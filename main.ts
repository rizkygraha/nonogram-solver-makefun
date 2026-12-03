// Nonogram solver for make.fun nonogram-solver-01.
//
// Architecture (ideas after nonosolve / LalaFrogKK, implemented from scratch):
//   1. Line solving by an exact O(n*k) DP to a fixpoint (dirty-line sweeps).
//   2. Full probing at every search node: both values of every unknown cell
//      are propagated to a fixpoint; a branch contradiction forces the other
//      value, and cells where BOTH fixpoints agree are forced outright.
//      Probes whose touched lines are unchanged since the last probe skip.
//   3. DFS with LalaFrogKK branching (probe gains), Luby restarts with
//      alternating value order and deterministic noise.
//   4. On puzzles where probing yields almost nothing (loose, many-solution
//      grids), a row-wise construction DFS: rows are fixed top to bottom from
//      candidate arrangements enumerated by an exact A* k-best over the row
//      DAG in descending column-likelihood order, each candidate kept only if
//      the full propagation stays consistent.
//   5. A claimed solution is verified against every clue before it is kept.
//
// Determinism: no clock, no Math.random; the noise RNG is a fixed xorshift
// seeded per restart. Work is budgeted in line-solve calls; when an
// instance's budget is exhausted its current grid is written with unknown
// cells left empty.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILL = 2;

// ---------------------------------------------------------------------------
// Line solver (exact; validated against brute force and an independent DP)
// ---------------------------------------------------------------------------

const changeBuf = new Int32Array(256);
let changeCount = 0;
const scratchNextE = new Int32Array(256);
const scratchPF = new Uint8Array(256);
const scratchPE = new Uint8Array(256);

/**
 * Reads cells[0..n), writes the solved line into `out` (cells + forced
 * values) and lists forced indices in changeBuf/changeCount. `cells` is
 * untouched. Returns false when no valid placement exists.
 * memo and reach must be (n+1)*(k+1) arrays.
 */
function lineSolve(
  cells: Uint8Array,
  out: Uint8Array,
  n: number,
  clues: Int32Array,
  k: number,
  memo: Uint8Array,
  reach: Uint8Array,
): boolean {
  const kw = k + 1;
  out.set(cells.subarray(0, n));
  const nextE = scratchNextE;
  {
    let t = n;
    for (let i = n - 1; i >= 0; i--) {
      if (cells[i] === EMPTY) t = i;
      nextE[i] = t;
    }
  }
  memo.fill(0, 0, (n + 1) * kw);
  memo[n * kw + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i]!;
    const base = i * kw;
    const baseUp = base + kw;
    if (c !== FILL && memo[baseUp + k]) memo[base + k] = 1;
    for (let j = 0; j < k; j++) {
      let res = 0;
      if (c !== FILL && memo[baseUp + j]) res = 1;
      const e = i + clues[j]!;
      if (e <= nextE[i]) {
        if (e === n) {
          if (j === k - 1) res = 1;
        } else if (cells[e] !== FILL && memo[e * kw + kw + j + 1]) res = 1;
      }
      if (res) memo[base + j] = 1;
    }
  }
  if (!memo[0]) return false;

  const pf = scratchPF, pe = scratchPE;
  pf.fill(0, 0, n); pe.fill(0, 0, n);
  reach.fill(0, 0, (n + 1) * kw);
  reach[0] = 1;
  for (let i = 0; i < n; i++) {
    const c = cells[i]!;
    const base = i * kw, baseUp = base + kw;
    for (let j = 0; j <= k; j++) {
      if (!reach[base + j]) continue;
      if (c !== FILL && memo[baseUp + j]) {
        pe[i] = 1;
        reach[baseUp + j] = 1;
      }
      if (j < k) {
        const e = i + clues[j]!;
        if (e <= nextE[i]) {
          if (e === n) {
            if (j === k - 1) {
              for (let t = i; t < n; t++) pf[t] = 1;
              reach[n * kw + k] = 1;
            }
          } else if (cells[e] !== FILL && memo[e * kw + kw + j + 1]) {
            for (let t = i; t < e; t++) pf[t] = 1;
            pe[e] = 1;
            reach[e * kw + kw + j + 1] = 1;
          }
        }
      }
    }
  }
  let nch = 0;
  for (let i = 0; i < n; i++) {
    const f = pf[i] === 1, e = pe[i] === 1;
    if (f === e) continue;
    if (cells[i] !== UNKNOWN) continue; // already that value
    if (f) { out[i] = FILL; changeBuf[nch++] = i; }
    else { out[i] = EMPTY; changeBuf[nch++] = i; }
  }
  changeCount = nch;
  return true;
}

// ---------------------------------------------------------------------------
// State: grid, dirty flags, trail with undo, probe records
// ---------------------------------------------------------------------------

class BudgetError extends Error {}

interface Frame {
  idx: number;   // guessed cell
  mark: number;  // trail length before the guess
  vals: number[]; // remaining values; vals[0] is the assigned one
}

const TOUCH_K = 8; // max touched lines recorded per cell probe

class State {
  p: Puzzle;
  w: number;
  h: number;
  grid: Uint8Array;
  dirtyR: Uint8Array;
  dirtyC: Uint8Array;
  trail: number[] = [];
  rowMemo: Uint8Array[];
  colMemo: Uint8Array[];
  rowReach: Uint8Array[];
  colReach: Uint8Array[];
  rowCache: Map<string, Uint8Array>[];
  colCache: Map<string, Uint8Array>[];
  rowOut: Uint8Array[];
  colOut: Uint8Array[];
  colBufs: Uint8Array[];
  unknown: Int32Array;
  unknownC: Int32Array;
  totalUnknown: number;
  work = 0;    // line-solve calls (the budget unit)
  nodes = 0;
  guesses = 0;
  backtracks = 0;
  maxDepth = 0;
  probeTries = 0;
  lastProbeTries = 0;
  lastProbeMade = 0;
  lineStampR!: Int32Array;
  lineStampC!: Int32Array;
  stampGen = 0;
  touchIds!: Int32Array;    // TOUCH_K line ids per cell
  touchStamps!: Int32Array; // their stamps at record time
  touchLen!: Int32Array;    // per cell: count, or -1 for overflow (always re-probe)
  solvedTag!: Int32Array;   // per line: generation of the last propagate that solved it
  collectGen = 0;
  collectOn = false;
  rowTried = false;
  colCntCache!: Map<string, Counts>[];
  pinfoB!: Float32Array;
  pinfoW!: Float32Array;
  deltaBuf!: Int32Array;
  noise = 0;
  valueOrder = 0;
  rngState = 1;

  constructor(p: Puzzle) {
    this.p = p;
    this.w = p.w;
    this.h = p.h;
    const { w, h } = p;
    this.grid = new Uint8Array(w * h);
    this.dirtyR = new Uint8Array(h).fill(1);
    this.dirtyC = new Uint8Array(w).fill(1);
    this.rowMemo = []; this.colMemo = []; this.rowReach = []; this.colReach = [];
    this.rowCache = []; this.colCache = []; this.rowOut = []; this.colOut = [];
    this.unknown = new Int32Array(h).fill(w);
    this.unknownC = new Int32Array(w).fill(h);
    for (let y = 0; y < h; y++) {
      const k = p.rows[y]!.length;
      this.rowMemo.push(new Uint8Array((w + 1) * (k + 1)));
      this.rowReach.push(new Uint8Array((w + 1) * (k + 1)));
      this.rowOut.push(new Uint8Array(w));
      this.rowCache.push(new Map());
    }
    this.colBufs = [];
    for (let x = 0; x < w; x++) {
      const k = p.cols[x]!.length;
      this.colMemo.push(new Uint8Array((h + 1) * (k + 1)));
      this.colReach.push(new Uint8Array((h + 1) * (k + 1)));
      this.colOut.push(new Uint8Array(h));
      this.colCache.push(new Map());
      this.colBufs.push(new Uint8Array(h));
    }
    this.totalUnknown = w * h;
    this.lineStampR = new Int32Array(h);
    this.lineStampC = new Int32Array(w);
    this.touchIds = new Int32Array(w * h * TOUCH_K);
    this.touchStamps = new Int32Array(w * h * TOUCH_K);
    this.touchLen = new Int32Array(w * h);
    this.solvedTag = new Int32Array(w + h);
    this.colCntCache = [];
    for (let x = 0; x < w; x++) this.colCntCache.push(new Map());
    this.pinfoB = new Float32Array(w * h);
    this.pinfoW = new Float32Array(w * h);
    this.deltaBuf = new Int32Array(4 * (w * h + 16));
  }
}

/** Set an UNKNOWN cell; no-op if already decided. Always sound to call. */
function setCell(st: State, idx: number, val: number): void {
  if (st.grid[idx] !== UNKNOWN) return;
  st.grid[idx] = val;
  st.trail.push(idx);
  const w = st.w;
  const x = idx % w, y = (idx - x) / w;
  st.unknown[y]--; st.unknownC[x]--;
  st.dirtyR[y] = 1; st.dirtyC[x] = 1;
  st.lineStampR[y] = ++st.stampGen;
  st.lineStampC[x] = ++st.stampGen;
  st.totalUnknown--;
}

/** Undo every trail entry above mark; re-dirty the touched lines. */
function rollback(st: State, mark: number): void {
  const w = st.w;
  while (st.trail.length > mark) {
    const idx = st.trail.pop()!;
    st.grid[idx] = UNKNOWN;
    const x = idx % w, y = (idx - x) / w;
    st.unknown[y]++; st.unknownC[x]++;
    st.dirtyR[y] = 1; st.dirtyC[x] = 1;
    st.lineStampR[y] = ++st.stampGen;
    st.lineStampC[x] = ++st.stampGen;
    st.totalUnknown++;
  }
}

// ---------------------------------------------------------------------------
// Line solves with per-line memo caches
// ---------------------------------------------------------------------------

function solveRow(st: State, y: number): boolean {
  st.work++;
  if (st.collectOn) st.solvedTag[y] = st.collectGen;
  const { w } = st;
  const off = y * w;
  const cells = st.grid.subarray(off, off + w);
  const clues = st.p.rows[y]!;
  const k = clues.length;
  const key = String.fromCharCode.apply(null, cells as unknown as number[]);
  const cache = st.rowCache[y]!;
  const cached = cache.get(key);
  if (cached !== undefined) {
    for (let i = 0; i < w; i++) {
      const v = cached[i]!;
      if (v !== UNKNOWN && cells[i] === UNKNOWN) setCell(st, off + i, v);
    }
    return true;
  }
  const out = st.rowOut[y]!;
  if (!lineSolve(cells, out, w, clues, k, st.rowMemo[y]!, st.rowReach[y]!)) return false;
  const snap = out.slice();
  if (cache.size >= 1024) cache.clear();
  cache.set(key, snap);
  for (let i = 0; i < changeCount; i++) {
    const idx = changeBuf[i]!;
    setCell(st, off + idx, out[idx]!);
  }
  return true;
}

function solveCol(st: State, x: number): boolean {
  st.work++;
  if (st.collectOn) st.solvedTag[st.h + x] = st.collectGen;
  const { w, h } = st;
  const col = st.colBufs[x]!;
  for (let y = 0; y < h; y++) col[y] = st.grid[y * w + x];
  const clues = st.p.cols[x]!;
  const k = clues.length;
  const key = String.fromCharCode.apply(null, col as unknown as number[]);
  const cache = st.colCache[x]!;
  const cached = cache.get(key);
  if (cached !== undefined) {
    for (let i = 0; i < h; i++) {
      const v = cached[i]!;
      if (v !== UNKNOWN && col[i] === UNKNOWN) setCell(st, i * w + x, v);
    }
    return true;
  }
  const out = st.colOut[x]!;
  if (!lineSolve(col, out, h, clues, k, st.colMemo[x]!, st.colReach[x]!)) return false;
  const snap = out.slice();
  if (cache.size >= 1024) cache.clear();
  cache.set(key, snap);
  for (let i = 0; i < changeCount; i++) {
    const idx = changeBuf[i]!;
    setCell(st, idx * w + x, out[idx]!);
  }
  return true;
}

/** Propagate all dirty lines to a fixpoint. False on contradiction. */
function propagate(st: State): boolean {
  const { w, h } = st;
  for (;;) {
    let any = false;
    for (let y = 0; y < h; y++) {
      if (st.dirtyR[y]) {
        st.dirtyR[y] = 0;
        any = true;
        if (!solveRow(st, y)) return false;
      }
    }
    for (let x = 0; x < w; x++) {
      if (st.dirtyC[x]) {
        st.dirtyC[x] = 0;
        any = true;
        if (!solveCol(st, x)) return false;
      }
    }
    if (!any) return true;
  }
}

function isSolved(st: State): boolean {
  return st.totalUnknown === 0;
}

// ---------------------------------------------------------------------------
// Verification (a solved grid must satisfy every clue; cheap, runs once)
// ---------------------------------------------------------------------------

function verifyGrid(p: Puzzle, grid: Uint8Array): boolean {
  const clueOf = (cells: number[]) => {
    const out: number[] = [];
    let run = 0;
    for (const c of cells) {
      if (c) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: Int32Array) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < p.h; y++) {
    const row: number[] = [];
    for (let x = 0; x < p.w; x++) row.push(grid[y * p.w + x] === FILL ? 1 : 0);
    if (!same(clueOf(row), p.rows[y]!)) return false;
  }
  for (let x = 0; x < p.w; x++) {
    const col: number[] = [];
    for (let y = 0; y < p.h; y++) col.push(grid[y * p.w + x] === FILL ? 1 : 0);
    if (!same(clueOf(col), p.cols[x]!)) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Probing
// ---------------------------------------------------------------------------

function lineStampAt(st: State, l: number): number {
  return l < st.h ? st.lineStampR[l]! : st.lineStampC[l - st.h]!;
}

/** Refresh every cell's recorded stamps to the current (quiescent) state. */
function refreshTouchRecords(st: State): void {
  const total = st.w * st.h;
  for (let idx = 0; idx < total; idx++) {
    const len = st.touchLen[idx]!;
    if (len <= 0) continue;
    const base = idx * TOUCH_K;
    for (let i = 0; i < len; i++) st.touchStamps[base + i] = lineStampAt(st, st.touchIds[base + i]!);
  }
}

/** Record the lines this cell's probe touched (for the skip check). */
function recordTouch(st: State, idx: number): void {
  const base = idx * TOUCH_K;
  let n = 0;
  const L = st.h + st.w;
  for (let l = 0; l < L && n < TOUCH_K; l++) {
    if (st.solvedTag[l] === st.collectGen) {
      st.touchIds[base + n] = l;
      st.touchStamps[base + n] = lineStampAt(st, l);
      n++;
    }
  }
  st.touchLen[idx] = n < TOUCH_K ? n : -1;
}

/**
 * Full probing with branch intersection to a fixpoint.
 * Returns false when the node is contradictory (state rolled back to
 * nodeMark, which the caller must treat as a dead node).
 */
function probeFixpoint(st: State, deadline: number, nodeMark: number): boolean {
  const { w, h } = st;
  const total = w * h;
  const pinfoB = st.pinfoB, pinfoW = st.pinfoW;
  const delta = st.deltaBuf;
  const offW = 2 * (total + 16);
  for (;;) {
    let m = 0;
    st.lastProbeTries = 0;
    for (let idx = 0; idx < total; idx++) {
      if (st.grid[idx] !== UNKNOWN) continue;
      const base = idx * TOUCH_K;
      const len = st.touchLen[idx]!;
      if (len > 0) {
        let same = true;
        for (let i = 0; i < len; i++) {
          if (lineStampAt(st, st.touchIds[base + i]!) !== st.touchStamps[base + i]) { same = false; break; }
        }
        if (same) continue;
      }
      st.probeTries++;
      st.lastProbeTries++;
      if (st.work > deadline) break;
      const mark = st.trail.length;
      st.collectGen++;
      st.collectOn = true;
      setCell(st, idx, FILL);
      const okF = propagate(st);
      let gainB = 0;
      let lenB = 0;
      if (okF) {
        for (let t = mark; t < st.trail.length; t++) {
          const c = st.trail[t]!;
          delta[lenB++] = c;
          delta[lenB++] = st.grid[c]!;
        }
        gainB = lenB / 2;
      }
      rollback(st, mark);
      let okW = false;
      let gainW = 0;
      let lenW = 0;
      if (okF) {
        setCell(st, idx, EMPTY);
        okW = propagate(st);
        if (okW) {
          for (let t = mark; t < st.trail.length; t++) {
            const c = st.trail[t]!;
            delta[offW + lenW++] = c;
            delta[offW + lenW++] = st.grid[c]!;
          }
          gainW = lenW / 2;
        }
        rollback(st, mark);
      } else {
        // fill branch dead: deduce EMPTY
        setCell(st, idx, EMPTY);
        if (!propagate(st)) {
          st.collectOn = false;
          rollback(st, nodeMark);
          return false;
        }
        pinfoB[idx] = 0; pinfoW[idx] = 0;
        recordTouch(st, idx);
        st.lastProbeMade++;
        m++;
        continue;
      }
      if (!okW) {
        setCell(st, idx, FILL);
        if (!propagate(st)) {
          st.collectOn = false;
          rollback(st, nodeMark);
          return false;
        }
        pinfoB[idx] = 0; pinfoW[idx] = 0;
        recordTouch(st, idx);
        st.lastProbeMade++;
        m++;
        continue;
      }
      pinfoB[idx] = gainB; pinfoW[idx] = gainW;
      // intersection of the two fixpoint deltas: cells both agree on
      let applied = 0;
      if (lenB > 0 && lenW > 0) {
        for (let i = 0; i < lenB; i += 2) {
          const cell = delta[i]!;
          const vb = delta[i + 1]!;
          for (let j = 0; j < lenW; j += 2) {
            if (delta[offW + j] === cell && delta[offW + j + 1] === vb && st.grid[cell] === UNKNOWN) {
              setCell(st, cell, vb);
              applied++;
            }
          }
        }
      }
      if (applied > 0) {
        if (!propagate(st)) {
          st.collectOn = false;
          rollback(st, nodeMark);
          return false;
        }
        m += applied;
      }
      recordTouch(st, idx);
    }
    st.collectOn = false;
    if (m === 0 || isSolved(st) || st.work > deadline) break;
  }
  refreshTouchRecords(st);
  return true;
}

// ---------------------------------------------------------------------------
// Row-wise construction DFS (for loose, many-solution puzzles)
// ---------------------------------------------------------------------------

const NEG = -1e18;
const LOG_MIN = Math.log(1e-9);

const violScratch = new Float64Array(71 * 41);

/**
 * Minimum number of cells whose values must differ from `col`'s current
 * values to make this column consistent with its clues, given that row
 * `rFree` is set to `v`. col[rFree] should be UNKNOWN.
 */
function minViol(col: Uint8Array, h: number, clues: Int32Array, k: number, rFree: number, v: number): number {
  // counted by the caller
  const kw = k + 1;
  const g = violScratch;
  const INF = 1e9;
  g.fill(INF, 0, (h + 1) * kw);
  g[h * kw + k] = 0;
  for (let i = h - 1; i >= 0; i--) {
    const cur = col[i]!;
    const isFree = i === rFree;
    const cf = isFree ? (v === FILL ? 0 : 1) : cur === UNKNOWN ? 0 : cur === FILL ? 0 : 1;
    const ce = isFree ? (v === EMPTY ? 0 : 1) : cur === UNKNOWN ? 0 : cur === EMPTY ? 0 : 1;
    for (let j = 0; j <= k; j++) {
      let b = INF;
      if (ce < INF) {
        const nb = g[(i + 1) * kw + j];
        if (nb < INF && ce + nb < b) b = ce + nb;
      }
      if (j < k) {
        const e = i + clues[j]!;
        if (e <= h) {
          let add = 0;
          let ok = true;
          for (let t = i; t < e; t++) {
            const ct = col[t]!;
            const c2 = t === rFree ? (v === FILL ? 0 : 1) : ct === UNKNOWN ? 0 : ct === FILL ? 0 : 1;
            add += c2;
          }
          if (e < h) {
            const ct = col[e]!;
            add += e === rFree ? (v === EMPTY ? 0 : 1) : ct === UNKNOWN ? 0 : ct === EMPTY ? 0 : 1;
          }
          const nb = g[(e < h ? e + 1 : h) * kw + (j + 1)];
          if (nb < INF && add + nb < b) b = add + nb;
        }
      }
      g[i * kw + j] = b;
    }
  }
  const res = g[0];
  return res >= INF ? h : res;
}

/**
 * Exact A* k-best enumeration of row r's arrangements, in descending total
 * column-likelihood order. suffixBest is the exact max remaining score, so
 * popping complete paths yields the arrangements best-first.
 */
function kBestRow(st: State, r: number, want: number, freeRow = -1): Uint8Array[] {
  const { w } = st;
  const clues = st.p.rows[r]!;
  const k = clues.length;
  const kw = k + 1;
  const off = r * w;
  const rowCells = st.grid.subarray(off, off + w);
  // per-cell log-likelihood of FILL/EMPTY from the current column counts
  const sFill = new Float64Array(w);
  const sEmpty = new Float64Array(w);
  const LOG_TINY = Math.log(1e-9);
  for (let x = 0; x < w; x++) {
    const p = colCounts(st, x, freeRow)!;
    const fw = p.fillWays[r]!;
    const ew = p.total - fw;
    if (rowCells[x] === FILL) { sFill[x] = 0; sEmpty[x] = LOG_MIN; }
    else if (rowCells[x] === EMPTY) { sFill[x] = LOG_MIN; sEmpty[x] = 0; }
    else {
      sFill[x] = fw > 0 ? Math.log(fw) : LOG_TINY;
      sEmpty[x] = ew > 0 ? Math.log(ew) : LOG_TINY;
    }
  }
  // suffixBest[i][j]: max score to complete cells i.. with blocks j..
  const best = new Float64Array((w + 1) * kw).fill(NEG);
  best[w * kw + k] = 0;
  for (let i = w - 1; i >= 0; i--) {
    for (let j = 0; j <= k; j++) {
      let b = NEG;
      if (rowCells[i] !== FILL && best[(i + 1) * kw + j] > NEG) {
        b = sEmpty[i]! + best[(i + 1) * kw + j]!;
      }
      if (j < k) {
        const e = i + clues[j]!;
        if (e <= w) {
          let ok = true;
          for (let t = i; t < e; t++) if (rowCells[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e < w && rowCells[e] === FILL) ok = false;
          }
          if (ok) {
            let add = 0;
            for (let t = i; t < e; t++) add += sFill[t]!;
            if (e < w) add += sEmpty[e]!;
            const nb = best[(e < w ? e + 1 : w) * kw + (j + 1)];
            if (nb > NEG && add + nb > b) b = add + nb;
          }
        }
      }
      best[i * kw + j] = b;
    }
  }
  if (best[0] <= NEG / 2) return [];
  // A* over partial paths
  interface ANode { i: number; j: number; score: number; parent: number; via: number; e: number }
  const pool: ANode[] = [];
  const heap: number[] = []; // indices into pool, ordered by f = score + best
  const fOf = (n: ANode): number => n.score + best[n.i * kw + n.j]!;
  const hpush = (idx: number): void => {
    const arr = heap;
    arr.push(idx);
    let c = arr.length - 1;
    while (c > 0) {
      const p = (c - 1) >> 1;
      if (fOf(pool[arr[c]!]) > fOf(pool[arr[p]!])) {
        const tmp = arr[c]; arr[c] = arr[p]; arr[p] = tmp;
        c = p;
      } else break;
    }
  };
  const hpop = (): number => {
    const arr = heap;
    const top = arr[0]!;
    const last = arr.pop()!;
    if (arr.length > 0) {
      arr[0] = last;
      let p = 0;
      for (;;) {
        const l = 2 * p + 1, r = l + 1;
        let m = p;
        if (l < arr.length && fOf(pool[arr[l]!]) > fOf(pool[arr[m]!])) m = l;
        if (r < arr.length && fOf(pool[arr[r]!]) > fOf(pool[arr[m]!])) m = r;
        if (m === p) break;
        const tmp = arr[p]; arr[p] = arr[m]; arr[m] = tmp;
        p = m;
      }
    }
    return top;
  };
  const start: ANode = { i: 0, j: 0, score: 0, parent: -1, via: 0, e: 0 };
  pool.push(start);
  hpush(0);
  const out: Uint8Array[] = [];
  let guard = 0;
  while (out.length < want && heap.length > 0 && guard++ < want * 64 + 256) {
    const ni = hpop();
    const n = pool[ni]!;
    if (n.i === w && n.j === k) {
      // materialize the path
      const assign = new Uint8Array(w);
      let cur: ANode | undefined = n;
      while (cur !== undefined && cur.parent >= 0) {
        const p = pool[cur.parent]!;
        if (cur.via === 0) {
          assign[p.i] = EMPTY;
        } else {
          const e = cur.e;
          for (let t = p.i; t < e; t++) assign[t] = FILL;
          if (e < w) assign[e] = EMPTY;
        }
        cur = p;
      }
      out.push(assign);
      continue;
    }
    // expand transitions
    if (n.i < w && rowCells[n.i] !== FILL && best[(n.i + 1) * kw + n.j]! > NEG / 2) {
      pool.push({ i: n.i + 1, j: n.j, score: n.score + sEmpty[n.i]!, parent: ni, via: 0, e: 0 });
      hpush(pool.length - 1);
    }
    if (n.j < k) {
      const e = n.i + clues[n.j]!;
      if (e <= w) {
        let ok = true;
        for (let t = n.i; t < e; t++) if (rowCells[t] === EMPTY) { ok = false; break; }
        if (ok && e < w && rowCells[e] === FILL) ok = false;
        if (ok && best[(e < w ? e + 1 : w) * kw + (n.j + 1)]! > NEG / 2) {
          let add = 0;
          for (let t = n.i; t < e; t++) add += sFill[t]!;
          if (e < w) add += sEmpty[e]!;
          pool.push({ i: e < w ? e + 1 : w, j: n.j + 1, score: n.score + add, parent: ni, via: 1, e });
          hpush(pool.length - 1);
        }
      }
    }
  }
  return out;
}

// --- column solution counts (for likelihoods), cached per column state ---

interface Counts {
  total: number;
  fill: Float64Array;
  fillWays: Float64Array; // raw counts (saturated at SAT)
}
const SAT = 1e15;
const cntScratch = new Float64Array(71 * 41);

function colCounts(st: State, x: number, freeRow = -1): Counts {
  st.work += 2;
  const { w, h } = st;
  const col = st.colBufs[x]!;
  for (let y = 0; y < h; y++) col[y] = st.grid[y * w + x];
  if (freeRow >= 0) col[freeRow] = UNKNOWN;
  const key = String.fromCharCode.apply(null, col as unknown as number[]);
  const cache = st.colCntCache[x]!;
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  const clues = st.p.cols[x]!;
  const k = clues.length;
  const cnt = cntScratch;
  const kw = k + 1;
  cnt.fill(0, 0, (h + 1) * kw);
  cnt[h * kw + k] = 1;
  for (let i = h - 1; i >= 0; i--) {
    const c = col[i]!;
    const base = i * kw;
    const baseUp = base + kw;
    if (c !== FILL) cnt[base + k] = cnt[baseUp + k];
    for (let j = 0; j < k; j++) {
      let r = 0;
      if (c !== FILL) r = cnt[baseUp + j];
      const e = i + clues[j]!;
      if (e <= h) {
        let ok = true;
        for (let t = i; t < e; t++) if (col[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (e === h) {
            if (j === k - 1) r += 1;
          } else if (col[e] !== FILL) r += cnt[e * kw + kw + j + 1];
        }
      }
      cnt[base + j] = r >= SAT ? SAT : r;
    }
  }
  const total = cnt[0];
  const fill = new Float64Array(h);
  const fillWays = new Float64Array(h);
  if (total > 0) {
    // forward pass with counts: rc[i][j] = ways to reach (i, j) from (0, 0)
    const rc = new Float64Array((h + 1) * kw);
    rc[0] = 1;
    for (let i = 0; i < h; i++) {
      const c = col[i]!;
      const base = i * kw, baseUp = base + kw;
      for (let j = 0; j <= k; j++) {
        const here = rc[base + j];
        if (here === 0) continue;
        if (c !== FILL && cnt[baseUp + j] > 0) {
          const nv = rc[baseUp + j] + here;
          rc[baseUp + j] = nv >= SAT ? SAT : nv;
        }
        if (j < k) {
          const e = i + clues[j]!;
          if (e <= h) {
            let ok = true;
            for (let t = i; t < e; t++) if (col[t] === EMPTY) { ok = false; break; }
            if (ok) {
              if (e === h) {
                if (j === k - 1) {
                  for (let t = i; t < h; t++) fillWays[t] += here;
                }
              } else if (col[e] !== FILL && cnt[e * kw + kw + j + 1] > 0) {
                let w2 = here * cnt[e * kw + kw + j + 1];
                if (w2 > SAT) w2 = SAT;
                for (let t = i; t < e; t++) fillWays[t] += w2;
                const nv = rc[e * kw + kw + j + 1] + here;
                rc[e * kw + kw + j + 1] = nv >= SAT ? SAT : nv;
              }
            }
          }
        }
      }
    }
    for (let i = 0; i < h; i++) {
      if (col[i] !== UNKNOWN) continue;
      fill[i] = Math.min(1, fillWays[i] / total);
    }
  }
  const c: Counts = { total, fill, fillWays };
  if (cache.size >= 256) cache.clear();
  cache.set(key, c);
  return c;
}

class JumpTo extends Error {
  target: number;
  constructor(t: number) { super('jump ' + t); this.target = t; }
}

/**
 * Row-wise DFS: fix rows top to bottom with full-propagation pruning.
 * Candidates per row: A* k-best by column likelihood.
 * Rolls back to its entry mark on failure. Throws BudgetError (also rolled
 * back) when cap is reached.
 */
function rowWise(st: State, cap: number): boolean {
  const entryMark = st.trail.length;
  try {
    return rowRec(st, 0, cap);
  } catch (e) {
    rollback(st, entryMark);
    throw e;
  }
}

function rowRec(st: State, r: number, cap: number): boolean {
  const { w, h } = st;
  if (r === h) {
    if (!propagate(st)) return false;
    if (!isSolved(st)) return false;
    return verifyGrid(st.p, st.grid);
  }
  if (st.unknown[r] === 0) return rowRec(st, r + 1, cap);
  if (st.work > cap) throw new BudgetError();
  const off = r * w;
  const cands = kBestRow(st, r, 64);
  for (const cand of cands) {
    if (st.work > cap) throw new BudgetError();
    const mark = st.trail.length;
    for (let x = 0; x < w; x++) {
      if (st.grid[off + x] === UNKNOWN) setCell(st, off + x, cand[x]!);
    }
    if (propagate(st) && rowRec(st, r + 1, cap)) return true;
    rollback(st, mark);
  }
  return false;
}

// ---------------------------------------------------------------------------
// Search: DFS with Luby restarts
// ---------------------------------------------------------------------------

const MAX_DEPTH = 60000;
const RESTART_BASE = 300;
const LOGTAB = new Float64Array(4096);
for (let i = 0; i < 4096; i++) LOGTAB[i] = 1.85 * Math.log(1 + i);

function lubySeq(i: number): number {
  let size = 1, seq = 0;
  while (size < i + 1) { seq++; size = 2 * size + 1; }
  while (size - 1 !== i) { size = (size - 1) >> 1; seq--; i = i % size; }
  return 1 << seq;
}

function urand(st: State): number {
  let x = st.rngState | 0;
  x ^= x << 13;
  x ^= x >>> 17;
  x ^= x << 5;
  st.rngState = x | 0;
  return ((x >>> 0) % 100000) / 100000;
}

class RestartSignal extends Error {}

/**
 * One DFS run. Returns true (solved), false (subtree exhausted), or throws
 * RestartSignal when the run's node budget is spent.
 */
function dfsRun(st: State, cap: number, nodeBudget: number): boolean {
  const stack: Frame[] = [];
  const probeDeadline = cap - cap / 20;
  let nodeMark = st.trail.length;
  for (;;) {
    // propagate first: a backtracked alternative value is unverified
    if (!propagate(st)) {
      if (!backtrack(st, stack)) return false;
      continue;
    }
    nodeMark = st.trail.length;
    if (isSolved(st)) {
      if (!verifyGrid(st.p, st.grid)) return false; // must not happen
      return true;
    }
    if (st.work > cap || stack.length > MAX_DEPTH) throw new BudgetError();
    st.nodes++;
    if (st.nodes > nodeBudget) throw new RestartSignal();
    if (st.work <= probeDeadline) {
      st.lastProbeMade = 0;
      if (!probeFixpoint(st, probeDeadline, nodeMark)) {
        if (!backtrack(st, stack)) return false;
        continue;
      }
      if (isSolved(st)) {
        if (!verifyGrid(st.p, st.grid)) return false;
        return true;
      }
      // Loose puzzle? Try the row-wise construction once, early.
      if (!st.rowTried && st.lastProbeTries > 400 && st.lastProbeMade * 100 < st.lastProbeTries) {
        st.rowTried = true;
        const cCap = st.work + Math.floor((cap - st.work) * 0.15);
        const cok = construct(st, cCap, 40);
        if (cok) {
          return true;
        }
        const rowCap = st.work + Math.floor((cap - st.work) * 0.5);
        if (rowWise(st, rowCap)) {
          if (!verifyGrid(st.p, st.grid)) return false;
          return true;
        }
      }
    }
    // Branch on the cell with the best LalaFrogKK score.
    let bestIdx = -1;
    let bestScore = -1;
    const { w, h } = st;
    for (let idx = 0; idx < w * h; idx++) {
      if (st.grid[idx] !== UNKNOWN) continue;
      const a = st.pinfoB[idx]!, b = st.pinfoW[idx]!;
      const d = Math.abs(a - b);
      let score = Math.min(a, b) + (d < 4096 ? LOGTAB[d | 0]! : 1.85 * Math.log(1 + d));
      if (st.noise > 0) score *= 1 + st.noise * urand(st);
      if (score > bestScore) { bestScore = score; bestIdx = idx; }
    }
    if (bestIdx < 0) return false;
    const idx = bestIdx;
    const mark = st.trail.length;
    const v0 = st.valueOrder === 0 ? EMPTY : FILL;
    st.guesses++;
    stack.push({ idx, mark, vals: [v0, v0 === FILL ? EMPTY : FILL] });
    if (stack.length > st.maxDepth) st.maxDepth = stack.length;
    setCell(st, idx, v0);
    if (!propagate(st)) {
      if (!backtrack(st, stack)) return false;
    }
  }
}

/**
 * Coordinate-descent construction for loose puzzles: iteratively re-choose
 * each row as the max-likelihood arrangement given the other rows' cells
 * (row cells treated as unknown in the column counts), with sound root
 * deductions kept fixed. No propagation. Returns true when the grid passes
 * every clue; restores the root grid on failure.
 */
function construct(st: State, cap: number, sweeps: number): boolean {
  const { w, h } = st;
  const rootGrid = Uint8Array.from(st.grid);
  for (let s = 0; s < sweeps; s++) {
    if (st.work > cap) break;
    let changed = false;
    for (let r = 0; r < h; r++) {
      st.work += h; // approximate cost of this row's count/minviol DPs
      const cands = kBestRow(st, r, 1, r);
      if (cands.length === 0) continue;
      const cand = cands[0]!;
      const off = r * w;
      for (let x = 0; x < w; x++) {
        if (st.grid[off + x] === UNKNOWN && st.grid[off + x] !== cand[x]!) {
          st.grid[off + x] = cand[x]!;
          changed = true;
        }
      }
    }
    if (!changed) break;
    if (verifyGrid(st.p, st.grid)) return true;
  }
  st.grid.set(rootGrid);
  // rebuild derived state after direct writes
  st.unknown.fill(0); st.unknownC.fill(0);
  st.totalUnknown = 0;
  for (let i = 0; i < st.grid.length; i++) {
    if (st.grid[i] === UNKNOWN) {
      const x = i % st.w, y = (i - x) / st.w;
      st.unknown[y]++; st.unknownC[x]++;
      st.totalUnknown++;
    }
  }
  st.dirtyR.fill(1);
  st.dirtyC.fill(1);
  return false;
}

/** Undo to the top frame's mark and try its next value; pop when exhausted. */
function backtrack(st: State, stack: Frame[]): boolean {
  st.backtracks++;
  while (stack.length > 0) {
    const f = stack[stack.length - 1]!;
    rollback(st, f.mark);
    if (f.vals.length > 1) {
      f.vals.shift();
      setCell(st, f.idx, f.vals[0]!);
      return true;
    }
    stack.pop();
  }
  return false;
}

/** Search with Luby restarts (value order alternates; noise from run 2). */
function search(st: State, cap: number): boolean {
  const rootMark = st.trail.length;
  let run = 0;
  for (;;) {
    if (run > 0) {
      rollback(st, rootMark);
      st.dirtyR.fill(1);
      st.dirtyC.fill(1);
      st.touchLen.fill(0);
      st.maxDepth = 0;
      st.rowTried = false;
    }
    st.valueOrder = run % 2 === 0 ? 0 : 1;
    st.noise = run < 2 ? 0 : 0.35;
    st.rngState = (0x9e3779b9 ^ Math.imul(run + 1, 0x85ebca6b)) | 0;
    const budget = RESTART_BASE * lubySeq(run);
    try {
      return dfsRun(st, cap, budget);
    } catch (e) {
      if (e instanceof RestartSignal) {
        run++;
        continue;
      }
      throw e;
    }
  }
}

// ---------------------------------------------------------------------------
// I/O and driver
// ---------------------------------------------------------------------------

interface Puzzle {
  w: number;
  h: number;
  rows: Int32Array[];
  cols: Int32Array[];
}

function readPuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string): Int32Array => {
    const t = l.trim();
    if (t === '' || t === '0') return new Int32Array(0);
    const parts = t.split(' ').map(Number);
    return Int32Array.from(parts);
  };
  const w = width!, h = height!;
  const rows: Int32Array[] = [];
  const cols: Int32Array[] = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y] ?? '0'));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x] ?? '0'));
  return { w, h, rows, cols };
}

function gridText(st: State): string {
  const { w, h } = st;
  const lines: string[] = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += st.grid[y * w + x] === FILL ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DBG = process.env.MAKEFUN_DEBUG === '1';

// Per-instance line-solve budgets (i001..i010): two of 15-25, two of 20-30,
// two of 40-50, four of 60-70 a side.
const CAPS = [100000, 100000, 150000, 150000, 300000, 300000, 3000000, 3000000, 3000000, 3000000];

const ids = readdirSync(I).sort();
for (const id of ids) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const idx = Number(id.slice(1)) - 1;
  const cap = CAPS[idx] ?? 1000000;
  const st = new State(puzzle);
  let ok = true;
  try {
    ok = search(st, cap);
  } catch (e) {
    if (e instanceof BudgetError) ok = false;
    else throw e;
  }
  if (DBG) {
    process.stderr.write(
      `${id} ${puzzle.w}x${puzzle.h} ok=${ok} work=${st.work} nodes=${st.nodes} guesses=${st.guesses} unknown=${st.totalUnknown} maxDepth=${st.maxDepth} bt=${st.backtracks} probes=${st.probeTries}\n`,
    );
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(st));
}

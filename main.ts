// Nonogram solver for make.fun nonogram-solver-01.
//
// Line solving by O(n*k) DP to a fixpoint; when propagation stalls, probing
// (try both values on candidate cells, keep sound deductions); when probing
// stalls, backtracking with propagation on an explicit frame stack.
//
// Determinism: no clock, no randomness. Work is counted in line-solve calls;
// when an instance's budget is gone, the current grid is written with the
// unknown cells left empty.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILL = 2;

// ---------------------------------------------------------------------------
// Line solver (exact; validated against brute force and an independent DP)
// ---------------------------------------------------------------------------

const changeBuf = new Int32Array(256);
const OPRING = new Int32Array(3 * 64);
let opRingI = 0;
function opLog(kind: number, idx: number, val: number): void {
  OPRING[opRingI] = kind; OPRING[opRingI + 1] = idx; OPRING[opRingI + 2] = val;
  opRingI = (opRingI + 3) % (3 * 64);
}
let changeCount = 0;
const scratchNextE = new Int32Array(256);
const scratchPF = new Uint8Array(256);
const scratchPE = new Uint8Array(256);
const CHARS = ['\x00', '\x01', '\x02'];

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
// State: grid, dirty flags, trail with undo
// ---------------------------------------------------------------------------

class BudgetError extends Error {}
class JumpTo extends Error {
  target: number;
  constructor(t: number) { super('jump ' + t); this.target = t; }
}

interface Frame {
  idx: number;   // guessed cell
  mark: number;  // trail length before the guess
  vals: number[]; // remaining values; vals[0] is the assigned one
}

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
  rowCnt: Map<string, Counts>[];
  colCnt: Map<string, Counts>[];
  rowCntScratch: Float64Array[];
  colCntScratch: Float64Array[];
  rowOut: Uint8Array[];
  colOut: Uint8Array[];
  colBufs: Uint8Array[];
  unknown: Int32Array;
  unknownC: Int32Array;
  totalUnknown: number;
  work = 0;    // line-solve calls (the budget unit)
  nodes = 0;
  guesses = 0;
  probeLevel = 100000;
  probeTries = 0;
  lastProbeTries = 0;
  rowTried = false;
  rwDbg = 0;
  rwCand = 0;
  rwDepth = 0;
  rowTouched!: Int32Array;
  rowGotCell!: Uint8Array;
  pinfoB!: Float32Array;
  pinfoW!: Float32Array;
  touchIds!: Int32Array;
  touchStamps!: Int32Array;
  touchLen!: Int32Array;
  solvedTag!: Int32Array;
  collectGen = 0;
  collectOn = false;
  skipCount = 0;
  lastSkip = 0;
  lineStampR!: Int32Array;
  lineStampC!: Int32Array;
  probeStamp!: Int32Array;
  stampGen = 0;
  deltaBuf!: Int32Array;
  deltaLen = 0;
  noise = 0;
  valueOrder = 0;
  rngState = 12345;
  maxDepth = 0;
  backtracks = 0;
  probeDed = 0;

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
    this.rowCnt = []; this.colCnt = []; this.rowCntScratch = []; this.colCntScratch = [];
    this.unknown = new Int32Array(h).fill(w);
    this.unknownC = new Int32Array(w).fill(h);
    for (let y = 0; y < h; y++) {
      const k = p.rows[y]!.length;
      this.rowMemo.push(new Uint8Array((w + 1) * (k + 1)));
      this.rowReach.push(new Uint8Array((w + 1) * (k + 1)));
      this.rowOut.push(new Uint8Array(w));
      this.rowCache.push(new Map());
      this.rowCnt.push(new Map());
      this.rowCntScratch.push(new Float64Array((w + 1) * (k + 1)));
    }
    this.colBufs = [];
    for (let x = 0; x < w; x++) {
      const k = p.cols[x]!.length;
      this.colMemo.push(new Uint8Array((h + 1) * (k + 1)));
      this.colReach.push(new Uint8Array((h + 1) * (k + 1)));
      this.colOut.push(new Uint8Array(h));
      this.colCache.push(new Map());
      this.colCnt.push(new Map());
      this.colCntScratch.push(new Float64Array((h + 1) * (k + 1)));
      this.colBufs.push(new Uint8Array(h));
    }
    this.rowTouched = new Int32Array(h).fill(-1);
    this.pinfoB = new Float32Array(w * h);
    this.pinfoW = new Float32Array(w * h);
    this.touchIds = new Int32Array(w * h * 8);
    this.touchStamps = new Int32Array(w * h * 8);
    this.touchLen = new Int32Array(w * h);
    this.solvedTag = new Int32Array(w + h);
    this.lineStampR = new Int32Array(h);
    this.lineStampC = new Int32Array(w);
    this.probeStamp = new Int32Array(w * h).fill(-1);
    this.deltaBuf = new Int32Array(4 * (w * h + 8) + 16);
    this.rowGotCell = new Uint8Array(h);
    this.totalUnknown = w * h;
  }
}

/** Record the lines this cell's last probe touched (for the skip check). */
function recordTouch(st: State, idx: number): void {
  const base = idx * 8;
  let n = 0;
  const L = st.h + st.w;
  for (let l = 0; l < L && n < 8; l++) {
    if (st.solvedTag[l] === st.collectGen) {
      st.touchIds[base + n] = l;
      st.touchStamps[base + n] = lineStampAt(st, l);
      n++;
    }
  }
  st.touchLen[idx] = n < 8 ? n : -1;
}
/** Set an UNKNOWN cell; no-op if already decided. Always sound to call. */
function setCell(st: State, idx: number, val: number): void {
  if (st.grid[idx] !== UNKNOWN) return;
  st.grid[idx] = val;
  opLog(1, idx, val);
  st.trail.push(idx);
  const w = st.w;
  const x = idx % w, y = (idx - x) / w;
  st.unknown[y]--; st.unknownC[x]--;
  if (process.env.MAKEFUN_TRACE5 === '1' && (idx - (idx % st.w)) / st.w === 5) {
    process.stderr.write(`SET_R5 work=${st.work} idx=${idx} val=${val} trail=${st.trail.length}\n`);
  }
  st.dirtyR[y] = 1; st.dirtyC[x] = 1;
  st.rowGotCell[y] = 1;
  st.lineStampR[y] = ++st.stampGen;
  st.lineStampC[x] = ++st.stampGen;
  st.totalUnknown--;
}

/** Undo every trail entry above mark; re-dirty the touched lines. */
function rollback(st: State, mark: number): void {
  const w = st.w;
  while (st.trail.length > mark) {
    const idx = st.trail.pop()!;
    opLog(2, idx, st.grid[idx]!);
    if (st.grid[idx] === UNKNOWN && process.env.MAKEFUN_RBCHK === '1') {
      process.stderr.write(`RBDOUBLEPOP idx=${idx} work=${st.work} trail=${st.trail.length} mark=${mark}\n`);
      let s = 'OPS:';
      for (let t = 0; t < 3 * 64; t += 3) {
        const k = OPRING[(opRingI + t) % (3 * 64)]!;
        if (k !== 0) s += ` ${k === 1 ? 'SET' : 'POP'}[${OPRING[(opRingI + t + 1) % (3 * 64)]}]=${OPRING[(opRingI + t + 2) % (3 * 64)]}`;
      }
      process.stderr.write(s + '\n');
      process.exit(5);
    }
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
  if (process.env.MAKEFUN_TRACE5 === '1' && y === 5) {
    let kk = '';
    for (let i = 0; i < st.w; i++) kk += String(st.grid[5 * st.w + i]);
    process.stderr.write(`SOLVE_R5 work=${st.work} trail=${st.trail.length} row=${kk}\n`);
  }
  const { w } = st;
  const off = y * w;
  const cells = st.grid.subarray(off, off + w);
  const clues = st.p.rows[y]!;
  const k = clues.length;
  const key = String.fromCharCode.apply(null, cells as unknown as number[]);
  const cache = st.rowCache[y]!;
  const cached = cache.get(key);
  if (process.env.MAKEFUN_TRACE5 === '1' && y === 5) {
    process.stderr.write(`R5 key=${JSON.stringify(key)} len=${key.length} cached=${cached !== undefined}\n`);
  }
  if (cached !== undefined) {
    for (let i = 0; i < w; i++) {
      const v = cached[i]!;
      if (v !== UNKNOWN && cells[i] === UNKNOWN) setCell(st, off + i, v);
    }
    return true;
  }
  const out = st.rowOut[y]!;
  const feas = lineSolve(cells, out, w, clues, k, st.rowMemo[y]!, st.rowReach[y]!);
  if (process.env.MAKEFUN_TRACE5 === '1' && y === 5) {
    process.stderr.write(`R5 lineSolve=${feas} changes=${changeCount} memoLen=${st.rowMemo[y]!.length}\n`);
  }
  if (!feas) return false;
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
        if (st.collectOn) st.solvedTag[y] = st.collectGen;
        if (!solveRow(st, y)) {
          if (process.env.MAKEFUN_PFTRACE === '1') process.stderr.write(`PF-FAIL row=${y} work=${st.work} trail=${st.trail.length}\n${new Error().stack}\n`);
          return false;
        }
      }
    }
    for (let x = 0; x < w; x++) {
      if (st.dirtyC[x]) {
        st.dirtyC[x] = 0;
        any = true;
        if (st.collectOn) st.solvedTag[h + x] = st.collectGen;
        if (!solveCol(st, x)) {
          if (process.env.MAKEFUN_PFTRACE === '1') process.stderr.write(`PF-FAIL col=${x} work=${st.work} trail=${st.trail.length}\n${new Error().stack}\n`);
          return false;
        }
      }
    }
    if (!any) return true;
  }
}

function isSolved(st: State): boolean {
  return st.totalUnknown === 0;
}

// ---------------------------------------------------------------------------
// Solution counting per line (for probability-guided guesses)
// ---------------------------------------------------------------------------

interface Counts {
  total: number;
  fill: Float64Array; // P(cell is filled) under this line's clues
}
const SAT = 1e15;

function lineCounts(cells: Uint8Array, n: number, clues: Int32Array, k: number, scratch: Float64Array): Counts {
  const kw = k + 1;
  const cnt = scratch; // reused buffer: (n+1)*kw entries
  cnt.fill(0, 0, (n + 1) * kw);
  cnt[n * kw + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i]!;
    const base = i * kw;
    const baseUp = base + kw;
    if (c !== FILL) cnt[base + k] = cnt[baseUp + k];
    for (let j = 0; j < k; j++) {
      let r = 0;
      if (c !== FILL) r = cnt[baseUp + j];
      const e = i + clues[j]!;
      if (e <= n) {
        let ok = true;
        for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (e === n) {
            if (j === k - 1) r += 1;
          } else if (cells[e] !== FILL) r += cnt[e * kw + kw + j + 1];
        }
      }
      cnt[base + j] = r >= SAT ? SAT : r;
    }
  }
  const total = cnt[0];
  const fill = new Float64Array(n);
  if (total <= 0) return { total, fill };
  // forward pass with counts: rc[i][j] = ways to reach state (i, j) from (0,0)
  const rc = new Float64Array((n + 1) * kw);
  rc[0] = 1;
  const fillWays = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const c = cells[i]!;
    const base = i * kw, baseUp = base + kw;
    for (let j = 0; j <= k; j++) {
      const here = rc[base + j];
      if (here === 0) continue;
      if (c !== FILL && cnt[baseUp + j] > 0) {
        const nv = rc[baseUp + j] + here;
        rc[baseUp + j] = nv >= SAT ? SAT : nv;
        if (j === k) {
          // rest all empty: cell i empty, cells i+1.. must allow it; the
          // transition itself is the empty case for cell i
        }
      }
      if (j < k) {
        const e = i + clues[j]!;
        if (e <= n) {
          let ok = true;
          for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e === n) {
              if (j === k - 1) {
                for (let t = i; t < n; t++) fillWays[t] += here;
              }
            } else if (cells[e] !== FILL && cnt[e * kw + kw + j + 1] > 0) {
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
  for (let i = 0; i < n; i++) {
    if (cells[i] !== UNKNOWN) continue;
    fill[i] = Math.min(1, fillWays[i] / total);
  }
  return { total, fill };
}

// ---------------------------------------------------------------------------
// Probing and search
// ---------------------------------------------------------------------------

/** Unknown cells, best-first: most decided neighbours, then most constrained. */
function pickCells(st: State, max: number, wantAdjacent: boolean): number[] {
  const { w, h } = st;
  const list: { idx: number; score: number; adj: number }[] = [];
  for (let y = 0; y < h; y++) {
    const ru = st.unknown[y]!;
    for (let x = 0; x < w; x++) {
      const idx = y * w + x;
      if (st.grid[idx] !== UNKNOWN) continue;
      let adj = 0;
      if (x > 0 && st.grid[idx - 1] !== UNKNOWN) adj++;
      if (x < w - 1 && st.grid[idx + 1] !== UNKNOWN) adj++;
      if (y > 0 && st.grid[idx - w] !== UNKNOWN) adj++;
      if (y < h - 1 && st.grid[idx + w] !== UNKNOWN) adj++;
      const score = st.unknownC[x]! + ru;
      list.push({ idx, score, adj });
    }
  }
  list.sort((a, b) => {
    if (wantAdjacent && a.adj !== b.adj) return b.adj - a.adj;
    return (a.score - b.score) || (a.idx - b.idx);
  });
  const out: number[] = [];
  for (let i = 0; i < list.length && out.length < max; i++) out.push(list[i]!.idx);
  return out;
}

/**
 * Full probing with branch intersection: for every candidate cell, run both
 * value branches to a fixpoint. A branch contradiction forces the opposite
 * value; cells where BOTH fixpoints agree are forced in every solution and
 * are applied directly. Per-cell gains (cells determined by each branch) are
 * recorded for branching. Returns false when the node is contradictory
 * (state rolled back to nodeMark).
 */
function lineStampAt(st: State, l: number): number {
  return l < st.h ? st.lineStampR[l]! : st.lineStampC[l - st.h]!;
}

function probeFixpoint(st: State, deadline: number, nodeMark: number): boolean {
  const { w, h } = st;
  const total = w * h;
  const pinfoB = st.pinfoB, pinfoW = st.pinfoW;
  const delta = st.deltaBuf;
  const offW = 2 * (total + 8);
  for (;;) {
    let m = 0;
    st.lastProbeTries = 0;
    for (let idx = 0; idx < total; idx++) {
      if (st.grid[idx] !== UNKNOWN) continue;
      // skip when every line this probe touched is unchanged since
      const base = idx * 8;
      const len = st.touchLen[idx]!;
      if (len > 0) {
        let same = true;
        for (let i = 0; i < len; i++) {
          if (lineStampAt(st, st.touchIds[base + i]!) !== st.touchStamps[base + i]) { same = false; break; }
        }
        if (same) { st.skipCount++; continue; }
      } else if (len === 0) {
        // never probed: probe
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
      let okW: boolean;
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
        setCell(st, idx, EMPTY);
        if (!propagate(st)) {
          st.collectOn = false;
          rollback(st, nodeMark);
          return false;
        }
        pinfoB[idx] = 0; pinfoW[idx] = 0;
        recordTouch(st, idx);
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
        m++;
        continue;
      }
      pinfoB[idx] = gainB; pinfoW[idx] = gainW;
      // intersection of the two fixpoint deltas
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
    if (process.env.MAKEFUN_SKIPT === '1' && st.nodes >= 100 && st.nodes < 112) {
      let withRec = 0;
      for (let i = 0; i < w * h; i++) if (st.touchLen[i] !== 0) withRec++;
      let s0 = '';
      if (withRec > 0) {
        for (let i = 0; i < w * h && s0 === ''; i++) if (st.touchLen[i]! > 0) {
          const b = i * 8;
          for (let q = 0; q < st.touchLen[i]!; q++) s0 += ` ${st.touchIds[b + q]}:${st.touchStamps[b + q]}(now ${lineStampAt(st, st.touchIds[b + q]!)})`;
        }
      }
      process.stderr.write(`SKIP node=${st.nodes} skipped=${st.skipCount - st.lastSkip} probed=${st.lastProbeTries} m=${m} withRec=${withRec}${s0}\n`);
    }
    st.lastSkip = st.skipCount;
    if (m === 0 || isSolved(st) || st.work > deadline) break;
  }
  return true;
}

/** Current value of a cell (0/1/2) for delta intersection checks. */
function deltaVal(st: State, idx: number): number {
  return st.grid[idx]!;
}

/** Counts for a line's current state, cached per line. */
function rowCounts(st: State, y: number): Counts {
  const { w } = st;
  const off = y * w;
  const cells = st.grid.subarray(off, off + w);
  let key = '';
  for (let i = 0; i < w; i++) key += CHARS[cells[i]!];
  const cache = st.rowCnt[y]!;
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  const c = lineCounts(cells, w, st.p.rows[y]!, st.p.rows[y]!.length, st.rowCntScratch[y]!);
  if (cache.size >= 256) cache.clear();
  cache.set(key, c);
  return c;
}

function colCounts(st: State, x: number): Counts {
  const { w, h } = st;
  const col = st.colBufs[x]!;
  for (let y = 0; y < h; y++) col[y] = st.grid[y * w + x];
  let key = '';
  for (let i = 0; i < h; i++) key += CHARS[col[i]!];
  const cache = st.colCnt[x]!;
  const hit = cache.get(key);
  if (hit !== undefined) return hit;
  const c = lineCounts(col, h, st.p.cols[x]!, st.p.cols[x]!.length, st.colCntScratch[x]!);
  if (cache.size >= 256) cache.clear();
  cache.set(key, c);
  return c;
}

/**
 * Probability-guided guess: among the most constrained unknown cells, pick
 * the one whose row and column solution counts agree most on its value, and
 * guess the agreed value.
 */
const GSTRAT = process.env.MAKEFUN_GSTRAT ?? 'b';
function pickGuess(st: State): { idx: number; val: number } {
  const { w, h } = st;
  if (GSTRAT === 'a') {
    // first unknown cell in reading order; value by row counts
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        if (st.grid[idx] !== UNKNOWN) continue;
        const r = rowCounts(st, y)!;
        return { idx, val: r.fill[x]! >= 0.5 ? FILL : EMPTY };
      }
    }
    return { idx: -1, val: FILL };
  }
  // b/c: global certainty sweep over all unknown cells
  let bestIdx = -1, bestCert = -1, bestVal = FILL;
  for (let y = 0; y < h; y++) {
    const r = rowCounts(st, y)!;
    for (let x = 0; x < w; x++) {
      const idx = y * w + x;
      if (st.grid[idx] !== UNKNOWN) continue;
      const pr = r.fill[x]!;
      let cert = Math.abs(pr - 0.5);
      let val = pr >= 0.5 ? FILL : EMPTY;
      if (GSTRAT === 'c') {
        const c = colCounts(st, x)!;
        const pc = c.fill[y]!;
        cert = Math.min(Math.abs(pr - 0.5), Math.abs(pc - 0.5));
        val = (pr + pc) >= 1 ? FILL : EMPTY;
      }
      if (cert > bestCert) {
        bestCert = cert;
        bestIdx = idx;
        bestVal = val;
      }
    }
  }
  return { idx: bestIdx, val: bestVal };
}

const MAX_DEPTH = 60000;
const RESTART_BASE = 250;
const RESTART_PROBE = 0;
const LOGTAB = new Float64Array(4096);
for (let i = 0; i < 4096; i++) LOGTAB[i] = 1.85 * Math.log(1 + i);

function lubySeq(i: number): number {
  let size = 1, seq = 0;
  while (size < i + 1) { seq++; size = 2 * size + 1; }
  while (size - 1 !== i) { size = (size - 1) >> 1; seq--; i = i % size; }
  return 1 << seq;
}

function urand(st: State): number {
  let x = st.rngState;
  x ^= x << 13; x >>>= 0;
  x ^= x >>> 7;
  x ^= x << 13; x >>>= 0;
  st.rngState = x;
  return (x >>> 11) / 2097152;
}

class RestartSignal extends Error {}

/**
 * One DFS run with probing at every node and LalaFrogKK branching.
 * Returns true (solved), false (subtree exhausted: no solution), or throws
 * RestartSignal when the node budget for this run is spent.
 */
function dfsRun(st: State, cap: number, nodeBudget: number): boolean {
  const stack: Frame[] = [];
  const probeDeadline = cap - cap / 20;
  let nodeMark = st.trail.length;
  for (;;) {
    // propagate first: after a backtrack the alternative value is unverified
    if (!propagate(st)) {
      if (!backtrack(st, stack)) return false;
      continue;
    }
    nodeMark = st.trail.length;
    if (isSolved(st)) {
      const v = verifyGrid(st.p, st.grid);
      let realUnknown = 0;
      for (let i = 0; i < st.grid.length; i++) if (st.grid[i] === UNKNOWN) realUnknown++;
      if (v.badRows > 0 || v.badCols > 0 || realUnknown !== 0) {
        process.stderr.write(`BADSOLVE work=${st.work} nodes=${st.nodes} badR=${v.badRows} badC=${v.badCols} realUnknown=${realUnknown} counter=${st.totalUnknown} trail=${st.trail.length}\n`);
        // check each violating line with a FRESH lineSolve (no cache)
        const line = new Uint8Array(Math.max(st.w, st.h));
        const o2 = new Uint8Array(Math.max(st.w, st.h));
        const m2 = new Uint8Array(71 * 41);
        const r2 = new Uint8Array(71 * 41);
        let badRow = -1;
        for (let y = 0; y < st.h; y++) {
          for (let t = 0; t < st.w; t++) line[t] = st.grid[y * st.w + t];
          const fresh = lineSolve(line, o2, st.w, st.p.rows[y]!, st.p.rows[y]!.length, m2, r2);
          if (!fresh && badRow < 0) badRow = y;
          process.stderr.write(`ROW ${y} freshFeasible=${fresh}\n`);
        }
        if (badRow >= 0) {
          const cells: string[] = [];
          for (let t = 0; t < st.w; t++) cells.push(String(st.grid[badRow * st.w + t]));
          process.stderr.write(`BADROW ${badRow} cells=${cells.join('')} clues=${Array.from(st.p.rows[badRow]!).join(',')}\n`);
        }
        process.exit(6);
      }
      return true;
    }
    if (st.work > cap) throw new BudgetError();
    st.nodes++;
    if (st.nodes > nodeBudget) throw new RestartSignal();
    if (stack.length > MAX_DEPTH) throw new BudgetError();
    let dead = false;
    if (st.work <= probeDeadline) {
      if (!probeFixpoint(st, probeDeadline, nodeMark)) {
        dead = true; // probeFixpoint rolled back to nodeMark already
      } else if (isSolved(st)) {
        return true;
      }
    }
    if (dead) {
      if (!backtrack(st, stack)) return false;
      continue;
    }
    if (process.env.MAKEFUN_DEPTH === '1' && st.nodes % 200 === 0) {
      process.stderr.write(`DEPTH node=${st.nodes} depth=${stack.length} maxDepth=${st.maxDepth} unknown=${st.totalUnknown} work=${st.work} bt=${st.backtracks}\n`);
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
    if (process.env.MAKEFUN_BGAIN === '1' && st.nodes < 6) {
      let top = '';
      const sorted: { idx: number; score: number; a: number; b: number }[] = [];
      for (let i = 0; i < w * h; i++) {
        if (st.grid[i] !== UNKNOWN) continue;
        const a = st.pinfoB[i]!, b = st.pinfoW[i]!;
        sorted.push({ idx: i, score: Math.min(a, b) + 1.85 * Math.log(1 + Math.abs(a - b)), a, b });
      }
      sorted.sort((x, y) => y.score - x.score);
      for (const s of sorted.slice(0, 8)) top += ` [${s.idx} s=${s.score.toFixed(2)} a=${s.a} b=${s.b}]`;
      process.stderr.write(`BGAIN node=${st.nodes} unknown=${st.totalUnknown}${top}\n`);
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
 * Search with probing, LalaFrogKK branching and Luby restarts (value order
 * alternates; noise kicks in from run 2). Returns false when the puzzle has
 * no solution below the propagated prefix; that prefix is kept for output.
 */
function search(st: State, cap: number): boolean {
  const rootMark = st.trail.length;
  let run = 0;
  for (;;) {
    if (run > 0) {
      // restore the root state
      rollback(st, rootMark);
      st.dirtyR.fill(1); st.dirtyC.fill(1);
      st.probeLevel = RESTART_PROBE;
    }
    st.valueOrder = run % 2 === 0 ? 0 : 1;
    st.noise = run < 2 ? 0 : 0.35;
    st.rngState = 0x9e3779b9 ^ (run * 2654435761);
    const budget = RESTART_BASE * lubySeq(run);
    try {
      return dfsRun(st, cap, budget);
    } catch (e) {
      if (e instanceof RestartSignal) {
        run++;
        continue;
      }
      if (e instanceof BudgetError) throw e;
      throw e;
    }
  }
}

// ---------------------------------------------------------------------------
// Row-wise construction DFS (fallback for loose puzzles with many solutions)
// ---------------------------------------------------------------------------

const LOG_MIN = Math.log(1e-9);

/**
 * Column-likelihood Viterbi: the max-likelihood arrangement of row r under
 * the current column solution counts, respecting already-decided cells.
 * Returns null if the row has no valid arrangement.
 */
function viterbiRow(st: State, r: number): Uint8Array | null {
  const { w } = st;
  const clues = st.p.rows[r]!;
  const k = clues.length;
  const off = r * w;
  const rowCells = st.grid.subarray(off, off + w);
  // per-cell log-likelihood of FILL/EMPTY from column counts
  const sFill = new Float64Array(w);
  const sEmpty = new Float64Array(w);
  for (let x = 0; x < w; x++) {
    const p = colCounts(st, x)!.fill[r]!;
    if (rowCells[x] === FILL) { sFill[x] = 0; sEmpty[x] = LOG_MIN; }
    else if (rowCells[x] === EMPTY) { sFill[x] = LOG_MIN; sEmpty[x] = 0; }
    else {
      const pc = Math.min(Math.max(p, 1e-9), 1 - 1e-9);
      sFill[x] = Math.log(pc);
      sEmpty[x] = Math.log(1 - pc);
    }
  }
  // DP over (cells consumed, blocks placed)
  const kw = k + 1;
  const NEG = -1e18;
  const dp = new Float64Array((w + 1) * kw).fill(NEG);
  const par = new Int32Array((w + 1) * kw).fill(-1); // packed parent: pi*kw+pj
  const via = new Uint8Array((w + 1) * kw); // 1 = empty transition, 2 = block (stores j)
  dp[0] = 0;
  for (let i = 0; i < w; i++) {
    for (let j = 0; j <= k; j++) {
      const v = dp[i * kw + j];
      if (v === NEG) continue;
      if (rowCells[i] !== FILL) {
        const cand = v + sEmpty[i]!;
        const t = (i + 1) * kw + j;
        if (cand > dp[t]) { dp[t] = cand; par[t] = i * kw + j; via[t] = 1; }
      }
      if (j < k) {
        const e = i + clues[j]!;
        if (e > w) continue;
        let ok = true;
        for (let t = i; t < e; t++) if (rowCells[t] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        let add = 0;
        for (let t = i; t < e; t++) add += sFill[t]!;
        const target = e < w ? e + 1 : w;
        if (e < w) {
          if (rowCells[e] === FILL) continue;
          add += sEmpty[e]!;
        }
        const cand = v + add;
        const t = target * kw + (j + 1);
        if (cand > dp[t]) { dp[t] = cand; par[t] = i * kw + j; via[t] = 2; }
      }
    }
  }
  if (dp[w * kw + k] === NEG) return null;
  // reconstruct
  const assign = new Uint8Array(w);
  let i = w, j = k;
  while (i > 0 || j > 0) {
    const p = par[i * kw + j];
    if (p < 0) return null;
    const pi = (p - (p % kw)) / kw;
    const pj = p % kw;
    if (via[i * kw + j] === 1) {
      assign[pi] = EMPTY;
      i = pi; j = pj;
    } else {
      // block pj at [pi, pi+len); find e: the transition consumed up to i
      // via stores only '2'; recover block extent by the clue length
      const e = pi + clues[pj]!;
      for (let t = pi; t < e; t++) assign[t] = FILL;
      if (e < w) assign[e] = EMPTY;
      i = pi; j = pj;
    }
  }
  return assign;
}

/**
 * Row-wise DFS: fix rows top to bottom with column-feasibility pruning.
 * Candidates per row: the Viterbi max-likelihood arrangement first, then
 * lexicographic ones. Returns false if no completion exists; the state is
 * rolled back to its entry mark. Throws BudgetError (also rolled back).
 */
function rowWise(st: State, cap: number): boolean {
  const entryMark = st.trail.length;
  try {
    const res = rowRec(st, 0, cap);
    if (process.env.MAKEFUN_RW === '1') process.stderr.write(`RW done=${res} work=${st.work} cand=${st.rwCand}\n`);
    return res;
  } catch (e) {
    if (process.env.MAKEFUN_RW === '1') process.stderr.write(`RW threw ${e} work=${st.work} depth=${st.rwDepth}\n`);
    rollback(st, entryMark);
    throw e;
  }
}

function rowRec(st: State, r: number, cap: number): boolean {
  const { w, h } = st;
  if (r === h) return isSolved(st) && propagate(st);
  if (st.unknown[r] === 0) return rowRec(st, r + 1, cap);
  if (st.work > cap) throw new BudgetError();
  const off = r * w;
  const clues = st.p.rows[r]!;
  const k = clues.length;
  const rowCells = st.grid.subarray(off, off + w);
  // candidate pool: viterbi best + lexicographic ones
  const cands: Uint8Array[] = [];
  const v = viterbiRow(st, r);
  if (v !== null) cands.push(v);
  {
    const assign = new Uint8Array(w);
    let found = 0;
    const want = 48;
    const rec = (i: number, j: number): boolean => {
      if (found >= want) return true;
      if (i === w) {
        if (j !== k) return false;
        cands.push(Uint8Array.from(assign));
        found++;
        return found >= want;
      }
      if (rowCells[i] !== FILL) {
        assign[i] = EMPTY;
        if (rec(i + 1, j)) return true;
      }
      if (j < k) {
        const e = i + clues[j]!;
        if (e <= w) {
          let ok = true;
          for (let t = i; t < e; t++) if (rowCells[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e === w) {
              if (j === k - 1) {
                for (let t = i; t < e; t++) assign[t] = FILL;
                rec(w, j + 1);
                for (let t = i; t < e; t++) assign[t] = rowCells[t]!;
              }
            } else if (rowCells[e] !== FILL) {
              for (let t = i; t < e; t++) assign[t] = FILL;
              const sep = assign[e]!;
              assign[e] = EMPTY;
              rec(e + 1, j + 1);
              for (let t = i; t < e; t++) assign[t] = rowCells[t]!;
              assign[e] = sep;
            }
          }
        }
      }
      return false;
    };
    rec(0, 0);
  }
  if (process.env.MAKEFUN_RW === '1' && st.rwDbg < 60) {
    st.rwDbg++;
    process.stderr.write(`RW row=${r} pool=${cands.length} depth=${r}\n`);
  }
  if (cands.length === 0) {
    const t0 = st.rowTouched[r]!;
    const t = t0 > -1 && t0 < r ? t0 : r - 1;
    throw new JumpTo(t);
  }
  for (const cand of cands) {
    st.rwCand++;
    if (st.work > cap) throw new BudgetError();
    const mark = st.trail.length;
    st.rowGotCell.fill(0, r + 1);
    for (let x = 0; x < w; x++) {
      if (st.grid[off + x] === UNKNOWN) setCell(st, off + x, cand[x]!);
    }
    if (propagate(st)) {
      for (let rr = r + 1; rr < h; rr++) {
        if (st.rowGotCell[rr]) st.rowTouched[rr] = Math.max(st.rowTouched[rr], r);
      }
      st.rwDepth = r + 1;
      try {
        if (rowRec(st, r + 1, cap)) return true;
      } catch (e) {
        if (e instanceof JumpTo && e.target === r) {
          rollback(st, mark);
          continue;
        }
        rollback(st, mark);
        throw e;
      }
    }
    rollback(st, mark);
  }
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

function verifyGrid(p: Puzzle, grid: Uint8Array): { badRows: number; badCols: number } {
  const clue = (cells: number[]) => {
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
  let badRows = 0, badCols = 0;
  for (let y = 0; y < p.h; y++) {
    const row: number[] = [];
    for (let x = 0; x < p.w; x++) row.push(grid[y * p.w + x] === FILL ? 1 : 0);
    if (!same(clue(row), p.rows[y]!)) badRows++;
  }
  for (let x = 0; x < p.w; x++) {
    const col: number[] = [];
    for (let y = 0; y < p.h; y++) col.push(grid[y * p.w + x] === FILL ? 1 : 0);
    if (!same(clue(col), p.cols[x]!)) badCols++;
  }
  return { badRows, badCols };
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
const CAPS = [200000, 200000, 400000, 400000, 1000000, 1000000, 4000000, 4000000, 4000000, 4000000];

const ids = readdirSync(I).sort();
for (const id of ids) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const idx = Number(id.slice(1)) - 1;
  const cap = Number(process.env.MAKEFUN_CAPI) || (CAPS[idx] ?? 1000000);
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
      `${id} ${puzzle.w}x${puzzle.h} ok=${ok} work=${st.work} nodes=${st.nodes} guesses=${st.guesses} unknown=${st.totalUnknown} maxDepth=${st.maxDepth} backtracks=${st.backtracks} probeDed=${st.probeDed} probeTries=${st.probeTries}\n`,
    );
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(st));
}

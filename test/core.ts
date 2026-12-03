const UNKNOWN = 0;
const EMPTY = 1;
const FILL = 2;

// ---------------------------------------------------------------------------
// Line solver
// ---------------------------------------------------------------------------

let changeBuf = new Int32Array(256);
let changeCount = 0;
const scratchNextE = new Int32Array(256);
const scratchPF = new Uint8Array(256);
const scratchPE = new Uint8Array(256);
const CHARS = ['\x00', '\x01', '\x02'];

/**
 * Reads cells[0..n), writes the solved line into `out` and lists forced
 * indices in changeBuf/changeCount. cells itself is left untouched.
 * Returns false on contradiction. memo and reach must be (n+1)*(k+1).
 */
export function lineSolve(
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
    if (cells[i] !== UNKNOWN) continue; // already that value (else no solution exists)
    if (f) { out[i] = FILL; changeBuf[nch++] = i; }
    else { out[i] = EMPTY; changeBuf[nch++] = i; }
  }
  changeCount = nch;
  return true;
}

// ---------------------------------------------------------------------------
// Puzzle state
// ---------------------------------------------------------------------------

export class BudgetError extends Error {}

interface Frame {
  idx: number;   // guessed cell
  mark: number;  // trail length before the guess
  vals: number[]; // values still to try (first is the assigned one)
}

export class State {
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
  work = 0; // line-solve calls
  nodes = 0;
  guesses = 0;
  totalUnknown: number;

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
  }
}

function setCell(st: State, idx: number, val: number): void {
  if (st.grid[idx] !== UNKNOWN) return; // already decided the same way (or a bug masked elsewhere)
  st.grid[idx] = val;
  st.trail.push(idx);
  const w = st.w;
  const x = idx % w, y = (idx - x) / w;
  st.unknown[y]--; st.unknownC[x]--;
  st.dirtyR[y] = 1; st.dirtyC[x] = 1;
  st.totalUnknown--;
}

function rollback(st: State, mark: number): void {
  const w = st.w;
  while (st.trail.length > mark) {
    const idx = st.trail.pop()!;
    st.grid[idx] = UNKNOWN;
    const x = idx % w, y = (idx - x) / w;
    st.unknown[y]++; st.unknownC[x]++;
    st.dirtyR[y] = 1; st.dirtyC[x] = 1;
    st.totalUnknown++;
  }
}

function solveRow(st: State, y: number): boolean {
  st.work++;
  const { w } = st;
  const off = y * w;
  const cells = st.grid.subarray(off, off + w);
  const clues = st.p.rows[y]!;
  const k = clues.length;
  let key = '';
  for (let i = 0; i < w; i++) key += CHARS[cells[i]!];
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
  const { w, h } = st;
  const col = st.colBufs[x]!;
  for (let y = 0; y < h; y++) col[y] = st.grid[y * w + x];
  const clues = st.p.cols[x]!;
  const k = clues.length;
  let key = '';
  for (let i = 0; i < h; i++) key += CHARS[col[i]!];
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
export function propagate(st: State): boolean {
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

export function isSolved(st: State): boolean {
  return st.totalUnknown === 0;
}

// ---------------------------------------------------------------------------

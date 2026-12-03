const UNKNOWN=0, EMPTY=1, FILL=2;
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

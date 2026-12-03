// Exact reference solver: propagation via independent line check + DFS.
// Reads /tmp/pre.json (a partial state), answers: solvable? and if the state
// is complete, does it satisfy all clues?
import { readFileSync } from 'node:fs';
const d = JSON.parse(readFileSync(process.argv[2] ?? '/tmp/pre.json', 'utf8'));
const UNKNOWN = 0, EMPTY = 1, FILL = 2;
const { w, h, grid, rows, cols } = d;
const n = w * h;

function lineForced(cells, clues) {
  // returns null if infeasible, else Uint8Array solved state
  const len = cells.length, k = clues.length;
  const feas = Array.from({ length: len + 2 }, () => new Array(k + 1).fill(-1));
  function F(i, j) {
    if (j === k) { for (let t = i; t < len; t++) if (cells[t] === FILL) return 0; return 1; }
    if (i >= len) return 0;
    if (feas[i][j] !== -1) return feas[i][j];
    let r = 0;
    if (cells[i] !== FILL && F(i + 1, j)) r = 1;
    if (!r) {
      const e = i + clues[j];
      if (e <= len) {
        let ok = true;
        for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (e === len) { if (j === k - 1) r = 1; }
          else if (cells[e] !== FILL && F(e + 1, j + 1)) r = 1;
        }
      }
    }
    feas[i][j] = r;
    return r;
  }
  if (F(0, 0) !== 1) return null;
  const canFill = new Array(len).fill(false), canEmpty = new Array(len).fill(false);
  const seen = Array.from({ length: len + 1 }, () => new Array(k + 1).fill(false));
  const stack = [[0, 0]];
  seen[0][0] = true;
  while (stack.length) {
    const [i, j] = stack.pop();
    if (i === len) continue;
    if (cells[i] !== FILL && F(i + 1, j)) {
      canEmpty[i] = true;
      if (!seen[i + 1][j]) { seen[i + 1][j] = true; stack.push([i + 1, j]); }
    }
    if (j < k) {
      const e = i + clues[j];
      if (e <= len) {
        let ok = true;
        for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (e === len) { if (j === k - 1) { for (let t = i; t < e; t++) canFill[t] = true; } }
          else if (cells[e] !== FILL && F(e + 1, j + 1)) {
            for (let t = i; t < e; t++) canFill[t] = true;
            canEmpty[e] = true;
            if (!seen[e + 1][j + 1]) { seen[e + 1][j + 1] = true; stack.push([e + 1, j + 1]); }
          }
        }
      }
    }
  }
  const out = Uint8Array.from(cells);
  for (let i = 0; i < len; i++) {
    if (out[i] !== UNKNOWN) continue;
    if (canFill[i] && !canEmpty[i]) out[i] = FILL;
    else if (!canFill[i] && canEmpty[i]) out[i] = EMPTY;
  }
  return out;
}

const g = Uint8Array.from(grid);
function propagate() {
  for (;;) {
    let changed = false;
    for (let y = 0; y < h; y++) {
      const line = Array.from(g.slice(y * w, y * w + w));
      const r = lineForced(line, rows[y]);
      if (r === null) return false;
      for (let x = 0; x < w; x++) if (r[x] !== g[y * w + x]) { g[y * w + x] = r[x]; changed = true; }
    }
    for (let x = 0; x < w; x++) {
      const line = [];
      for (let y = 0; y < h; y++) line.push(g[y * w + x]);
      const r = lineForced(line, cols[x]);
      if (r === null) return false;
      for (let y = 0; y < h; y++) if (r[y] !== g[y * w + x]) { g[y * w + x] = r[y]; changed = true; }
    }
    if (!changed) return true;
  }
}

function dfs() {
  if (!propagate()) return false;
  let cell = -1;
  for (let i = 0; i < n; i++) if (g[i] === UNKNOWN) { cell = i; break; }
  if (cell < 0) return true;
  const snapshot = g.slice();
  for (const v of [FILL, EMPTY]) {
    g.set(snapshot);
    g[cell] = v;
    if (dfs()) return true;
  }
  g.set(snapshot);
  return false;
}

// count unknowns
let unk = 0;
for (let i = 0; i < n; i++) if (g[i] === UNKNOWN) unk++;
console.log('unknown cells:', unk, 'of', n);
console.log('solvable:', dfs());

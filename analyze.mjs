// Analyze the dumped state: run a fresh propagate with an INDEPENDENT line
// feasibility check (plain memoized recursion) to find the first line that
// claims contradiction, then compare with a brute-force check on that line.
import { readFileSync } from 'node:fs';
const d = JSON.parse(readFileSync('/tmp/dump.json', 'utf8'));
const UNKNOWN = 0, EMPTY = 1, FILL = 2;
const { w, h, grid, rows, cols } = d;

// independent line check: returns [feasible, forced] with a different DP style
function lineCheck(cells, clues) {
  const n = cells.length, k = clues.length;
  // feas[i][j][v] = can cell i take value v with clues j.. remaining, given prefix
  // Use plain recursion with memo over (i, j): feasible(i, j)
  const feas = Array.from({ length: n + 1 }, () => new Array(k + 1).fill(-1));
  function F(i, j) {
    if (feas[i][j] !== -1) return feas[i][j];
    let r = 0;
    if (i === n) { return j === k ? 1 : 0; }
    if (j === k) { r = 1; for (let t = i; t < n; t++) if (cells[t] === FILL) { r = 0; break; } }
    else {
      // cell i empty
      if (cells[i] !== FILL && F(i + 1, j)) r = 1;
      // block j at i
      const e = i + clues[j];
      if (!r && e <= n) {
        let ok = true;
        for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (e === n) { if (j === k - 1) r = 1; }
          else if (cells[e] !== FILL && F(e + 1, j + 1)) r = 1;
        }
      }
    }
    feas[i][j] = r;
    return r;
  }
  const feasible = F(0, 0);
  // per-cell possibilities by enumerating reachable transitions
  const canFill = new Array(n).fill(false), canEmpty = new Array(n).fill(false);
  if (feasible) {
    const seen = Array.from({ length: n + 1 }, () => new Array(k + 1).fill(false));
    const stack = [[0, 0]];
    seen[0][0] = true;
    while (stack.length) {
      const [i, j] = stack.pop();
      if (j === k) {
        let allEmpty = true;
        for (let t = i; t < n; t++) if (cells[t] === FILL) { allEmpty = false; break; }
        if (allEmpty) { for (let t = i; t < n; t++) canEmpty[t] = true; continue; }
      }
      if (i === n) continue;
      if (cells[i] !== FILL && F(i + 1, j)) {
        canEmpty[i] = true;
        if (!seen[i + 1][j]) { seen[i + 1][j] = true; stack.push([i + 1, j]); }
      }
      if (j < k) {
        const e = i + clues[j];
        if (e <= n) {
          let ok = true;
          for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
          if (ok) {
            if (e === n) {
              if (j === k - 1) { for (let t = i; t < e; t++) canFill[t] = true; }
            } else if (cells[e] !== FILL && F(e + 1, j + 1)) {
              for (let t = i; t < e; t++) canFill[t] = true;
              canEmpty[e] = true;
              if (!seen[e + 1][j + 1]) { seen[e + 1][j + 1] = true; stack.push([e + 1, j + 1]); }
            }
          }
        }
      }
    }
  }
  return { feasible, canFill, canEmpty };
}

function rowCells(y) { return Array.from(grid.slice(y * w, y * w + w)); }
function colCells(x) { const c = []; for (let y = 0; y < h; y++) c.push(grid[y * w + x]); return c; }

// find all lines that are infeasible per independent check
let badRows = [], badCols = [];
for (let y = 0; y < h; y++) if (!lineCheck(rowCells(y), rows[y]).feasible) badRows.push(y);
for (let x = 0; x < w; x++) if (!lineCheck(colCells(x), cols[x]).feasible) badCols.push(x);
console.log('independent infeasible rows:', badRows, 'cols:', badCols);
console.log('probe cell idx', d.idx, 'value', grid[d.idx], 'row', Math.floor(d.idx / w), 'col', d.idx % w);

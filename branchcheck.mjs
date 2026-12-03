// Check the dumped FILL-branch state: (a) all lines feasible independently?
// (b) is the state jointly solvable? Use DFS with independent line pruning.
import { readFileSync } from 'node:fs';
const d = JSON.parse(readFileSync('/tmp/branch.json', 'utf8'));
const UNKNOWN = 0, EMPTY = 1, FILL = 2;
const { w, h, grid, rows, cols, idx } = d;

function lineFeas(cells, clues) {
  const n = cells.length, k = clues.length;
  const feas = Array.from({ length: n + 2 }, () => new Array(k + 1).fill(-1));
  function F(i, j) {
    if (j === k) { for (let t = i; t < n; t++) if (cells[t] === FILL) return 0; return 1; }
    if (i >= n) return 0;
    if (feas[i][j] !== -1) return feas[i][j];
    let r = 0;
    if (cells[i] !== FILL && F(i + 1, j)) r = 1;
    if (!r) {
      const e = i + clues[j];
      if (e <= n) {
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
  return F(0, 0) === 1;
}
const rowOf = (y) => Array.from(grid.slice(y * w, y * w + w));
const colOf = (x) => { const c = []; for (let y = 0; y < h; y++) c.push(grid[y * w + x]); return c; };
let bad = [];
for (let y = 0; y < h; y++) if (!lineFeas(rowOf(y), rows[y])) bad.push(['row', y]);
for (let x = 0; x < w; x++) if (!lineFeas(colOf(x), cols[x])) bad.push(['col', x]);
console.log('branch state: infeasible lines:', JSON.stringify(bad));
console.log('probe idx', idx, 'row', Math.floor(idx / w), 'col', idx % w, 'grid[idx]=', grid[idx]);

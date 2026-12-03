import { readFileSync } from 'node:fs';
const args = process.argv.slice(2);
const cells = args[0].split('').map(Number);
const clues = args[1].split(',').map(Number);
const n = cells.length;
const UNKNOWN = 0, EMPTY = 1, FILL = 2;
const k = clues.length;
const feas = Array.from({ length: n + 2 }, () => new Array(k + 1).fill(-1));
function F(i, j) {
  if (j === k) { for (let t = i; t < n; t++) if (cells[t] === FILL) return 0; return 1; }
  if (i + clues.slice(j).reduce((a, b) => a + b, 0) + (k - j - 1) > n) return 0;
  if (feas[i][j] !== -1) return feas[i][j];
  let r = 0;
  if (cells[i] !== FILL && F(i + 1, j)) r = 1;
  const e = i + clues[j];
  if (!r && e <= n) {
    let ok = true;
    for (let t = i; t < e; t++) if (cells[t] === EMPTY) { ok = false; break; }
    if (ok) {
      if (e === n) { if (j === k - 1) r = 1; }
      else if (cells[e] !== FILL && F(e + 1, j + 1)) r = 1;
    }
  }
  feas[i][j] = r;
  return r;
}
console.log('feasible:', F(0, 0) === 1);

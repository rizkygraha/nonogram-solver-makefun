// Differential test: main.ts lineSolve vs independent implementation on large lines.
import { readFileSync } from 'node:fs';
const UNKNOWN = 0, EMPTY = 1, FILL = 2;

function independent(cells, clues) {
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
  const feasible = F(0, 0) === 1;
  const canFill = new Array(n).fill(false), canEmpty = new Array(n).fill(false);
  if (feasible) {
    const seen = Array.from({ length: n + 1 }, () => new Array(k + 1).fill(false));
    const stack = [[0, 0]];
    seen[0][0] = true;
    while (stack.length) {
      const [i, j] = stack.pop();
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
            if (e === n) { if (j === k - 1) { for (let t = i; t < e; t++) canFill[t] = true; } }
            else if (cells[e] !== FILL && F(e + 1, j + 1)) {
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
export { independent };

// load main.ts lineSolve
const src = readFileSync(new URL('/root/bounty/nonogram/repo/main.ts', import.meta.url), 'utf8');
const start = src.indexOf('let changeBuf');
const end = src.indexOf('// Puzzle state');
let body = src.slice(start, end);
body = 'const UNKNOWN=0, EMPTY=1, FILL=2;\n' + body.replace('function lineSolve(', 'export function lineSolve(');
import { writeFileSync } from 'node:fs';
writeFileSync('/tmp/lines2.ts', body);
const { lineSolve } = await import('/tmp/lines2.ts');

let seed = 777;
function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x80000000; }
let fails = 0;
const T = 20000;
for (let trial = 0; trial < T; trial++) {
  const n = 40 + Math.floor(rnd() * 31); // 40..70
  const k = Math.floor(rnd() * 20); // 0..19
  const clues = [];
  let budget = n;
  for (let j = 0; j < k; j++) {
    const d = 1 + Math.floor(rnd() * Math.max(2, Math.floor(n / 8)));
    if (d > budget) break;
    clues.push(d); budget -= d + 1;
  }
  const cells = new Uint8Array(n);
  for (let i = 0; i < n; i++) { const r = rnd(); cells[i] = r < 0.5 ? UNKNOWN : r < 0.75 ? EMPTY : FILL; }
  const ref = independent(cells, clues);
  const memo = new Uint8Array((n + 1) * (clues.length + 1));
  const reach = new Uint8Array((n + 1) * (clues.length + 1));
  const out = new Uint8Array(n);
  const got = lineSolve(cells, out, n, Int32Array.from(clues), clues.length, memo, reach);
  if (got !== ref.feasible) { console.log('MISMATCH feas', Array.from(cells), clues, 'got', got, 'ref', ref.feasible); fails++; if (fails > 3) break; continue; }
  if (!ref.feasible) continue;
  for (let i = 0; i < n; i++) {
    const want = ref.canFill[i] && ref.canEmpty[i] ? cells[i] : ref.canFill[i] ? FILL : EMPTY;
    if (out[i] !== want) { console.log('MISMATCH cell', i, 'want', want, 'got', out[i], Array.from(cells), clues); fails++; if (fails > 3) process.exit(1); break; }
  }
}
console.log('done, fails', fails);

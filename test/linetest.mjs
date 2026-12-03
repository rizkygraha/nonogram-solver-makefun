import { lineSolve } from './lines.ts';
const UNKNOWN = 0, EMPTY = 1, FILL = 2;
let seed = 12345;
function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x80000000; }
function brute(cells, clues) {
  const n = cells.length; const results = []; const cur = new Array(n).fill(0);
  function rec(i, j) {
    if (i === n) { if (j === clues.length) results.push(cur.slice()); return; }
    if (cells[i] !== FILL) { cur[i] = EMPTY; rec(i + 1, j); cur[i] = cells[i]; }
    if (j < clues.length) {
      const d = clues[j];
      if (i + d <= n) {
        let ok = true;
        for (let t = i; t < i + d; t++) if (cells[t] === EMPTY) { ok = false; break; }
        if (ok) {
          if (i + d === n) {
            if (j === clues.length - 1) { for (let t = i; t < n; t++) cur[t] = FILL; rec(n, j + 1); for (let t = i; t < n; t++) cur[t] = cells[t]; }
          } else if (cells[i + d] !== FILL) {
            const old = cur[i + d];
            for (let t = i; t < i + d; t++) cur[t] = FILL;
            cur[i + d] = EMPTY;
            rec(i + d + 1, j + 1);
            for (let t = i; t < i + d; t++) cur[t] = cells[t];
            cur[i + d] = old;
          }
        }
      }
    }
  }
  rec(0, 0);
  return results;
}
let fails = 0, tests = 0;
for (let trial = 0; trial < 40000; trial++) {
  const n = 3 + Math.floor(rnd() * 12);
  const kmax = Math.floor(rnd() * 4);
  const clues = []; let budget = n;
  for (let j = 0; j < kmax; j++) { const d = 1 + Math.floor(rnd() * 3); if (d > budget) break; clues.push(d); budget -= d + 1; }
  const cells = new Uint8Array(n);
  for (let i = 0; i < n; i++) { const r = rnd(); cells[i] = r < 0.4 ? UNKNOWN : r < 0.7 ? EMPTY : FILL; }
  const sols = brute(cells, clues);
  const memo = new Uint8Array((n + 1) * (clues.length + 1));
  const reach = new Uint8Array((n + 1) * (clues.length + 1));
  const out = new Uint8Array(n);
  const feasible = lineSolve(cells, out, n, Int32Array.from(clues), clues.length, memo, reach);
  tests++;
  if (sols.length === 0) { if (feasible) { console.log('FAIL feasible-but-none', Array.from(cells), clues); fails++; } continue; }
  if (!feasible) { console.log('FAIL infeasible', Array.from(cells), clues); fails++; continue; }
  const canFill = new Array(n).fill(false), canEmpty = new Array(n).fill(false);
  for (const s of sols) for (let i = 0; i < n; i++) (s[i] === FILL ? canFill : canEmpty)[i] = true;
  for (let i = 0; i < n; i++) {
    if (!canFill[i] && out[i] !== EMPTY) { console.log('FAIL cell', i, 'must empty got', out[i], Array.from(cells), clues); fails++; break; }
    if (!canEmpty[i] && out[i] !== FILL) { console.log('FAIL cell', i, 'must fill got', out[i], Array.from(cells), clues); fails++; break; }
    if (canFill[i] && canEmpty[i] && out[i] !== cells[i]) { console.log('FAIL cell', i, 'free changed', Array.from(cells), clues); fails++; break; }
  }
}
console.log('tests', tests, 'fails', fails);

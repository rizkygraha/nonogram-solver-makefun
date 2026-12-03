import { State, propagate } from './core.ts';
const UNKNOWN = 0, EMPTY = 1, FILL = 2;
let seed = 999;
function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x80000000; }
function clueOf(cells) {
  const out = []; let run = 0;
  for (const c of cells) { if (c) run++; else if (run > 0) { out.push(run); run = 0; } }
  if (run > 0) out.push(run);
  return out;
}
let fails = 0;
for (let trial = 0; trial < 40; trial++) {
  const w = 20 + Math.floor(rnd() * 30), h = 20 + Math.floor(rnd() * 20);
  const planted = new Uint8Array(w * h);
  for (let i = 0; i < w * h; i++) planted[i] = rnd() < 0.5 ? FILL : EMPTY;
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(Int32Array.from(clueOf(Array.from(planted.slice(y * w, y * w + w)))));
  for (let x = 0; x < w; x++) { const c = []; for (let y = 0; y < h; y++) c.push(planted[y * w + x]); cols.push(Int32Array.from(clueOf(c))); }
  const p = { w, h, rows, cols };
  // corrupt: flip a few cells
  const grid = Uint8Array.from(planted);
  const flips = 1 + Math.floor(rnd() * 3);
  for (let f = 0; f < flips; f++) {
    const i = Math.floor(rnd() * w * h);
    grid[i] = grid[i] === FILL ? EMPTY : FILL;
  }
  const st = new State(p);
  // set all cells to the corrupted grid without trail (direct writes + counters)
  for (let i = 0; i < w * h; i++) {
    st.grid[i] = grid[i];
    const x = i % w, y = (i - x) / w;
    st.unknown[y]--; st.unknownC[x]--; st.totalUnknown--;
  }
  const ok = propagate(st);
  if (ok) { console.log('FAIL: corrupted grid accepted', trial, w, h, flips); fails++; }
}
console.log('corrupt tests done, fails', fails);

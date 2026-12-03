// Fuzz the main solver end-to-end on small planted puzzles.
import { readFileSync, writeFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';

let seed = 424242;
function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x80000000; }

function clueOf(cells) {
  const out = []; let run = 0;
  for (const c of cells) { if (c) run++; else if (run > 0) { out.push(run); run = 0; } }
  if (run > 0) out.push(run);
  return out;
}

const fails = [];
const T = 300;
for (let t = 0; t < T; t++) {
  const w = 8 + Math.floor(rnd() * 10), h = 8 + Math.floor(rnd() * 10);
  const density = 0.35 + rnd() * 0.3;
  const planted = [];
  for (let i = 0; i < w * h; i++) planted.push(rnd() < density ? 1 : 0);
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(clueOf(planted.slice(y * w, y * w + w)));
  for (let x = 0; x < w; x++) { const c = []; for (let y = 0; y < h; y++) c.push(planted[y * w + x]); cols.push(clueOf(c)); }
  let puzzle = `${w} ${h}\n`;
  for (const r of rows) puzzle += (r.length ? r.join(' ') : '0') + '\n';
  for (const c of cols) puzzle += (c.length ? c.join(' ') : '0') + '\n';
  writeFileSync('/tmp/fz/in/i001/puzzle.txt', puzzle);
  const res = spawnSync('node', ['/root/bounty/nonogram/repo/main.ts'], {
    env: { ...process.env, MAKEFUN_INPUT_DIR: '/tmp/fz/in', MAKEFUN_OUTPUT_DIR: '/tmp/fz/out' },
    encoding: 'utf8', timeout: 20000,
  });
  let sol;
  try {
    sol = readFileSync('/tmp/fz/out/i001/solution.txt', 'utf8').trim().split('\n');
  } catch {
    fails.push([t, 'no-output', res.stderr.slice(0, 200)]);
    continue;
  }
  if (res.status !== 0) { fails.push([t, 'crash', res.stderr.slice(0, 300)]); continue; }
  // verify
  let bad = 0;
  if (sol.length !== h) bad++;
  for (let y = 0; y < h && !bad; y++) {
    if (sol[y].length !== w) { bad++; break; }
    const cells = [...sol[y]].map((c) => (c === '#' ? 1 : 0));
    if (JSON.stringify(clueOf(cells)) !== JSON.stringify(rows[y])) bad++;
  }
  if (bad) {
    fails.push([t, `${w}x${h}`, puzzle.split('\n').slice(0, 3).join('|')]);
    writeFileSync(`/tmp/fail-${t}.txt`, puzzle + '---\n' + sol.join('\n'));
  }
}
console.log('fuzz done:', T, 'cases,', fails.length, 'failures');
for (const f of fails.slice(0, 10)) console.log(f);

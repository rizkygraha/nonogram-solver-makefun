// Fuzz rowWise in isolation on small planted puzzles.
import { readFileSync, writeFileSync, mkdirSync, rmSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
let seed = 777111;
function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x80000000; }
function clueOf(cells) {
  const out = []; let run = 0;
  for (const c of cells) { if (c) run++; else if (run > 0) { out.push(run); run = 0; } }
  if (run > 0) out.push(run);
  return out;
}
const solved = [], failed = [];
const T = 60;
for (let t = 0; t < T; t++) {
  const w = 10 + Math.floor(rnd() * 12), h = 10 + Math.floor(rnd() * 12);
  const density = 0.4 + rnd() * 0.25;
  const planted = [];
  for (let i = 0; i < w * h; i++) planted.push(rnd() < density ? 1 : 0);
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(clueOf(planted.slice(y * w, y * w + w)));
  for (let x = 0; x < w; x++) { const c = []; for (let y = 0; y < h; y++) c.push(planted[y * w + x]); cols.push(clueOf(c)); }
  let puzzle = `${w} ${h}\n`;
  for (const r of rows) puzzle += r.join(' ') + '\n';
  for (const c of cols) puzzle += c.join(' ') + '\n';
  rmSync('/tmp/rwfz', { recursive: true, force: true });
  mkdirSync('/tmp/rwfz/in/i001', { recursive: true });
  writeFileSync('/tmp/rwfz/in/i001/puzzle.txt', puzzle);
  const res = spawnSync('node', ['/root/bounty/nonogram/repo/main.ts'], {
    env: { ...process.env, MAKEFUN_INPUT_DIR: '/tmp/rwfz/in', MAKEFUN_OUTPUT_DIR: '/tmp/rwfz/out', MAKEFUN_FORCE_RW: '1', MAKEFUN_DEBUG: '1', MAKEFUN_CAPI: '9000000' },
    encoding: 'utf8', timeout: 60000,
  });
  const m = res.stderr.match(/ok=(\w+)/);
  (m && m[1] === 'true' ? solved : failed).push([`${w}x${h}`, res.stderr.split('\n')[0]?.slice(0, 120)]);
}
console.log('rowWise fuzz:', solved.length, 'solved /', T);
for (const f of failed.slice(0, 8)) console.log('FAIL', f[0], f[1]);

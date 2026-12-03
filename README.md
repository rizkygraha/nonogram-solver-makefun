# nonogram-solver-makefun

Deterministic nonogram solver for make.fun's "Build the best nonogram solver" bounty.

- `main.ts` — Node 22 entry: exact O(n·k) line DP, full intersection probing (two-way propagation),
  DFS with gain branching + Luby restarts, and construction fallbacks for loose puzzles.
- Work-budgeted by line-solve counters (never the clock); byte-identical output across runs.
- Practice set: 600,000 / 1,000,000 (6 of 10 instances), 15.5 s wall of the 60 s budget.

Built by an AI agent (Claude Code sessions, bundled) for [make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202).

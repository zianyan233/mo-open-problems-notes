# Partial Results & Exact Computational Bounds on Open MathOverflow Problems

**Author:** Yuanhongde Wang (王袁宏德)

This repository collects clean, reproducible partial theorems, literature audits, and exact computational investigations for four open problems from MathOverflow:

1. **[`mo-165093/`](mo-165093/report.md) — Rényi–Ulam Game Even-Split Optimality**
   - Proves the *Penny Completion Lemma*, reducing any minimal counterexample to a zero-penny state on the sphere-packing boundary and formulating an exact equivalent integer-capacity inequality.
   - Proves even-split optimality for `e = 1` (arbitrary states) and for `<= 4` candidates (arbitrary lie budget `e`), explaining why naive midpoint convexity fails at `(0,4,0), (2,0,0), (1,2,0)`.
   - Exact C++ scanner (`mo-165093/deep_scan.cpp`) verified **0 counterexamples** across all lie budgets `e` for child horizon `k <= 15` (and up to `e=2, k<=22`; `e=3, k<=18`; `e=4, k<=16`), plus all populations with `<= 12` candidates across unbounded horizons.

2. **[`mo-513849/`](mo-513849/report.md) — Triangle-Free `j`-Colorable Ramsey Edge Colorings**
   - Elementary cyclic proof of `F(3, k) >= (3^k + 1) / 2` for all `k >= 1`, ruling out `F(3, k) = o(3^k)`.
   - Explicit construction `K_3 x Clebsch` (48 vertices) attaining `alpha = 16`, fractional chromatic number `chi_f = 3`, and uniform graph entropy `log 3` (extended via random graphs to every fixed `j >= 2`).
   - Exact LP and SAT verification (`mo-513849/experiments.py`) reproducing `F(3, 3) = 14` and `F(3, 4) = 41`.

3. **[`mo-423115/`](mo-423115/report.md) — Truncated Two-Player Zero-Sum Item Picking Game**
   - Exact FPT kernelization theorem: for `k` rounds, restricting to the union of `A`'s top `2k` items and `B`'s top `2k` items (`<= 4k` items) strictly preserves the minimax value for arbitrary signed rationals.
   - Dominance pruning lemma and explicit 7-item counterexample refuting two-head greedy policies; verified with **0 discrepancies across 60,000 randomized rational trials** (`mo-423115/test_game.py`).

4. **[`mo-242112/`](mo-242112/report.md) — Weighted-Proportional Cake Cutting with `2n - 2` Cuts (`n = 3`)**
   - Exact rational simplex verification across **9,527 distinct rational instances** (`mo-242112/search_n3.py`) finding 4-cut interval solutions and strong circular witnesses in all cases.
   - Distinct-weight tight 4-cut lower-bound instance `(1, 3, 37)/41`, equivalence between weak and strong circular conjectures for fixed singleton role at `n = 3`, and two explicit counterexamples ruling out fixed-singleton and fixed-grid moving-knife proofs.

## Disclaimer

None of these four open problems is claimed to be fully solved in general; each directory clearly separates proved partial theorems and exact finite verifications from the remaining open obstructions.

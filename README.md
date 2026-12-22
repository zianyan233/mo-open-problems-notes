# Open Math & TCS Problems: Formal Refutations, Partial Theorems, and Exact Bounds

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24922207.svg)](https://doi.org/10.5281/zenodo.24922207)

**Author:** Yuanhongde Wang (王袁宏德) · ORCID: [`0009-0002-0915-1481`](https://orcid.org/0009-0002-0915-1481)

This repository collects a complete Lean 4 kernel-verified refutation (`mo-456293`) together with reproducible partial theorems, literature audits, and exact computational certificates across ten additional open problems in theoretical computer science, combinatorics, combinatorial games, fair division, and statistical physics.

---

## I. Complete Kernel-Verified Refutation

1. **[`mo-456293/`](mo-456293/report.md) — Simple Random Walk Green's Function Distance on $\mathbb{Z}^n$ ($n \ge 3$)**
   - **Original thread:** [MathOverflow 456293](https://mathoverflow.net/questions/456293) · **OMA:** [mo-456293](https://lefttosolve.com/p/mo-456293)
   - **Refutes the triangle inequality** for $d_n(x, y) = G_n(x - y)^{1/(2-n)}$ in every tested dimension $n \ge 3$:
     - **Lean 4 formal disproof (`OMA.disproof`)**: In $\mathbb{Z}^4$, `mo_456293/mo_456293_disproof.lean` certifies $G_4(2e_1) \ge 0.061425267$ and $0 < G_4(4e_1) \le 0.014556382$ (42-step finite barrier + explicit exterior superharmonic bound $\frac{1}{4(|x|^2+2)}$), giving $d_4(4e_1, 0) > d_4(4e_1, 2e_1) + d_4(2e_1, 0)$ (submitted as [OMA PR #219636](https://github.com/lefttosolve2/open-math-agents/pull/219636), passing `tools/check.sh` with `[propext, Classical.choice, Quot.sound]`).
     - **Certified $\mathbb{Z}^3$ violation**: At $(0, e_1, 2e_1)$, `mo_456293/certify_three.py` proves $G_3(e_1) - 2G_3(2e_1) > 0.00062247$ via 1024-step exact walk counts and Fourier tail bounds ($d_3(0, 2e_1) \approx 3.88597 > d_3(0, e_1) + d_3(e_1, 2e_1) \approx 3.87307$).
     - **Positivity & transience (`H2`)**: `mo_456293/mo_456293_R1_H2.lean` proves $x \neq y \implies 0 < d_n(x, y)$ for all $n \ge 3$ ([OMA PR #219586](https://github.com/lefttosolve2/open-math-agents/pull/219586)).

---

## II. Partial Theorems & Exact Computational Certifications

### Theoretical Computer Science, Matching & Fair Division

2. **[`matching-2602.07563/`](matching-2602.07563/report.md) — Zero-Free Disk for Minimum Bipartite Matching Cost (`arXiv:2602.07563`)**
   - Extends Wästlund's $k \le 3$ proof to **every $k \in \{4, 5, 6, 7, 8\}$ and arbitrary $m, n \ge k$** using exact bivariate resultant and Schur/Pellet root certificates (ruling out any counterexample with $k \le 8$).
   - Certifies 993 additional triples through $k = 40$, locates a real zero of the $(40,40,40)$ transform in $(40.019, 40.020)$ just outside $R = 40$, and flags a sign/normalization discrepancy in equations (37)–(38) of v1 §4.3.

3. **[`bernoulli-2606.30287/`](bernoulli-2606.30287/report.md) — Milojević–Sudakov Weighted Bernoulli Tail Conjecture (`arXiv:2606.30287`)**
   - Exact rational polyhedral certification of $\Pr[\sum w_i v_i \ge p] \ge p$ for all $p \in [0, 1/3]$, arbitrary positive weights through $m \le 15$, and two distinct weights through $m \le 18$.
   - Proves the sharp uniform surplus $p + 3/256$ whenever all weights are strictly below $p$ in the certified range, plus all-$m$ arguments for $p \in \{1/3, 2/7, 3/10, 5/17, 7/23\}$ and sharp upper bounds through $m = 6$.

4. **[`mo-423115/`](mo-423115/report.md) — Truncated Two-Player Zero-Sum Item Picking Game ([MathOverflow 423115](https://mathoverflow.net/questions/423115))**
   - Exact FPT kernelization theorem: keeping the union of `A`'s top `2k` items and `B`'s top `2k` items (`<= 4k` items) strictly preserves minimax values for arbitrary signed rationals.
   - Refutes naive two-head greedy policies on 7 items; verified with **0 discrepancies across 60,000 randomized rational trials**.

5. **[`mo-242112/`](mo-242112/report.md) — Weighted-Proportional Cake Cutting with $2n-2$ Cuts ([MathOverflow 242112](https://mathoverflow.net/questions/242112))**
   - Exact rational simplex verification across **9,527 distinct rational instances** for $n = 3$, tight 4-cut lower-bound witness `(1, 3, 37)/41`, equivalence reduction under fixed singleton role, and counterexamples to fixed-singleton and fixed-grid moving-knife proofs.

### Combinatorics, Combinatorial Games & Graph Theory

6. **[`greedy-a401735/`](greedy-a401735/report.md) — Greedy Square-Free 2D Array ([OEIS A401735](https://oeis.org/A401735) / [A401737](https://oeis.org/A401737))**
   - Exact C++ scan through $x \le 36{,}000$ (**648,018,000 pairs**, 0 violations), independently audited against the mex recurrence.
   - Discovers **A401737(34) = 34,783** (extending the published 34-term OEIS table) and unconditionally proves the bound for all $y \le 190$ and arbitrary $x > y$ via a row-153 periodicity certificate (`period = 19,660,800`).

7. **[`mo-401753/`](mo-401753/report.md) — Subtractive Euclidean Algorithm Game ([MathOverflow 401753](https://mathoverflow.net/questions/401753))**
   - Proves eventual-periodicity decidability of single-element extensions for every fixed finite hereditary P-set (`{1,6,8}` is inclusion-maximal; `{1,2,4,8,16}` admits infinitely many extensions such as $672 + 6720j$).
   - Exhaustive census through $176$ (max size 6; 10 optimal sets) and full stream check of `{1,2,4,8,16,32}` through $50{,}000{,}000$ (nearest miss `247808`).

8. **[`ssw-rainbow-king/`](ssw-rainbow-king/report.md) — 3-Colored Tournaments: Monochromatic Reachability vs Rainbow Triangles ([OPG](https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles))**
   - Exact branch-and-bound / SAT elimination ruling out every 3-colored counterexample on **$n \le 12$ vertices** (`n = 13` first unresolved order), plus **31,094,840** heuristic/structured evaluations through $n = 35$ (`355` saved witnesses independently audited with 0 mismatches).

9. **[`mo-165093/`](mo-165093/report.md) — Rényi–Ulam Game Even-Split Optimality ([MathOverflow 165093](https://mathoverflow.net/questions/165093))**
   - Proves the *Penny Completion Lemma* reducing any minimal counterexample to the zero-penny sphere-packing boundary, proves even-split optimality for $e = 1$ and $\le 4$ candidates (all $e$), and certifies 0 counterexamples for child horizon $k \le 15$ (all $e$) and $\le 12$ candidates (all horizons).

10. **[`mo-513849/`](mo-513849/report.md) — Triangle-Free $j$-Colorable Ramsey Colorings ([MathOverflow 513849](https://mathoverflow.net/questions/513849))**
    - Elementary cyclic proof of $F(3, k) \ge (3^k + 1)/2$, explicit $K_3 \times \text{Clebsch}$ construction achieving $\chi_f = 3$ and uniform graph entropy $\log 3$, and exact LP/SAT checks for $F(3,3) = 14$ and $F(3,4) = 41$.

### Statistical Physics & Graph Theory

11. **[`arboreal-bunkbed-2509.18788/`](arboreal-bunkbed-2509.18788/report.md) — Arboreal-Gas Bunkbed Conjecture (`arXiv:2509.18788`)**
    - Exhaustive exact polynomial census across **all 1,253 simple base graphs on $|V| \le 7$ vertices** (`33,159` vertex pairs, `454,710` coefficients, 0 negative coefficients), plus 236 targeted graphs through 14 vertices (including Hollom's 10–14 vertex fan witnesses under independent spoke/rim/rung activities).
    - Proves the cut-vertex factorization identity $D_G(u,v) = D_A(u,w)\,D_B(w,v)$, exact unique-path formula covering all base forests, and endpoint formulas.

---

## Disclaimer & Disclosure

- **`mo-456293` is a complete refutation** (`OMA.disproof` kernel-checked in Lean 4 on $\mathbb{Z}^4$, plus exact rational Fourier certification on $\mathbb{Z}^3$).
- **All ten remaining problems (Items 2–11) remain open in general**: each directory strictly separates proved partial theorems and exact finite certifications from the remaining open obstructions.
- AI coding/proof-search tools assisted the formalizations, exact C++/Python computations, and drafting; every Lean certificate and computational claim was checked independently with standard libraries and exact arithmetic/SAT/kernel verifiers.

---

## Licensing & Citation

- **Code, Lean 4 formalizations, C++/Python verifiers, and certificates:** Licensed under the [MIT License](LICENSE) (© 2026 Yuanhongde Wang).
- **Research reports and mathematical notes (`*/report.md` and documentation):** © 2026 Yuanhongde Wang, licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-NOTES) (`https://creativecommons.org/licenses/by/4.0/`). Any redistribution or adaptation must preserve attribution to the author (`Yuanhongde Wang`, ORCID `0009-0002-0915-1481`).

Cite Yuanhongde Wang (王袁宏德, ORCID `0009-0002-0915-1481`), *Open Math & TCS Problems: Formal Refutations, Partial Theorems, and Exact Bounds*, DOI: [`10.5281/zenodo.24922207`](https://doi.org/10.5281/zenodo.24922207) (see [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json)).

---

*(See also [`truthful-nonexcludable-cake-sharing`](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing) — DOI [`10.5281/zenodo.24920768`](https://doi.org/10.5281/zenodo.24920768) — for the standalone preprint, exact polynomial-time algorithm, and Lean 4 formalizations answering MathOverflow 386375 and Bei–Lu–Suksompong Theorem 6.2.)*


## December 22, 2026 — additional partial research

- [Directed Detour4: exact continuation states](directed-detour4/README.md) — scoped results and exact finite replay; unrestricted Detour4 remains open in this work. No new Lean verification or DOI is claimed for this update.

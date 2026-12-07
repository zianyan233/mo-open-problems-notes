# Refutation of the Random Walk Green's Function Metric Conjecture (`mo-456293`)

**Author:** Yuanhongde Wang (王袁宏德)  
**Source:** [MathOverflow 456293](https://mathoverflow.net/questions/456293) · [OMA Problem Page](https://lefttosolve.com/p/mo-456293)  
**Open Math Agents Submissions:** [PR #219636](https://github.com/lefttosolve2/open-math-agents/pull/219636) (`OMA.disproof`, accepted locally by `tools/check.sh`) · [PR #219586](https://github.com/lefttosolve2/open-math-agents/pull/219586) (`mo-456293.R1.H2`, accepted locally by `tools/check.sh`)

For $n \ge 3$ and $x \in \mathbb{Z}^n$, let
$$G_n(x) = \sum_{k=0}^{\infty} \frac{\mathrm{walks}_n(k, x)}{(2n)^k}$$
be the Green's function of the simple symmetric random walk on $\mathbb{Z}^n$, and set $d_n(x, y) = G_n(x - y)^{1/(2-n)}$ for $x \neq y$ and $d_n(x, x) = 0$.

**Result: $d_n$ is NOT a metric.** While symmetry (`H1`) and positivity/transience (`H2`) hold for all $n \ge 3$, the triangle inequality fails in **every** tested dimension $n \ge 3$ (starting already on collinear triples along a coordinate axis).

## 1. Kernel-Verified Lean 4 Disproof ($\mathbb{Z}^4$)

In $n = 4$, $d_4(x, y) = G_4(x - y)^{-1/2}$. Using 42-step finite linear-programming / barrier certificates extended to the exterior by the explicit superharmonic bound $U(x) = \frac{1}{4(|x|^2 + 2)}$, [`mo_456293_disproof.lean`](mo_456293_disproof.lean) proves rigorously in Lean 4 (depending only on `[propext, Classical.choice, Quot.sound]`):
- $G_4(2e_1) \ge 0.061425267$,
- $0 < G_4(4e_1) \le 0.014556382$.

Hence $G_4(2e_1) > 4\, G_4(4e_1)$, which after taking $x \mapsto x^{-1/2}$ reverses the triangle inequality at $(4e_1, 2e_1, 0)$:
$$d_4(4e_1, 0) > d_4(4e_1, 2e_1) + d_4(2e_1, 0) = 2\,d_4(2e_1, 0).$$

[`mo_456293_R1_H2.lean`](mo_456293_R1_H2.lean) separately formalizes positivity $x \neq y \implies 0 < d_n(x, y)$ for all $n \ge 3$ using the superharmonic potential $(10000 + \sum_i x_i^2)^{-1/4}$ and an explicit coordinate-by-coordinate walk.

## 2. Certified Counterexample in $\mathbb{Z}^3$

In dimension $n = 3$, $d_3(x, y) = G_3(x - y)^{-1}$, so the triangle inequality on $(0, e_1, 2e_1)$ reduces to $G_3(e_1) \le 2 G_3(2e_1)$. Using exact walk counts through time $K = 1024$ and an explicit Fourier tail bound on $[-\pi, \pi]^3$ ([`certify_three.py`](certify_three.py)), we obtain the rigorous rational margin:
$$G_3(e_1) - 2 G_3(2e_1) > 0.00062247 > 0,$$
giving $d_3(0, 2e_1) \approx 3.8859717961 > d_3(0, e_1) + d_3(e_1, 2e_1) \approx 3.8730712508$.

## Files
- [`mo_456293_disproof.lean`](mo_456293_disproof.lean) — Lean 4 root disproof (`OMA.disproof`).
- [`mo_456293_R1_H2.lean`](mo_456293_R1_H2.lean) — Lean 4 proof of `H2` (positivity & transience for all $n \ge 3$).
- [`check_tri.py`](check_tri.py), [`certify_three.py`](certify_three.py), [`certify_four.py`](certify_four.py) — Python exact rational scripts verifying $\mathbb{Z}^3$ and $\mathbb{Z}^4$ counterexamples and higher-dimensional violations.

# Weighted Bernoulli sums at their mean

**7 December 2026.** No counterexample to Conjecture 1 was found. The exact calculation proves the conjecture for arbitrary positive weights through **15 terms** and for every vector with at most two distinct weights through **18 terms**, over the entire real interval `0 ≤ p ≤ 1/3`. In these ranges the minimum at each fixed positive bias is exactly `p`. If every individual weight is strictly below the bias, the probability is at least **`p + 3/256`**. This surplus is the sharp uniform infimum for each covered support size from four upwards.

The endpoint `p = 1/3` holds for **every** support size by a coloring argument. A finite Manickam–Miklós–Singhi (MMS) argument also handles `2/7` and `3/10` for every support size. For $m=16,17,18$ and three or more distinct weights, coverage at other biases comes from the all-support results, the endpoint interval below, and the sampled vectors. A proof for general support over the full interval remains open in this investigation. The numerical search evaluated 1,414,043 rational instances, including 829,506 with every weight below the bias. Its minimum observed surplus was zero.

## The endpoint and two other all-support biases

Write $F_t=\{S:w(S)\ge t\}$ and let $\mu_p$ be the product Bernoulli measure. Independently color each index uniformly with one of $k$ colors. The weights of the color classes sum to one, so at least one class has weight at least $1/k$. The expected number of such classes is $k\mu_{1/k}(F_{1/k})$. This proves the claim whenever $p=1/k$, including $1/3$, $1/4$ and $1/5$. At $p=0$ the event has probability one. [Milojević–Sudakov, introduction](https://arxiv.org/html/2606.30287v1) · [Alon, Emek, Feldman and Tennenholtz](https://web.math.princeton.edu/~nalon/PDFS/leakage7.pdf)

For three equal weights, the probability at $1/3$ is $1-(2/3)^3=19/27$. Its **right-hand limit** is $7/27$. For $1/3<p<1/2$ the deficit is $p(1-p)(1-2p)$. For $1/2<p<1$, two equal weights give probability $p^2$. At $1/2$, complement symmetry gives probability at least $1/2$. [Milojević–Sudakov, Proposition 7](https://arxiv.org/html/2606.30287v1#S2)

More generally, color into $n$ bins and write $y_j$ for bin $j$'s weight. Select a uniformly random $k$-subset of the bins, independently of the coloring. Given the selected bins, the included indices have independent Bernoulli$(k/n)$ indicators. Given the bin weights, a choice of bins succeeds exactly when the corresponding $k$-sum of $y_j-1/n$ is nonnegative. Thus **one** valid finite MMS pair $(n,k)$ proves the Bernoulli statement at $k/n$ for all $m$. Hartke and Stolee give MMS for $n\ge14,17,20,23$ when $k=4,5,6,7$, respectively. In particular, take $(14,4)$ for $2/7$, $(20,6)$ for $3/10$, $(17,5)$ for $5/17$ and $(23,7)$ for $7/23$. The choice of a nonreduced fraction matters. For $(10,3)$, three entries $-7$ and seven entries $3$ have only $35$ nonnegative triples, one short of the required $36$. [Hartke–Stolee, pp. 1–2](https://arxiv.org/pdf/1302.3636) · [Milojević–Sudakov, Claims 5–6](https://arxiv.org/html/2606.30287v1#S2)

## Literature and status

| Source | Result and relation to this problem |
|---|---|
| Milojević and Sudakov, June 2026 | Theorem 4 transfers a restricted MMS result for $n\ge ck$ into the Bernoulli bound for $p<1/c$. With Pokrovskiy's result they obtain $0\le p\le10^{-46}$, including the reciprocal endpoint. Ordinary MMS at $4k$ gives the range through $1/4$. They also cite the earlier general bound $p(1-p)/10$. [Original paper](https://arxiv.org/html/2606.30287v1) |
| Fan and Chen, November 2026 | Corollary 5.2 of their preprint states the conclusion for **all $0<p\le1/4$** and gives stability relative to a single-coordinate event. The finite computations here are independent of that preprint. [Corollary 5.2](https://arxiv.org/html/2611.41040v1#S5) |
| Barritz, October 2026 | The deposited preprint reports a candidate exact computation with the same sharp $3/256$ surplus for all weights below $p$ and $m\le7$. The enumeration below independently recovers that range and extends the support checked. [Author's deposit](https://doi.org/10.5281/zenodo.23779015) |
| Feige | For independent nonnegative summands with means at most one, Feige's original result bounds $\Pr(S<\mathbb ES+1)$ below by $1/13$ and conjectures $1/e$. The direction and unit of slack matter when comparing it with a tail at the mean. [Feige's paper, Theorem 1](https://www.wisdom.weizmann.ac.il/~feige/Others/newmarkov.pdf) |
| Samuels | The 1966 problem minimizes $\Pr(S<\lambda)$ over independent nonnegative variables with specified means and $\lambda>\mathbb ES$. After rescaling the Bernoulli sum by $1/p$, the present threshold equals the mean and the desired inequality **upper**-bounds its strict lower tail. Ling's 2026 preprint claims the sharp Samuels formula in the positive-slack regime. [Samuels (1966)](https://doi.org/10.1214/aoms/1177699614) · [Ling, v2](https://arxiv.org/abs/2608.18392) |
| Keller and Klein | Their 2022 theorem gives $\Pr(\lvert\sum a_i\varepsilon_i\rvert\le1)\ge1/2$ for independent uniform signs and $\sum a_i^2=1$. It concerns a symmetric two-sided interval. Here the bias and the one-sided threshold both vary with $p$. [Keller–Klein](https://www.sciencedirect.com/science/article/pii/S0001870822003759) |

## Exhaustive threshold families

In [threshold_cells.py](threshold_cells.py), permute the weights into decreasing order and intersect the normalized weight simplex times $[0,1/3]$ with each hyperplane $w(S)=p$. Exact rational polyhedral arithmetic decides whether the whole cell lies on one side. When the hyperplane crosses its relative interior, recurse on both closed halves. Each full-dimensional chamber gives one attainable sign pattern with positive weights and strict signs. Each sign pattern has convex realization space, so it occurs in one chamber. With two value classes of sizes $h,l$, the hyperplane for selecting $i,j$ indices occurs with multiplicity $\binom hi\binom lj$. All 153 possible ordered multiplicity pairs through $m=18$ were checked.

**Why this includes ties.** At an admissible point with $p>0$, decrease $p$ by less than the gap to every losing subset sum. This keeps precisely the same winning subsets and gives strict signs. A sufficiently small ordered perturbation of the weights then preserves them and enters the relative interior. Letting the perturbations tend to zero puts the original point in the chamber's closure. This also handles equal weights and the upper endpoint. When calculating *attained extrema at a fixed bias*, the code additionally intersects each candidate upper projection endpoint with the actual strict inequalities for losing subsets and positivity. This excludes cells that only approach the requested bias with a different event.

| $m$ | All attainable families up to ordering, $0<p\le1/3$ | Families with every singleton losing |
|---:|---:|---:|
| 2 | 2 | 0 |
| 3 | 4 | 0 |
| 4 | 10 | 1 |
| 5 | 32 | 6 |
| 6 | 173 | 55 |
| 7 | 2,192 | 1,080 |
| 8 | 88,373 | 58,999 |

For every chamber let $c_k$ be the number of winning $k$-sets. Its probability at bias $p$ is
$$P_c(p)=\sum_{k=0}^m c_k p^k(1-p)^{m-k}.$$
The rank coefficients for $p$ are $d_0=0$ and $d_k=\binom{m-1}{k-1}$ for $k\ge1$. For the stronger bound the integer coefficients to check are $256(c_k-d_k)-3\binom mk$. The exact minimum and maximum of the bias over the closed chamber are $u/d$ and $v/e$. Substitute
$$p=\frac{u+vt}{d+et},\qquad t\ge0.$$
After multiplying by $(d+et)^m$, the basis element becomes $(u+vt)^k(d-u+(e-v)t)^{m-k}$. Nonnegative integer coefficients certify the entire interval, including the upper endpoint by continuity. The logs give 90,786 chamber checks over arbitrary weights and 8,121 over ordered two-class multiplicities. Every applicable base and surplus polynomial passed directly on its interval in those enumerations.

For larger supports, [bound_search.py](bound_search.py) enforces $\max w_i\le p$ and $1/m\le p\le1/3$. At each node it tests each subset against **all vertices** of the current closed rational polytope. A subset with $w(S)\ge p$ at every vertex wins everywhere in that node. The polynomial from just these forced winners is a lower bound at every point. If it certifies the surplus on the projected interval, the entire node closes. Otherwise a subset having both signs at vertices splits the node on $w(S)=p$. The two closed children cover the parent, including ties. The choice of subset uses the ordering of the weights only to speed the search. For $m=15$ two runs cover the closed intervals $[1/15,3/10]$ and $[3/10,1/3]$. [Exact node and leaf counts](results.txt)

## Sharp values and extremizers

For any fixed $0<p\le1/3$ and any support size, taking one weight greater than $1-p$ and making all others positive gives probability exactly $p$. Within the proved support ranges this attains the minimum. In fact equality there requires such a coordinate. If a singleton wins but its complement also wins, the latter gives positive probability of winning without that coordinate. If no singleton wins, the $3/256$ surplus applies. For $m\le3$ a winning singleton always exists.

**Sharp upper bound for every bias through six terms.** For $2\le m\le6$ and $0<p\le1/3$, set $r=\min(m,\lfloor1/p\rfloor)$. The maximum is $1-(1-p)^r$ except at the six entries in the following table. For $r=m$, equal weights make every nonempty set win. For $r<m$ and $p<1/r$, give $r$ equal weights nearly all the mass and make the remaining total smaller than $p$. The event then means at least one of the $r$ coordinates succeeds. The reverse inequality was checked using 466 exact polynomial comparisons across the chambers and their intersections with $(1/(r+1),1/r)$. At an exception, positivity of the other $m-r$ weights prevents $r$ winning singletons. The exact fixed-bias search gives the replacements.

| $m$ | $p=1/5$ | $p=1/4$ | $p=1/3$ |
|---:|---:|---:|---:|
| 4 | formula | formula | $49/81$ |
| 5 | formula | $619/1024$ | $49/81$ |
| 6 | $9481/15625$ | $2395/4096$ | $473/729$ |

At $p=1/3$ the exact attained extrema over arbitrary positive weights are as follows. Here “all weights below $p$” rules out the automatic winning singleton. The other requested rational slices appear in [results.txt](results.txt).

| $m$ | Minimum | Maximum | Minimum with all weights below $p$ |
|---:|---:|---:|---:|
| 2 | $1/3$ | $5/9$ | infeasible |
| 3 | $1/3$ | $19/27$ | infeasible |
| 4 | $1/3$ | $49/81$ | $11/27$ |
| 5 | $1/3$ | $49/81$ | $11/27$ |
| 6 | $1/3$ | $473/729$ | $11/27$ |
| 7 | $1/3$ | $1291/2187$ | $11/27$ |
| 8 | $1/3$ | $3937/6561$ | $11/27$ |

**Four significant weights explain $3/256$.** If $m=4$ and every weight is below $p$, then $p>1/4$ and the complement of each pair has weight below $2p$. Thus every pair has weight above $1-2p\ge p$. The event is exactly two or more successes, with probability $6p^2-8p^3+3p^4$. Its surplus is increasing on $(1/4,1/3]$ since its derivative is $12p(1-p)^2-1>0$. Its right limit at $1/4$ is $3/256$. At $p=1/4$ the four-equal vector counts every singleton.

For any fixed $m>4$, set $p=1/4+\varepsilon$, give each of four weights mass $(1-\varepsilon)/4$, and share $\varepsilon$ equally among the rest. One large weight plus all the small ones totals $1/4+3\varepsilon/4<p$. Two large weights already win for $0<\varepsilon\le1/12$. Thus the same binomial polynomial proves sharpness for every covered support, even within the two-value family. More generally, if every weight is below $p$ and $1/m<p\le1/(m-1)$, every pair wins by the same complement argument and the exact answer is $\Pr(\mathrm{Bin}(m,p)\ge2)$.

**The surplus cannot stay uniform in $m$.** At $p=1/3$ use one weight $(n-1)/(3n)$ and $n$ weights $(2n+1)/(3n^2)$. All are below $p$ for $n\ge3$. If the large coordinate is selected, one small success suffices and is necessary. Otherwise $\lceil n/2\rceil$ small successes are necessary and sufficient. The surplus is
$$\frac23\Pr(\mathrm{Bin}(n,1/3)\ge\lceil n/2\rceil)-\frac13(2/3)^n.$$
It tends to zero by the law of large numbers. At $n=39$ it is exactly $125598106610823190/12157665459056928801$, strictly between zero and $3/256$. This distinguishes the small-support improvement from Conjecture 1 itself.

## An elementary interval immediately below the endpoint

For every $m\ge2$ and $q=1/k$, $k\ge3$, the conjecture holds whenever
$$0<p\le q,\qquad q-p\le\frac{(k-1)m}{4k^m}.$$
In particular, for **all $m\le20$** the interval $[1/3-10/3^{20},\,1/3]$ is covered without a solver. This includes $p=1/3-10^{-9}$.

It suffices to consider $\max w_i<p$. Let $G$ consist of the subsets whose weights lie in $[q,1-q]$. In any permutation take the first prefix to reach $q$. Its weight is below $2q\le1-q$, so every maximal chain meets $G$. Both a member of $G$ and its complement have at least two indices. A uniform permutation chain visits a given $r$-set with probability $1/\binom mr$, at most $1/\binom m2$ for these ranks. Consequently $|G|\ge\binom m2$.

In a uniform $k$-coloring there is always one winning color at quota $q$. Choosing two colors, assigning a member of $G$ to the smaller label and assigning its complement to the other gives $\binom k2|G|$ distinct colorings with two winners. Hence $\mu_q(F_q)-q\ge(k-1)\binom m2/(2k^m)$. Couple the $p$- and $q$-indicators using the same independent uniforms. The probability that at least one coordinate changes is at most $m(q-p)$, and $F_q\subseteq F_p$. Subtracting $p$ now gives the displayed interval. The coloring surplus is strictly positive at $q$ whenever there is no winning singleton.

**Exact second-smallest tail.** At $q=1/k$ with $k\ge3$ and any $m\ge2$, once the event differs from every single-coordinate event, its minimum probability is exactly
$$q+(1-q)q^{m-1}.$$
If a singleton wins, its full complement must also win or the event would depend on that coordinate alone. This adds at least $(1-q)q^{m-1}$ to the singleton probability. Without a winning singleton the coloring count above gives at least the same surplus (here $m>k$). The weights $w_1=1-q$ and $w_2=\cdots=w_m=q/(m-1)$ attain the bound because the event is precisely success of coordinate 1 or success of all the others. In particular the runner-up at $1/3$ is $1/3+2/3^m$, even beyond the support range of the computation.

In the computationally proved support ranges the same runner-up formula holds for **every** $0<p\le1/3$. For $m\ge5$, $(1-p)p^{m-1}\le 2/243<3/256$. For $m=4$ and no winning singleton the binomial tail exceeds $p+(1-p)p^3$ by $p(1-p)^2(4p-1)\ge0$. For $m=2,3$ there is always a winning singleton. The attaining construction uses just two weight values.

## Rational search and reproduction

[search_bernoulli.cpp](search_bernoulli.cpp) visits every reduced ratio in $(0,1/3]$ of denominator at most 48, plus $1/3-10^{-k}$ for $k=1,2,3,4,6,9,12$ and $1/4+10^{-k}$ for $k=2,3,4,6,9,12$. The union has 249 biases. Every support from 2 to 18 receives dictator controls, padded equal-weight cores, two-level starts and randomized probes. The longer optimization runs include geometric decay, randomly skewed and nearly equal weights, and moves to integer neighbors of an exact coordinate threshold. The counts include revisits. The quota comparison uses integer cross-products, the meet-in-the-middle count gives exact winning counts by cardinality, and GMP integers decide every probability comparison. Floating-point calculations only propose some starting weights.

[verify_results.py](verify_results.py) uses a separate algorithm. It normalizes rational weights and propagates integer probability masses by partial sum, merging all totals above the inclusive quota. It reconstructs the number of probes per support, checks all 267 recorded minimum-witness rows plus 68 additional sampled vectors with Python fractions, and finds explicit integer vectors attaining all 57 tabulated fixed-slice maxima and feasible constrained minima. It also tests the three-equal endpoint, the failure above $1/3$, and the 40-term surplus example. The underlying guarantees differ: arbitrary higher-dimensional C++ samples give evidence at those samples, while the exact polytope certificates cover continua.

The search used GCC 13.3.0. A second build with undefined-behavior checks produced the same output byte for byte. The following commands reproduce the calculation from this directory with Python 3.12, pplpy 0.9.0, a C++17 compiler and GMP development headers. Logs can be concatenated in the order shown. A direct witness check takes a rational bias and comma-separated positive raw weights.

```bash
python3 -m pip install --target .research-deps pplpy==0.9.0
export PYTHONPATH="$PWD/.research-deps"
python3 threshold_cells.py full 2 3 4 5 6 7 8
python3 threshold_cells.py two $(seq 2 18)
for m in 9 10 11 12 13 14; do python3 bound_search.py "$m" --bands 120; done
python3 bound_search.py 15 1/15 3/10 --bands 180
python3 bound_search.py 15 3/10 1/3 --bands 180
g++ -std=c++17 -O3 -fopenmp search_bernoulli.cpp -lgmpxx -lgmp -o .bernoulli-search
OMP_NUM_THREADS=5 ./.bernoulli-search 400
python3 verify_results.py results.txt
python3 verify_results.py --witness 1/3 1,1,1
```

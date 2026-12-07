# MO 513849: three vertex labels cannot witness the limit

**Status.** For every $k ≥ 1$,
$$
                 F(3,k) ≥ (3^k+1)/2.
$$
There is a direct cyclic coloring proving this, not an extrapolation from the first few values. In particular **neither** an exponential improvement **nor** $F(3,k)=o(3^k)$ is possible. The entropy obstruction is real: the supremum of the fractional chromatic numbers in the question is **3, attained**, even with uniform-distribution graph entropy equal to $\log 3$. The first four values of $F(3,k)$ are **2, 5, 14, 41**. The latter two agree with [Arevalo's computational results](https://fabianarevalo.com/chromatic-ramsey); the computations below independently reproduce both upper and lower bounds.

**The existential Lean statement is not settled.** Its witness, if there is one, must have $j≥4$. No change to `statement.lean` and no claim of a Lean proof. All formulas here about positive numbers of colors assume $k≥1$: in the supplied definition the edge function is total even on the diagonal, so `Good j 0 n` is impossible for $n>0$. This finite exception does not affect any limit.

## 1. The entropy test, including the distribution

Use the stable-set-polytope convention, with edges denoting distinguishability. Write $P_G$ for the convex hull of the incidence vectors of independent sets. Then
$$
 H(G,p)=\min_{x\in P_G} \sum_v p_v\log(1/x_v).
$$
A complete graph gives ordinary Shannon entropy. For the **same** distribution $p$, $H(G∪G',p)≤H(G,p)+H(G',p)$: sample independent sets from convex representations of the two optimizers independently and intersect. The coordinatewise product of their marginals is feasible for the union. This is the subadditivity used in [Körner–Simonyi–Tuza, *Perfect Couples of Graphs*](https://www.renyi.hu/~simonyi/kst.pdf).

If $t=χ_f(G)$, normalizing an optimal fractional coloring gives a random independent set with all inclusion probabilities at least $1/t$. Hence $H(G,p)≤\log t$ for **every** $p$. Equality is guaranteed for the **maximum** over $p$: take an optimal dual packing $y_v≥0$ with $\sum y_v=t$ and $\sum_{v∈I}y_v≤1$ for each independent $I$. At $p=y/t$, every feasible $x$ has $\sum p_v x_v≤1/t$; Jensen gives the opposite bound. Uniform $p=u$ need not maximize entropy (one edge and one isolated vertex already gives $H(G,u)=(2/3)\log2<\log χ_f$). Thus the proposed chain itself is correct:
$$
 \log n=H(K_n,u)≤\sum_i H(G_i,u)≤\sum_i\log χ_f(G_i).
$$
It is the proposed **strict** per-color improvement that fails.

### A family approaching 3

On the residues modulo $3t-1$, join two points when their directed difference is in $[t,2t-1]$, for $t≥2$. This is symmetric. Three cyclic gaps around a triangle would each be at least $t$, but they sum to $3t-1$. Three consecutive blocks of sizes $t,t,t-1$ are independent and give a proper labeling. An independent set translated to contain 0 can use only the other residues $±1,\ldots,±(t-1)$. For $1≤i<t$ it cannot use both $i$ and $i-t$. Consequently $α=t$, attained by a block. Uniform weight $1/t$ on vertices is dual-feasible; the $3t-1$ translated blocks with weight $1/t$ each give a matching fractional cover. Hence
$$
                  χ_f=(3t-1)/t=3-1/t .
$$
These are the [Andrásfai graphs](https://arxiv.org/abs/2406.10745). Uniform entropy equals the log of this value: Jensen gives $H(G,u)≥\log(|V|/α)$.

### A finite graph attaining 3, not just approaching it

Take the categorical product $G=K_3×C$, with $C$ the 16-vertex Clebsch graph (degree five version). Adjacency requires adjacency in **both** factors. The first coordinate is a proper 3-coloring; projecting any triangle into $C$ would give a triangle there.

For a hand check of $C$, use the even subsets of a 5-set, adjacent at symmetric difference of size four. The sum (symmetric difference) of two distinct size-four sets has size two, so there is no triangle. Translate an independent set to contain the empty set. Its other members are pairwise intersecting 2-sets. Such a family is a star or is contained in a triangle, so has at most four members; four are possible. Thus $α(C)=5$. This is the same graph as the script's four-bit model: take four of the five size-four sets as a basis over $\mathbb F_2$; their sum is the fifth.

For independent $M⊆V(C)$, put $U=M∪N(M)$, where $N(M)$ is the open neighborhood. A random translate $I$ of a maximum independent set has $\mathbb E|I∩U|=5|U|/16$. Replacing $I∩U$ by $M$ preserves independence, so $|M|≤5|U|/16$. In particular $|N(M)|≥2|M|$. Now take an independent set of the product and let $M$ be the base vertices whose fibers contain at least two selected labels. They form an independent set, and every fiber over $N(M)$ is empty. Thus the product independent set has size at most
$$
               16+2|M|-|N(M)|≤16 .
$$
One entire label class attains 16. It follows that $α/|V|=1/3$, $χ_f=3$, and $H(G,u)=\log3$. The program separately checks the fiber bound on all 393 independent subsets $M$ of $C$. Independent blow-ups preserve the ratio and triangle-freeness. Thus neither a regularity argument nor a minimum-degree theorem can forbid the independence ratio asked about under the stated hypotheses.

**This obstruction persists at every fixed $j≥2$.** Here is an elementary existence argument. Start with a triangle-free graph $B$ with $α(B)<|B|/j$: in $G(N,N^{-3/4})$ the expected number of triangles is $O(N^{3/4})$, whereas the expected number of independent sets of size $\lceil N/(2j)\rceil$ is at most $2^N(1-N^{-3/4})^{\binom{\lceil N/(2j)\rceil}{2}}=o(1)$. With positive probability one can delete fewer than $N/4$ vertices to hit all triangles and retain this independence bound. Take a nonempty induced subgraph $H$ minimizing $r=α(H)/|H|<1/j$ among induced subgraphs of $B$. For independent $M⊆H$, a maximum independent set outside $N[M]$ can be joined to $M$ without creating an edge, so
$$
   r(|H|-|N[M]|)≤α(H-N[M])≤α(H)-|M|.
$$
Thus $|N(M)|≥(j-1)|M|$. The same fiber count gives $α(K_j×H)=|H|$. The product is triangle-free and $j$-colorable with uniform entropy exactly $\log j$. This is a result about **one** graph, not a decomposition of a complete graph.

## 2. A positive-density construction for all k at j=3

Let $n=(3^k+1)/2$ and take vertices $\mathbb Z/n$. For a nonzero oriented difference $d$, give its edge the **least** index $0≤i<k$ such that
$$
              n < 3(3^i d\bmod n) < 2n.                 \tag{1}
$$
Equivalently, the fractional part of $3^i d/n$ lies in the open middle third of the circle.

* **Coverage.** Use the representative $1≤d<n$. Since $3^k=2n-1$, $\lfloor  3^k d/n\rfloor=2d-1$, an **odd** integer. Its base-three expansion padded to $k$ digits gives the first $k$ ternary digits of $d/n$. If these were all 0 or 2, the integer would be even. A digit 1 puts the corresponding iterate in the middle third. There is no endpoint ambiguity: $3$ is coprime to $n$, and no such nonzero residue represents a third or two thirds. The interval is symmetric under negation, so $d$ and $-d$ select exactly the same index.
* **No monochromatic triangle.** For a fixed $i$, map $v$ to $s_i(v)=(3^iv\bmod n)/n$ on the unit circle. The endpoints of any color-$i$ edge are at circular distance strictly greater than $1/3$. Three pairwise such points would have three clockwise gaps all greater than $1/3$, impossible since the gaps sum to 1.
* **Proper vertex labels.** Set $f_i(v)=\lfloor 3s_i(v)\rfloor∈\{0,1,2\}$. Two vertices with the same label lie in the same half-open third and cannot form a color-$i$ edge. Choosing the least permissible index only deletes edges from each of these properly labeled triangle-free graphs. Give diagonal pairs the arbitrary color 0 for Lean's total function.

This proves $F(3,k)≥n$ without a solver. In particular it proves the $j=3$ *lower bound* suggested in [Wiesner's comment on Sawin's question](https://mathoverflow.net/questions/513849/ramsey-numbers-when-each-color-has-small-chromatic-number?noredirect=1); it does not assert equality for every $k$, or priority for the construction.

Fixing one coordinate of the product labeling and keeping a largest fiber gives $F(j,k+1)≤jF(j,k)$ for $k≥1$. Thus $D_j(k)=F(j,k)/j^k$ decreases weakly to a limit. The construction and the fourth finite value pin down
$$
        \tfrac12 ≤ \lim_k D_3(k) ≤ \tfrac{41}{81}.
$$
For $j=1,2$ the limit is 1 (singleton, respectively binary first difference). For $j>3$ the same cyclic construction gives only a lower bound of order $3^k$, not $j^k$. Simply widening the permitted arc to $(1/j,1-1/j)$ fails: the three equally spaced points on the circle now form a triangle.

## 3. Computation: witnesses and upper bounds

| $k$ | $F(3,k)$ | Lower evidence | Upper evidence |
|---:|---:|---|---|
| 1 | 2 | Single edge | A triangle is forbidden |
| 2 | 5 | Two complementary 5-cycles | At a vertex of $K_6$, three incident edges have one color; the triangle on their other endpoints cannot be colored |
| 3 | 14 | Explicit construction; independent circulant search | Exhaustive product-label backtracking rejects 15 |
| 4 | 41 | Explicit construction; independent circulant search | Exhaustive 14-set census plus 37 unrestricted SAT cases reject 42 |
| 5 | 122–123 | Explicit construction | $3·41=123$; not resolved here |
| 6 | 365–369 | Explicit construction | $3·123=369$; not resolved here |

In particular **all** of $K_9,K_{10},K_{11},K_{12}$ work with three colors. Restrict the cyclic $K_{14}$ coloring with undirected distances $1,\ldots,7$ colored `0110220` in that order. For $K_{41}$ a distance string for $1,\ldots,20$ is `01020201030301132321`. The script found these by assigning distances, forbidding monochromatic zero-sum signed triples and using exact DSATUR backtracking to find proper labels. The nonexistence verdicts for **circulants alone** are not used for the upper bounds. Separately, the all-$k$ construction was checked on every edge and for common neighbors through $k=6$, and on every nonzero difference through $k=11$.

**Why the unrestricted upper search is complete.** The proper labels embed the vertices injectively as a support in the ternary grid. Conversely, on such a support each edge may choose any coordinate on which its endpoints differ, provided no triangle chooses just one coordinate. Thus fixing the grid loses no solutions. The property is hereditary, so ruling out the next order suffices.

1. A coordinate plane contains at most five points by the two-color bound. Test every 4- and 5-point subset of the $3×3$ grid by recursive assignment of all eligible edge colors. Exactly 90 and 45 supports pass.
2. A 15-set in the 3-grid must have layer sizes $5,5,5$ in each direction; a 14-set must have sizes $5,5,4$ in each direction. Form all triples of feasible parallel plane sections of the right sizes; reject if any other section is infeasible. Permutations of coordinates and independent permutations of the three digits in each preserve the problem. Up to these symmetries, 4 candidate 15-sets pass the plane test and **none** pass edge backtracking. Of 50 candidate 14-set orbits, **37** pass, totaling **33,831** labeled supports. The layer-size argument uses only $F(3,2)=5$, not the 3D result being tested.
3. A 42-set in the 4-grid would have exactly 14 points in **each of its 12 coordinate sections**. By symmetry its first layer can be taken to be one of the 37 orbit representatives. Choose the other two layers from the full 33,831-shape list, modulo swapping their order. The bitset join tests whether their three planar restrictions, stacked in order, give an allowed 14-set in each of the nine transverse sections. This leaves 137,918 placements across the 37 cases; the count is not asserted to be a count up to all 4D isomorphisms.
4. For each case, a CNF requires at least one surviving placement selector. Each selected placement forces its vertices present. For each pair of present vertices at least one eligible coordinate-edge variable must be true. For each triangle and each coordinate eligible on all three edges, one clause forbids the three corresponding variables from all being true. No at-most-one clauses are needed: from a satisfying assignment select any true eligible color per edge; deletion cannot create a monochromatic triangle. Conversely a valid placement and its coloring extend to a satisfying assignment by turning unused variables off. Extra selectors are not required. All 37 CNFs returned **UNSAT**. This run trusts the SAT solver; it did not generate or check DRUP proofs. [Arevalo's code and certificate inventory](https://github.com/farev/Matematica/tree/main/conjectures/chromatic-ramsey) use a different encoding of the 42-vertex step, and describe which proof logs are archived and which must be regenerated.

**Fractional LP results.** The script enumerates maximal independent sets and solves the independent-set packing dual with rational simplex. At termination it checks both nonnegative solutions, every maximal-set packing inequality, every vertex covering inequality, and equality of objectives. Restricting to maximal sets is valid because vertex weights are nonnegative. This is not an edge-cover LP or floating-point rounding.

| Graph | $n$ | $α$ | exact $χ_f$ | proper 3-coloring? |
|---|---:|---:|---:|---|
| $C_5$ | 5 | 2 | 5/2 | yes |
| Petersen | 10 | 4 | 5/2 | yes |
| Clebsch | 16 | 5 | 16/5 | **no** |
| Grötzsch $M(C_5)$ | 11 | 5 | 29/10 | **no** |
| Grötzsch minus an original / twin / apex | 10 | 5 / 4 / 5 | 8/3, 14/5, 5/2 | yes in all three cases |
| Andrásfai, $t=2,\dots,8$ | $3t-1$ | $t$ | $(3t-1)/t$ | yes |

For the random test: eight reproducible runs per size, balanced planted parts, shuffled cross-pairs, acceptance probability 0.45 unless the edge would close a triangle. This is a random greedy model, **not** uniform sampling of all triangle-free tripartite graphs.

| $n$ | min–max exact $χ_f$ in sample | $α$ of reported maximizer |
|---:|---|---:|
| 9 | 2 – 5/2 | 5 |
| 12 | 2 – 5/2 | 6 |
| 15 | 5/2 – 11/4 | 7 |
| 18 | 5/2 – 17/6 | 8 |
| 21 | 8/3 – 26/9 | 9 |

The seed rule and tie-breaking are in the script. The samples illustrate behavior; the proof of the supremum does not depend on them.

## 4. What is left of the two asymptotic routes?

**Upper-bound route.** The single-class entropy loss is exactly zero in some examples for every $j$. Any proof by entropy must exploit the fact that the classes *jointly cover* the complete graph, not just optimize each class separately. A density theorem that finds a combinatorial line also does not directly force a monochromatic triangle: if several coordinates vary together, its edges can use different coordinates. Fixed-coordinate lines really are forbidden, but dense sets avoiding those exist (for example, omit the words with coordinate sum 0 mod $j$). The cyclic example gives an actual positive-density *colorable* set when $j=3$.

In fact a fixed exponential gap is the wrong target **for every fixed $j$**. Here is the polynomial-loss argument, following the [fixed-alphabet palette construction](https://fabianarevalo.com/chromatic-ramsey), with its needed gadget directly in [*Ten Advances*, multicolor Ramsey chapter, Lemma 2.2](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=236). For each fixed $h≥2$, the lemma supplies a constant $s$ and functions $f,g:[h]^s→[h]^s$ such that for each $x,y$ some $x_d=f(y)_d$ or some $y_d=g(x)_d$. Its primary antecedent is the [Alon–Ben-Eliezer–Shangguan–Tamo hat-guessing construction](https://arxiv.org/abs/1812.09752).

Induct from $h=2$, where the full binary cube works. Choose $t$ maximizing $\binom kt h^{k-t}$, so this term is at least $(h+1)^k/(k+1)$. The ratio of successive terms is $(k-t)/(h(t+1))$, so $k-t$ tends to infinity at this maximum. Greedily pack $t$-subsets of $[k]$ with both directed differences at least $s$ for distinct subsets. Each chosen set removes at most $\sum_{a=0}^{s-1}\binom ta\binom{k-t}a\le k^{O_h(1)}$ candidates (as a polynomial upper bound). A block with missing palette $P$ carries an $h$-label witness on the other $k-t$ colors. For blocks $P<Q$ in a fixed total order, fix $s$ colors from $Q\setminus P$ and $s$ from $P\setminus Q$, in paired order. The active internal labels of two vertices on the respective lists give $x,y$. Color their cross edge by a color on the first list with $x_d=f(y)_d$, or one on the second with $y_d=g(x)_d$.

For each color, cross edges join an active to a missing block, so a triangle on three distinct blocks is impossible. In a two-block triangle, the internal edge cannot be in a missing block; in an active block its two endpoints would get the same label prescribed by the opposite vertex and the fixed pair of blocks. That too is impossible. Each color is properly $(h+1)$-labelled by assigning its missing blocks the extra label. Thus the induction multiplies $F(h,k-t)$ by at least $\binom kt/k^{O_h(1)}$. Using the induction bound at $k-t$ and absorbing polynomial losses gives $F(j,k)≥j^k/k^{O_j(1)}$ for each fixed $j≥2$ and sufficiently large $k$. Together with injectivity, this proves $F(j,k)^{1/k}→j$. It does **not** give positive limiting density: a polynomial divisor can tend to infinity.

**Lower-bound route.** The cyclic construction removes the entire polynomial loss at $j=3$. Block products alone give only $F(j,k+l)≥F(j,k)F(j,l)$; iterating any fixed block of density strictly below 1 loses density exponentially. Neither this inequality nor a root limit of $j$ allows one to replace a vanishing density by a positive constant. Rank or slice-rank arguments giving a strict exponential base would contradict the palette bound; that observation does not rule out a subexponential saving.

For comparison, [Chung's multicolor triangle recurrence](https://doi.org/10.1016/0012-365X(73)90125-8) concerns unrestricted color graphs; it does not supply $j$ proper labels per class. [Gyárfás et al. on Gallai colorings](https://ftp.cs.wpi.edu/pub/techreports/pdf/08-11.pdf) require the absence of *rainbow* triangles, not assumed here. [Fox–Sudakov's dependent random choice](https://arxiv.org/abs/0909.3271) extracts large sets with common neighborhoods under density hypotheses, but there is no fixed positive density guaranteed for an individual color as $k$ grows. None of these implications by itself yields the required deficit.

**Precise remaining alternative.** Let $L_j=\inf_{k≥1}D_j(k)$, which equals the limit by the fiber bound. For $h≤j$, independently keep $h$ uniformly chosen labels in each coordinate of a $j$-witness. The expected number of surviving vertices is $(h/j)^kF(j,k)$; their restricted labels give an $h$-witness. Therefore $L_h≥L_j$. A proof of `main` must show **$L_j=0$ at one fixed $j≥4$**; a disproof must give **$L_j>0$ at unbounded $j$** (equivalently at every fixed $j$). Small constants that go to zero only as $j→∞$ do not prove the existential statement. No such proof or disproof is claimed here.

## Reproduction

From `mo-513849/`:

```sh
python3 -B experiments.py          # exact LPs, cyclic tests, circulant search, complete 3D census
python3 -B experiments.py --k42    # also the 37 unrestricted K42 cases; requires python-sat
```

Run without Python's `-O` flag (the verification uses assertions). The full run used Python 3.15.2, `python-sat==1.9.dev26` (CaDiCaL 1.9.5 backend), and `six==1.17.0` in a job-local import path. [run.txt](run.txt) is the complete stdout of that run. If the solver is not on the import path, install these two packages into a local directory and include it in `PYTHONPATH` for the second command. The default run needs only the standard library. No external graph data or previous SAT witnesses are required. The SHA-256 of the unmodified Lean statement is `561311b9438461d987bb67b5e45ec0611db27e675d647ec3f35bddf7f638445a`.

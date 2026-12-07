# Exact search for the arboreal-gas bunkbed inequality

**No counterexample was found. Every finite simple base graph on at most seven vertices satisfies Conjecture 1.7 for every positive fugacity.** The census proves the stronger finite statement that every coefficient of the unnormalized difference is nonnegative. The search also covers 236 targeted inputs through 14 vertices. For three small versions of the Hollom construction, the calculation rules out a reversal at the published witness pair even with arbitrary rung activities and uniform horizontal activity. On the ten-vertex version it also allows independently chosen spoke and rim activities.

The quantifiers used here are those in `statement.lean`. All horizontal copies and all rungs are available in the ordinary model, and isolated vertices count as singleton trees. Write $D=\sum_k c_k\lambda^k$. Each event weight has nonnegative coefficients by definition. Nonnegativity of their **difference** requires a proof or a computation. An isolated negative interior coefficient would require a further sign check at positive fugacity. The general conjecture remains open in the literature located for this report.

## What the literature establishes

- Ayyer, Linusson and Ravichandran's Theorem 1.6 gives random-cluster counterexamples for $0.56<q<1.43$. To recover a forest of activity $\lambda$, one instead takes $q\downarrow0$ with $p/(1-p)=\lambda q$. Factoring out $q^{|V(H)|}$ leaves an extra power of $q$ for each independent cycle. Theorems 4.1 and 4.2 cover complete and complete bipartite bases for random-cluster measures, hence also for the forest limit. Section 5 proves the outerplanar result with at most two posts under the post restriction. Theorem 6.1 already establishes the sufficiently-large-$\lambda$ forest inequality for each finite graph. Section 3 concerns $p\uparrow1$ at fixed $q$. [Paper and theorem statements](https://arxiv.org/html/2509.18788v1)
- Hollom's obstruction uses hyperedges. Gladkov, Pak and Zimin simulate a three-terminal law with fans under Bernoulli percolation. Their Theorem 1.2 uses 7,222 base vertices and three prescribed posts. Their Theorem 6.1 treats percolation on the full product. Both the acyclicity restriction and the new rungs introduced by subdivisions matter when testing these constructions in the arboreal gas. [Hollom, §5](https://arxiv.org/html/2406.01790v1#S5) · [Gladkov, Pak and Zimin, §§3–6](https://arxiv.org/html/2410.02545v1)
- Donderwinkel, Jorritsma and Perarnau study independent percolation on an acyclic **base**. Their path argument motivates the bridge calculation below. A later manuscript by Zhenhao Liu states a coefficientwise result for outerplanar bases with at most three forced posts, all other posts absent, and matched horizontal weights. Its cut-vertex argument in §2 uses the same layer symmetry as the factorization below. None of these restricted post statements settles the sum over all post sets for arbitrary outerplanar or series-parallel bases. [Percolation on forests](https://arxiv.org/html/2511.13589v1) · [Liu, Theorem 1 and §2](https://mathdb.com/pdf/2611.00200v1)

## The census

Layer exchange and undirected connectivity give $D_G(u,v)=D_G(v,u)$, so unordered pairs including $u=v$ cover the Lean quantifiers. Each nonzero census polynomial has **strictly positive coefficients at every degree from its first to its last nonzero term**. The zero polynomials are precisely the pairs in different base components.

| Base vertices | Isomorphism classes | Pair polynomials | Identically zero | Negative coefficients |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 0 |
| 2 | 2 | 6 | 1 | 0 |
| 3 | 4 | 24 | 5 | 0 |
| 4 | 11 | 110 | 21 | 0 |
| 5 | 34 | 510 | 77 | 0 |
| 6 | 156 | 3,276 | 334 | 0 |
| 7 | 1,044 | 29,232 | 1,656 | 0 |
| **Total** | **1,253** | **33,159** | **2,094** | **0** |

The C++ generator visits the orbits of labelled edge masks under adjacent vertex transpositions. Python independently computes a canonical form by permuting within sorted degree classes, checks that all representatives are distinct, and checks that the sum of $n!/|\operatorname{Aut}(G)|$ is $2^{\binom n2}$ at each order. The archive contains every graph and pair polynomial, including all 454,710 census coefficients.

## Where a reversal could occur

Let $n=|V(G)|$, $M=2|E(G)|+n$, and $d=d_G(u,v)<\infty$. Write $s_j$ for the number of simple base paths of length $j$ from $u$ to $v$, including the empty path for coincident terminals.

**The first two coefficients.** All coefficients below $d$ vanish, and

$$
 c_d=s_d,\qquad c_{d+1}=(M-2d-1)s_d+s_{d+1}.
$$

With $d$ edges, only a same-layer geodesic can contribute. With $d+1$ edges, a same-layer connection consists of a geodesic plus one of the $M-d$ remaining edges, or of a path of length $d+1$ by itself. Geodesics have no chords, and the unique path in a forest prevents double counting. A cross-layer connection at this degree inserts one rung at one of the $d+1$ vertices of a geodesic. Subtracting proves the formula. In particular $c_{d+1}\ge0$, since $M\ge3d+1$. For computation, walks of length $d$ or $d+1$ are automatically simple, since removing a repetition would save at least two steps.

**The last nonzero coefficient.** Suppose $G$ is connected. Write $H=G\square K_2$, $L=L_G$, and $\tau$ for spanning-tree count. Then

$$
 c_{2n-1}=0,\qquad
 c_{2n-2}=2\tau(H)(L+2I)^{-1}_{uv}
          =\tau(G)\operatorname{adj}(L+2I)_{uv}>0 .
$$

Every spanning tree contributes $1-1=0$. At degree $2n-2$, the gap is the count of two-tree forests separating $u_1,v_2$ minus those separating $u_1,v_1$. Kirchhoff's identity gives $\tau(H)$ times the corresponding difference of effective resistances. On equal and opposite layer vectors the lifted Laplacian acts by $L$ and $L+2I$ respectively. The diagonal terms of the resistance cancel by layer symmetry, leaving $2(L+2I)^{-1}_{uv}$. The same decomposition gives $\tau(H)=\tau(G)\det(L+2I)/2$ by the eigenvalue form of the matrix-tree theorem. For strict positivity, write $L+2I=S-A$ with $S_{ii}=\deg(i)+2$. Its inverse is $\sum_{j\ge0}(S^{-1}A)^j S^{-1}$. Row sums of $S^{-1}A$ are less than one, and some walk joins $u,v$. The normalized probability gap is therefore $2(L+2I)^{-1}_{uv}/\lambda+O(\lambda^{-2})$. [Effective-resistance argument in the source paper, §§2 and 6](https://arxiv.org/html/2509.18788v1#S6)

For $b$ base components, a pair in different components has $D=0$. For a pair in one component, multiply that component's gap by the ordinary forest partition functions of the other bunkbeds. The degree is $h=2n-b-1$, with leading coefficient multiplied by their spanning-tree counts. For any pair in the same component, $\sum_k |c_k|\le2^M$ because each forest contributes a sign of magnitude at most one. The two endpoint formulas thus give explicit, coarse strict intervals $0<\lambda<2^{-M/2}$ and $\lambda>2^M$. At small $\lambda$ the potentially adverse tail starts at $d+2$. At large $\lambda$ it has degree at most $h-1$.

## A factorization on bridges and trees

**Cut-vertex identity.** If $G=A\cup B$ with $V(A)\cap V(B)=\{w\}$, $u\in A$, $v\in B$, then

$$
 D_G(u,v)=D_A(u,w)\,D_B(w,v).
$$

Give the shared rung to $A$ when splitting a configuration. Two side forests glue to a forest exactly when at most one of them joins the two copies of $w$. Whenever one side joins the copies, exchange layers throughout $B$, including its incidences at $w$. This preserves acyclicity and weight. Both boundary vertices are accessible together from either side in the glued forest, so the exchange swaps the two target events. If $v=w$ these configurations already contribute zero.

When both sides separate the copies, $u_1$ can reach at most one boundary copy on its own side. Let $a_i$ be the weight reaching $w_i$ there, and $b_i$ the signed target weight starting from $w_i$ on the other side, restricted in each case to forests separating the copies. Every pair of such side forests is compatible, and the sum is $a_1b_1+a_2b_2=(a_1-a_2)b_1$ by layer symmetry. The first factor is $D_A(u,w)$ since joined copies cancel pointwise. The second is $D_B(w,v)$ since joined copies cancel in pairs under global reflection. This also explains why the shared rung may occur in the definition of both factors.

**Unique-path formula.** Suppose $G$ is connected and its unique simple $u,v$ path is $w_0,\ldots,w_d$. Delete the path edges and let $B_i$ be the component containing $w_i$. Define $A_i(\lambda)$ to count forests in $\widetilde B_i$ separating the two copies of $w_i$. Then

$$
 D_G(u,v)=[\lambda(1+\lambda)]^d\prod_{i=0}^d A_i(\lambda).
$$

Apply the cut-vertex identity successively to the $B_i$ and the path edges. A piece attached at its terminal contributes $D_{B_i}(w_i,w_i)=A_i$. The single-edge base contributes $\lambda+\lambda^2$, by direct enumeration of its four-cycle lift. Each $A_i$ has nonnegative coefficients and constant term one. This proves coefficientwise nonnegativity for **every pair on every base forest**, and for any unique-path pair even when arbitrary cyclic graphs hang off its path. In particular the end-to-end gap of a length-$d$ path is exactly $\lambda^d(1+\lambda)^d$. The census checks the factorization on 1,215 distinct-vertex pairs in connected graphs.

## Subdivisions, bundles and the Hollom witness

The 236 targeted input records contain 2,401 ordinary pair polynomials. All have nonnegative coefficients. The 48 inputs at order eight include dense graphs, complete bipartite graphs, complements, wheels with chords, the cube, the Wagner graph, bundled-edge variants and fixed-seed samples at five edge counts. The larger inputs include the Petersen graph, subdivided spokes and rims, opposite bundles on $K_4$, and a bundle of ten internally disjoint two-edge paths. The generator checks all pairs on the eight-vertex inputs and selected larger graphs. Other inputs specify their witness pair explicitly. Family variants can be isomorphic. Orders eight through fourteen are targeted samples.

For the Hollom construction we use GPZ's vertex numbering minus one. The witness is $(0,9)$, and the three original posts are $\{1,6,8\}$. Each of six triples is represented by two spokes from its designated post to the other vertices and a rim edge between them. A fan expansion subdivides the rim once and adds a spoke to its new midpoint. We tested all choices of one to four expanded fans, all 63 nonempty subsets of rim deletions, individual spoke and rim bundles, and pendant leaves at the post vertices. All new base vertices receive ordinary rungs in the unconditioned search. The ten-vertex six-triangle base has $D(1)=9{,}097{,}590{,}296$ at the published pair. [GPZ triple order and fan construction](https://arxiv.org/html/2410.02545v1#S3)

**Varying activities.** Force exactly the rungs at $T$, omit the others, and let $Q_T$ count the signed difference by horizontal degree, stripping the weight of forced rungs. A post at either witness gives zero, pointwise at the target and by layer exchange at the source. For rung activities $z_i$,

$$
 D(\lambda;\mathbf z)=\sum_T Q_T(\lambda)\prod_{i\in T}z_i.
$$

The table gives the exact scope at the original witness. The two-activity column uses $x$ for every horizontal spoke and $y$ for every horizontal rim edge. Both copies of a base edge have the same activity.

| Base construction | Vertices | Post sets checked with one horizontal activity | Post sets checked with two horizontal activities |
|---|---:|---:|---:|
| Six triangles | 10 | All 256 avoiding the witnesses | All 256 |
| Expand fan 0 | 11 | All 512 avoiding the witnesses | All 8 subsets of the original three posts |
| Expand fans 0, 1, 2, 3 | 14 | All 4,096 avoiding the witnesses | All 8 subsets of the original three posts |

All 4,864 one-activity polynomials are coefficientwise nonnegative. All 11,897 nonzero coefficients in the 272 two-activity polynomials are positive. In particular, on the six-triangle base **no choice of positive spoke activity, rim activity, or individual rung activities reverses the witness**. For the three original forced posts the six-triangle polynomial starts at degree six, with coefficient one, and $Q_T(1)=503{,}678$.

These rung checks also cover arbitrarily many pendant leaves at core vertices. In the lift, each leaf supplies a three-edge path in parallel with its parent's rung. The disconnected and connected forest weights of this path are $a=(1+\lambda)^3-\lambda^3$ and $b=\lambda^3$. Of $k$ such paths and the original rung, at most one may connect the terminals. Summing over the paths multiplies both event weights by $a^k$ and replaces the rung activity by $\lambda+kb/a$. Thus the arbitrary-rung result applies at the core witness for every $k$ at every vertex.

Horizontal replacement behaves differently. In isolation, $k$ two-edge paths in parallel have effective forest activity $k\lambda^2/(1+2\lambda)$. A subdivision made **before** taking the bunkbed introduces a midpoint rung. The gadget alone can then connect the two copies of one endpoint while isolating the other endpoint copies. Two horizontal edges of a scalar activity cannot realize that boundary partition. This is why the ordinary gadget runs use the actual lifted graph. The large GPZ fans and arbitrary independent activities on individual horizontal edges remain outside the search.

## Independent checks on the fixed-post polynomials

For connected $G$ and distinct witnesses outside $T$, put $U=V(G)\setminus T$. If $u,v$ lie in different components of $G[U]$, then $Q_T=0$. More generally, condition on the projection of the **occupied** horizontal edges onto the base. If its restriction to $U$ separates the witnesses, exchange layers on the projected component of $v$, including the incidences to posts. After contracting the forced rungs this exchanges target copies and preserves acyclicity and weight. Consequently the first nonzero coefficient, when there is one, occurs at $\delta=d_{G[U]}(u,v)$ and counts its geodesics. At that degree, a projection connecting the witnesses without posts must consist of exactly such a path, singly occupied on every edge. Only the all-source-layer choice contributes.

For $p=|T|>0$ with the witnesses joined in $G[U]$, the last nonzero horizontal coefficient is

$$
 [\lambda^{2n-p-2}]Q_T=2^p\tau(G)\operatorname{adj}(L[U,U])_{uv}.
$$

Indeed the graph $J$ after contracting the $p$ forced rungs is connected with $2n-p$ vertices. Parallel horizontal edges retain their multiplicity. The antisymmetric block of its Laplacian is the Dirichlet matrix $K=L[U,U]$. The symmetric block in an orthonormal layer basis is $SLS$, with $S_{ii}=\sqrt2$ on posts and $1$ elsewhere, as follows by summing the edge energies of the two layers. Delete one post vertex for a tree cofactor. The symmetric block then has determinant $2^{p-1}\tau(G)$, giving $\tau(J)=2^{p-1}\tau(G)\det K$. The resistance difference is $2(K^{-1})_{uv}$, as for the ordinary lift. Their product proves the formula. The inverse entry is positive within a component of $G[U]$, for instance by the killed-walk expansion for the walk stopped on $T$. When $T=\varnothing$ the two layers are disjoint and the top coefficient is $\tau(G)^2$ at degree $2n-2$. The verifier checks these formulas or the separating-set identity for all 4,864 rows.

## Algorithms and reproduction

The dense C++ solver computes the unrooted forest polynomial $P(S)$ and the spanning-tree count $t(S)$ on each induced vertex set of the lift. To count trees, remove a distinguished root $r$ and choose the branch $B$ containing the least remaining vertex. Its contribution is $t(B)t(S\setminus B)|N(r)\cap B|$. For $P(S)$, choose the vertex set $C$ of the root component and sum $t(C)\lambda^{|C|-1}P(S\setminus C)$, with $P(\varnothing)=1$. Marking one component in the full lift and summing over supersets of each terminal pair gives both event counts for all pairs at once. The dominating subset loops take $O(N3^N)$ arithmetic operations with $N=2n$. Storage is $O(N2^N)$. At $n\le8$, even intermediate marked counts at degree $k\le15$ are bounded by $16\binom{64}{15}<2^{63}$.

The sparse solver uses the identity $Z_{\rm sep}(a,b)=Z^F(H/(a=b))$ for distinct terminals. An edge set survives identification as a forest exactly when it was a forest separating them. It deletes loops, retains parallel edges, and computes $D=Z_{\rm sep}(u_1,v_2)-Z_{\rm sep}(u_1,v_1)$. A connectivity partition of the active boundary detects cycles. Subset DP chooses a base vertex order minimizing the largest base boundary. Counts use signed 64-bit integers through 62 lifted edges and 128-bit integers through 126, bounded by the number of edge subsets. All searches used full polynomial enumeration.

The Python verifier uses a direct include/delete edge enumerator and a separate frontier implementation that retains the three terminal copies and scores both events. It packs unsigned coefficients in an integer whose radix exceeds the number of possible edge subsets, extracting both event counts before subtraction. For the two-activity check the digit index is total horizontal degree plus $2n$ times rim degree. At zero spoke activity all 272 rows also agree with the path formula on the rim. The results reproduce the C++ fixed-post polynomials on setting $x=y$. All 35,560 ordinary rows pass the low- and high-coefficient checks. Independent full-polynomial checks include 205 via edge enumeration, 509 on census trees, and selected higher-order graphs. The `hunt` command also handles mixed signs by Sturm root counts and exact rational subdivision.

Use a C++17 compiler with `__int128` and Python 3.10 or later. The recorded runs used GCC 13.3 and Python 3.12. OpenMP parallelizes the census. From this directory run

```sh
g++ -O3 -std=c++17 -march=native -fopenmp bunkbed_search.cpp -o ./bunkbed_search
OMP_NUM_THREADS=6 ./bunkbed_search census > replay.txt
python3 verify_counterexample.py targets | ./bunkbed_search batch >> replay.txt
python3 verify_counterexample.py post-targets | ./bunkbed_search posts >> replay.txt
python3 verify_counterexample.py weights >> replay.txt
python3 verify_counterexample.py audit replay.txt
python3 verify_counterexample.py hunt replay.txt
python3 verify_counterexample.py verify 'IySgwcd?W' 0 9 --lambda 1/2
```

The final command returns $3{,}508{,}286{,}179/8{,}192$. The bundled `results.txt` accepts the same `audit` and `hunt` commands. Its `G` lines give a name and graph6 code. Each following `D u v` line lists $c_0,\ldots,c_{2n-1}$. An `H` header introduces fixed-post `P` lines with a zero-based vertex bitmask and horizontal coefficients. A `W` header adds the rim-subgraph graph6 code, and each `B` line gives a mask and nonzero triples (spoke degree, rim degree, coefficient). Omitted triples are zero.

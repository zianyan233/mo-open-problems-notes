# MO 242112: Do four cuts suffice for three agents?

**Result.** I found no proof or counterexample for arbitrary demands. The best universal bounds I could verify for three agents are **four necessary in some instances and five sufficient in all instances**. The exact checker found a division with at most four cuts in all **9,527** distinct rational instances. Every instance also satisfied the circle conjecture. Two explicit examples below rule out narrower moving-knife arguments, not either conjecture.

## Literature check (through December 7, 2026)

- [Segal-Halevi's MathOverflow question and follow-up](https://mathoverflow.net/questions/242112/how-many-cuts-are-required-for-a-weighted-proportional-cake-cutting) give the lower bound and discuss why some circle-peeling rules fail. [Segal-Halevi's 2019 paper](https://arxiv.org/pdf/1803.05470) gives the older general upper bound and, in Theorem 3, proves the four-cut bound for three agents when one entitlement is half or two rational entitlements coincide. It singles out `(1,2,4)/7` as an unresolved test case. In particular, `(1,1,9)/11` is a positive control, not an unresolved case.
- [Crew–Narayanan–Spirkl, *Disproportionate division*, Bull. LMS 52 (2020), 885–890](https://doi.org/10.1112/blms.12368), Theorem 1.1, proves the **3n−4** upper bound, i.e. five cuts for three agents. [Section 3 of the author copy](https://sites.math.rutgers.edu/~narayanan/pdf/disprop_div.pdf#page=6) explicitly leaves even the three-measure case of its stronger circle Conjecture 3.1 undecided. It also distinguishes the weaker version with inequalities.
- [McGinnis–Zerbib, *Using the KKM theorem* (2024), §5.2](https://arxiv.org/pdf/2408.03921#page=21) still records the same cut-bound gap and recasts the circle conjecture as Conjecture 5.9. The nearby Theorem 5.8 permits permuting the interval assignment; it is not a fixed-entitlement four-cut theorem. The section's prose uses exact shares for Problem 5.7; the target here is the at-least inequality in Lean and in Crew–Narayanan–Spirkl's theorem.
- [Kawase–Sanpui, *Exact Cut Complexity of Equal-Length Proportional Cake Cutting* (MFCS 2026)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.34) does prove a **2n−2** theorem, but for equal **1/n** entitlements with a physical equal-length constraint. It does not settle the unequal-entitlement problem.

I searched for `mo-242112`, `Crew Narayanan Spirkl disproportionate division`, `Segal-Halevi 2n-2 cuts`, the arXiv identifier, and follow-up combinations of the three-agent/four-cut and circular conjectures. No 2020–2026 source located gave a general three-agent resolution. That is a literature-search conclusion, not proof of absence.

## Exact interval and circle decisions

[search_n3.py](search_n3.py) accepts three rational mass rows and rational relative weights. Each atom is an equal-width interval with constant density; a row is normalized by its total. No measure has point masses. Internally, cut coordinates range from 0 to M; output coordinates are in unit-interval units.

**Interval.** A certificate consists of nondecreasing cuts and the owner of each successive interval. With four cuts there are 243 raw owner words, including padded and repeated labels. `--all-words` uses these raw words, discarding only words missing a positive-demand agent. The default exact route merges adjacent equal labels, then considers all 6, 18, and 42 reduced words with respectively 3, 4, and 5 pieces. This is exhaustive because repeated cuts can be deleted and merged pieces can be padded back with zero-length ones.

For each word, put the ordered cuts into all weakly increasing tuples of atom indices. On each cell the cumulative distribution functions are affine in the within-atom cut offsets. Offset bounds, the ordering of cuts sharing an atom, and the three demand inequalities form a rational linear feasibility problem. Cells are pruned only when an agent's upper bound on the entire offset box is already below demand. An exact phase-I simplex with Bland's rule decides surviving cells. It returns a rational allocation witness as soon as one succeeds. **NO** requires exhaustion, not a sampling or numerical tolerance. The optional greedy routine can certify only **YES**; both search runs disabled this shortcut for final interval decisions.

**Circle.** For an arc $X$ and a singleton agent $i$, set $a=\alpha_i$. Conjecture 3.1 says that for some $i,X$,
```text
μ_i(X) = a,     max_{j≠i} μ_j(X) = a.
```
The weak version replaces the second equality by ≤. For each singleton the script exactly minimizes $g_i(X)=\max_{j\ne i}(\mu_j(X)-a)$ subject to $\mu_i(X)=a$. It partitions lifted start/end coordinates by their atoms, including cells crossing the seam. Intersecting each cell with the mass-equality plane gives a segment or, in a flat case, a polygon. The maximum of the two deviations is affine on each side of their equality line. Its minimum is attained at a vertex of that subdivision, which is checked in rational arithmetic. The script separately finds witnesses with $g_i=0$, including crossings between a negative minimum and a nonnegative vertex. The zero is therefore checked directly, not inferred from a floating-point gap.

## Executed adversarial search

Each run used 32 proposals in each of 160 chains: four atom counts, eight weight triples, five starting families (dense, staggered spikes, sparse spikes, near-common densities, and periodic profiles). Weights were `(1,2,4)`, `(1,1,9)`, `(3,2,1)`, `(1,3,37)`, `(10,11,12)`, `(1,2,3)`, `(1,3,8)`, and `(2,3,7)`. Seeded mutations swap, perturb, replace, or transfer masses. The first simulated anneal maximized the least singleton gap, penalizing easy interval instances using greedy witnesses for inflated demands. The second maximized the middle singleton gap, trying to block at least two singleton choices. Deduplication and rejection of zero-total rows account for the difference between 10,240 proposals and the checked count. Annealing and padding only guide sampling; neither determines feasibility.

| M | Seed 242112 | Seed 242113 | Total |
|---:|---:|---:|---:|
| 6 | 1,174 | 1,197 | 2,371 |
| 8 | 1,202 | 1,184 | 2,386 |
| 10 | 1,182 | 1,206 | 2,388 |
| 12 | 1,193 | 1,189 | 2,382 |
| **Total** | **4,751** | **4,776** | **9,527** |

- **Interval:** 8,851 instances needed two cuts, 675 needed three, and one needed four. The exact search tried reduced words in increasing length, so these are minimum counts for the tested instances. There were 1,172 instances at `(1,2,4)/7` and 1,195 at `(1,1,9)/11`.
- **Circle:** Every sample had a strong witness. In 295 samples exactly one singleton choice was impossible even in the weak version; no sample blocked two choices. The largest observed least-singleton gap was `−415/838122` (seed 242113). The largest observed middle-singleton gap in that run was `−21/411722`. These exact negative values measure proximity to the search objective, not distance to a counterexample in the space of measures.
- [verify_results.py](verify_results.py) independently integrated the saved interval and arc certificates by atom overlaps and checked all shares exactly. This checks feasibility and attainment at reported arcs, not independently the minima of the gap or the impossibility of shorter divisions. The first corpus also replayed byte-for-byte with the delivered script. Full case records and counts are in [search_results.jsonl](search_results.jsonl), [second_results.jsonl](second_results.jsonl), and [verification_run.txt](verification_run.txt).

### Four cuts really are needed, even for distinct weights

The search found [a 12-atom example](distinct_lower_bound.json) with weights `(1,3,37)`. Number the agents and atoms from zero. Agent 0 must take some of atom 4: its total mass outside that atom is only `39/10039 < 1/41`. Agent 1 must take some of atom 10: its total mass elsewhere is `153/10155 < 3/41`. Agent 2 must take some of each of atoms 3, 5, and 11: omitting any leaves at most `62/82 < 37/41`. Thus in left-to-right order the owner must follow **2,0,2,1,2** at the five indicated atoms, forcing at least four changes. The checker found those owners with cuts `(1/3, 550013/1640000, 5746499/12300000, 343833/410000)` and exact shares `(1,3,37)/41`. [The raw-word controls](controls_run.txt) returned NO with three cuts and YES with four on both this instance and the known `(9,1,1)/11` lower-bound construction.

## Constructive and topological analysis

### Exact reduction and a successful half-demand argument

Fix $i$ and $a=\alpha_i\in(0,1)$. Let $L_i(a)$ be the set of lifted arcs, parametrized by start $s\in S^1$ and length $\ell\in[0,1]$, with $\mu_i(X)=a$. This set is compact and connected: the mass of an arc is continuous in its endpoints by non-atomicity, and for every start the lengths attaining $a$ form a nonempty closed interval. A separation of the compact set into two nonempty disjoint closed sets would project to two closed sets covering the circle. Connectedness of the fibers makes the projections disjoint, contradicting connectedness of the circle. This argument handles zero-density regions and singular non-atomic measures.

For $a=p/Q$, mark $Q$ consecutive arcs of equal $\mu_i$-mass. In the $Q$ cyclic windows of $p$ of these arcs, any other measure has average $a$, since each point off the boundaries is counted $p$ times. Thus for any fixed $j\ne i$, there are points of $L_i(a)$ where $\mu_j(X)-a$ is nonpositive and nonnegative. For real $a$, obtain the same signs by rational approximation and compactness. By connectedness, for two measures this proves the existence of one arc on which both have mass $a$.

For **three** measures, $g_i$ is continuous. The preceding averaging supplies a point with $g_i\ge0$. Thus if a weak witness exists for a given singleton ($g_i\le0$), a strong witness exists for that *same singleton* ($g_i=0$). Also, starting with $\mu_i(X)\ge a$ and $\mu_j(X)\le a$ for the others is enough: shorten the arc down to exact $\mu_i$-mass $a$. In the three-agent case, this is an exact equivalence between the weak and strong circle claims, not between the circle and interval problems.

If $a=1/2$, use the two-measure statement to find an arc of mass $1/2$ for $i$ and one opponent $j$. One of that arc and its complement is worth at most $1/2$ to the third agent. This proves Conjecture 3.1 in the half-demand case for three agents. For equal demands $a$ of two agents, use the equal-mass cyclic windows for one of those agents to find a window worth at most $a$ to the third. If the other equal-demand agent values it at most $a$, award it to the cutter; if they value it more, award it to them and trim as above. This gives a circle proof in the rational equal-pair case and extends to real equal-pair weights by compactness. The corresponding four-cut interval cases were already known from Segal-Halevi's Theorem 3.

Any weak singleton arc gives **at most four cuts** in the original interval. Cut out the arc on the circle using its two endpoints. On its complementary arc, normalize each remaining agent's measure by that agent's remaining mass. Their scaled demands $\alpha_j/(1-a)$ and $\alpha_k/(1-a)$ sum to one and suffice. Glue the residual arc's endpoints and apply the two-measure common-arc statement at the scaled ratio. Ungluing produces no new interior cut, so the cost is at most two further cuts. Opening the original circle at the existing 0/1 seam adds no interior cut either. Conversely, a four-cut interval allocation whose end owners differ can have five circular ownership boundaries, so one cannot rule out the interval conjecture simply by ruling out the circle reduction.

### Obstruction 1: averaging and a fixed singleton do not suffice

Take [six equal-width atoms](fixed_singleton.json), weights `(3,2,4)`, and mass rows
```text
0: 6 6 6 6 6 6
1: 7 7 6 5 5 6
2: 2 5 7 6 9 7
```
Every row sums to 36. Since agent 0 is uniform and demands $1/3$, their exact arc must have length two atoms. For starts $s=0,1,\ldots,5$ in atom coordinates, the two opponents' deviations from $1/3$, multiplied by 36, are
```text
       0   1   2   3   4   5
h₁:    2   1  −1  −2  −1   1
h₂:   −5   0   1   3   4  −3
```
They interpolate linearly and periodically. Where $h_1\le0$, namely $s\in[3/2,9/2]$, $h_2\ge1/2$. Hence a weak singleton arc for agent 0 is impossible even with a continuously moving knife; the exact minimum of the maximum is $1/324$ by checking vertices and intersections of the two deviations. Both deviations separately average to zero. The missing condition is a **common** nonpositive point, which does not follow from connectedness or separate zero averages. The complement map sends $L_i(a)$ to $L_i(1-a)$, so the half-demand sign reversal is not an antipodal symmetry of the same space at general $a$. The other two singleton choices in this instance do have exact witnesses. This is not a failure of Conjecture 3.1.

### Obstruction 2: one reference grid can miss all three choices at `(1,2,4)/7`

In [the seven-atom control](grid_trap.json), agent 2 (entitlement $4/7$) is uniform. In units of $1/7$, agents 0 and 1 have nonzero masses respectively `(4.8,2.2)` and `(1.05,5.95)` on just atoms 0 and 3. Restrict the two endpoints to the uniform agent's original grid and try all three singleton choices:

- A one-atom window with agent 0's required mass or more must include a spike. Agent 1 values either such atom at more than one unit. This rules out the grid window as a weak witness for agent 0.
- A two-atom window with agent 1's required mass or more must include atom 3. Agent 0 values that window at more than two units. This rules out the grid window for agent 1.
- For agent 2's four-atom window to work, its complementary three-atom window must have at least three units for each opponent. Such a grid window cannot contain both spikes, so it cannot meet both bounds.

The same instance **does** work off grid: the arc `[1/14,1/2]` takes half of each spike and has geometric length $3/7$. Give its complement to agent 2; both opponents value the removed part at exactly $1/2 < 4/7$. The experiment also found strong circle witnesses and an exact four-cut interval allocation.

### Remaining gap

What is missing for the circle argument is a theorem that at least one singleton has $\min_{X\in L_i(\alpha_i)}g_i(X)\le0$ for arbitrary distinct demands with none equal to $1/2$. Moving the grid cures the seven-atom example but does not fix the fixed-role obstruction. No antipodal or KKM cover satisfying the hypotheses and giving the required fixed labels was established. A weaker avenue would suffice for four cuts: for an arc worth its demand to agent $i$, find positive residual values $R_j,R_k$ with $\alpha_j/R_j+\alpha_k/R_k\le1$. This would allow the two remaining measures to divide the residual arc in two more cuts even when one individual $1-\alpha_i$ bound fails. After clearing the positive denominators this is a quadratic inequality on each endpoint cell of the finite-density model. Its universal feasibility is not shown here.

There is also a precise limitation to the numerical result. For any allocation with at most four cuts, changing each CDF uniformly by at most $\epsilon$ changes any owner's total by at most $4\epsilon$: sum the CDF differences at ownership changes, with the fixed endpoints canceling. The maximum over all owner words and ordered cuts of the minimum demand slack is therefore continuous in CDF sup norm. Non-atomic CDFs can be uniformly approximated by CDFs of rational piecewise-uniform measures on finer equal grids, by interpolation and small rational changes to the atom masses. A general counterexample has strictly negative optimal slack by compactness and would therefore persist in this rational model for sufficiently fine grids. This justifies exact finite-density search, but neither bounds the required grid fineness nor turns sampling into a proof.

## Reproduction

Run from the `mo-242112/` directory. Python 3.15.2 was used; only the standard library is required. Use new output paths because the script refuses to overwrite an existing corpus.

```sh
python3 -B search_n3.py --self-test
python3 -B search_n3.py --seed 242112 --steps 32 --force-lp --output new_a.jsonl
python3 -B search_n3.py --seed 242113 --steps 32 --force-lp --seek-two --output new_b.jsonl
python3 -B verify_results.py new_a.jsonl new_b.jsonl
python3 -B search_n3.py --instance distinct_lower_bound.json --cuts 3 --all-words
python3 -B search_n3.py --instance distinct_lower_bound.json --cuts 4 --all-words
python3 -B search_n3.py --instance fixed_singleton.json --all-words
python3 -B search_n3.py --instance grid_trap.json --all-words
```

`statement.lean` was read but not modified or claimed proved. Its before-and-after SHA-256 is `959ea806b9c72d82fa63f4562fbd9e6c0b121e3e502bfe88f68025512c21d1a5`.

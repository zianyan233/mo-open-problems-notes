# Three-colored tournaments, monochromatic reachability and rainbow directed triangles

**Result, 7 December 2026.** The exact search excluded every three-colored counterexample on at most **12 vertices**. The first order left unresolved by this search is **13**. The computational lower bound depends on the finite reductions and solvers described below. I found no published numerical cutoff for this precise three-color question and could not establish priority for the bound.

Across **31,094,840** scored states in the annealing and block-construction runs, **11,002,719** had zero rainbow directed triangles. Every one of those had a universal source. Among the **204,198** source-free states, every one had a rainbow directed triangle. The counts include repeat visits and rejected proposals. Neither a general proof nor a three-color counterexample emerged, so no Lean submission was created.

## Statement and literature

The supplied Lean theorem quantifies over a finite **nonempty** vertex set. A qualifying source is one vertex $v$ for which every other $w$ is reachable **from** $v$ along a path of one color, with the color chosen separately for each $w$. For distinct endpoints, a monochromatic walk contains a monochromatic simple path. The triangle must be a directed cycle. Values of the color function on nonarcs have no effect. Several papers use a sink; reversing every arc exchanges the two formulations and preserves rainbow directed triangles. [Open Problem Garden statement](https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles)

| Source | What it establishes |
|---|---|
| Sands, Sauer and Woodrow (1982) | Their two-color theorem gives a single monochromatic sink in a finite tournament. They pose the three-color question. [Original paper](https://doi.org/10.1016/0095-8956(82)90047-8) |
| Shen Minggang (1988) | For any number of colors, excluding rainbow triples of **both** tournament orientations suffices. The Lean theorem allows rainbow transitive triples. Shen also describes the Hamilton cycle of a minimal obstruction. [Paper](https://doi.org/10.1016/0095-8956(88)90059-7) |
| Galeana-Sánchez and Rojas-Monroy (2004, 2005) | Four colors permit a counterexample at every order at least six. Their positive three-color result assumes each vertex is incident with at most two colors. [Four-color construction](https://doi.org/10.1016/j.disc.2003.11.015) · [Local two-color theorem](https://doi.org/10.1007/s00373-005-0618-z) |
| Georgakopoulos and Sprüssel (2009) | Lemmas 2.1 and 2.5 give the Hamilton cycle and the interval property used below. Proposition 2.4 and Theorem 3.1 further constrain incident colors at each vertex of a minimal obstruction. [Paper](https://arxiv.org/pdf/0904.1967) |
| Aikin and Bland (2019) | They obtain a sink when every triangle has at most two color switches and every longer cycle has at most three. They also distinguish the open question from known counterexamples with additional colors. [Paper](https://ajc.maths.uq.edu.au/pdf/73/ajc_v73_p071.pdf) |
| Bousquet, Lochet and Thomassé (2017 preprint, 2019 publication) | Their Erdős–Sands–Sauer–Woodrow theorem bounds the size of a **set** of starting vertices as a function of the number of colors. The present question asks for a single vertex under a triangle hypothesis. [Paper](https://arxiv.org/abs/1703.08123) |

I found no complete proof of the unrestricted three-color statement. One 2025 text labels it Theorem 134 and tries induction by deleting a vertex. Its induction needs a deletion that still has no universal source. It supplies no argument for that step. In a smallest counterexample every proper nonempty induced subtournament would have a source, precisely the fact used in the exact search. [Claimed induction, §2.224](https://www.jstage.jst.go.jp/article/jsaisigtwo/2025/AGI-031/2025_01/_pdf/-char/en#page=56)

## Why the finite search covers all smaller counterexamples

Write $i\not\leadsto j$ when $i$ cannot reach $j$ in any single color. In a counterexample every vertex misses somebody. Following missed targets in a finite graph eventually gives a directed cycle of misses. Its vertices alone still form a counterexample: deleting other vertices cannot create a path or a rainbow triangle. Thus in a smallest counterexample the cycle spans all vertices. Label it so $i\not\leadsto i-1\pmod n$. The tournament arcs on the ring must be $i-1\to i$. A second missed target at a vertex would give a shorter cycle of misses by using the corresponding chord. Thus each vertex misses exactly its predecessor. A monochromatic ring would reach every predecessor, so two consecutive ring arcs differ. Rotate and rename colors to make the first two ring colors 0 and 1. [Georgakopoulos–Sprüssel, Lemma 2.1](https://arxiv.org/pdf/0904.1967)

Consider a proper forward interval $[i,j]$ of this ring. Its induced subtournament is rainbow-cycle-free, so minimality gives it a universal source. Every vertex in it except $i$ still misses its predecessor, which lies in the interval. Hence $i$ reaches $j$ in some color using only interval vertices. In particular, some arc of that color crosses each cut of the interval separating $i$ from $j$, directed from the side of $i$ to the side of $j$. [Georgakopoulos–Sprüssel, Lemma 2.5](https://arxiv.org/pdf/0904.1967)

**SAT encoding.** Each unordered pair has exactly one of its six directed colored arcs. For every oriented triangle, clauses forbid the six distinct-color permutations. For each color $k$, a Boolean relation $R_k$ contains its arcs and is closed under transitivity on distinct vertex triples. All three $R_k(i,i-1)$ are forbidden. Every actual simple monochromatic path forces its endpoint pair into the corresponding relation. Conversely the true monochromatic reachability relations satisfy these constraints.

For each proper interval a separate choice of color requires its endpoint reachability and a possible first and last arc inside the interval. The split runs also require every separating cut to be crossed for forward distances at most six. These are necessary constraints on a minimal counterexample. The solver may overestimate positive reachability, but it cannot hide an actual path to a forbidden predecessor. A satisfying arc assignment would therefore be a genuine counterexample, independently checkable by BFS. An UNSAT result at a given order excludes a **smallest** counterexample of that order. Consecutive exclusions starting at order one give the stated unrestricted lower bound.

| Orders | Completed coverage |
|---|---|
| 1–2 | Immediate from nonemptiness and the single arc at order two. Also checked by enumeration. |
| 1–5 | C++ labeled census, allowing six choices per unordered pair and pruning already-rainbow branches. Of the 60,466,176 labeled assignments at order five, 34,294,176 were rainbow-cycle-free, including 24,163,200 with exactly one source. Python independently enumerated every labeled graph through order four. |
| 3–8 | A second exact C++ backtracker used only the forced ring, its initial color switch, forbidden predecessor paths and rainbow pruning. At order eight it visited 22,134,510 partial assignments. |
| 3–9 | CaDiCaL 1.9.5 and Glucose 4.2 both returned UNSAT on each unsplit formula. |
| 10 | Both solvers returned UNSAT for all 1,001 ring-color words. |
| 11 | All 2,684 words returned UNSAT. In the first pass two reached their conflict budgets. Both returned UNSAT on explicit retry, and a second full pass also completed. |
| 12 | All 7,433 words returned UNSAT with 7,124,213 total conflicts across five workers. |
| 13–22 | Each unsplit formula reached the 4,000-conflict budget. The additional order-13 split is described below. |

The unstrengthened split enumerates all tails following the initial 0,1. Among rotations that start at a color change it keeps the lexicographically first word after renaming colors in order of first occurrence. Each nonmonochromatic ring has such a representative. Fixing the ring colors leaves all chord directions and colors free. The C++ backtracker branches on the unassigned pair with the fewest legal choices. Adding $x\to y$ in color $k$ adds exactly the pairs from the old predecessors of $x$ to the old successors of $y$ in that color, including the endpoints themselves. Both pruning conditions persist under extensions.

**Order 13 frontier.** A stronger pass also identified a cycle word with its reversal and required every vertex to meet all three colors and to have at least two colors in each of its incoming and outgoing sets. Reversal is valid for a minimal obstruction. Every vertex lies on the cycle of misses, so the reverse tournament also has no source. In a proper induced subtournament, remove universal sources successively. Every removed vertex can reach the last one, giving a source of the reversed subtournament. Thus the reverse is again minimal. Of the 10,584 resulting word classes, 4,072 were excluded and 6,512 reached the budget of 1,400 conflicts per word. The first pass lists all 6,512 budget-limited words in `results.txt`. The order-12 bound uses neither the reversal reduction nor the incident-color conditions. [Georgakopoulos–Sprüssel, Lemma 2.3, Proposition 2.4 and Theorem 3.1](https://arxiv.org/pdf/0904.1967)

A second search fixed six specified ring-color words at each order 13–22 and allowed arbitrary chords. It ruled out **29 of 60** order/word pairs. At each order it excluded a ring with a single exceptional arc color and the word obtained by truncating 010101… to that length. At order 13 it settled two classes that the main split had left unresolved, represented in canonical form by `0111112222000` and `0102010201022`. Combined order-13 coverage is **4,074 of 10,584** classes, leaving **6,510**. The exact words, solver budgets and outcomes are in the `PATTERN` rows.

The reported exclusions are reproducible finite computations. The Python BFS independently checks concrete graphs. The SAT runs record verdicts and conflict counts. The archive contains no solver proof traces.

## Heuristic and structured coverage

For each color the C++ checker computes a separate bitset Warshall closure, then unions the three rows for each source. It updates the rainbow count on a single arc edit by intersecting the two other colors' out-neighbor and in-neighbor masks. Every proposed graph is scored, even if the annealer subsequently rejects it. The general runs vary orientation and color. The predecessor and critical runs fix the **direction** of the Hamilton ring and can recolor its arcs. The predecessor objective rewards missed predecessors. The critical objective also penalizes misses off the ring to favor the unique-miss pattern of a smallest obstruction.

| Family | Orders | Scored | Zero rainbows | Zero sources |
|---|---|---:|---:|---:|
| General, free orientations | 7–22 | 8,192,512 | 3,591,606 | 23,695 |
| General, fixed ring | 7–22 | 8,192,512 | 2,534,510 | 96,474 |
| General, minimal-obstruction objective | 7–22 | 10,240,512 | 2,791,100 | 58,371 |
| Circulant orientations, free arc colors | Every odd order 7–35 | 480,120 | 104,720 | 1,843 |
| Paley orientations, free arc colors | 3, 7, 11, 19, 23, 27, 31 | 224,056 | 65,113 | 11,549 |
| Cyclic 3-part template | Every order 7–35 | 928,232 | 374,597 | 2,089 |
| Cyclic 5-part template | Every order 7–35 | 928,232 | 299,420 | 2,842 |
| Cyclic 7-part template | Every order 7–35 | 928,232 | 270,174 | 3,026 |
| Transitive blocks and transitive quotient | Every order 7–35 | 928,232 | 928,232 | 0 |
| Recursive lexicographic blow-ups of directed triangles | Every order 7–35 | 52,200 | 43,247 | 4,309 |

Each of the first two rows used 32 restarts × 16,000 moves at each order. The third used 32 × 20,000. The structured annealers used 8 × 4,000. Each restart contributes one additional initial graph. For the cyclic templates, nearly equal transitive blocks sit on the odd cyclic quotient with forward differences 1 through $(b-1)/2$. Cross-arc colors can vary edge by edge. For Paley order 27 the field model is $\mathbb F_3[t]/(t^3-t-1)$. The recursive blow-ups use 1,800 constructions per order, with a uniform direction and color between each pair of children. These are sampled families. The corresponding records in `results.txt` give the per-order counts and encodings.

**Exact circulant subfamily.** If both directions and colors are translation-invariant on $\mathbb Z/n$, the step between consecutive residues is uniformly either +1 or −1 and has a fixed color. Its arcs form a monochromatic Hamilton cycle. **Every vertex is a source**, at every admissible odd order, including 35. As a separate enumeration, C++ tested all $6^{(n-1)/2}$ signed, colored step words at each odd order 3–17. Of 2,015,538 words, 799,998 were rainbow-cycle-free. A rainbow exists exactly when three steps of different colors sum to zero modulo $n$. Independent Python expanded every word into a graph at orders 3, 5, 7 and 9, agreeing on the zero-rainbow counts 6, 36, 204 and 1,080.

**Exact blow-up subfamily.** In a substitution with uniform direction and color per block pair, a source of the quotient can reach each other block along a monochromatic quotient path. Such a path lifts from any vertex in its start block to any vertex in its end block. Choose an internal source of the start block to reach targets within that block as well. In a rainbow-free blow-up the quotient and every block are themselves rainbow-free. This proves the assertion for arbitrary recursive substitutions with transitive leaves and quotients covered by the exact bound, including all the uniform 3-, 5- and 7-part versions at any total order. The sampled edge-by-edge cross-colorings in the table allow many more assignments.

## Nearest misses and independent checks

* At every order 7–22, the free-orientation annealer found both a rainbow-free tournament with exactly **one universal source** and a tournament with **zero sources and exactly one rainbow directed triangle**. The latter satisfies the first disjunct of the statement.
* A stronger proximity test compares all ordered misses with the predecessor cycle. At orders 7, 8 and 9 the critical search found a rainbow-free graph whose miss relation differs from the cycle in **one ordered pair**. The nine-vertex code is `111111130555444054455045050544045050`. Its missed-target lists, in vertex order, are `[8], [], [1], [2], [3], [4], [5], [6], [7]`. Vertex 1 reaches all eight targets. Every other vertex misses exactly one.
* The fixed-ring search found clean one-source graphs missing $n-1$ prescribed predecessors at **every order 7–14**. Additional misses away from the ring are possible in this statistic. The transitive control always had exactly one source, so the source count alone does not measure closeness to a minimal counterexample.
* A four-color positive control produced the six-vertex code `031461317235021`. BFS found zero rainbow triangles and missed-target lists `[5], [0], [1], [2], [3], [4]`. Merging each of the six possible color pairs kept the triangle count zero and restored 1–5 universal sources. Merging colors 0 and 2 produced just one, vertex 2. This tests both the forbidden-triangle check and the quantification over all possible path colors.
* The independent standard-library verifier reconstructs every arc, tries both cycle directions on each unordered triple, and runs a separate outgoing queue BFS from each vertex in each color. All **355** saved C++ witness records agreed on the rainbow count, source count, total ordered misses, and number of missed predecessors. This audits the retained witnesses. The search counters count the full C++ runs.

A code lists the digits for pairs $(0,1),(0,2),\ldots,(n-2,n-1)$ in lexicographic order. For $q$ colors, $0,\ldots,q-1$ give an arc from the smaller endpoint to the larger, and $q,\ldots,2q-1$ give the reverse arc in color $d-q$.

## Reproduction

Run the following in the research directory. These commands use GCC 13.3.0, Python 3.12.3, and the recorded seeds. The final annealing build disables floating-point contraction for consistent Metropolis decisions. All three seeded runs reproduced byte-for-byte on this build. The verifier and C++ search have no SAT dependency. PySAT is needed only for the `sat` and `split` commands.

```bash
mkdir -p .run
g++ -std=c++17 -O3 -ffp-contract=off -march=native -fopenmp ssw_search.cpp -o .run/ssw
.run/ssw census
.run/ssw branch 8
.run/ssw invariant
OMP_NUM_THREADS=3 .run/ssw general 32 16000 1982
OMP_NUM_THREADS=3 .run/ssw critical 32 20000 2009
OMP_NUM_THREADS=2 .run/ssw structured 8 4000 1988
python3 verify_ssw.py small
python3 verify_ssw.py invariants
python3 verify_ssw.py audit results.txt
python3 verify_ssw.py merge-control
python3 verify_ssw.py one 6 031461317235021 --colors 4

python3 -m pip install --target .run/pylibs 'python-sat==1.9.dev26'
export PYTHONPATH="$PWD/.run/pylibs"
python3 verify_ssw.py sat {3..11} --conflicts 300000
python3 verify_ssw.py sat {12..22} --conflicts 4000
python3 verify_ssw.py sat {3..6} --colors 4
python3 verify_ssw.py split 10 --workers 2 --conflicts 10000
python3 verify_ssw.py split 11 --workers 2 --conflicts 20000
python3 verify_ssw.py split 12 --workers 5 --conflicts 30000
python3 verify_ssw.py split 13 --strengthen --workers 5 --conflicts 1400
python3 verify_ssw.py patterns {13..22} --workers 4 --conflicts 12000
python3 verify_ssw.py sat {3..9} --solver glucose42
python3 verify_ssw.py split 10 --workers 2 --solver glucose42 --conflicts 0
```

# MO-423115: what can be computed without solving the open case?

**Verdict.** I did not find a uniform polynomial-time algorithm or a hardness reduction for the game in `statement.lean`. I can prove an exact reduction: keep only the union of the top **$2k$ items for A and $2k$ items for B**, ranked by their respective *own* values. The minimax value is unchanged. This gives a fixed-parameter algorithm in the number of rounds, including linear input scanning for $k=2$. It does **not** prove `OMA.S_mo_423115.main`. A plausible stronger algorithm, using only the heads of a few sorted lists, gave the wrong answer even with **one** unpicked item.

## What the published results cover

The [original MathOverflow question](https://mathoverflow.net/questions/423115/two-player-item-picking-game) mentions the full-draft rule and asks about the shorter horizon. The retrieved page shows no posted answer. The [Left to Solve entry](https://lefttosolve.com/p/mo-423115) and local Lean file use the owner-valued, zero-sum interpretation. The following are the closest results I found, not evidence that the general problem is hard.

| Source | Relevant result or distinction |
|---|---|
| [Kohler & Chandrasekaran, *A Class of Sequential Games* (1971)](https://doi.org/10.1287/opre.19.2.270); [Kalinowski et al., *Strategic Behavior when Allocating Indivisible Goods Sequentially* (2013)](https://cgi.cse.unsw.edu.au/~twalsh/knwxaaai13.pdf) | The latter paper explicitly distinguishes the relative-payoff game from own-bundle utility and discusses the maximum-sum rule for the full allocation. Its two-agent allocation result and its PSPACE-hardness construction with additional strategic agents are not results about this truncated game. |
| [Levine & Stange, *How to make the most of a shared meal*](https://arxiv.org/abs/1104.0961); [Levine, Sheffield & Stange, *A duality principle for selection games*](https://arxiv.org/abs/1110.2712) | Ethiopian Dinner's crossout equilibrium uses preferences over what a guest eats; the related duality result has specific preference assumptions. Leaving a pile for a fictitious final guest does not turn our two players' score differences into own-bundle preferences. |
| [Bouveret & Lang, *A General Elicitation-Free Protocol for Allocating Indivisible Goods*](https://ijcai.org/proceedings/2011/24); [Aziz, Bouveret, Lang & Mackenzie, *Complexity of Manipulating Sequential Allocation*](https://cgi.cse.unsw.edu.au/~haziz/seqbr.pdf) | Expected allocations or optimal reports against nonmanipulating agents differ from adversarial play at every node. In particular the latter paper's NP-completeness result uses several nonmanipulating agents. |
| [Brams, Kilgour & Klamler on the Brams–Taylor procedure](https://mpra.ub.uni-muenchen.de/47400/); [Gourvès, Monnot & Tlilane on worst-case allocation](https://ijcai.org/Abstract/13/030) | A contested pile in an envy-free allocation procedure is not the remainder of a minimax draft. Maximizing the least happy agent's utility in a constrained allocation is also a different objective. |
| [*The Subset Sum game*](https://pmc.ncbi.nlm.nih.gov/articles/PMC4375680/) | A weight-dependent remaining capacity can make a future move infeasible. Here removing an item never makes any *other* remaining item illegal. |

I found no source establishing P, NP-hardness or PSPACE-hardness for **two strategic players, owner-valued score difference, common pool, strict alternation, exogenous stopping time** together. That is a search result, not a proof of novelty or of the absence of a theorem.

## What optimal play looks like

Write $s_i=a_i+b_i$. For one round the exact answer is
$$\max_x\left(a_x-\max_{y\ne x} b_y\right).$$
Once A chooses, B can do no better than taking the largest remaining $b$. Keep the top two $b$'s **by item**, including equal values if tied, then scan A's choices. This takes $O(n)$ comparisons and arithmetic operations.

Consider $X=(10,0),Y=(3,12),Z=(0,z)$:

| $z$ | Open X | Open Y | Open Z | Unique optimal opening |
|---:|---:|---:|---:|:---|
| 4 | −2 | −1 | −12 | Y |
| 6 | −2 | −3 | −12 | X |

The entries are against an *optimal reply*. Both instances have the same strict orders by $a$, by $b$, **and by $s$**. Changing only the fallback available to B reverses A's preference between X and Y. In the second case, both playing sum-greedy yields **3**; committing A alone to sum-greedy yields **−3**; the value is **−2**. Distinguish those three quantities. Even an oracle guessing a pair and then running a full draft on it cannot reproduce −2: the full-draft values on XY, XZ, YZ are 3, 4, −3.

This is also an obstruction to a fixed subgame-perfect priority list *within one instance*. Put X, Y, both versions of Z, and a fifth item in a two-round game. Legal first-round histories can remove the fifth item and either version of Z. A then needs opposite strict priorities for X and Y. This does not exclude a list that happens to give the correct **root** value.

**Two rounds, five items.** Index the pairs $(14,6),(1,14),(15,1),(12,9),(4,13)$ from 0. Forcing A's first move to be 0, 1, 2, 3, 4 gives respectively **2, −6, 2, 0, −4**. Item 3 has the largest sum; it can be left on the table under optimal play. One optimal line is A0, B1, A2, B4, scoring $14+15-14-13=2$. After A0, B1 and B4 are tied optimal replies. After A0, B1, A2, B chooses which of 3 and 4 is left, by taking 4. Earlier moves determine what choices B has; neither player is given an independent decision over the entire leftover set.

## Exact rank reduction (arbitrary signed rational inputs)

**Theorem.** Let $H=2k>0$, and let $U$ be the union of any top $H$ indices by $a$ and any top $H$ indices by $b$, breaking ties arbitrarily. Playing $H$ turns on $U$ has the same value as playing them on all $n$ items. In particular $H\le |U|\le \min(n,2H)$. For $H=0$ return zero.

**Proof.** Let $\alpha,\beta$ be the respective $H$-th largest coordinates. Subtract $\alpha$ from every A value and $\beta$ from every B value. On a compulsory-pick play this changes the payoff by the same $-k\alpha+k\beta$ on either board. On each board each player now has at least $H$ items of nonnegative own value. Every item outside $U$ has both shifted values nonpositive.

1. Temporarily allow either player to **pass** for zero own reward, consuming one turn. In this game, if the mover has an available item $i$ of nonnegative own value, taking it is at least as good for the mover as passing. To see this, follow a shadow strategy that starts with a pass, but take $i$ now in real play. Copy the opponent's subsequent actions into the shadow game: every real item available to the opponent is also there in the shadow game. Copy the shadow mover's later actions into real play, except that if it ever calls for $i$, pass instead. The boards then synchronize. On each resulting history the opponent has the same rewards; the mover has either the same rewards with $i$ merely taken earlier, or the additional nonnegative reward from $i$. Applying this to an optimal strategy after a pass proves the comparison for either mover.
2. Before any turn fewer than $H$ items have been removed. Thus a nonnegative own item always exists on either board, even following earlier passes. By step 1, some non-pass move attains the optimum at every nonterminal node. Backward induction therefore identifies the optional-pass and compulsory-pick values at the root on each board.
3. In the optional-pass game, adjoining one item $x$ nonpositive for **both** players changes no value. Induct on turns remaining, simultaneously for all other available sets. Passing or taking an old item has the same continuation value with or without $x$, by induction. The extra move of taking $x$ has the same continuation as a pass on the smaller board, plus a nonpositive reward for its mover. Hence it cannot improve the mover's optimum. The zero-turn base is immediate.
4. Delete all items outside $U$ by step 3, remove optional passes by step 2, and undo the translation. This proves the claim. In particular we did **not** assume an item of negative own value is never worth taking to deny it to the opponent. The deletion argument uses nonpositivity on both sides. ∎

Compute the two lists by bounded heaps, then run subset minimax on $m=|U|$ items. This uses $O(n\log(k+1)+m2^m)$ comparisons/arithmetic operations for $k\ge 1$, with $O(2^m)$ DP entries. Thus for $k=2$ at most **eight** items enter the DP, irrespective of $n$. For variable $k$ this is an FPT bound, not a uniform polynomial. These are operation counts; rational bit costs are addressed below.

## Which moves can be pruned?

**Exchange lemma.** For A, $x$ weakly dominates opening $y$ whenever $a_x\ge a_y$ and $s_x\ge s_y$. For B replace $a$ by $b$. Compare the two child trees by interchanging labels $x,y$ on every later move. The table gives A’s terminal payoff after opening $x$ minus the corresponding payoff after opening $y$:

| Fate of $x$ after the original opening $y$ | Payoff change |
|---|---:|
| A later takes $x$ | 0 |
| B later takes $x$ | $s_x-s_y$ |
| $x$ is never picked | $a_x-a_y$ |

The tree isomorphism preserves who moves at each node. Pointwise weak improvement at leaves survives all maxima and minima, proving the claim. The same argument in B's payoff proves the B version. With no leftovers the last row cannot occur: a maximum-sum move dominates **every** alternative regardless of own value, proving the full-draft rule by induction.

For the truncated game, sort by descending sum, breaking sum ties by descending own value. Only strict record highs in own value along the remaining list need be considered (keep the first duplicate). This is the pruning implemented by the exact candidate. One tractable unbounded-horizon subcase: if the items form $d$ chains each nonincreasing in both $a,b$, both players may restrict to chain heads. A tuple of $d$ consumed-prefix lengths is sufficient, giving at most $(n+1)^d$ states for a supplied chain cover. In particular grouping by equal $b$ and ordering by decreasing $a$ supplies such a cover without any search.

**Why this DP still takes exponential time in general.** Set $n=4k$, and for $0\le i<4k$ use $a_i=i, b_i=8k-2i$. The top lists retain the whole board. With $s_i=8k-i$, all remaining items are records for A; B takes the smallest remaining index. If the first $k-1$ A moves are chosen from the last $2k$ indices, B removes exactly the first $k-1$ indices. The implemented, memoized record-search reaches at least $\binom{2k}{k-1}$ different masks at that depth. This is a lower bound for **this algorithm**, not the problem.

**A tempting polynomial DP that is false.** Try offering each mover only the maximum-own and maximum-sum items. Only heads of fixed lists are removed, so the remaining set can be represented by a constant number of prefix lengths. On the following $n=7,k=3$ instance it returns **6** instead of **5**:

$$ (6,6),(2,3),(5,1),(4,0),(0,4),(4,0),(2,3). $$

A's unique best opening is 0. Against it, the six B replies have continuation payoffs to A of **−1, 0, 2, 0, 2, −1**, excluding A's already earned 6. Items 2 and 4 are respectively the unique sum and B-own maxima; neither is optimal. B must choose an item worth $(2,3)$. Thus tie-breaking cannot repair the restriction. A sequence-form LP for the explicit game tree would retain exponentially many histories; an LP argument needs a compact formulation that preserves these contingent replies.

## Experiments and reproduction

From the task directory run `python3 -Bu test_game.py` (no dependencies). [Literal run output](test_results.txt); [source](test_game.py). Seed **423115**, Python 3.15.2, exit status 0. The unpruned oracle exactly implements the Lean max/min recurrence with a remaining-item mask; accumulated payoff is an additive constant and the mask fixes the number of remaining turns. The candidate uses the rank reduction, record pruning and a mover-perspective negamax recurrence. The common test harness scales rationals to exact integers before calling either solver; there is no floating-point tolerance. A separate move-list alpha-beta search uses native fractions, cumulative scores and no shared DP table. The unpruned DP visits at most $2^n$ masks and tries at most $n$ moves per mask; it has exponential worst-case time and storage.

| Randomized suite | Trials | Result against unpruned oracle |
|---|---:|---|
| Strict truncation, $5\le n\le 12, 2\le k\le 5$ | 20,000 | Exact reduced DP: **0** discrepancies; **11,233** boards strictly reduced in size |
| Same instances, both players follow sum-greedy | same 20,000 | **13,284** value discrepancies |
| Same instances, minimax restricted to two heads | same 20,000 | **9** value discrepancies |
| One round, $2\le n\le 12$ | 20,000 | Top-two formula and reduced DP: **0** discrepancies each |
| Full draft, even $2\le n\le 10$ | 20,000 | Sum-greedy and reduced DP: **0** discrepancies each |

The generator cycles through independent signed rationals, tie-heavy values, nearly opposite values and positively related values. The strict-truncation suite used random horizons from 2 up to the largest strictly truncated horizon for each size; the log records the actual size and horizon histograms. The native-fraction alpha-beta check matched on 193 sampled partial cases. Additional boundary boards of sizes 0, 1, 13, 14 passed at **every valid $k$**. These are tests of values, not counts of strategy failures: suboptimal policies can coincide in value on an instance.

## Complexity and Lean feasibility

Let $L$ be the encoded input length. The product $D$ of the coordinate denominators has only $O(L)$ bits; the LCM is no larger. Scale by $D$. Every minimax value is attained at a leaf because play is finite and each extremum selects a child. Each resulting scaled payoff has magnitude at most $M=n\max_i(|D a_i|,|D b_i|)$ (take $M=0$ on the empty board); its bit length is $O(L+\log(n+1))$. Integer arithmetic, rational reduction and the fixed number of nested delimiters cost polynomial time per operation in this encoding. This justifies fixed-parameter **bit** time and rules out output length as an obstruction.

* **Unconditional upper bound.** The rational-threshold decision problem is in PSPACE: traverse legal moves depth-first without the exponential memo table, storing a mask, iterator and best-so-far payoff per stack frame for at most $n$ frames. Compare at the root. Detect invalid horizons with a binary comparison before recursing. Conversely, a polynomial decision algorithm would give an exact value algorithm by binary search on the integer interval $[-M,M]$ using thresholds $j/D$, followed by fraction reduction. Only polynomially many queries and bits are needed.
* **A failed reduction, not a hardness claim.** Encoding a PARTITION weight as $(w_i,C-w_i)$ makes all $s_i=C$. By the exchange lemma A can always take the largest remaining $w_i$, B the smallest: after sorting, even the partial game is solved. Using $(w_i,w_i)$ likewise gives a common priority order. Accumulated score never changes future legal moves and only translates the subgame value. A reduction that relies on testing remaining capacity or equality to a running target needs an actual strategic gadget, not just these weights. I have no such gadget for PARTITION, SAT or QBF.
* **Exact formal target.** The local `main` requires one `solve : Instance → ℚ` and one [`TM2ComputableInPolyTime` witness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/Computable.html) for the supplied binary encodings, not one machine or polynomial per fixed $k$. On $2k>n$ the solver can return zero; it still needs a polynomial time bound. The exchange and pass arguments are candidates for Lean lemmas about `value`; neither their informal proofs nor executable tests construct the required general machine. No Lean proof was produced or claimed.
* **What a hardness proof would buy.** A polynomial many-one reduction from an NP-complete (respectively PSPACE-complete) language to valid threshold instances would give `main ⇒ P = NP` (respectively `main ⇒ P = PSPACE`) by evaluating and comparing the encoded rational output. Contraposition using the corresponding separation would then be a **conditional** negative theorem, not an unconditional `OMA.disproof`. In fact, the space bound and value recovery above show that $P=PSPACE$ would suffice for an ordinary deterministic polynomial-time value algorithm. Failing to find an algorithm, or refuting one class of sorted policies, does not establish either separation.

**Disposition:** retain the oracle, restricted-case proofs and counterexamples. There is no basis here to submit either a proof or a disproof of the unrestricted statement.

# Directed Detour4: exact continuation states in layered path banks

**Partial result.** Let $D$ be the shortest $s$-to-$t$ distance in an explicitly given, unweighted directed graph. Detour4 asks for a simple original $s$-to-$t$ path of length at least $D+4$. This note gives two exact continuation reductions for certified portions of such inputs, and a lower bound on one proposed state representation. It does not settle unrestricted Detour4.

## The certified local problem

We use the actual layered product DAG of two ordered, nonmeeting routes in a bank. Each product move carries its original pair of physical cells. The bank certificate supplies literal helper routes and disjoint sets of bottleneck cells, called groups. A group $g$ has initial supply $d_g$ and one fixed helper compatibility signature $s(g)$: a set of eligible entry classes and a set of eligible exit types. Every allowed pairing within a signature has a literal route. The certificate must establish that the two tracked routes use up one slot in $g$ if they ever touch one of its designated bottleneck cells, and that no other occupancy is omitted from the capacity model. These are hypotheses of the local reduction, not assumptions about arbitrary directed graphs.

Write $E$ for the groups already touched by the pair, $H(W)$ for the groups touched on a complete continuation $W$, and $h$ for the number of remaining helpers. With fixed entry/exit demands, the capacity delivered by signature $j$ is

$
c_j(E,W)=\min\left(h,\sum_{s(g)=j}\left(d_g-\mathbf{1}_{g\in E\cup H(W)}\right)\right).
$

The resulting helper check is an integral flow from entry classes, through signature capacities, to exit types. Reconstruct by retaining a predecessor for the tracked routes, recomputing their occupancy, distributing each signature's flow to actual groups, and choosing distinct physical labels. Mixing independently successful legs or forgetting the input labels is not a valid reconstruction.

## Two exact reductions

1. **Individual future hit languages.** For each group $g$, delete the transitions that touch it and scan the surviving DAG backward. Record, at each actual product vertex, which other groups can be touched on any surviving complete suffix. This tests whether one group can be touched without another, in either direction. Groups with the same signature and the same future hit language can share a count of their past hits rather than a list of identities. If the next real move touches only some members of such a class, all its untouched members are forced later on that move's successor. No ambiguous count must be split. The language test needs only the explicit DAG, not a list of its paths.
2. **Clipped capacity languages.** Two prefixes at the same product vertex can be merged if the full vector $c_j(E,W)$ agrees for every *same* continuation $W$. This is preserved after any common move. For each signature, fold forced hits into the initial supplies and ignore future-never groups. Retain first-hit bits only for groups that can recur on a real suffix. All remaining loss events are additive. The comparison DP fixes the first prefix's loss and records the attained minimum and maximum second loss at each product vertex and repeat mask. At a finish, clipping is monotone, so checking the two extrema checks every continuation in that state. A mismatch has a recoverable literal suffix. If $r$ mutable groups can recur and there are $g$ groups total, one signature comparison uses $O(2^r(g+1)(|V_P|+|E_P|))$ table operations before bitset and dictionary costs, on the explicit paired DAG $P$. This is not a bound in the detour threshold alone.

A search may cap the number of retained representatives and return **OPEN** if it cannot certify a merge or stay within budget. **NONE** means only that the explicitly checked local domain was exhausted. It does not mean that the original graph has no detour.

## Exact controls on original unit graphs

| Control | Original graph | What the replay checks |
|---|---:|---|
| Synchronized physical collision | 560 vertices, 1,659 arcs; `D=27`, shortest qualifying length 53 | Two actual groups must both be hit or both avoided in the tail. The DAG test merges them without a suffix catalog; original arc-ID output and a pinned local NONE are checked. |
| Independent tails | 3,328 vertices, 13,073 arcs; `D=59`, shortest qualifying length 117 | All six actual groups have distinct future hit languages. Every ordered pair has a hit-one/avoid-the-other suffix. The budgeted method returns OPEN rather than discarding unproved states. |
| Two one-of-two windows | 644 vertices, 1,303 arcs; `D=35`, shortest qualifying length 69 | Four actual group languages are distinct, but past sets `{0,1}` and `{2,3}` leave the same capacity for every tail. Clipping also merges the empty past set with `{0}` at `h=1`. It does not merge `{0,1}` with `{0,2}`: an actual 8-step paired suffix leaves capacities 1 and 0. The new search used 136 retained states versus 184 with the individual-hit quotient; this measures states, not running time. |

The independent-tail pattern also shows why retaining only an aggregate past hit count is unsound. With $r$ unit-supply groups of one signature, $h$ helpers, and a true prefix set $E$ of size $r-h$, a suffix that touches just $i$ preserves feasibility exactly when $i\in E$. If the underlying graph realizes those choices, the $\binom{r}{r-h}$ prefix sets have different labelled continuations. This is a bound for that representation, not a hardness result for Detour4.

Run:
```sh
node replay.js > result.json
diff -u replay.expected.json result.json
```

The bundled replay derives its graph data from synthetic original input arcs and uses integer counting and exact comparisons. Its three frozen output sections matched when repackaged and run in V8. The first two controls verify explicit original arc-ID path tapes; the final capacity comparison verifies original shortest-path grades separately and reports its checked local pack and distinguishing cell pairs. This is finite computational verification plus a scoped paper argument, not a Lean proof of this note or a verified unrestricted solver.

AI-assisted research note. Copyright (c) 2026 Yuanhongde Wang. See the repository's [license](../LICENSE).

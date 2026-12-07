# MO-165093: when is the even question optimal?

**Verdict: unresolved in general.** No counterexample in an exact search covering **every lie budget and every state for child horizons `k ≤ 15`**, and larger horizons for small fixed lie budgets. There is a proof for one lie, for up to four candidates with any lie budgets, and for a class of winning questions described below. None requires midpoint convexity of the winning set.

The strongest reduction here is that a counterexample, if one exists, must occur **both with no last-class candidates in the parent and exactly on the sphere boundary**, with the same earlier coordinates. This leads to an exact integer-capacity recurrence and a specific inequality still to prove. The reported large counts are states covered by that recurrence, not numbers of independently traversed game trees.

## 1. What the siblings have in common

Use the indexing of `statement.lean`: a candidate in class `i` has `e-i` lies **remaining**. Put `x[-1]=0` and let `S` shift coordinates one place to the right, discarding the overflow. Write a legal question as `q=x+d` in the even parent `2x`, so `|d_i| ≤ x_i`. The two children are exactly

    m = x + Sx,       u = m + (I-S)d,       v = m - (I-S)d.

In particular the even question has **two identical children**, not merely two children of equal weight. Conversely, to realize a proposed ordered pair, solve successively for `x_i = m_i - x_{i-1}` and `d_i = sum_{j≤i}(u_j-m_j)`, where `m=(u+v)/2`. Integrality, nonnegative x and the displayed bounds on d are necessary and sufficient.

For `u=(0,4,0), v=(2,0,0)`, the midpoint is `(1,2,0)`. The inversion gives `x=(1,1,-1)`: **no such parent exists**, even before trying questions. With the suggested actual parent `(2,2,0)` and question `(0,2,0)`, the children are `(0,4,0)` and `(2,0,2)`, and the midpoint is `(1,2,1)`. The second child has weight 34 at horizon 5, above 32. The unconstrained counterexample is genuine: the literal game and the capacity calculation reproduce win, win, loss for the original three states. Section 3 gives a short explanation without enumeration.

## 2. Volume, pennies, and a rigorous partial result

Let `B(t,r)=sum_{j=0}^r binom(t,j)` with out-of-range binomials zero, and let `W_t(s)=sum_i s_i B(t,e-i)`. In a full depth-t question tree a particular candidate with r remaining lies is consistent with exactly B(t,r) answer strings: map each permitted set of lie positions to its transcript by running the adaptive strategy. This map is injective and exhaustive. A strategy that stops early can be padded to depth t; continuing cannot introduce a new candidate. Winning means these transcript sets are disjoint. Thus `W_t ≤ 2^t` is necessary, and Pascal's identity gives conservation of weight across any question.

**Penny completion lemma.** Write `(h,P)` for a vector of nonpennies (positive remaining lie budgets) and P pennies (zero remaining lies). Then

    Win(t,(h,P))  iff  Win(t,(h,0)) and W_t(h,0)+P ≤ 2^t.

Necessity follows by restriction and volume. For sufficiency, use a winning tree for the nonpennies. Choose P distinct unused leaves. Give each penny the truthful membership bit along its assigned path at each question; off that path its membership is immaterial. This changes no nonpenny answers and makes each new candidate consistent with just its assigned leaf. This uses unrestricted subset questions, as in Lean; it would not be valid for arbitrary restrictions on question size.

**Consequences for the search.** Hold all coordinates of x except the last fixed. Throughout the sphere-admissible interval of `x_e`, parent winnability is constant, by penny completion. So is balanced-child winnability: its nonpennies are fixed and `W_k(m)=W_{k+1}(2x)/2 ≤ 2^k`. Hence either the entire interval is counterexamples, or none is. Both endpoints are integers; the upper endpoint gives equality because W is linear and the weight of a penny is one. For the existential premise in Lean, a nonempty all-even parent has at least two candidates, so a winning strategy must make a first move. The empty parent admits the zero question.

**Same-sign theorem.** If there is a winning question for which all the nonpenny deviations `d_0,...,d_{e-1}` are nonnegative, or all nonpositive, the even question wins. Indeed, for each `i<e` the difference between the number in classes 0 through i of u and of m is exactly `d_i`. Choose u or v according to sign. Its nonpennies dominate those of m in every such prefix. List the candidates from strongest to weakest: this gives an injection matching each nonpenny of m to a candidate with at least its remaining lie budget. Delete unmatched candidates and lower budgets on matched ones. The winning tree still wins. Now restore the pennies of m by the lemma. The volume condition holds because both original children win and m has their average weight.

This proves the target for **e=1**, and for any e when the parent has at most one occupied nonpenny class (any number of pennies is allowed). For e=0 it is ordinary binary search. It also identifies what cannot work as a counterexample: a winning alternative would have to put **more** than half of one nonpenny class and **less** than half of another in its question. No requirement for large `x_0` alone emerges; leading zero classes can always be added or removed.

**The one-lie boundary is real, but it is not an even-split failure.** For an arbitrary state (a,b) at horizon t, the exact criterion is the conjunction of `(t+1)a+b ≤ 2^t` and winnability of (a,0). For the latter, Pelc's criterion is `(t+1)a ≤ 2^t` for even a, and `(t+1)a+(t-1) ≤ 2^t` for odd a (handle t=0 directly). See [Pelc](https://doi.org/10.1016/0097-3165(87)90065-3) and [Ellis–Ponomarenko–Yan, Corollary 4](https://vadim.sdsu.edu/epy-els-revised.pdf). For example, (3,0) has weight 15 at t=4 but loses: in every first question one child has at least two untouched candidates, and the best such split leaves (2,1) of weight 9 at horizon 3. The scanner independently matches the pure one-lie capacity to Pelc for t=0 through 22.

## 3. A second partial proof: up to four candidates, for every e

Call a candidate with r remaining lies a candidate with r+1 **lives**. An absent candidate has zero lives. For a nonterminal state with at most four candidates, the exact optimal number of questions is **the sum of the three largest lives, minus one**, padding with zero when needed.

* For two candidates with lives A,B, the responder can keep both alive for A+B-2 rounds: if their predictions differ, penalize a candidate with a spare life; if not, penalize neither. Opposing predictions on every move give the matching upper bound.
* For three, the responder takes the majority prediction up to the first elimination. Each answer spends at most one of their lives. If the elimination is at move h, the two survivors have at least their original three-way total minus h lives between them. The two-candidate bound gives the stated lower bound. For four, restrict the responder's attention to the strongest three to get the same lower bound.
* For the upper bound with four alive, ask a two-versus-two question. Total lives decrease by two, and the smallest of the four lives (including a new zero) decreases by at most one. The sum of the top three therefore falls by at least one. With two or three alive use any nontrivial split; now the sum of the top three is the total and falls by at least one. A nonterminal state needs at least two lives, proving the upper bound.

The componentwise even question from a four-candidate even parent **is** two versus two. From a two-candidate even parent it is one versus one. Hence it attains the optimal bound in both cases. In particular, at e=2 the optimal depths of `(0,4,0), (2,0,0), (1,2,0)` are respectively **5, 5, 6**: the original midpoint failure has a three-candidate adversary, not just a failed numerical test.

**The three-candidate obstruction respects constrained midpoints even in larger games.** Let F(s) be zero at a terminal state and otherwise the sum of the three largest lives minus one. Restricting play to these candidates proves F is a lower bound for any population. For every legal q on an even parent, `F(m) ≤ max(F(u),F(v))`. To see this, express the top-three sum as the sum over thresholds h≥1 of the number of lives ≥h, capped at three. At threshold h, all chips originally *above* h still count; of those originally *at* h, precisely the unpenalized ones count. If the strongest original life level has at least four chips, every term below it is saturated. Choose the answer retaining at least half at the strongest level. Otherwise exactly two chips start at the strongest level. Only two terms can vary: the top term is the number retained there (0, 1 or 2), and at the next occupied level the term is 2 or 3. Between those levels it is always 2; below the second it is always 3. If one child retains both strongest chips, the gain of one over m pays for a possible loss of one at the second level. If each retains one, choose the child retaining at least half at the second level. If there is no second level, only the top term matters. In all cases with nonterminal m the chosen child is nonterminal: either the top level alone retains at least two, or the two strongest originally had more than one life and both survive. Thus the inequality holds also with the terminal convention. A counterexample cannot be explained by this lower bound alone; the shape of the feasible answer trees matters.

## 4. Exact recurrence and the missing induction

For e≥1 write a state as (a,b,p), where a has e−1 entries with at least two lies left, b is the one-lie class, and p counts pennies. Define `C_t(a)` to be the largest b with `Win(t,(a,b,0))`, or −1 when no such b exists. Deletion of candidates makes admissible b an initial interval. The following is a **proved invariant**, not a conjectured substitute for Win:

    Win(t,(a,b,p))  iff  b ≤ C_t(a) and W_t(a,b,p) ≤ 2^t.

At t=0 use total count ≤1. To test a given b at positive t with p=0, enumerate all questions on a, up to simultaneous complementation. Let u,v be the resulting stronger-class prefixes and let L,R be the numbers spilled into the one-lie class on YES, NO respectively. If z of b are in the question, the children are

    (u, L+z, b-z),        (v, R+b-z, z).

Thus a split works **iff** there is an integer z in [0,b] satisfying

    L+z ≤ C_{t-1}(u),       R+b-z ≤ C_{t-1}(v),
    W_{t-1}(u,0,0)+t(L+z)+(b-z) ≤ 2^{t-1},
    W_{t-1}(v,0,0)+t(R+b-z)+z   ≤ 2^{t-1}.

These are four interval bounds; there is no heuristic use of volume as a sufficient test. Binary search in b computes the capacity from smaller depths, using the sphere bound as the initial upper limit.

**Precise remaining obstacle.** For a half-state x=(a,b,p), put `M=a+Sa` restricted to the same prefix length, and `L=last(a)`, or zero for the empty prefix. The desired universal theorem is equivalent, for e≥1, to

    C_{k+1}(2a) ≥ 0  implies  L + floor(C_{k+1}(2a)/2) ≤ C_k(M).        (*)

Proof of equivalence: discard the parent pennies. The largest feasible b in an even parent is exactly the floor on the left. The balanced child's one-lie count is L+b; its volume is already admissible by conservation. Apply the invariant. Conversely, test the original claim at this largest b and zero parent pennies. This proves the equivalence, **not** the inequality. Different legal prefix questions give different intersections of the four intervals above. I do not have an interchange argument showing that their union at 2a satisfies (*). Unconstrained midpoint closure is false, and assuming (*) in the recurrence would make the search circular.

**A tight case one can check by hand.** For e=2, k=13 the only value of the strong prefix `x_0` admitting any sphere-admissible but losing midpoint is 77. The first such half-state is `(77,2,0)`. The parent is `(154,4,0)`; the midpoint is `(77,79,2)`, of weight exactly 8192. Its two successor weights would have to be equal. Their difference is a sum of 66 times an odd integer, 12 times an odd integer, and one of −2,0,2. This cannot vanish modulo 12. But the parent itself is also tight: a feasible first question must satisfy `78 d_0+13 d_1=0`, with `|d_1|≤2`, forcing both deviations to vanish. So the even question loses **and no alternative wins**. Here the coefficients are simply the binomials `binom(t-1,r)` for the respective remaining lie budgets at a t-round node. This example, unlike the four-candidate example, passes the three-largest-lives lower bound. Both combinatorial and arithmetic obstructions matter.

## 5. Executed search coverage

In this table k counts rounds **after** the first question. Each row covers *every* integer x with `W_{k+1}(2x)≤2^{k+1}` at **every** k in the indicated interval. Above that bound the antecedent is impossible. Counts and coordinate maxima in the last three columns describe the **last k only**, not a bounding box whose corners were all tested.

| e | k range | Admissible x at last k | Exactly tight x | Coordinatewise maxima of x |
|---:|:---|---:|---:|:---|
| 1 | 0–22 | 366,506,147,843 | 174,763 | (174762,4194304) |
| 2 | 0–22 | 1,850,054,456,256,026 | 1,323,213,954 | (15141,174762,4194304) |
| 3 | 0–18 | 44,871,036,885,241 | 682,888,965 | (225,1372,13107,262144) |
| 4 | 0–16 | 1,585,557,231,702 | 117,287,880 | (20,78,425,3640,65536) |
| 5 | 0–15 | 139,400,437,493 | 22,425,470 | (4,13,47,239,1927,32768) |

**Violations: zero in every completed row.** For the specifically requested e=2, k=13 slice: 58,931,539 states, 21,420 tight, maxima (77,546,8192). A trial extension at e=4, k=17 was stopped; no result at that horizon is claimed.

The program enumerates a, not every p or b. At fixed a it computes the smallest b for which the midpoint can lose (`max(0,C_k(M)-L+1)`). If that b is within the sphere bound, it tests the parent there by the unrestricted recurrence. If that parent loses, all larger b lose; if it wins there is a counterexample and the code recovers a first question. This covers interior, tight, and skewed states alike. For each feasible (a,b) exactly one value of p fills the sphere. Counts in the table sum the actual lengths of those penny intervals.

**Why all e are covered through k=15.** Leading empty classes do not affect the game. If the strongest occupied class in the even parent has r remaining lies, at least two candidates have that budget. They alone require 2r+1 questions by Section 3, so `r≤floor(k/2)` whenever the antecedent holds. In addition to the table, `top` mode tested all states with strongest occupied radius exactly 6 or 7 through k=15. At k=15 these were respectively 6,410,999,524 and 65,875,571 sphere-admissible half-states, with zero counterexamples. There is no higher effective radius to check. The empty state is trivial.

**Independent high-budget test.** Mode `small` uses neither volume, penny completion, nor (*). It stores minimum winning depth for every sorted multiset of at most N candidates with budgets 0 through e. Each nontrivial question lowers total lives in both outcomes, so minimax is acyclic; asking a trivial question cannot improve the optimum. Multiset ranks order both children before their parent. For each nonempty even parent it compares unrestricted depth to one plus the balanced child's depth. Thus this scan tests **all horizons** for its populations:

| max e | max N in parent | multiset states evaluated | nonempty even parents | largest optimal even-parent depth | violations |
|---:|---:|---:|---:|---:|---:|
| 32 | 6 | 3,262,623 | 7,139 | 99 | 0 |
| 15 | 8 | 735,471 | 4,844 | 48 | 0 |
| 10 | 10 | 352,716 | 4,367 | 34 | 0 |
| 8 | 12 | 293,930 | 5,004 | 28 | 0 |

**Literal cross-check.** For e=1,…,4, k=0,…,6, and every state of total size ≤6, a separate recursion over the literal Lean questions agreed with the capacity solver in all 5,488 comparisons. For half-states of size ≤3 in the same e,k ranges, it also tested **every legal q**: 9,793 tuples, 1,134 with both children winning, of which 918 had a non-even question. All 1,134 had a winning midpoint.

## 6. What the literature establishes

* The [original MathOverflow question and comments](https://mathoverflow.net/questions/165093) pose exactly the worst-case, arbitrary-even-state problem. They mention the one-lie result and a small computational check, not an all-e proof.
* [Berlekamp's feedback coding work](https://math.berkeley.edu/~berlek/publications/theses.html) underlies the volume approach. [Deppe, *Coding with Feedback and Searching with Lies*, §8](https://doi.org/10.1007/978-3-540-32777-6_2) explicitly distinguishes **local** optimality, equalizing successor volumes, from an optimal whole-game strategy. Its remark about even entries refers to the former. [Ellis–Ponomarenko–Yan, packing interpretation](https://people.tamu.edu/~huafei-yan/Files/7renyi.pdf), discusses the disjoint adaptive transcript sets used in Section 2.
* [Pelc's exact one-lie solution](https://doi.org/10.1016/0097-3165(87)90065-3) and [Ellis–Ponomarenko–Yan's splitting strategy](https://vadim.sdsu.edu/epy-els-revised.pdf) give the one-lie conclusions above. [Guzicki's two-lie solution](https://doi.org/10.1016/0097-3165(90)90002-E) determines optimal length starting with n fresh candidates: that quantifier is not “all mixed starting states.”
* Spencer's [*Guess a Number—with Lying*](https://doi.org/10.2307/2689593) is an earlier treatment. His [*Ulam's searching game with a fixed number of lies*](https://doi.org/10.1016/0304-3975(92)90270-P) gives necessary and sufficient conditions for fixed lie budget and sufficiently large initial size and question count. It is not a uniform midpoint theorem. [Dumitriu–Spencer, *The Liar Game over an Arbitrary Channel*](https://cs.nyu.edu/~spencer/papers/k_channelsubm.pdf), gives asymptotics with the channel and lie bound fixed, rather than an exact optimal first move at every mixed state.
* [Cicalese–Deppe–Mundici, *Q-Ary Ulam-Rényi Game with Weighted Constrained Lies*, pp. 82–91](https://www.nzdr.ru/data/media/biblio/kolxoz/Cs/CsLn/C/Computing%20and%20Combinatorics%2C%2010%20conf.%2C%20COCOON%202004%28LNCS3106%2C%20Springer%2C%202004%29%28ISBN%20354022856X%29%28486s%29_CsLn_.pdf#page=95), treats asymptotic search over constrained channels. A channel asymptotic does not settle this finite, binary, adaptive implication.

I did not locate a published proof or counterexample for the exact arbitrary-e mixed-state claim. That is a literature-search finding, not a claim to have proved it open.

## Reproduction and files

From inside `mo-165093/`, using a C++17 compiler:

```sh
TMPDIR="$PWD" clang++ -std=c++17 -O3 -Wall -Wextra deep_scan.cpp -o deep_scan
./deep_scan test
./deep_scan example
./deep_scan 1 0 22
./deep_scan 2 0 22
./deep_scan 3 0 18
./deep_scan 4 0 16
./deep_scan 5 0 15
./deep_scan top 6 0 15
./deep_scan top 7 0 15
./deep_scan small 32 6
./deep_scan small 15 8
./deep_scan small 10 10
./deep_scan small 8 12
```

Per-horizon outputs: `scan-e1.txt` through `scan-e5.txt`, `scan-top.txt`; independent checks: `scan-small.txt`, `self-test.txt`. No Lean proof of the unrestricted theorem is claimed, and no `solution.lean` was created. The supplied `statement.lean` was not edited.

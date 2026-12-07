# MO 401753 — the subtractive Euclidean algorithm game

The infinite-set question remains unresolved in this investigation. Call a set *hereditary P* when every nonempty finite subset is a P-position. One can decide **exactly which single integers extend any given finite hereditary P-set**. That decision can give quite different answers even for small seeds. The seed `{1,6,8}` is inclusion-maximal among all positive integers. The seed `{1,2,4,8,16}` has infinitely many extensions, with 113 admissible residues in a period of 6720. For example, adjoining any integer of the form $672+6720j$, $j\ge0$, gives a six-element hereditary P-set.

The exhaustive census through 176 gives maximum size **six** and exactly **ten** sets of that size. All 63 nonempty subsets of the MathOverflow six-element example are P. The five-element counterexample has exactly one winning opening, $64-1=63$. No larger integer up to 50,000,000 extends the full six-power seed. [Full results](results.txt)

## Literature and rules

Roland Bacher posted the question in August 2021. The original thread gives both examples and showed no posted answer when consulted. The local formal statement credits Sudharsan Rajendiran. The Lean quantifier over P-sets uses the same recurrence as the computation. Induction on the sum gives existence and uniqueness of the outcome on positive positions. [MathOverflow question 401753](https://mathoverflow.net/questions/401753/a-game-based-on-the-euclidean-algorithm) · [Local statement](statement.lean)

Cole and Davie's *Euclid* permits subtraction of a positive integer multiple. In Grossman's variant, equality ends the game. Nivasch gives a Sprague–Grundy formula for the latter rules. Ho's three-entry variants also permit multiples and require a positive result. Here each turn subtracts exactly once, a pair of equal occurrences can lose one copy, and play continues on the remaining multiset. I found no solution of Bacher's infinite-set question in those sources. [Cole and Davie](https://doi.org/10.2307/3612461) · [Cairns and Ho](https://arxiv.org/abs/1202.4597) · [Nivasch](https://www.gabrielnivasch.org/fun/combinatorial-games/euclid) · [Ho on 3-Euclid](https://onlinelibrary.wiley.com/doi/10.1155/2012/406250)

## Exact outcomes for pairs and a class of triples

Write $P(A)$ when the player to move loses on multiset $A$. Each move decreases the sum and preserves the gcd. Scaling every entry by a positive integer gives an isomorphism of the reachable game graphs, including equal-entry deletions.

**Pairs.** For $0<a\le b$, count Euclidean division quotients through the division with remainder zero. The sum of those quotients is the exact number of plies. Indeed, $b=qa+r$ gives $q$ successive moves to $\{r,a\}$ for $r>0$. If $r=0$, there are $q-1$ strict subtractions and one deletion. The pair is P precisely when the sum is even. Its Grundy value is the parity of the sum, since every nonterminal pair has one distinct follower. In particular, $\{g,g\}$ is N and $\{g\}$ is P.

For fixed $a$, the pair outcome at $b+a$ is opposite to its outcome at $b>0$, since the former has the latter as its unique follower. Thus only half of the residues modulo $2a$ can join $a$ in a hereditary P-set. Such a set cannot contain $a,b,a+b$ for distinct $a,b$. In $[1,N]$, if a nonempty hereditary set $S$ has minimum $a$, then $S$ and $(S\setminus\{a\})-a$ have intersection contained in $\{a\}$. Counting their union gives $2|S|-2\le N$.

**Triples containing a unit.** The following classification permits repeated entries.

| Parities of $a,b$ | Outcome of $\{1,a,b\}$ |
|---|---|
| Both odd | P |
| One odd, one even | N |
| Both even | The outcome of the pair $\{a/2,b/2\}$ |

For the first two rows, induct on $a+b$. A mixed pair of residual entries admits a unit subtraction from the even entry, producing two odds. From two odds, each strict subtraction produces mixed parities. Each equality deletion leaves a pair $\{1,t\}$ with $t$ odd, which is N. This includes cases with extra copies of 1. For two evens, a move using the unit produces a mixed triple, hence an N follower. A move between the even entries gives the same reduced pair move after division by two. On equality the actual follower is $\{1,2u\}$, a P-position, agreeing with the singleton $\{u\}$ in the reduced game. Induction gives the last row.

Consequently, **every nonempty subset of size at most three of any infinite divisibility chain with even successive ratios is P**. For a triple $x<y<z$ in the chain, divide through by $x$ and apply the last row. The reduced pair has even ratio $z/y$. Thus a universal obstruction must allow a bad subset of at least four elements. On powers of two the arity four is attained by $\{1,2,128,256\}$.

A second pairing identity holds for larger multisets. If $1\in A$, appending two more copies of 1 preserves $P(A)$. Every move on the enlarged position either simulates a move on $A$, with the two additional units still present, or removes one additional unit. In the latter case the opponent can remove the other and return to $A$. If $A$ is P these two kinds of options are N by induction and the return move, respectively. If $A$ is N, simulate its move to a P-position and use induction. All followers of $A$ still contain a unit.

## Why the two MO examples differ

| Subset size | P / N among powers through 32 | P / N among powers through 64 |
|---:|---:|---:|
| 1 | 6 / 0 | 7 / 0 |
| 2 | 15 / 0 | 21 / 0 |
| 3 | 20 / 0 | 35 / 0 |
| 4 | 15 / 0 | 35 / 0 |
| 5 | 6 / 0 | 18 / 3 |
| 6 | 1 / 0 | 3 / 4 |
| 7 | — | 0 / 1 |

All ten legal openings from $\{1,2,8,16,64\}$ were checked. Only replacing 64 by 63 reaches P. The other two five-element N-positions among these powers are $\{1,4,8,16,64\}$ and $\{1,8,16,32,64\}$. In the six-power P example, one optimal line repeatedly halves the largest entry to match its neighbor, then deletes the duplicate. It lasts ten plies. The transcript also gives a P reply to each of the 15 possible openings. In the five-element N example the transcript gives a 17-ply optimal line to $\{1\}$. At an N node the solver chooses a P child. At a P node every child gives the opponent a win. This tests the alternatives that a single line of play cannot establish. [Move-by-move transcripts](results.txt)

## An effective periodicity theorem for extensions

For a fixed nonempty positive multiset $A$, let $f_A(n)=1$ if $A\uplus\{n\}$ is P, and use $f_A(0)=1_{P(A)}$ as a boundary convention. For $n>\max A$, precisely two sorts of move are available. The recurrence is

$$
 f_A(n)=1 \quad\Longleftrightarrow\quad
 \bigl(\forall B,\ A\to B\ \Longrightarrow\ f_B(n)=0\bigr)
 \quad\text{and}\quad
 \bigl(\forall a\in A,\ f_A(n-a)=0\bigr).
$$

**Proof of eventual periodicity.** Given a finite seed $F$, take the closure $\mathcal D$ of all its nonempty subsets under internal moves. This is finite by finite branching and strict decrease of the sum. Put $m=\max F$. At each $n>m$, evaluate the displayed recurrence for all $A\in\mathcal D$ in increasing order of sum. The preceding $m$ columns determine the next column. The sequence of windows is therefore a deterministic sequence on at most $2^{m|\mathcal D|}$ states. A repeated window certifies equality of the whole subsequent tail by induction. Initial columns come from the original game. This yields an algorithm both to find the eventual period and to decide every residue and every exception.

For hereditary $F$ and $n>m$, the extension test is the conjunction of $f_A(n)=1$ over all nonempty $A\subseteq F$. The singleton $\{n\}$ is automatically P. The extension set is effectively ultimately periodic and its finiteness is decidable.

A window starting at $u$ comprises columns $u,\ldots,u+m-1$. The verifier checks equality for **every** row of the closure. It then checks all the seed subsets across the prefix and a full period.

| Seed | Closure rows | Width | Equal window starts | Larger extensions |
|---|---:|---:|---:|---|
| $\{1,6,8\}$ | 49 | 8 | 24 and 72 | None |
| $\{1,2,4,8\}$ | 95 | 8 | 14 and 62 | Exactly the positive multiples of 16 |
| $\{1,2,4,8,16\}$ | 1036 | 16 | 635 and 7355 | 13 earlier extensions, then 113 classes modulo 6720 |

The complete prefix and the 113 residues are in the transcript. The eventual density of extensions for the five-element seed is $113/6720$. Residue zero fails. Indeed, $\{1,2,4,8,16,6720\}$ is N even though every proper nonempty subset is P. Thus taking a sufficiently large multiple of all detected periods does not give a general induction. [Independent verifier](verify.py) · [Residues and exceptions](results.txt)

**A first-player reply that certifies maximality of $\{1,6,8\}$.** Let $x$ be a prospective new member. The pair with 1 forces $x=2k$. The pairs with 6 and 8 force $\{3,k\}$ and $\{4,k\}$ to be P. The triple with 6 and 8 forces $\{3,4,k\}$ to be P. The pair tests give $k\bmod 6\in\{0,4,5\}$ and $k\bmod 8\in\{0,1,2,3\}$. The certified row for $\{3,4\}$ gives $k\bmod 8\in\{0,6\}$. Hence $k\equiv0,16\pmod{24}$ and $x\equiv0,32\pmod{48}$. In either case $x\ge32$. Play $x\mapsto x-8$. The resulting last entry is at least 24 and is 24 or 40 modulo 48. The certificate gives $f_{\{1,6,8\}}=1$ on both classes from 24 onward. This wins from the full four-element position for every candidate that passed the smaller-subset tests. The three pairs in the seed and the seed itself are P.

Another seed with a finite extension set is $\{1,6,20\}$. Its only larger hereditary extension is 80. The C++ row certificates give no admitted residues from 101 onward in a common period of 1680. The independent verifier confirms the same conclusion by checking width-20 windows for all 135 rows at 191 and 10271.

## Bounded search and candidate sequences

Let $H(N)$ be the largest hereditary P-set size inside $[1,N]$. The census found $H(1)=1$, followed by the first appearances of sizes 2, 3, 4, 5, 6 at $N=2,4,8,16,32$, respectively. Six remains the maximum through 176. The columns count distinct sets, including their scaled copies.

| $N$ | size 1 | size 2 | size 3 | size 4 | size 5 | size 6 | $H(N)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 8 | 14 | 5 | 1 | 0 | 0 | 4 |
| 16 | 16 | 60 | 34 | 5 | 1 | 0 | 5 |
| 32 | 32 | 250 | 234 | 33 | 6 | 1 | 6 |
| 64 | 64 | 1018 | 1874 | 235 | 27 | 2 | 6 |
| 80 | 80 | 1594 | 3669 | 485 | 51 | 3 | 6 |
| 128 | 128 | 4066 | 14437 | 1764 | 118 | 6 | 6 |
| 176 | 176 | 7748 | 37998 | 4734 | 216 | 10 | 6 |

The census visits each set by its unique increasing enumeration. Candidates must form P-pairs with every earlier element. For each surviving candidate it tests every newly created subset of size at least three and prunes immediately on an N result. Any hereditary superset must have a hereditary prefix, so the pruning preserves the maximum and the counts. One non-dyadic six-element witness is $\{1,2,4,8,32,80\}$.

For the specific seed $D=\{1,2,4,8,16,32\}$, a second search covered **every** $32<x\le50{,}000{,}000$. The pair conditions force $64\mid x$ by testing each successive power of two. The table counts candidates for which *all* subsets of $D\cup\{x\}$ up through the indicated size are P.

| Maximum subset size tested | Surviving candidates |
|---:|---:|
| 2 | 781,250 |
| 3 | 781,250 |
| 4 | 781,250 |
| 5 | 21,233 |
| 6 | 103 |
| 7 | 0 |

This is a bounded extension search for $D$. The exact eventual extension classes for this particular seed remain undetermined.

Testing every subset up to size six can miss a loss. For

$$
F=\{1,2,4,8,16,32,247808\},
$$

all 126 proper nonempty subsets are P, and $F$ is N. Its unique winning opening is $16-4=12$, leaving $247808$ untouched. A second evaluation using scalar rows verified the complete subset counts and all 21 possible opening moves. The size-seven example rules out a six-subset test for heredity of a given finite set.

| Candidate pattern | Exact result |
|---|---|
| Powers of four through 256 | The full five-element set is N. All 30 proper nonempty subsets are P. |
| Factorials $1,2,6,24,120$ | The pair $\{2,6\}$ already takes three plies and is N. |
| $1,2,8,64,1024$ | All 31 nonempty subsets are P. |
| $1,2,4,16,256$, then 65536 | The first five are hereditary P. The next term creates the N quadruple $\{1,2,256,65536\}$. |
| Odd modular construction starting $5,13,193$ | All pairs along the infinite construction below are P. The first triple is N. |

For the modular construction, start at 5 and take the next term to be three times the product of the previous terms minus two. All terms are 1 modulo 4. For any earlier term $a$, every later $b$ is congruent to $a-2$ modulo $2a$. The pair outcome therefore equals that of $\{a-2,a\}$. Its unique move reaches $\{2,a-2\}$, which is N since $a-2\equiv3\pmod4$. This gives a pair-compatible infinite sequence entirely among odd integers. Joint congruences for pairs leave genuine triple constraints.

## Reproduction and scope

From this directory, `bash reproduce.sh > results.txt` builds the C++20 solver with `-O3` and runs every reported experiment and the independent checks. Individual sections can be run after `bash reproduce.sh build`, for example `bash reproduce.sh checks` or `bash reproduce.sh census`. The exhaustive census is the memory-intensive step and uses several GiB. [Reproduction script](reproduce.sh) · [C++ solver](game_search.cpp)

The game-tree solver memoizes sorted multisets with collision-free combinatorial ranks and falls back to full vector keys when the rank exceeds its table limits. For large last-entry searches the `stream` command evaluates batches of 64-bit words from the recurrence above. At a fixed row, P bits of internal children exclude their columns. An earlier P bit at $n-a$ excludes $n$ for each $a\in A$. Processing remaining bits from least to greatest implements exactly the same recurrence. The Python verifier separately generates every move by choosing two occurrence indices and sorting the result. It also checks all 65,535 nonempty subsets of $[1,16]$ by an independent census.

Infinite Ramsey homogeneity alone leaves the color undetermined even for pairs. All distinct pairs of powers of three are N by their odd ratios, whereas powers of two give P. A construction for the full statement would need an infinite nested chain of successful extensions. A uniform finite-obstruction disproof would need a bound covering arbitrary entries. A finite interval census, an unextendable particular seed, and infinitely many alternatives for a single next term leave these questions open. No Lean proof or disproof was submitted.

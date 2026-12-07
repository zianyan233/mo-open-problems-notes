# Greedy square-free array A401735

**No counterexample through coordinate 36,000.** All 648,018,000 pairs with $0\le y<x\le36{,}000$ satisfy the stated inequality. The first occurrence of color 34 is the single cell $(34{,}783,34{,}783)$ in the square of that radius. This gives **A401737(34) = 34,783**, extending the 34-term OEIS table available on 2026-12-07. Color 34 occurs at 29 diagonal cells and zero off-diagonal cells in the full scan. [OEIS record table](https://oeis.org/A401737/b401737.txt)

**The inequality also holds for every $y\le190$, for arbitrarily large $x>y$.** A checked periodicity certificate covers rows through 153. A three-row growth bound extends the conclusion to row 190. A counterexample would therefore require both $x>36{,}000$ and $y\ge191$. The unrestricted conjecture remains unresolved.

## What the literature establishes

A401735 is the full array read by antidiagonals. Its entry proves the bitwise description of the zeros and reports a check of the strict earlier-diagonal bound through $x=32{,}769$. The entry attributes the part starting at $x=16{,}384$ to one computation. The fact that arbitrarily large colors occur somewhere follows from Gallai–Witt applied to square grids. [A401735](https://oeis.org/A401735)

A401736 is $D(n)=T(n,n)$. Its entry characterizes $D(n)=1$ and gives the diagonal mex recurrence below. A401737 lists the first diagonal index for each color. Its published last entry is $r_{33}=30{,}279$. The OMA problem page lists the unrestricted inequality as open with a reduction to two open hypotheses. [A401736](https://oeis.org/A401736) · [A401737](https://oeis.org/A401737) · [OMA problem and reduction](https://lefttosolve.com/p/oeis-a401735)

The one-dimensional greedy coloring that avoids monochromatic three-term progressions has a proved base-three recurrence. The two-dimensional array fails a scalar doubling rule already at $(6,4)$. For fixed rows of the two-dimensional array, eventual periodicity provides a different exact description. The published row periods and preperiods supplied candidate windows for the strip certificate. [Gerver, Propp and Simpson (1988)](https://doi.org/10.1090/S0002-9939-1988-0929018-1) · [Row periods](https://oeis.org/A399521/b399521.txt) · [Row preperiods](https://oeis.org/A401738/b401738.txt)

## Square scan and records

Let $M(x)=\max_{0\le k<x}D(k)$ for $x>0$. Each comparison uses the maximum **before** adding $D(x)$. Equality counts include $(1,0)$.

| Inclusive upper coordinate | Pairs checked | Violations | Pairs with $T(x,y)=M(x)$ | Largest diagonal value through the endpoint |
|---:|---:|---:|---:|---:|
| 2,500 | 3,126,250 | 0 | 33 | 16 |
| 3,000 | 4,501,500 | 0 | 34 | 17 |
| 32,769 | 536,920,065 | 0 | 57 | 33 |
| 36,000 | 648,018,000 | 0 | 59 | 34 |

Here $r_c$ is the first diagonal index of color $c$. The coordinate $(x,y)$ is its first strict off-diagonal occurrence, ordered by $x$ and then $y$. The dash means that the color did not occur off the diagonal through 36,000. For each color observed, only the diagonal cell of its first square had that color.

| Color | First diagonal | First off-diagonal | Color | First diagonal | First off-diagonal |
|---:|---:|:---|---:|---:|:---|
| 0 | 0 | (1, 0) | 18 | 3,501 | (4,088, 4,087) |
| 1 | 1 | (3, 1) | 19 | 4,088 | (5,116, 5,097) |
| 2 | 3 | (6, 4) | 20 | 5,335 | (6,010, 5,965) |
| 3 | 6 | (12, 11) | 21 | 6,010 | (7,071, 7,061) |
| 4 | 12 | (15, 11) | 22 | 7,071 | (9,035, 9,020) |
| 5 | 22 | (28, 27) | 23 | 9,035 | (10,183, 10,151) |
| 6 | 28 | (47, 45) | 24 | 10,183 | (11,517, 11,367) |
| 7 | 47 | (91, 87) | 25 | 11,609 | (13,204, 13,133) |
| 8 | 102 | (118, 117) | 26 | 13,204 | (14,796, 14,737) |
| 9 | 118 | (239, 231) | 27 | 15,026 | (16,235, 16,177) |
| 10 | 239 | (440, 429) | 28 | 17,919 | (19,409, 19,357) |
| 11 | 455 | (723, 721) | 29 | 19,409 | (22,102, 22,015) |
| 12 | 742 | (926, 910) | 30 | 22,102 | (24,297, 24,270) |
| 13 | 983 | (1,263, 1,259) | 31 | 24,297 | (27,338, 27,321) |
| 14 | 1,263 | (1,725, 1,716) | 32 | 27,410 | (30,279, 30,156) |
| 15 | 1,779 | (2,398, 2,375) | 33 | 30,279 | (34,747, 34,655) |
| 16 | 2,398 | (2,866, 2,853) | 34 | 34,783 | — |
| 17 | 2,866 | (3,501, 3,495) |  |  |  |

The diagonal starts `0 1 1 2 1 2 3 3 1 2 3 3 4 4 4 4 1`. At coordinate 34,747, color 33 reaches the off-diagonal cell with $y=34{,}655$. It takes another 36 columns before the diagonal first reaches 34. The complete counts by color and the first 64 diagonal values are in [results.txt](results.txt).

## Symmetry, binary structure, and the remaining implication

**Symmetry.** All three predecessor cells at side $d$ have smaller coordinate sum. Induct on that sum. Transposition exchanges the first two predecessors and transposes the third, so both target cells have identical forbidden sets and identical mex. The same induction proves uniqueness for the arbitrary function satisfying `IsT` in [statement.lean](statement.lean). Finitely many sides forbid finitely many colors, so the natural-number infimum in that statement is the mex.

**Zero set.** Write $e=x\mathbin{\&}y$. When $e>0$, subtracting $e$ clears precisely the shared bits in each coordinate. The other three corners at side $e$ therefore all have bitwise AND zero. When $e=0$, subtraction of any allowed $d$ toggles bit $v_2(d)$ in each coordinate. Of the four corners, exactly one has that bit set in both coordinates, and it is a predecessor. Induction on $x+y$ gives $T(x,y)=0\iff x\mathbin{\&}y=0$. In particular every strict off-diagonal cell in column $2^a$ is zero. [OEIS zero-set argument](https://oeis.org/A401735)

**Diagonal.** By symmetry, putting $k=n-d$ reduces the diagonal recurrence to

$$
D(n)=\operatorname{mex}\{D(k): k<n,\ T(n,k)=D(k)\}.
$$

Every smaller color has an earlier diagonal witness. Hence the diagonal records increase by one. For $p=2^a$, all $T(p,k)$ with $k<p$ vanish, so $D(p)=1$. Conversely, for any $n>0$ take $p=2^{v_2(n)}$. For $1\le d\le p$, the bit of weight $p$ is clear in $n-d$, so $T(n-d,p)=0$. Side $p$ forbids zero at $(n,p)$, giving $T(n,p)=1$. If $p<n$, the diagonal recurrence with $k=p$ forbids 1, and $k=0$ forbids 0. Thus $D(n)=1$ precisely at positive powers of two. [A401736](https://oeis.org/A401736)

**Why the diagonal recurrence is insufficient.** If $o_c$ is the column of the first off-diagonal occurrence, the witness for $c$ at $D(r_{c+1})=c+1$ proves $o_c\le r_{c+1}$ whenever $r_{c+1}$ exists. By the no-skips property on the diagonal, the conjecture is equivalent to the existence of $r_c<o_c$ for every occurring off-diagonal color. At a general target $(x,y)$, a witness places the smaller color at $(x-d,y-d)$, on the line of displacement $x-y$. This proves a no-skips property along *each* such line. It supplies no diagonal witness when $x-y>0$.

The first cells also rule out several stronger formulas.

- $(6,5)$ and $(7,4)$ both have AND 4 and XOR 3, but their colors are 2 and 1. Even the pair (AND, XOR) fails to determine the color.
- Both $T(1,1)$ and $T(3,2)$ equal 1. Doubling both coordinates gives $T(2,2)=1$ and $T(6,4)=2$. No rule $T(2x,2y)=f(T(x,y))$ works.
- $T(24,17)=3$ while $D(24)=D(17)=2$. Also $T(15,11)=4$ while the diagonal maximum through 11 is 3. Including the earlier diagonal at 12 gives the required bound at $(15,11)$.

## A recursive bound and the infinite strip

Let $F(h)=\max\{T(x,y):x\ge0,\ 0\le y\le h\}$. It exists because $T(x,y)\le y$, as each smaller color requires a distinct side.

**Lemma.** $F(h+1)\le F(h)+1$ and $F(h+3)\le F(h)+2$.

For the first inequality, a positive color $c$ in the new row has a lower-row witness of color $c-1$. For the second, put $m=F(h)$. If the maximum rose by three in three rows, a cell $(x,h+3)$ of color $m+3$ would need a square forbidding $m+2$. The first inequality bounds all rows through $h+1$ by $m+1$, so only side 1 can witness $m+2$. In particular, $(x,h+2)$ and $(x-1,h+2)$ both have color $m+2$. At $(x,h+2)$ a witness for $m+1$ must also use side 1, since every row through $h$ is bounded by $m$. This requires $(x-1,h+2)$ to have color $m+1$, a contradiction.

Iterating from $F(0)=0$ gives the unconditional bound $T(x,y)\le\lceil 2\min(x,y)/3\rceil$ by symmetry.

**Finite certificate for $F(153)=9$.** The strip program evaluated the mex recurrence directly through column 91,578,046, without using transposition or the zero-set formula. It compared all 154 entries of each of 153 consecutive columns starting at 71,917,094 against those 19,660,800 columns later. Every entry matched. Once the column index is at least 153, the previous 153 columns determine the next column, filled from row 0 upward. Equality of the two windows therefore propagates forever. The largest color in the computed prefix and one period was 9, attained at $(118,118)$. Row 128 reaches its maximum of 7 for the first time at column 1,414,140. The per-row maxima and first attaining columns are in [results.txt](results.txt). [Period data](https://oeis.org/A399521/b399521.txt) · [Preperiod data](https://oeis.org/A401738/b401738.txt)

Applying the three-row lemma twelve times gives $F(189)\le9+24=33$, and the one-row lemma gives $F(190)\le34$. For $x>36{,}000$, the earlier diagonal contains $D(34{,}783)=34$. The finite square check covers $x\le36{,}000$. This proves the stated infinite-strip result.

## Evaluation and reproduction

The evaluator adapts the reversed row and antidiagonal masks from the A401737 program. It reuses the masks for each positive color and keeps unassigned cells in 64-bit words. In column $x$, after admitting $(x,j)$ for that color, it blocks every later $t\le x$ for which both $(x+j-t,j)$ and $(x+j-t,t)$ have the color. Those two cells are exactly the other corners at side $t-j$. A reversed row mask and an antidiagonal mask test 64 candidates at once. Installing both transposed positions before the test handles $t=x$. Processing $j$ in increasing order within each color implements the mex. [OEIS bitmask program](https://oeis.org/A401737)

The independent `--audit` pass reads the completed triangle and verifies the defining recurrence at every cell, including zeros. For displacement $h\ge0$, southwest corner $(h+j,j)$, and target $(h+t,t)$ with $j<t$, it intersects ordinary row masks for the two corners $(h+j,t)$ and $(h+t,j)$. For each color $c$, it demands a witness at every cell labeled above $c$ and forbids a witness at every cell labeled $c$. This checks all 648,054,001 cells of the closed triangle. Transposition covers the opposite triangle. A separate Python evaluator, using sets and the original recurrence on ordered pairs, checks the square through 256. Its online check matched all 10,011 published A401735 array entries and all 34 published A401737 record positions.

Use a C++20 compiler and Python 3. With GCC 13.3 and four audit threads, the full square evaluation and audit took 309 seconds and peaked at 1.82 GiB. OpenMP parallelizes the audit. The final optional online comparison uses `curl`.

```sh
g++ -O3 -march=native -std=c++20 -fopenmp scan_a401735.cpp -o scan_a401735
g++ -O3 -march=native -std=c++20 certify_strip.cpp -o certify_strip
OMP_NUM_THREADS=4 ./scan_a401735 36000 --audit > results.txt
./certify_strip 153 71917094 19660800 >> results.txt
python3 verify_a401735.py --oeis-records results.txt >> results.txt
```

For a quick offline check, run `./scan_a401735 3000 --audit` and `python3 verify_a401735.py`. A second integer argument such as `./scan_a401735 64 64` prints every value in the indicated triangular prefix. The saved results use inclusive coordinates throughout. No Lean proof file was produced.

# Zero-free disks for minimum bipartite matching costs

The exact transforms for all requested cases have zero numerator roots in the closed disk of radius $R=mn/k$. A symbolic computation also gives a uniform certificate for each $k=4,5,6,7,8$, valid for **every** pair of integers $m,n\ge k$. A separate search checked 993 triples, including perfect matchings up to size 40. For the 40-by-40 perfect matching, the smallest zero modulus lies strictly between 40.019 and 40.020. Together with the known cases through $k=3$, this rules out a counterexample with $k\le8$. The unrestricted conjecture remains unresolved.

## Exact transforms and roots

Each row gives a reduced fraction $F(z)=P(z)/Q(z)$. The root column lists all zeros of its meromorphic continuation, with a conjugate pair written using $\pm$. All listed roots are simple. The cubics in the numerator column specify the algebraic roots exactly. Decimal locations are rounded here, and the run log gives enclosing intervals. [Run log](results.txt)

| $(k,m,n)$ | $P(z)$ | $Q(z)$ | $R$ | Numerator roots |
|---|---|---|---:|---|
| $(1,m,n)$ | $mn$ | $mn-z$ | $mn$ | none |
| $(2,2,2)$ | $2(4-z)$ | $(2-z)^3$ | 2 | 4 |
| $(2,2,3)$ | $6(6-z)$ | $(3-z)^2(4-z)$ | 3 | 6 |
| $(2,3,3)$ | $36(9-z)$ | $(9-2z)(6-z)^2$ | 4.5 | 9 |
| $(3,3,3)$ | $6(162-90z+16z^2-z^3)$ | $(3-z)^5(4-z)$ | 3 | $3.50850148, 6.24574926\pm2.67659768i$ |
| $(2,2,4)$ | $12(8-z)$ | $(4-z)^2(6-z)$ | 4 | 8 |
| $(2,3,4)$ | $36(12-z)$ | $(6-z)(8-z)(9-z)$ | 6 | 12 |
| $(3,3,4)$ | $24(864-348z+45z^2-2z^3)$ | $(4-z)^3(9-2z)(6-z)^2$ | 4 | $4.97930093, 8.76034954\pm3.16471845i$ |
| $(2,4,4)$ | $72(16-z)$ | $(8-z)(12-z)^2$ | 8 | 16 |

For every $m,n\ge2$, the $k=2$ rows are specializations of

$$
F_{2,m,n}(z)=\frac{1-z/(mn)}
{(1-2z/(mn))(1-z/((m-1)n))(1-z/(m(n-1)))}.
$$

Its unique zero is exactly $2R=mn$. [Wästlund, §4.3](https://arxiv.org/html/2602.07563v1#S4.SS3)

Two cases follow directly from the distribution. For $k=1$, the survival probability of the least edge is $e^{-mn t}$ for $t\ge0$. For the 2-by-2 perfect matching, the diagonal and off-diagonal sums use disjoint edges. Each sum has survival probability $(1+t)e^{-t}$, so their minimum has survival probability $(1+t)^2e^{-2t}$. Integrating its density gives $2/(2-z)^2+4/(2-z)^3$, as in the table.

Edge order alone does not determine the optimal matching. For example, the matrices with rows $(1,3),(4,5)$ and $(1,3),(4,7)$ have the same strict entry order. Their optimal matchings are the diagonal and the off-diagonal, respectively.

## From the Lean integral to an exact rational function

For the admissible parameters in `statement.lean`, the embeddings enumerate a finite nonempty set of matchings. Each edge occurs in the same fraction $k/(mn)$ of enumerations. The minimum cost $C$ is at most the average matching cost, so $0\le C\le\sum a_{ij}/R$ on the integration region. For $\operatorname{Re}z<R$, the absolute integrand is bounded by $\exp[-(1-\max(\operatorname{Re}z,0)/R)\sum a_{ij}]$, which is integrable. The rational transform therefore agrees with the defining expectation throughout the conjectured disk. The positive boundary point $R$ is a pole. Indeed, $C\ge k\min a_{ij}$, and the latter variable is exponential of rate $R$.

Wästlund expresses the MGF as the final entry $L_{k,k}$ of a triangular recurrence. The implementation clears its linear denominators in each triangular state before adding polynomials. Proposition 9 gives an unreduced denominator and numerator degree

$$
 Q_0(z)=\prod_{i,j\ge0,\ i+j<k}\big((m-i)(n-j)-(k-i-j)z\big),
 \qquad d=\deg(Q_0F)=\binom{k}{2}.
$$

The denominator degree is $d+k=\binom{k+1}{2}\le mn$. Its factors have positive real roots at least $R$, since $k(m-i)(n-j)-mn(k-i-j)=in(m-k)+jm(n-k)+kij\ge0$. Cancelling the polynomial gcd gives the fractions in the table. [Wästlund, Theorem 8, Proposition 9 and equation (41)](https://arxiv.org/html/2602.07563v1#S4)

The code evaluates the original ghost recurrence in exact rational arithmetic at $z=0,-1,\ldots,-d$, multiplies each value by $Q_0(z)$, and interpolates. Those $d+1$ values uniquely determine the numerator. For every requested numerical example, the two implementations agree coefficient by coefficient. The checks also include $F(0)=1$, transposition symmetry, and the independent mean $F'(0)=\sum_{i+j<k}1/((m-i)(n-j))$, with nonnegative indices. [Implementation](matching.py) · [Linusson and Wästlund on the Coppersmith–Sorkin formula](https://arxiv.org/abs/math/0303214)

There is a sign and normalization issue in the displayed cubic in §4.3 of arXiv v1. With the unnormalized denominator of equation (36), the recurrence gives the following identity in the polynomial ring $\mathbb Z[m,n,z]$, where $(a)_3=a(a-1)(a-2)$.

$$
 Q_0(z) F_{3,m,n}(z)
 = (m)_3(n)_3\big[(mn-2z)((m-1)n-z)(m(n-1)-z)-z^2\big].
$$

The product in brackets has cubic coefficient $-2$. Equations (37)–(38) display a plus sign in the expanded cubic, and the common prefactor is needed for $F(0)=1$ with (36). Using the factored product preserves the paper's comparison by $z^2$ and reproduces its 3-by-3 example in equation (10). The script checks the identity symbolically. [Wästlund, §4.3](https://arxiv.org/html/2602.07563v1#S4.SS3)

## Uniform certificates for fixed matching size

Fix $k$, put $u=m-k, v=n-k$, and form $A(s)$ from the exact numerator by substituting $z=Rs$, clearing scalar denominators and dividing out the gcd of its coefficients in $\mathbb Z[u,v]$. The removed factor never vanishes for $u,v\ge0$ because it divides the positive constant-in-$s$ coefficient $k^d Q_0(0)$. The coefficients of $A$ thus extend continuously across the entire real quadrant, including its axes.

To exclude a root on the unit circle, form

$$
 H(w)=(w+1)^d A\big((w-1)/(w+1)\big)=E(w^2)+wO(w^2).
$$

The points $s=-1,1$ give $A(-1),A(1)$. Every other circle point corresponds to $w=iy$ for real $y\ne0$. A root there would require both $E(-y^2)=0$ and $O(-y^2)=0$. It therefore suffices to show that $A(-1)$, $A(1)$ and $S(u,v)=\operatorname{Res}_t(E(t),O(t))$ are nonzero on the quadrant.

For each row below, after an overall choice of sign for $S$, **every nonzero monomial coefficient of each of the three polynomials is positive, including its constant coefficient**. These are exact integer sign checks. The table gives the bidegree and support size of the resultant. The log also records the smallest nonzero integer coefficient of each polynomial, after dividing the signed resultant by its integer content. [Certificate code](family_certificate.py) · [Integer checks](results.txt)

| $k$ | Degree of $A$ | Bidegree of signed resultant | Positive coefficients in resultant |
|---:|---:|---:|---:|
| 4 | 6 | $(15,15)$ | 256 |
| 5 | 10 | $(54,54)$ | 3,025 |
| 6 | 15 | $(140,140)$ | 19,881 |
| 7 | 21 | $(300,300)$ | 90,601 |
| 8 | 28 | $(567,567)$ | 322,624 |

For the larger rows, the script reconstructs the **whole resultant polynomial** from integer specializations. If each coefficient of $H$ has degree at most $b$ in each parameter, the Sylvester determinant bounds each degree of $S$ by $D=b(\deg E+\deg O)=b(d-1)$. Interpolation on $\{0,\ldots,D\}^2$ is therefore exact. The code verifies symmetry before using a triangular grid, checks the specialized degrees, and evaluates the reconstructed polynomial at an additional point. Direct elimination and interpolation also give matching resultant summaries at $k=5,6$.

At $u=v=0$ the script certifies zero interior roots by Schur reduction. For real $f(s)=\sum_{j=0}^h c_j s^j$ with $|c_0|>|c_h|$, the reduction $g(s)=c_0 f(s)-c_h s^h f(1/s)$ has smaller degree. On the unit circle, $s^h f(1/s)=s^h\overline{f(s)}$, so a boundary zero of $f$ would also be a boundary zero of $g$. If $g$ is zero-free on the closed disk, then $f$ is nonzero on the circle, where the reciprocal polynomial has modulus $|f|$. Rouché's theorem gives $f$ and $g$ the same interior count. Iteration down to a nonzero constant proves the base case. Along a line segment from $(0,0)$ to any $(u,v)$ in the quadrant, the winding number of $A$ on the circle stays constant by the three sign checks above. It follows that the numerator is zero-free on the closed disk for each listed $k$ and every admissible $m,n$.

## Larger-instance root hunt

The search covered all 969 triples $4\le k\le m\le n\le20$, and 24 additional triples. For each $k\in\{21,24,28,32,36,40\}$, the four shapes were $(m,n)=(k,k),(k,k+1),(k,2k),(k+3,k+9)$. All 993 reduced numerators have zero roots on or inside their target circle. These shapes extend the paper's systematic computation through $n=15$. [Wästlund, §4.2](https://arxiv.org/html/2602.07563v1#S4.SS2)

For each case, start with $p(s)=P(Rs)$. Write $p(s)=e(s^2)+s\,o(s^2)$. One Graeffe step gives $g(t)=e(t)^2-t\,o(t)^2$, whose roots are the squares of the previous roots, with multiplicities. This preserves the count in the unit disk. Once the absolute value of the constant coefficient strictly exceeds the sum of absolute values of all other coefficients, Rouché's theorem certifies zero roots on or inside the circle. The script uses outward-rounded real balls and increases precision until the strict inequality holds. It also tests other dominant coefficients, which would certify a positive interior count. [Search script](hunt.py)

For $(40,40,40)$, the numerator has degree 780. At radius 40.019 the constant term dominates after 13 Graeffe steps at 8,192-bit precision. Exact rational substitution gives $P(40.019)>0>P(40.020)$. Thus the lower bound applies to **all complex roots**, and a positive real root supplies the upper bound.

## Related literature and scope

- Wästlund proves the disk result for every $k\le3$, and Proposition 16 leaves at most finitely many exceptional integer pairs for each fixed $k$. The paper also illustrates the 190 numerator zeros for $k=m=n=20$. [Wästlund, §§4.2–4.4](https://arxiv.org/html/2602.07563v1#S4.SS2)
- Alm and Sorkin computed assignment-cost Laplace transforms in small cases, including $k\le4$. The earlier expected-cost formulas give a separate test of the linear Taylor coefficient. [Alm and Sorkin](https://doi.org/10.1017/S0963548302005114) · [Linusson and Wästlund](https://arxiv.org/abs/math/0303214)
- Barvinok and Regts study complex-weighted sums over solutions of sparse systems, including matching applications. Applying their zero-free estimates here would require a representation of the exponential moment of the random optimum in their partition-function model. The literature search did not locate such a reduction or a proof for unrestricted $k$. [Barvinok and Regts](https://arxiv.org/abs/1706.05423)

The certificate requires a separate resultant sign check for every matching size. A proof uniform in $k$, or a triple with a verified interior zero, is still needed to settle the Lean statement. No Lean proof file was created.

## Reproduction

The run used Python 3.12 and `python-flint==0.9.0`. In an activated Python environment, the following commands install the dependency and reproduce the full run or individual cases. [FLINT polynomial root enclosures](https://python-flint.readthedocs.io/en/latest/fmpz_poly.html#flint.fmpz_poly.complex_roots)

```bash
python3 -m pip install python-flint==0.9.0
python3 hunt.py > results.txt
python3 hunt.py --case 3 3 4
python3 family_certificate.py 4 5 6 7 8
```

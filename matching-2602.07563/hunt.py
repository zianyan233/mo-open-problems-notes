"""Reproduce the exact matching transforms, root enclosures, and disk searches."""

import argparse
from collections import Counter
from fractions import Fraction

from flint import arb, arb_poly, ctx, fmpq, fmpq_poly, fmpz_mpoly_ctx, fmpz_poly

from family_certificate import boundary_certificate, schur_outside
from matching import (cleared_transform, denominator_at, exact_transform,
                      interpolated_numerator)


REQUESTED = [(2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3),
             (2, 2, 4), (2, 3, 4), (3, 3, 4), (2, 4, 4)]


def scaled(p, radius):
    a, b = radius.as_integer_ratio()
    d = p.degree()
    return [p[j] * a**j * b**(d - j) for j in range(d + 1)]


def pellet_count(p, radius):
    """Count roots in the disk by dominant coefficient after Graeffe squaring."""
    c = scaled(p, radius)
    for precision in (128, 512, 2048, 8192, 32768):
        with ctx.workprec(precision):
            coeff = [arb(x) / arb(c[0]) for x in c]
            for iteration in range(20):
                if abs(coeff[0]) > sum(abs(x) for x in coeff[1:]):
                    return 0, iteration, precision
                # Any strictly dominant coefficient gives a rigorous count.
                j = max(range(len(coeff)), key=lambda i: abs(coeff[i]).mid())
                if j and abs(coeff[j]) > sum(abs(x) for i, x in enumerate(coeff) if i != j):
                    return j, iteration, precision
                even, odd = arb_poly(coeff[::2]), arb_poly(coeff[1::2])
                coeff = (even * even - (odd * odd).left_shift(1)).coeffs()
                if any(not x.is_finite() for x in coeff):
                    break
    raise ArithmeticError(f"disk count inconclusive at radius {radius}")


def polynomial(p):
    terms = []
    for j, value in enumerate(p):
        if not value:
            continue
        value = int(value)
        sign = "-" if value < 0 else "+"
        v = abs(value)
        variable = ("z" if j == 1 else f"z^{j}") if j else ""
        scalar = str(v) if v != 1 or not variable else ""
        term = scalar + ("*" if scalar and variable else "") + variable
        terms.append((sign, term))
    return "".join((("-" if s == "-" else "") if i == 0 else f" {s} ") + t
                   for i, (s, t) in enumerate(terms))


def factored_denominator(q):
    const, factors = q.factor()
    pieces = []
    for factor, multiplicity in sorted(factors, key=lambda pair: Fraction(-int(pair[0][0]), int(pair[0][1]))):
        assert factor.degree() == 1
        if factor[0] < 0:
            factor = -factor
            const *= (-1)**multiplicity
        pieces.append(f"({polynomial(factor)})" + (f"^{multiplicity}" if multiplicity > 1 else ""))
    if const != 1:
        pieces.insert(0, str(const))
    return "*".join(pieces)


def check_case(k, m, n):
    z = fmpz_poly([0, 1])
    p, q = exact_transform(k, m, n)
    raw_p, raw_q = cleared_transform(k, m, n, z)
    assert p[0] == q[0] and raw_q == denominator_at(k, m, n, z)
    assert interpolated_numerator(k, m, n) == raw_p
    assert (p, q) == exact_transform(k, n, m)
    radius = Fraction(m * n, k)
    mean = sum(Fraction(1, (m-i)*(n-j)) for i in range(k) for j in range(k-i))
    assert Fraction(int(p[1] - q[1]), int(q[0])) == mean
    count, _, _ = pellet_count(p, radius)
    assert schur_outside(scaled(p, radius)) == (count == 0)
    print(f"(k,m,n) = {(k,m,n)}, R = {radius}, mean = {mean}")
    print(f"  P(z) = {polynomial(p)}")
    print(f"  Q(z) = {factored_denominator(q)}")
    with ctx.workprec(128):
        roots = p.complex_roots()
        assert sum(mult for _, mult in roots) == p.degree()
        R = arb(radius.numerator) / radius.denominator
        inside = 0
        for root, mult in roots:
            assert abs(root) < R or abs(root) > R
            if abs(root) < R:
                inside += mult
            print(f"  root = {root.str(16)}, multiplicity = {mult}")
        assert inside == count
    print(f"  numerator roots in closed disk = {count} (exact Schur and certified Pellet tests)")


def scan(cases):
    counts = Counter()
    iterations = Counter()
    precisions = Counter()
    hits = []
    for k, m, n in cases:
        p, _ = exact_transform(k, m, n)
        count, it, prec = pellet_count(p, Fraction(m * n, k))
        counts[count] += 1
        iterations[it] += 1
        precisions[prec] += 1
        if count:
            hits.append((k, m, n, count))
    print(f"  cases by number of interior roots = {dict(sorted(counts.items()))}")
    print(f"  cases by Graeffe iterations = {dict(sorted(iterations.items()))}")
    print(f"  cases by working precision in bits = {dict(sorted(precisions.items()))}")
    print(f"  positive counts = {hits}")


def symbolic_checks():
    ring = fmpz_mpoly_ctx.get(("m", "n", "z"))
    m, n, z = ring.gens()
    p, _ = cleared_transform(2, m, n, z)
    assert p == m*(m-1)*n*(n-1)*(m*n-z)
    p, _ = cleared_transform(3, m, n, z)
    product = (m*n - 2*z) * ((m-1)*n - z) * (m*(n-1) - z)
    assert p == m*(m-1)*(m-2)*n*(n-1)*(n-2) * (product - z*z)
    print("k=3 symbolic identity: with Q from (36), P=(m)_3*(n)_3*"
          "[(mn-2z)((m-1)n-z)(m(n-1)-z)-z^2], falling factorials.")


def near_boundary_example():
    p, _ = exact_transform(40, 40, 40)
    lower = Fraction(40019, 1000)
    upper = Fraction(40020, 1000)
    count, it, prec = pellet_count(p, lower)
    assert count == 0
    polynomial = fmpq_poly(p)
    assert polynomial(fmpq(*lower.as_integer_ratio())) > 0
    assert polynomial(fmpq(*upper.as_integer_ratio())) < 0
    print(f"  Closed disk of radius {lower}: 0 roots ({it} Graeffe steps, {prec} bits).")
    print("  P(40.019) > 0 and P(40.020) < 0 by exact rational evaluation.")
    print("  40.019 < minimum zero modulus < 40.020. A real zero lies in that interval.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, nargs=3, metavar=("K", "M", "N"))
    args = parser.parse_args()
    if args.case:
        check_case(*args.case)
        return
    # Check the detector on known nonzero counts, including nonreal roots.
    assert pellet_count(fmpz_poly([1, 0, 4]), Fraction(1))[0] == 2
    assert pellet_count(fmpz_poly([2, -5, 2]), Fraction(1))[0] == 1
    print("Exact transforms; conventions F=P/Q and R=mn/k.")
    print("k=1, all m,n >= 1: F(z)=mn/(mn-z), pole mn, no numerator roots.")
    for n in (1, 4, 23):
        p, q = exact_transform(1, 7, n)
        assert (p, q) == (fmpz_poly([7*n]), fmpz_poly([7*n, -1]))
    symbolic_checks()
    for example in REQUESTED:
        check_case(*example)
    # Separate check from the underlying probability law:
    # the disjoint matchings of K_2,2 give independent Gamma(2,1) sums.
    p, q = exact_transform(2, 2, 2)
    z = fmpz_poly([0, 1])
    assert p * (2-z)**3 == q * (8-2*z)
    print("\nAdditional exact example")
    check_case(4, 4, 4)
    print("\nUniform fixed-k boundary certificates over m,n >= k")
    print("Entries are (bidegree in m-k,n-k, number of terms, smallest nonzero coefficient).")
    for k in (4, 5, 6, 7, 8):
        print(f"  k={k}: P(-R), P(R), signed primitive resultant = {boundary_certificate(k)}", flush=True)
    print("\nRectangular grid: all 4 <= k <= m <= n <= 20", flush=True)
    scan((k,m,n) for n in range(4,21) for m in range(4,n+1) for k in range(4,m+1))
    print("\nLarger cases: k in {21,24,28,32,36,40}, (m,n) = (k,k),(k,k+1),(k,2k),(k+3,k+9)", flush=True)
    scan((k,m,n) for k in (21,24,28,32,36,40) for m,n in ((k,k),(k,k+1),(k,2*k),(k+3,k+9)))

    print("\nNear-boundary example (40,40,40)")
    near_boundary_example()


if __name__ == "__main__":
    main()

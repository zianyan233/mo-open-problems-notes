"""Uniform fixed-k disk certificates via exclusion of unit-circle crossings."""

from functools import reduce
from math import comb, factorial, gcd

from flint import fmpz_mpoly_ctx, fmpz_poly

from matching import cleared_transform, interpolated_numerator


def scaled_coefficients(k):
    """Coefficients of a primitive positive multiple of P(m*n*s/k)."""
    xyz = fmpz_mpoly_ctx.get(("u", "v", "z"))
    uv = fmpz_mpoly_ctx.get(("u", "v"))
    u, v, z = xyz.gens()
    p, _ = cleared_transform(k, k + u, k + v, z)
    d = k * (k - 1) // 2
    groups = [{} for _ in range(d + 1)]
    for (a, b, h), value in p.terms():
        groups[h][a, b] = value
    u, v = uv.gens()
    mn = (k + u) * (k + v)
    polys = [uv.from_dict(g) * mn**j * k**(d - j) for j, g in enumerate(groups)]
    content = reduce(lambda a, b: a.gcd(b), polys)
    polys = [p // content for p in polys]
    if polys[0](0, 0) < 0:
        polys = [-p for p in polys]
    # The discarded content cannot vanish in the quadrant: the input constant
    # coefficient is k^d Q(0), a positive product there.
    return polys


def positive_summary(p):
    """A positive constant and nonnegative coefficients certify the quadrant."""
    coefficients = p.coeffs()
    if not coefficients or min(coefficients) <= 0 or p(0, 0) <= 0:
        raise ArithmeticError("coefficient-positivity certificate unavailable")
    return (tuple(map(int, p.degrees())), len(coefficients), int(min(coefficients)))


def boundary_certificate(k):
    if k < 3:
        raise ValueError("family resultant certificate requires k >= 3")
    a = scaled_coefficients(k)
    d = len(a) - 1
    uv = a[0].context()
    # H(w) = (w+1)^d P(R*(w-1)/(w+1)), up to the same positive scale.
    w = fmpz_poly([0, 1])
    h = [uv.constant(0) for _ in a]
    for j, coeff in enumerate(a):
        term = (w - 1)**j * (w + 1)**(d - j)
        for i, v in enumerate(term):
            h[i] += coeff * v
    assert h[0] == sum((-1)**j * p for j, p in enumerate(a))
    assert h[d] == sum(a)
    endpoint_minus = positive_summary(h[0])
    endpoint_plus = positive_summary(h[-1])
    # E(w^2)+w*O(w^2)=H(w); an imaginary root away from zero
    # gives a common zero of E and O (their coefficients are real).
    if k <= 5:
        resultant = direct_resultant_summary(h)
        if k == 5:
            assert resultant == interpolated_resultant_summary(h)
    else:
        resultant = interpolated_resultant_summary(h)
    # Anchor the parameter homotopy by exact Schur reduction at m=n=k.
    assert schur_outside([p(0, 0) for p in a])
    # At a rectangular specialization, also check against direct rational
    # ghost values and degree-bounded interpolation in z.
    m, n = k + 1, k + 3
    p = interpolated_numerator(k, m, n)
    for j, coeff in enumerate(a):
        assert coeff(1, 3) * p[0] * k**j == a[0](1, 3) * p[j] * (m*n)**j
    return endpoint_minus, endpoint_plus, resultant


def direct_resultant_summary(h):
    uv = h[0].context()
    uvt = fmpz_mpoly_ctx.get(("u", "v", "t"))

    def by_parity(parity):
        return uvt.from_dict({(x, y, i): c for i, p in enumerate(h[parity::2])
                              for (x, y), c in p.terms()})

    res = by_parity(0).resultant(by_parity(1), "t").project_to_context(uv)
    if res(0, 0) < 0:
        res = -res
    _, res = res.primitive()
    return positive_summary(res)


def integer_interpolator(degree):
    """Lagrange interpolation at 0,...,degree, with integer-polynomial output."""
    x = fmpz_poly([0, 1])
    levels = [[x - i for i in range(degree + 1)]]
    # Each node stores the product of (x-i) over the leaves it contains.
    while len(levels[-1]) > 1:
        nodes = levels[-1]
        levels.append([nodes[i] * nodes[i+1] if i+1 < len(nodes) else nodes[i]
                       for i in range(0, len(nodes), 2)])
    weights = [(-1)**(degree-i) * comb(degree, i) for i in range(degree+1)]
    denominator = factorial(degree)

    def interpolate(values):
        sums = [fmpz_poly([w*v]) for w, v in zip(weights, values, strict=True)]
        for nodes in levels[:-1]:
            sums = [sums[i]*nodes[i+1] + sums[i+1]*nodes[i]
                    if i+1 < len(sums) else sums[i] for i in range(0, len(sums), 2)]
        polynomial, remainder = divmod(sums[0], denominator)
        assert remainder == 0
        return polynomial
    return interpolate


def interpolated_resultant_summary(h):
    """Compute every integer coefficient of Res(E,O) by tensor interpolation."""
    d = len(h) - 1
    # Homogeneity of the Sylvester determinant in each polynomial's
    # coefficients gives at most (deg E + deg O) * b in each parameter.
    b = max(max(map(int, p.degrees())) for p in h)
    bound = (d - 1) * b
    size = bound + 1
    grouped = []
    for p in h:
        terms = p.to_dict()
        assert all(terms.get((y, x)) == c for (x, y), c in terms.items())
        dx, dy = map(int, p.degrees())
        grouped.append([fmpz_poly([terms.get((x,y), 0) for x in range(dx+1)])
                        for y in range(dy+1)])

    def specialize_first(u):
        return [fmpz_poly([col(u) for col in by_v]) for by_v in grouped]

    def scalar_resultant(at_u, v):
        values = [p(v) for p in at_u]
        even = fmpz_poly(values[::2])
        odd = fmpz_poly(values[1::2])
        assert even.degree() == d//2 and odd.degree() == (d-1)//2
        return even.resultant(odd)

    samples = [[None] * size for _ in range(size)]
    for u in range(size):
        at_u = specialize_first(u)
        for v in range(u+1):
            value = scalar_resultant(at_u, v)
            samples[u][v] = samples[v][u] = value

    interpolate = integer_interpolator(bound)
    for u in range(size):
        samples[u] = interpolate(samples[u])
    # coeffs[j] is the coefficient of v^j, a polynomial in u.
    coeffs = [interpolate([p[j] for p in samples]) for j in range(size)]
    del samples
    test = fmpz_poly([p(size) for p in coeffs])
    assert test(size+1) == scalar_resultant(specialize_first(size), size+1)

    content = reduce(gcd, (p.content() for p in coeffs))
    sign = 1 if coeffs[0][0] > 0 else -1
    assert coeffs[0][0] != 0
    minimum = None
    count = 0
    for p in coeffs:
        for c in p:
            if c:
                signed = sign * c
                if signed <= 0:
                    raise ArithmeticError("mixed coefficient signs in resultant")
                minimum = signed if minimum is None else min(minimum, signed)
                count += 1
    degrees = (max(p.degree() for p in coeffs), max(j for j,p in enumerate(coeffs) if p))
    return degrees, count, int(minimum // content)


def schur_outside(coeffs):
    """Check that all roots are strictly outside the unit circle, exactly."""
    while len(coeffs) > 1:
        first, last = coeffs[0], coeffs[-1]
        if abs(first) <= abs(last):
            return False
        reduced = [first * a - last * b for a, b in zip(coeffs, reversed(coeffs))]
        reduced.pop()
        while len(reduced) > 1 and reduced[-1] == 0:
            reduced.pop()
        content = reduce(gcd, reduced)
        coeffs = [a // content for a in reduced]
    return coeffs[0] != 0


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="+")
    for k in parser.parse_args().k:
        print(f"k={k}: P(-R), P(R), primitive signed resultant "
              f"(bidegree, terms, minimum coefficient) = {boundary_certificate(k)}", flush=True)

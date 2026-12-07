"""Exact MGF of the iid exponential bipartite k-matching cost (python-flint)."""

from fractions import Fraction
from math import prod

from flint import fmpz_poly


def cleared_transform(k, m, n, z):
    """Wästlund (41) with denominators cleared. Supports polynomial m,n,z."""
    one = 0 * z + 1
    previous = [one]
    columns = [one] * k
    denominator = one
    for i in range(1, k + 1):
        width = n - k + i
        row = one
        current = []
        left = 0 * z
        for j in range(i):
            # previous[j] is Q_{i-1,j} L_{i-1,j}. Here left is
            # Q_{i,j-1} L_{i,j-1} / width (zero at the left boundary).
            entry = row * previous[j]
            if j:
                entry += (m - j) * columns[j] * (
                    (i - j + 1) * z * left + row * previous[j - 1]
                )
            current.append(width * entry)
            left = entry
            factor = (m - j) * width - (i - j) * z
            row *= factor
            columns[j] *= factor
        current.append(z * left + row * previous[-1])
        denominator *= row
        previous = current
    return previous[-1], denominator


def exact_transform(k, m, n):
    if not 1 <= k <= min(m, n):
        raise ValueError("require 1 <= k <= min(m,n)")
    z = fmpz_poly([0, 1])
    p, q = cleared_transform(k, m, n, z)
    assert p.degree() == k * (k - 1) // 2 and q.degree() == k * (k + 1) // 2
    common = p.gcd(q)
    if common[0] < 0:
        common = -common
    return p // common, q // common


def ghost_value(k, m, n, z):
    """Evaluate (30)-(31) directly in rational arithmetic, without clearing."""
    z = Fraction(z)
    previous = [Fraction(1)]
    for size in range(1, k + 1):
        width = n - k + size
        current = [Fraction(0)] * (size + 2)
        for d in range(size, 0, -1):
            rows = m - size + d
            value = previous[d - 1] / rows + (d + 1) * z * current[d + 1] / width
            if d < size:
                value += previous[d]
            current[d] = value / (1 - d * z / (rows * width))
        current[0] = previous[0] + z * current[1] / width
        previous = current
    return previous[0]


def denominator_at(k, m, n, z):
    return prod((m - i) * (n - j) - (k - i - j) * z
                for i in range(k) for j in range(k - i))


def interpolated_numerator(k, m, n):
    """Recover Q(z)F(z) from its exact values at 0,-1,...,-binom(k,2)."""
    from flint import fmpq, fmpq_poly
    from math import factorial

    degree = k * (k - 1) // 2
    values = []
    for t in range(degree + 1):
        v = denominator_at(k, m, n, -t) * ghost_value(k, m, n, -t)
        values.append(fmpq(v.numerator, v.denominator))
    z = fmpq_poly([0, 1])
    numerator = fmpq_poly()
    basis = fmpq_poly([1])
    for j in range(degree + 1):
        numerator += values[0] * basis / factorial(j)
        values = [b - a for a, b in zip(values, values[1:])]
        basis *= -z - j
    assert numerator.denom() == 1
    return numerator.numer()

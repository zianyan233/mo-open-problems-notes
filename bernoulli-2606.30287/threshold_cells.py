#!/usr/bin/env python3
"""Exact chamber enumeration and polynomial certificates. Requires pplpy 0.9.0."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod

import ppl


@lru_cache(maxsize=8192)
def change_of_interval(m, lo, hi):
    # Column k of the transformation for p^k (1-p)^(m-k), under
    # p = (u+v*t)/(d+e*t), after multiplying by (d+e*t)^m.
    u, d = lo.as_integer_ratio()
    v, e = hi.as_integer_ratio()
    columns = []
    for k in range(m + 1):
        left = [comb(k, i) * u**(k-i) * v**i for i in range(k+1)]
        n = m - k
        right = [comb(n, j) * (d-u)**(n-j) * (e-v)**j for j in range(n+1)]
        columns.append([sum(left[i] * right[j-i]
                            for i in range(max(0, j-n), min(k, j)+1))
                        for j in range(m+1)])
    return tuple(zip(*columns))


def certificate(coeffs, lo, hi, depth=0):
    """Return number of subintervals proved, or 0 if the test is inconclusive."""
    rows = change_of_interval(len(coeffs)-1, lo, hi)
    transformed = [sum(a*b for a, b in zip(row, coeffs)) for row in rows]
    if min(transformed) >= 0:
        return 1
    if transformed[0] < 0 or transformed[-1] < 0 or depth == 12:
        return 0
    mid = (lo + hi) / 2
    a = certificate(coeffs, lo, mid, depth+1)
    b = certificate(coeffs, mid, hi, depth+1)
    return a+b if a and b else 0


def tail(counts, p):
    a, b = p.as_integer_ratio()
    m = len(counts)-1
    return F(sum(c * a**k * (b-a)**(m-k) for k, c in enumerate(counts)), b**m)


def projection(poly, p):
    a, b = poly.minimize(p), poly.maximize(p)
    return F(int(a['inf_n']), int(a['inf_d'])), F(int(b['sup_n']), int(b['sup_d']))


QUERIES = tuple(map(F, ['1/5', '1/4', '2/7', '3/10', '1/3']))


def enumerate_groups(groups, details=False):
    # Each variable is an individual weight of the specified multiplicity.
    g, m = len(groups), sum(groups)
    w = [ppl.Variable(i) for i in range(g)]
    p = ppl.Linear_Expression(ppl.Variable(g))
    poly = ppl.C_Polyhedron(g+1)
    poly.add_constraint(sum(n*x for n, x in zip(groups, w)) == 1)
    for a, b in zip(w, w[1:]):
        poly.add_constraint(a >= b)
    poly.add_constraint(w[-1] >= 0)
    poly.add_constraint(p >= 0)
    poly.add_constraint(3*p <= 1)
    included = ppl.Poly_Con_Relation.is_included()
    planes = []
    for pattern in product(*(range(n+1) for n in groups)):
        size = sum(pattern)
        expr = sum(a*x for a, x in zip(pattern, w)) - p
        multiplicity = prod(comb(n, a) for a, n in zip(pattern, groups))
        planes.append((size, expr >= 0, expr <= 0, expr < 0, multiplicity))

    # Process in descending cardinality; the rank counts are mutated and restored.
    planes.sort(key=lambda item: -item[0])
    counts = [0]*(m+1)
    losses = []
    stats = Counter()
    extrema = {q: [None, None, None] for q in QUERIES}
    rank_p = [0] + [comb(m-1, k-1) for k in range(1, m+1)]
    rank_one = [comb(m, k) for k in range(m+1)]

    def record(cell):
        lo, hi = projection(cell, p)
        assert lo < hi
        coeff = [c-d for c, d in zip(counts, rank_p)]
        pieces = certificate(coeff, lo, hi)
        if not pieces:
            raise ArithmeticError(f"base certificate failed: {groups} {lo} {hi} {counts}")
        stats['cells'] += 1
        stats['base_pieces'] += pieces
        if details and m <= 6:
            # Interior upper envelope candidate: union of floor(1/p) stars.
            for r in range(3, m):
                left, right = max(lo,F(1,r+1)), min(hi,F(1,r))
                if left >= right:
                    continue
                diff = [comb(m,k)-comb(m-r,k)-c for k,c in enumerate(counts)]
                if not certificate(diff,left,right):
                    stats['upper_inconclusive'] += 1
                stats['upper_tests'] += 1
        if not counts[1]:
            stats['light'] += 1
            strong = [256*a-3*b for a, b in zip(coeff, rank_one)]
            pieces = certificate(strong, lo, hi)
            stats['strong_pieces'] += pieces
            if not pieces:
                stats['strong_inconclusive'] += 1
        if not details:
            return
        for q in QUERIES:
            if not lo < q <= hi:
                continue
            if q == hi:
                # Exact NNC feasibility. At an upper projection endpoint every
                # losing subset and the smallest weight must still be strict.
                face = ppl.NNC_Polyhedron(cell)
                face.add_constraint(q.denominator*p == q.numerator)
                face.add_constraint(w[-1] > 0)
                for h in losses:
                    face.add_constraint(h)
                if face.is_empty():
                    continue
            prob = tail(counts, q)
            row = extrema[q]
            row[0] = prob if row[0] is None else min(row[0], prob)
            row[1] = prob if row[1] is None else max(row[1], prob)
            if counts[1] == 0:
                row[2] = prob if row[2] is None else min(row[2], prob)

    def visit(index, cell):
        if index == len(planes):
            record(cell)
            return
        size, win, lose, strict_loss, mult = planes[index]
        all_win = cell.relation_with(win).implies(included)
        all_lose = cell.relation_with(lose).implies(included)
        assert not (all_win and all_lose)
        if not all_lose:
            child = cell
            if not all_win:
                child = ppl.C_Polyhedron(cell)
                child.add_constraint(win)
            counts[size] += mult
            visit(index+1, child)
            counts[size] -= mult
        if not all_win:
            if not all_lose:
                cell.add_constraint(lose)
            losses.append(strict_loss)
            visit(index+1, cell)
            losses.pop()

    visit(0, poly)
    return stats, extrema


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['full', 'two'])
    parser.add_argument('m', nargs='+', type=int)
    args = parser.parse_args()
    for m in args.m:
        if args.mode == 'two':
            blocks = [(i, m-i) for i in range(1, m)]
        else:
            blocks = [(1,)*m]
        total = Counter()
        for groups in blocks:
            stats, extrema = enumerate_groups(groups, args.mode == 'full')
            total.update(stats)
            if args.mode == 'full':
                for q, (low, high, light) in extrema.items():
                    print(f"fixed m={m} p={q} min={low} max={high} light_min={light}")
        print(f"{args.mode} m={m} patterns={len(blocks)} cells={total['cells']} "
              f"light={total['light']} base_pieces={total['base_pieces']} "
              f"strong_pieces={total['strong_pieces']} "
              f"strong_inconclusive={total['strong_inconclusive']} "
              f"upper_tests={total['upper_tests']} upper_inconclusive={total['upper_inconclusive']}", flush=True)


if __name__ == '__main__':
    main()

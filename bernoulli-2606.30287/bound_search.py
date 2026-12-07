#!/usr/bin/env python3
"""Certify a whole region once its forced winning outcomes have sufficient mass."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb

import ppl
from threshold_cells import certificate


def masks(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits -= bit


def certify(m, lo, hi, bands=0):
    assert m >= 4 and F(1,m) <= lo < hi <= F(1,3)
    size = 1 << m
    universe = (1 << size)-1
    ranks = [0]*(m+1)
    below = [0]*size
    above = [0]*size
    for s in range(size):
        ranks[s.bit_count()] |= 1 << s
        # Bit m-1 is the heaviest weight. Moving a 1 to the right one position
        # (lower significance), or deleting the last bit, weakens a coalition.
        weaker = [s-1] if s & 1 else []
        for j in range(1,m):
            if (s >> (j-1)) & 3 == 2:
                weaker.append(s-(1 << (j-1)))
        below[s] = 1 << s
        for t in weaker:
            below[s] |= below[t]
    for s in reversed(range(size)):
        above[s] = 1 << s
        if not s & 1:
            above[s] |= above[s+1]
        for j in range(1,m):
            if (s >> (j-1)) & 3 == 1:
                above[s] |= above[s+(1 << (j-1))]

    w = [ppl.Variable(i) for i in range(m)]
    p = ppl.Variable(m)
    root = ppl.C_Polyhedron(m+1)
    root.add_constraint(sum(w) == 1)
    for a,b in zip(w,w[1:]):
        root.add_constraint(a <= b)
    root.add_constraint(w[0] >= 0)
    root.add_constraint(w[-1] <= p)
    root.add_constraint(lo.denominator*p >= lo.numerator)
    root.add_constraint(hi.denominator*p <= hi.numerator)
    expr = [sum(w[j] for j in range(m) if s & (1<<j))-p for s in range(size)]
    pos = [e >= 0 for e in expr]
    neg = [e <= 0 for e in expr]
    target = [3*comb(m,k) + (256*comb(m-1,k-1) if k else 0) for k in range(m+1)]

    @lru_cache(maxsize=65536)
    def winning_bits(weights, cutoff):
        if cutoff <= 0:
            return (1 << (1 << len(weights)))-1
        if sum(weights) < cutoff:
            return 0
        prefix = weights[:-1]
        without = winning_bits(prefix, cutoff)
        with_last = winning_bits(prefix, cutoff-weights[-1])
        return without | (with_last << (1 << len(prefix)))

    @lru_cache(maxsize=32768)
    def vertex(info):
        weights = info[:m]
        threshold, denom = info[m:]
        wins = winning_bits(weights, threshold)
        losses = universe ^ winning_bits(weights, threshold+1)
        return wins, losses, F(threshold, denom)

    stats = Counter()

    def visit(poly, depth):
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'],depth)
        wins = losses = universe
        lower, upper = hi, lo
        for v in poly.minimized_generators():
            assert v.is_point()
            info = tuple(int(c) for c in v.coefficients()) + (int(v.divisor()),)
            win, lose, vp = vertex(info)
            wins &= win
            losses &= lose
            lower, upper = min(lower,vp), max(upper,vp)
        assert lower < upper and not wins & losses
        co = [256*(wins&r).bit_count()-t for r,t in zip(ranks,target)]
        if certificate(co,lower,upper):
            stats['leaves'] += 1
            return
        unknown = universe ^ (wins|losses)
        if not unknown:
            raise ArithmeticError(f"uncertified complete chamber m={m}, {lower}..{upper}, {co}")
        def score(s):
            up = (above[s] & unknown).bit_count()
            down = (below[s] & unknown).bit_count()
            return min(up,down), up*down
        split = max(masks(unknown), key=score)
        child = ppl.C_Polyhedron(poly)
        child.add_constraint(pos[split])
        visit(child,depth+1)
        poly.add_constraint(neg[split])
        visit(poly,depth+1)

    cuts = [lo] + [F(i,bands) for i in range(1,bands) if lo < F(i,bands) < hi] + [hi]
    for left, right in zip(cuts, cuts[1:]):
        slab = ppl.C_Polyhedron(root)
        slab.add_constraint(left.denominator*p >= left.numerator)
        slab.add_constraint(right.denominator*p <= right.numerator)
        visit(slab,0)
    stats['slabs'] = len(cuts)-1
    assert stats['nodes']==2*stats['leaves']-stats['slabs']
    return stats


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('m',type=int)
    parser.add_argument('lo',nargs='?',type=F)
    parser.add_argument('hi',nargs='?',type=F,default=F(1,3))
    parser.add_argument('--bands',type=int,default=0)
    args = parser.parse_args()
    lo = args.lo or F(1,args.m)
    stats = certify(args.m,lo,args.hi,args.bands)
    print(f"bound m={args.m} lo={lo} hi={args.hi} nodes={stats['nodes']} "
          f"slabs={stats['slabs']} grid={args.bands} leaves={stats['leaves']} max_depth={stats['depth']} light_surplus=3/256")

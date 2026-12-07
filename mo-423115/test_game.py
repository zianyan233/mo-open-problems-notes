#!/usr/bin/env python3
"""Reproduce the MO-423115 experiments (Python 3.10+; standard library only).
Public entry points: minimax(items, k), reduced_value(items, k). Use exact
integer/Fraction coordinates. Both return Fraction. Indices are zero-based.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from heapq import nlargest
from math import lcm
from random import Random

SEED = 423115


def scaled(items):
    g = [(Q(a), Q(b)) for a, b in items]
    d = lcm(*(z.denominator for pair in g for z in pair))
    return tuple(tuple(z.numerator * (d // z.denominator) for z in p) for p in g), d


def check(g, k):
    if not isinstance(k, int) or not 0 <= 2*k <= len(g):
        raise ValueError("require integer k and 0 <= 2k <= n")


def oracle(g, k):
    """Unpruned subset DP, additive payoff to A. No move-order assumptions."""
    check(g, k)
    n = len(g)
    end = n - 2*k

    @cache
    def f(mask):
        left = mask.bit_count() - end
        if not left:
            return 0
        best = None
        moves = mask
        while moves:
            bit = moves & -moves
            moves ^= bit
            a, b = g[bit.bit_length()-1]
            child = f(mask ^ bit)
            z = child - b if left % 2 else child + a
            if best is None or (z < best if left % 2 else z > best):
                best = z
        return best

    v = f((1 << n)-1)
    f.cache_clear()
    return v


def minimax(items, k):
    g, d = scaled(items)
    return Q(oracle(g, k), d)


def one_round(g):
    """Top two b's by item, *including ties*, then a linear scan."""
    y, z = nlargest(2, range(len(g)), key=lambda i: g[i][1])
    return max(a - g[z if i == y else y][1] for i, (a, _) in enumerate(g))


def greedy(g, k):
    order = sorted(g, key=sum, reverse=True)[:2*k]
    return sum(-b if t % 2 else a for t, (a, b) in enumerate(order))


def kernel(g, k):
    I = range(len(g))
    ids = set(nlargest(2*k, I, key=lambda i: g[i][0]))
    ids.update(nlargest(2*k, I, key=lambda i: g[i][1]))
    return tuple(g[i] for i in sorted(ids))


def ordered_dp(g, k, heads=False):
    """Negamax from mover's perspective. heads=True is a *false* heuristic.
    Otherwise discard only exchange-dominated moves. Equal sums ordered by
    descending own value; item index consistently breaks duplicate ties.
    """
    order = [sorted(range(len(g)), key=lambda i: (-sum(g[i]), -g[i][p], i))
             for p in (0, 1)]
    own = [sorted(range(len(g)), key=lambda i: (-g[i][p], i)) for p in (0, 1)]

    @cache
    def f(mask, t):
        if not t:
            return 0
        p = t % 2  # B when odd: remaining sequence ends in B
        if heads:
            candidates = {next(i for i in seq if mask & (1 << i))
                          for seq in (own[p], order[p])}
        else:
            candidates = []
            high = None
            for i in order[p]:
                if mask & (1 << i) and (high is None or g[i][p] > high):
                    candidates.append(i)
                    high = g[i][p]
        return max(g[i][p] - f(mask ^ (1 << i), t-1) for i in candidates)

    v = f((1 << len(g))-1, 2*k)
    f.cache_clear()
    return v


def reduced_value(items, k):
    g, d = scaled(items)
    check(g, k)
    return Q(ordered_dp(kernel(g, k), k), d)


def alpha_beta(items, k):
    """Independent move-list alpha-beta in native Fraction arithmetic.
    Bounds are on the accumulated final payoff, not on a child's increment.
    No transposition table: in particular no cutoff is cached as an exact value.
    """
    check(items, k)

    def visit(rem, t, total, lo, hi):
        if not t:
            return total
        best = None
        for j, (a, b) in enumerate(rem):
            v = visit(rem[:j]+rem[j+1:], t-1, total + (-b if t % 2 else a), lo, hi)
            if t % 2:
                best = v if best is None else min(best, v)
                hi = best if hi is None else min(hi, best)
            else:
                best = v if best is None else max(best, v)
                lo = best if lo is None else max(lo, best)
            if lo is not None and hi is not None and lo >= hi:
                break
        return best

    return visit(tuple(items), 2*k, Q(0), None, None)


def options(g, ids, t):
    """Payoff to A of each legal move assuming exact optimal continuation."""
    if t == 0:
        return {}
    out = {}
    for i in ids:
        kids = options(g, tuple(j for j in ids if j != i), t-1)
        after = (max if t % 2 else min)(kids.values()) if kids else 0
        out[i] = after + (-g[i][1] if t % 2 else g[i][0])
    return out


def examples():
    for g, k in [
        ([(10, 0), (3, 12), (0, 4)], 1), ([(10, 0), (3, 12), (0, 6)], 1),
        ([(14, 6), (1, 14), (15, 1), (12, 9), (4, 13)], 2),
        ([(6, 6), (2, 3), (5, 1), (4, 0), (0, 4), (4, 0), (2, 3)], 3)
    ]:
        ids = tuple(range(len(g)))
        choices = options(g, ids, 2*k)
        v = oracle(g, k)
        assert max(choices.values()) == v == alpha_beta(g, k) == reduced_value(g, k)
        print("example", g, "k", k, "forced-A", list(choices.values()), "V", v,
              "sum-policy", greedy(g, k), "two-head", ordered_dp(g, k, True))
        if k == 2:
            for t in range(2*k, 0, -1):
                choices = options(g, ids, t)
                best = (min if t % 2 else max)(choices.values())
                best_ids = [i for i in ids if choices[i] == best]
                print("  t", t, "move values", choices, "optimal", best_ids)
                ids = tuple(i for i in ids if i != best_ids[0])
            print("  leftover", ids)
        if k == 3:
            print("  B replies after 0", options(g, ids[1:], 5))


def experiment():
    rng = Random(SEED)
    print("seed", SEED)
    examples()
    def draw(n, mode):
        def val():
            return Q(rng.randint(-26, 26), rng.randint(2, 13))
        if mode == 0:
            return [(val(), val()) for _ in range(n)]
        if mode == 1:
            return [(Q(rng.randrange(-4, 5), 3), Q(rng.randrange(-4, 5), 5))
                    for _ in range(n)]
        if mode == 2:
            return [(x, -x + Q(rng.randint(-4, 4), 7)) for x in (val() for _ in range(n))]
        return [(x, x + val()) for x in (val() for _ in range(n))]

    sizes, turns, reduced, bad_sum, bad_heads, ab = Counter(), Counter(), 0, 0, 0, 0
    for i in range(20000):
        n = rng.randint(5, 12)
        k = rng.randint(2, (n-1)//2)
        raw = draw(n, i % 4)
        g, d = scaled(raw)
        v = oracle(g, k)
        u = kernel(g, k)
        w = ordered_dp(u, k)
        if v != w:
            raise AssertionError((i, raw, k, Q(v,d), Q(w,d)))
        if i % 50 == 0 and n <= 8:
            assert alpha_beta(raw, k) == Q(v, d)
            ab += 1
        reduced += len(u) < n
        bad_heads += ordered_dp(g, k, True) != v
        bad_sum += greedy(g, k) != v
        sizes[n] += 1
        turns[k] += 1
    print("partial k>=2: 20000; kernel+dominance discrepancies 0; strictly shrunk", reduced)
    print("n histogram", sorted(sizes.items()), "k histogram", sorted(turns.items()))
    print("partial value discrepancies: sum-policy", bad_sum, "two-head", bad_heads)
    print("native Fraction alpha-beta spot checks", ab, "discrepancies 0")

    for tag in ("one round", "full"):
        for i in range(20000):
            n = rng.randint(2, 12) if tag == "one round" else 2*rng.randint(1, 5)
            k = 1 if tag == "one round" else n//2
            g, _ = scaled(draw(n, i % 4))
            v = oracle(g, k)
            assert v == (one_round(g) if tag == "one round" else greedy(g, k))
            assert v == ordered_dp(kernel(g, k), k)
        print(tag, "20000; special formula and reduced DP discrepancies 0")

    for n in (0, 1, 13, 14):
        g = draw(n, 0)
        for k in range(n//2+1):
            v = minimax(g, k)
            assert v == reduced_value(g, k)
            if k == 0:
                assert v == 0
            if n == 14 and k == 7:
                print("n=14 k=7 value", v)
    print("boundary checks n=0,1,13,14 all valid k: PASS")


if __name__ == "__main__":
    experiment()

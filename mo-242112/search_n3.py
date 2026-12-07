#!/usr/bin/env python3
"""Exact rational decision for a continuous 3-agent cake; seeded adversarial search.

Inputs hold per-atom masses (not atomic measures). Coordinates in the code run
from 0 to M; divide reported cut coordinates by M for the unit interval.
No LP package, floating-point feasibility test, or grid restriction is used.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement, product
from math import exp
from random import Random
import json


class Cake:
    def __init__(self, rows, weights):
        w = tuple(F(x) for x in weights)
        if len(rows) != 3 or len(w) != 3 or min(w) <= 0:
            raise ValueError("expected three rows and three positive weights")
        self.rows = tuple(tuple(F(x) for x in row) for row in rows)
        self.m = len(self.rows[0])
        if not self.m or any(len(r) != self.m or min(r) < 0 or sum(r) <= 0 for r in self.rows):
            raise ValueError("invalid atom masses")
        self.alpha = tuple(x / sum(w) for x in w)
        self.tot = tuple(sum(r) for r in self.rows)
        self.p = tuple(tuple(accumulate(r, initial=F(0))) for r in self.rows)
        self.need = tuple(x * a for x, a in zip(self.tot, self.alpha))

    def value(self, i, x):
        q, a = divmod(x, self.m)
        a = int(a)
        return q * self.tot[i] + self.p[i][a] + (x % self.m - a) * self.rows[i][a]

    def allocation(self, own, cuts):
        pts = (F(0), *cuts, F(self.m))
        vals = [F(0)] * 3
        assert all(l <= r for l, r in zip(pts, pts[1:]))
        for i, l, r in zip(own, pts, pts[1:]):
            vals[i] += self.value(i, r) - self.value(i, l)
        return tuple(x / t for x, t in zip(vals, self.tot))

    def mark(self, i, l, mass):
        if mass == 0:
            return l
        target = self.value(i, l) + mass
        if target > self.tot[i]:
            return None
        for a in range(int(l), self.m):
            if self.p[i][a + 1] >= target:
                return a + (target - self.p[i][a]) / self.rows[i][a]
        raise AssertionError("a mark must be in a positive-density atom")


@lru_cache(None)
def words(length, reduced):
    return tuple(w for w in product(range(3), repeat=length)
                 if not reduced or (len(set(w)) == 3 and all(a != b for a, b in zip(w, w[1:]))))


def fast_witness(cake, cuts, factor=F(1), depths=(2, 8)):
    """Try earliest marks for rational splits of repeat owners; positive certificates only."""
    needs = tuple(a * factor for a in cake.need)
    for d in depths:
        for length in range(3, cuts + 2):
            for w in words(length, True):
                active = tuple((i, w.count(i)) for i in set(w) if w.count(i) > 1)
                splits = [tuple(tuple(b - a for a, b in zip((0, *j), (*j, d)))
                                for j in combinations_with_replacement(range(1, d), n - 1)
                                if len(set(j)) == len(j))
                          for i, n in active]
                for pieces in product(*splits):
                    portion = {i: iter(s) for (i, _), s in zip(active, pieces)}
                    x, points = F(0), []
                    for i in w[:-1]:
                        need = needs[i] * next(portion[i]) / d if i in portion else needs[i]
                        x = cake.mark(i, x, need)
                        if x is None:
                            break
                        points.append(x)
                    else:
                        i = w[-1]
                        need = needs[i] * next(portion[i]) / d if i in portion else needs[i]
                        if cake.tot[i] - cake.value(i, x) >= need:
                            return w, tuple(points)
    return None


def lp_feasible(rows, rhs, n):
    """Phase-I rational simplex: A*x <= b, x >= 0. Bland's pivot selection."""
    # Dictionary form x_B = rhs - D*x_N, objective z = rhs - D*x_N.
    m = len(rows)
    D = [[*(F(x) for x in row), F(-1), F(b)] for row, b in zip(rows, rhs)]
    D.append([F(0)] * n + [F(1), F(0)])  # maximize -artificial
    B, N = list(range(n + 1, n + 1 + m)), list(range(n + 1))

    def pivot(r, s):
        v = D[r][s]
        normalized = [x / v for x in D[r]]
        normalized[s] = 1 / v
        for i, row in enumerate(D):
            if i == r or not row[s]:
                continue
            a = row[s]
            D[i] = [y - a * z for y, z in zip(row, normalized)]
            D[i][s] = -a / v
        D[r] = normalized
        B[r], N[s] = N[s], B[r]

    r = min(range(m), key=lambda i: (D[i][-1], B[i]))
    if D[r][-1] < 0:
        pivot(r, n)
        while True:
            choices = [j for j in range(n + 1) if D[m][j] < 0]
            if not choices:
                break
            s = min(choices, key=N.__getitem__)
            choices = [i for i in range(m) if D[i][s] > 0]
            if not choices:
                raise ArithmeticError("phase I cannot be unbounded")
            r = min(choices, key=lambda i: (D[i][-1] / D[i][s], B[i]))
            pivot(r, s)
        if D[m][-1] != 0:
            return None
    result = [F(0)] * n
    for i, b in enumerate(B):
        if b < n:
            result[b] = D[i][-1]
    assert min(result) >= 0 and all(sum(a*x for a, x in zip(row, result)) <= b
                                    for row, b in zip(rows, rhs))
    return result


def exact_interval(cake, cuts=4, use_fast=True, all_words=False):
    """Return a rational witness, or None only after exact exhaustion."""
    if use_fast and (cert := fast_witness(cake, cuts)) is not None:
        own, pts = cert
        assert all(v >= a for v, a in zip(cake.allocation(own, pts), cake.alpha))
        return cert
    m = cake.m
    # Reduced words fold all owner words with unused colors or adjacent repeats.
    # --all-words instead searches all 3^(cuts+1) words, including redundant ones.
    cases = words(cuts + 1, False) if all_words else (
        w for k in range(3, cuts + 2) for w in words(k, True))
    for w in cases:
        if len(set(w)) < 3:
            continue  # impossible because all three demands are positive
        k = len(w) - 1
        for atoms in combinations_with_replacement(range(m), k):
            # Axis-aligned box upper bound, one best slope per cut for each row.
            base = [F(0), F(0), F(0)]
            base[w[-1]] = cake.tot[w[-1]]
            coeff = [[F(0)] * k for _ in range(3)]
            for j, a in enumerate(atoms):
                l, r = w[j:j+2]
                if l != r:
                    base[l] += cake.p[l][a]
                    base[r] -= cake.p[r][a]
                    coeff[l][j] = cake.rows[l][a]
                    coeff[r][j] = -cake.rows[r][a]
            if any(b + sum(max(0, v) for v in row) < n
                   for b, row, n in zip(base, coeff, cake.need)):
                continue
            A = [[int(i == j) for j in range(k)] for i in range(k)]
            b = [1] * k
            for j in range(k - 1):
                if atoms[j] == atoms[j + 1]:
                    row = [0] * k
                    row[j], row[j + 1] = 1, -1
                    A.append(row)
                    b.append(0)
            A.extend([[-v for v in row] for row in coeff])
            b.extend(h - t for h, t in zip(base, cake.need))
            offsets = lp_feasible(A, b, k)
            if offsets is not None:
                pts = tuple(a + t for a, t in zip(atoms, offsets))
                assert all(v >= a for v, a in zip(cake.allocation(w, pts), cake.alpha))
                return w, pts
    return None


def interpolate(a, b, t):
    return tuple(x + t * (y - x) for x, y in zip(a, b))


def sliced_vertices(points, values, edges):
    # Intersect a convex polygon (or line segment) with an affine zero plane.
    out = {p for p, v in zip(points, values) if not v}
    for i, j in edges:
        a, b = values[i], values[j]
        if (a < 0 < b) or (b < 0 < a):
            out.add(interpolate(points[i], points[j], a / (a - b)))
    return sorted(out)


def circle(c):
    """For each singleton i: exact min max(other shares minus alpha_i),
    conditioned on i getting exactly alpha_i. Also return an exact strong
    witness (score zero) when one exists, independently of the weak test.
    Model all ordered (lifted) circular arcs, crossing the seam or not.
    """
    out = []
    m = c.m
    V = [[*(p[:-1]), *(x + t for x in p)] for p, t in zip(c.p, c.tot)]
    for i in range(3):
        others = tuple(j for j in range(3) if j != i)
        best, best_arc, strong = None, None, None
        for a in range(m):
            for b in range(a, a + m + 1):
                base = V[i][b] - V[i][a] - c.need[i]
                u, v = c.rows[i][a], c.rows[i][b % m]
                if base - u > 0 or base + v < 0:
                    continue
                square = ((F(a), F(b)), (F(a+1), F(b)), (F(a+1), F(b+1)), (F(a), F(b+1)))
                ends = sliced_vertices(square, (base, base-u, base-u+v, base+v),
                                       ((0,1), (1,2), (2,3), (3,0)))
                def deviations(arc):
                    x, y = arc
                    return tuple((V[j][b] - V[j][a] +
                                  (y - b) * c.rows[j][b % m] - (x - a) * c.rows[j][a]) /
                                 c.tot[j] - c.alpha[i] for j in others)
                ds = [deviations(p) for p in ends]
                # All vertex pairs are safe chords. They include all polygon edges,
                # so intersecting them with h1=h2 captures every required vertex.
                knots = sliced_vertices(ends, [x-y for x,y in ds],
                                        tuple((u,v) for u in range(len(ends)) for v in range(u+1,len(ends))))
                val, arc = min((max(deviations(p)), p) for p in set(ends + knots))
                if best is None or val < best:
                    best, best_arc = val, arc
                if strong is None and val <= 0:
                    if val == 0:
                        strong = arc
                    else:
                        for p, d in zip(ends, ds):
                            if max(d) >= 0:
                                src = deviations(arc)
                                t = min(x/(x-y) for x, y in zip(src,d) if y >= 0)
                                strong = interpolate(arc, p, t)
                                assert max(deviations(strong)) == 0
                                break
        assert best is not None
        for arc, s in ((best_arc, best), (strong, F(0))):
            if arc is not None:
                l,r = arc
                assert 0 <= l <= m and l <= r <= l+m
                assert c.value(i,r)-c.value(i,l) == c.need[i]
                assert max((c.value(j,r)-c.value(j,l))/c.tot[j]-c.alpha[i] for j in others) == s
        out.append((best, best_arc, strong))
    return out


def family(rng, m, name):
    if name == "dense":
        return tuple(tuple(rng.randint(1, 30) for _ in range(m)) for _ in range(3))
    if name == "staggered":
        order = rng.sample(range(3), 3)
        shift = rng.randrange(m)
        return tuple(tuple(rng.choice((25, 100, 1000)) if order[((j+shift) % m) % 3] == i
                           else rng.choice((0, 0, 1, 2)) for j in range(m)) for i in range(3))
    if name == "near-common":
        base = [rng.randint(5, 30)*100 for _ in range(m)]
        return tuple(tuple(x + rng.randrange(-20, 21) for x in base) for _ in range(3))
    if name == "sparse":
        return tuple(tuple(rng.choice((0, 0, 1, 5, 20, 10000)) for _ in range(m))
                     for _ in range(3))
    assert name == "periodic"
    periods = [d for d in range(2, m + 1) if m % d == 0]
    rows = []
    for _ in range(3):
        period = rng.choice(periods)
        base = tuple(rng.randint(1, 50) for _ in range(period))
        rows.append(base * (m // period))
    return tuple(rows)


def mutate(rng, rows):
    rows = [list(r) for r in rows]
    for _ in range(rng.choice((1, 1, 2, 3))):
        r = rng.choice(rows)
        a, b = rng.sample(range(len(r)), 2)
        op = rng.randrange(4)
        if op == 0:
            r[a], r[b] = r[b], r[a]
        elif op == 1:
            r[a] = max(0, r[a] + rng.randint(-max(1,r[a]//2), max(5, r[a]//2)))
        elif op == 2:
            r[a] = rng.choice((0, 1, r[b], 2 * r[b]))
        else:
            delta = rng.randint(0, r[b])
            r[a] += delta
            r[b] -= delta
    return tuple(tuple(r) for r in rows)


def packed(c, w, cert, cir):
    def unit(pts):
        return [str(x / c.m) for x in pts] if pts is not None else None
    result = {"rows": [[str(x) for x in r] for r in c.rows], "weights": w,
              "circle": [{"gap": str(s), "min_arc_lift": unit(arc),
                          "strong_arc_lift": unit(strong)} for s, arc, strong in cir]}
    if cert is not None:
        own, pts = cert
        result.update(owners=own, cuts=unit(pts), values=list(map(str,c.allocation(own,pts))))
    else:
        result["owners"] = None
    return result


def self_test():
    assert lp_feasible([[1], [-1]], [1, -1], 1) == [F(1)]
    assert lp_feasible([[1], [-1]], [0, -1], 1) is None
    # Degenerate feasible LP with an equality encoded by two inequalities.
    assert lp_feasible([[1, -1], [-1, 1], [-1, -1]], [0, 0, -2], 2) == [1, 1]
    # Known lower bound: A must retain all three of its separate atoms;
    # B and C require positive amounts from the gaps.
    lower = Cake(((1,0,1,0,1,0),(0,1,0,0,0,0),(0,0,0,1,0,0)), (9,1,1))
    assert exact_interval(lower, 3, False) is None
    assert exact_interval(lower, 3, False, True) is None
    wl = exact_interval(lower, 4, False, True)
    assert wl is not None
    uniform = Cake(((1,1),)*3, (1,2,4))
    wu = exact_interval(uniform, 2, False, True)
    assert wu is not None and uniform.allocation(*wu) == uniform.alpha
    assert all(s == 0 and k is not None for s,a,k in circle(uniform))
    # Circle flat zones and an arc straddling the seam must not be discarded.
    flat = Cake(((0, 1, 0, 1),)*3, (1,2,4))
    assert all(s == 0 and k is not None for s,a,k in circle(flat))
    # All three cuts lie in the same atom; enforce their order in that cell.
    one = Cake(((1,),)*3, (1,2,4))
    w1 = exact_interval(one, 4, False, True)
    assert w1 is not None and one.allocation(*w1) == one.alpha
    print("self-test: exact feasible/infeasible LP, 3-cut NO/4-cut YES lower bound,"
          " padded/degenerate cuts, identical and flat-support circle PASS", flush=True)


def search(args, sink):
    rng = Random(args.seed)
    groups = Counter()
    best_circle, weakest_interval, best_two = None, None, None
    seen = set()
    families = ("dense", "staggered", "sparse", "near-common", "periodic")
    weight_sets = ((1,2,4), (1,1,9), (3,2,1), (1,3,37), (10,11,12), (1,2,3), (1,3,8), (2,3,7))
    for m in args.atoms:
        for j, weights in enumerate(weight_sets):
            for f in families:
                current, score = None, None
                for step in range(args.steps):
                    if not step or step % 16 == 0:
                        rows = family(rng, m, f)
                    else:
                        rows = mutate(rng, current)
                    if any(not sum(r) for r in rows):
                        continue
                    key = (rows, weights)
                    if key in seen:
                        continue
                    seen.add(key)
                    c = Cake(rows, weights)
                    cir = circle(c)
                    gap, second, _ = sorted(x[0] for x in cir)
                    strong = any(x[2] is not None for x in cir)
                    # Extra pressure on the interval: how much inflated demand
                    # can cheap split sweeps verify? This score is heuristic only.
                    padding = 0
                    for t in (F(1,100), F(1,1000)):
                        if fast_witness(c, 4, 1+t, (2,)):
                            padding = 2 if t == F(1,100) else 1
                            break
                    objective = (float(second) if args.seek_two else float(gap) - 0.015*padding)
                    temp = 0.02 * (1 - (step % 16)/16)
                    if current is None or step % 16 == 0 or objective >= score or rng.random() < exp((objective-score)/temp):
                        current, score = rows, objective
                    cert = None if args.force_lp else fast_witness(c, 4)
                    used_lp = cert is None
                    if used_lp:
                        cert = exact_interval(c, 4, False)
                    record = packed(c, weights, cert, cir)
                    record.update(family=f, step=step, interval_lp=used_lp, padding_bucket=padding)
                    print(json.dumps(record), file=sink)
                    groups[(m, "total")] += 1
                    groups[(m, "interval_no")] += cert is None
                    groups[(m, "interval_lp")] += used_lp
                    groups[(m, "circle_weak_no")] += gap > 0
                    groups[(m, "circle_strong_no")] += not strong
                    groups[(m, "two_singletons_fail")] += second > 0
                    groups[(m, "no_heuristic_padding")] += padding == 0
                    if best_circle is None or gap > best_circle[0]:
                        best_circle = gap, record
                    if best_two is None or second > best_two[0]:
                        best_two = second, record
                    metric = (padding, -gap)
                    if weakest_interval is None or metric < weakest_interval[0]:
                        weakest_interval = metric, record
                    if cert is None or not strong:
                        print("FAILURE", json.dumps(record), flush=True)
                        sink.flush()
                print(f"M={m} weights={weights} family={f} processed", flush=True) if args.verbose else None
        print(json.dumps({"atoms":m, **{k:v for (mm,k),v in groups.items() if mm == m}}), flush=True)
    if best_circle is not None:
        print("BEST_CIRCLE", str(best_circle[0]), json.dumps(best_circle[1]), flush=True)
        print("BEST_SECOND_GAP", str(best_two[0]), json.dumps(best_two[1]), flush=True)
        print("LOW_PADDING", json.dumps(weakest_interval[1]), flush=True)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--seed", type=int, default=242112)
    ap.add_argument("--atoms", type=int, nargs="+", default=[6,8,10,12])
    ap.add_argument("--steps", type=int, default=16)
    ap.add_argument("--output", default="search_results.jsonl")
    ap.add_argument("--instance", help="JSON file with rows (rational strings allowed) and weights")
    ap.add_argument("--cuts", type=int, choices=(2,3,4), default=4)
    ap.add_argument("--all-words", action="store_true", help="enumerate raw words for --instance")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--force-lp", action="store_true", help="disable greedy witness shortcut in search")
    ap.add_argument("--seek-two", action="store_true", help="try to block two designated singleton roles")
    ap.add_argument("--verbose", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    elif args.instance:
        with open(args.instance) as f:
            inst = json.load(f)
        w = inst["weights"]
        c = Cake(inst["rows"], w)
        print(json.dumps(packed(c, w, exact_interval(c,args.cuts,False,args.all_words), circle(c))))
    else:
        if args.steps < 1 or min(args.atoms) < 3:
            ap.error("search requires positive steps and atom counts at least 3")
        with open(args.output, "x", buffering=1) as sink:
            print(f"seed={args.seed} steps/chain={args.steps} force_lp={args.force_lp} seek_two={args.seek_two}", flush=True)
            search(args, sink)


if __name__ == "__main__":
    main()

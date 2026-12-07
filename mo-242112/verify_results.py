#!/usr/bin/env python3
"""Independent exact re-integration of the saved positive certificates."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
import json


def integrate(row, left, right):
    """Directly sum intersections with each atom, including a second turn."""
    m = len(row)
    return sum(
        max(0, min(right, F(k+1, m)) - max(left, F(k, m))) * m * row[k % m]
        for k in range(m if right <= 1 else 2*m)
    ) / sum(row)


def check(r, maxcuts=4):
    rows = tuple(tuple(map(F, row)) for row in r["rows"])
    w = tuple(map(F, r["weights"]))
    a = tuple(t / sum(w) for t in w)
    count = None
    if r["owners"] is not None:
        owners = r["owners"]
        cuts = [F(x) for x in r["cuts"]]
        assert 2 <= len(cuts) <= maxcuts and len(cuts)+1 == len(owners)
        assert set(owners) == {0, 1, 2} and cuts == sorted(cuts) and all(0 <= c <= 1 for c in cuts)
        pts = [F(0), *cuts, F(1)]
        values = tuple(
            sum(integrate(rows[i], x, y)
                for x, y, j in zip(pts, pts[1:], owners) if j == i)
            for i in range(3)
        )
        assert values == tuple(map(F, r["values"])) and all(v >= q for v, q in zip(values, a))
        count = len(cuts)
    gaps, strong_count = [], 0
    for i, h in enumerate(r["circle"]):
        gaps.append(F(h["gap"]))
        for k, g in (("min_arc_lift", gaps[-1]), ("strong_arc_lift", F(0))):
            if h[k] is not None:
                x, y = tuple(map(F, h[k]))
                assert 0 <= x <= 1 and x <= y <= x+1
                assert integrate(rows[i], x, y) == a[i]
                assert max(integrate(rows[j], x, y) - a[i] for j in range(3) if i != j) == g
                strong_count += k == "strong_arc_lift"
    return count, gaps, strong_count


def summarize(paths):
    union = set()
    for path in paths:
        groups, cuts_hist, failed_singletons, weights = Counter(), Counter(), Counter(), Counter()
        n_strong, seen = 0, set()
        with open(path) as f:
            for line in f:
                r = json.loads(line)
                k = (tuple(tuple(row) for row in r["rows"]), tuple(r["weights"]))
                assert k not in seen
                seen.add(k)
                union.add(k)
                count, gaps, strong = check(r)
                assert count is not None and strong > 0 and min(gaps) <= 0 and r["interval_lp"]
                groups[len(k[0][0])] += 1
                weights[k[1]] += 1
                cuts_hist[count] += 1
                failed_singletons[sum(x > 0 for x in gaps)] += 1
                n_strong += strong
        print(path, "positive interval witnesses:", len(seen), "by M:", sorted(groups.items()),
              "by number of cuts:", sorted(cuts_hist.items()),
              "strong circular witnesses:", n_strong,
              "blocked singleton choices per instance:", sorted(failed_singletons.items()),
              "by weights:", sorted(weights.items()))
    print("Unique mass-matrix/weight pairs across runs:", len(union))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("corpora", nargs="+")
    summarize(p.parse_args().corpora)

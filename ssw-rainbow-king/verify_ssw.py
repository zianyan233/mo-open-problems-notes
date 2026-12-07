#!/usr/bin/env python3
"""Independent outgoing BFS and optional exact SAT search for minimal obstructions."""
import argparse
from collections import deque
from itertools import combinations, permutations, product
from pathlib import Path


def inspect(n, code, colors=3):
    """Digits are in lexicographic pair order, 0..q-1 forward, q..2q-1 reverse."""
    if n < 1 or len(code) != n * (n - 1) // 2:
        raise ValueError("invalid order or pair count")
    arcs = [[None] * n for _ in range(n)]
    for (u, v), ch in zip(combinations(range(n), 2), code, strict=True):
        if ch not in "0123456789"[:2 * colors]:
            raise ValueError("invalid arc code")
        d = int(ch)
        if d >= colors:
            u, v = v, u
        arcs[u][v] = d % colors
    rain = 0
    for a, b, c in combinations(range(n), 3):
        for x, y in ((b, c), (c, b)):
            edges = (arcs[a][x], arcs[x][y], arcs[y][a])
            rain += None not in edges and len(set(edges)) == 3
    missed = []
    for start in range(n):
        targets = {start}
        for k in range(colors):
            seen = {start}
            queue = deque([start])
            while queue:
                u = queue.popleft()
                for v, arc in enumerate(arcs[u]):
                    if arc == k and v not in seen:
                        seen.add(v)
                        queue.append(v)
            targets.update(seen)
        missed.append(sorted(set(range(n)) - targets))
    return rain, missed


def minimal_cnf(n, colors=3):
    """Every smallest obstruction admits this encoding. See report.md for the reduction."""
    vertices = range(n)
    palette = range(colors)
    triples = list(permutations(vertices, 3))
    ids = {}

    def var(kind, i, j, k):
        key = (kind, i, j, k)
        if key not in ids:
            ids[key] = len(ids) + 1
        return ids[key]

    a = {(i, j, k): var('arc', i, j, k) for i, j in permutations(vertices, 2) for k in palette}
    r = {(i, j, k): var('reach', i, j, k) for i, j, k in a}
    clauses = []
    for i, j in combinations(vertices, 2):
        choices = [a[u, v, k] for u, v in ((i, j), (j, i)) for k in palette]
        clauses.append(choices)
        clauses.extend([-x, -y] for x, y in combinations(choices, 2))
    for key in a:
        clauses.append([-a[key], r[key]])
    for i, j, t in triples:
        for k in palette:
            clauses.append([-r[i, j, k], -r[j, t, k], r[i, t, k]])
        if i < j and i < t:
            for p, q, s in permutations(palette, 3):
                clauses.append([-a[i, j, p], -a[j, t, q], -a[t, i, s]])
    for i in vertices:
        pred = (i - 1) % n
        for k in palette:
            clauses.append([-r[i, pred, k]])
        for dist in range(1, n - 1):
            j = (i + dist) % n
            # The interval's source must be i. Its path to j has a first and last arc.
            interior = [(i + d) % n for d in range(1, dist)]
            used = [var('interval', i, j, k) for k in palette]
            clauses.append(used)
            for k, use in enumerate(used):
                clauses.append([-use, r[i, j, k]])
                clauses.append([-use, a[i, j, k]] + [a[i, z, k] for z in interior])
                clauses.append([-use, a[i, j, k]] + [a[z, j, k] for z in interior])
    # A monochromatic Hamilton cycle would reach every predecessor.
    clauses += [[a[0, 1, 0]], [a[1, 2, 1]]]
    return clauses, a, ids


def checked_model(solver, arc, n, colors):
    model = set(solver.get_model())
    digits = []
    for i, j in combinations(range(n), 2):
        options = [(u, v, k) for u, v in ((i, j), (j, i)) for k in range(colors)]
        chosen = [digit for digit, key in enumerate(options) if arc[key] in model]
        if len(chosen) != 1:
            raise ValueError("SAT model did not select exactly one arc")
        digits.append(str(chosen[0]))
    code = ''.join(digits)
    rain, missed = inspect(n, code, colors)
    if rain or not all(missed):
        raise ValueError("SAT model failed independent BFS")
    return code, missed


def sat_search(args):
    from pysat.solvers import Solver
    from importlib.metadata import version
    for n in args.orders:
        if n < 3:
            raise ValueError("cycle encoding requires n >= 3")
        cnf, arc, _ = minimal_cnf(n, args.colors)
        with Solver(name=args.solver, bootstrap_with=cnf) as solver:
            if args.conflicts:
                solver.conf_budget(args.conflicts)
                verdict = solver.solve_limited()
            else:
                verdict = solver.solve()
            stats = solver.accum_stats()
            status = {True: 'SAT', False: 'UNSAT', None: 'UNKNOWN'}[verdict]
            print(f"SAT n={n} q={args.colors} solver={args.solver} pysat={version('python-sat')} "
                  f"budget={args.conflicts} clauses={len(cnf)} status={status} conflicts={stats['conflicts']}", flush=True)
            if verdict:
                code, missed = checked_model(solver, arc, n, args.colors)
                print(f"MODEL n={n} q={args.colors} code={code} missed={missed}", flush=True)


def canonical_colors(word):
    mapping = {}
    return tuple(mapping.setdefault(x, len(mapping)) for x in word)


def cycle_words(n):
    """Rotation and global color renaming. First two digits are always 01."""

    for tail in product(range(3), repeat=n - 2):
        word = (0, 1) + tail
        if all(word <= canonical_colors(word[i:] + word[:i]) for i in range(1, n)
               if word[i] != word[(i + 1) % n]):
            yield word


def split_search(args):
    from multiprocessing import Pool
    n = args.order
    if n < 3 or args.workers < 1:
        raise ValueError("invalid order or worker count")
    words = list(cycle_words(n))
    if args.strengthen:
        # Reversing all arcs preserves minimal counterexamples (report.md).
        def reverse_canonical(w):
            rev = w[::-1]
            rotations = (rev[i:] + rev[:i] for i in range(n) if rev[i] != rev[(i+1) % n])
            return min(canonical_colors(rot) for rot in rotations)
        words = [w for w in words if w <= reverse_canonical(w)]
    if args.retry:
        requested = {tuple(map(int, line.split('word=')[1]))
                     for line in args.retry.read_text().splitlines()
                     if line.startswith(f'UNKNOWNWORD n={n} ')}
        if not requested or not requested.issubset(set(words)):
            raise ValueError("retry file has no matching words or incompatible symmetry")
        words = [w for w in words if w in requested]
    batches = [(n, args.solver, args.conflicts, args.strengthen, words[i::args.workers])
               for i in range(args.workers)]
    with Pool(args.workers) as pool:
        results = pool.map(solve_words, batches)
    unknown = sorted(w for rem, _ in results for w in rem)
    print(f"SPLIT n={n} q=3 solver={args.solver} budget_per_word={args.conflicts} "
          f"workers={args.workers} strengthened={int(args.strengthen)} words={len(words)} unsat={len(words)-len(unknown)} "
          f"unknown={len(unknown)} conflicts={sum(c for _, c in results)}")
    for word in unknown:
        print("UNKNOWNWORD n=" + str(n) + " word=" + "".join(map(str, word)))


def patterned_orders(args):
    from multiprocessing import Pool
    names = ("one_exception", "two_runs", "three_runs", "alternating", "period3", "period4")
    batches = []
    for n in args.orders:
        if n < 6:
            raise ValueError("patterns require at least six vertices")
        # Set the first switch to 01 for every word. A period is truncated to n.
        words = [(0, 1) + (0,)*(n-2), (0,) + (1,)*(n//2) + (0,)*(n-1-n//2),
                 (0,) + (1,)*(n//3) + (2,)*(n//3) + (0,)*(n-1-2*(n//3)),
                 tuple(i%2 for i in range(n)), tuple(i%3 for i in range(n)),
                 tuple((0,1,2,1)[i%4] for i in range(n))]
        batches.append((n, 'cadical195', args.conflicts, False, words))
    with Pool(args.workers) as pool:
        results = pool.map(solve_words, batches)
    for (n, backend, budget, _, words), (unknown, conflicts) in zip(batches, results, strict=True):
        for name, word in zip(names, words, strict=True):
            status = 'UNKNOWN' if word in unknown else 'UNSAT'
            print(f"PATTERN n={n} family={name} word={''.join(map(str, word))} status={status}")
        print(f"PATTERNS n={n} solver={backend} budget_per_word={budget} "
              f"words={len(words)} unsat={len(words)-len(unknown)} conflicts={conflicts}")


def solve_words(batch):
    from pysat.solvers import Solver
    n, backend, budget, strengthened, words = batch
    cnf, arc, ids = minimal_cnf(n)
    # Lemma 2.5: for any proper cyclic interval an actual monochromatic path
    # crosses each separating cut in that interval. Strengthen short intervals.
    for i in range(n):
        for dist in range(2, min(n - 2, 6) + 1):
            middle = [(i+d) % n for d in range(1,dist)]
            j = (i+dist) % n
            for mask in range(1, (1 << len(middle)) - 1):
                left = [i] + [z for h,z in enumerate(middle) if mask & (1 << h)]
                right = [j] + [z for h,z in enumerate(middle) if not mask & (1 << h)]
                for k in range(3):
                    use = ids['interval', i, j, k]
                    cnf.append([-use] + [arc[x,y,k] for x in left for y in right])
    if strengthened:
        # Prop. 2.4 and Thm. 3.1, Georgakopoulos & Sprüssel (2009).
        for v in range(n):
            for k in range(3):
                others = [w for w in range(n) if w != v]
                cnf.append([arc[v,w,t] for w in others for t in range(3) if t != k])
                cnf.append([arc[w,v,t] for w in others for t in range(3) if t != k])
                cnf.append([arc[v,w,k] for w in others] + [arc[w,v,k] for w in others])
    unknown = []
    with Solver(name=backend, bootstrap_with=cnf) as solver:
        for word in words:
            assumptions = [arc[i, (i+1)%n, k] for i,k in enumerate(word)]
            if budget:
                solver.conf_budget(budget)
                result = solver.solve_limited(assumptions=assumptions)
            else:
                result = solver.solve(assumptions=assumptions)
            if result is None:
                unknown.append(word)
            elif result:
                code, _ = checked_model(solver, arc, n, 3)
                raise RuntimeError(f"COUNTEREXAMPLE {n=} {word=} {code=}")
        return unknown, solver.accum_stats()['conflicts']


def merge_control():
    # The four-color SAT model is also recorded in results.txt.
    n, model = 6, '031461317235021'
    rain, missed = inspect(n, model, 4)
    if rain or not all(missed):
        raise ValueError("four-color control failed")
    for a, b in combinations(range(4), 2):
        mapping = canonical_colors(tuple(a if k == b else k for k in range(4)))
        code = ''.join(str(mapping[int(d)%4] + 3*(int(d)>=4)) for d in model)
        rain, missed = inspect(n, code)
        sources = [i for i, targets in enumerate(missed) if not targets]
        print(f"MERGE n=6 pair={a}{b} code={code} rain={rain} sources={sources}")


def check_invariants():
    for n in (3, 5, 7, 9):
        total = clean = 0
        for word in product(range(6), repeat=n//2):
            code = []
            for i, j in combinations(range(n), 2):
                d = j-i
                digit = word[min(d,n-d)-1]
                code.append(str(digit if d <= n//2 else (digit+3)%6))
            rain, missed = inspect(n, ''.join(code))
            if any(missed):
                raise ValueError("invariant coloring lacks a Hamiltonian monochromatic step")
            total += 1
            clean += rain == 0
        print(f"PY-INVARIANT n={n} words={total} clean={clean} universal_each={n}")


def audit_file(path):
    witnesses = 0
    for line in path.read_text().splitlines():
        if not line.startswith('WIT '):
            continue
        fields = dict(x.split('=', 1) for x in line.split()[1:])
        n = int(fields['n'])
        rain, missed = inspect(n, fields['code'])
        sources = [i for i, targets in enumerate(missed) if not targets]
        cyclemiss = sum((i - 1) % n in misses for i, misses in enumerate(missed))
        actual = (rain, len(sources), sum(map(len, missed)), cyclemiss)
        expected = tuple(int(fields[key]) for key in ('rain', 'sources', 'missing', 'predmiss'))
        if actual != expected:
            raise ValueError(f"incorrect record {actual=} {line}")
        witnesses += 1
        print(f"CHECK family={fields['family']} n={n} rain={rain} sources={sources} missing={actual[2]} predmiss={cyclemiss}")
    if not witnesses:
        raise ValueError("no witnesses")
    print(f"AUDIT witnesses={witnesses} mismatches=0")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    audit = commands.add_parser('audit')
    audit.add_argument('path', type=Path)
    one = commands.add_parser('one')
    one.add_argument('n', type=int)
    one.add_argument('code')
    one.add_argument('--colors', type=int, choices=(3, 4), default=3)
    exact = commands.add_parser('sat')
    exact.add_argument('orders', nargs='+', type=int)
    exact.add_argument('--colors', type=int, choices=(3, 4), default=3)
    exact.add_argument('--solver', default='cadical195')
    exact.add_argument('--conflicts', type=int, default=0, help='zero means unlimited')
    split = commands.add_parser('split')
    split.add_argument('order', type=int)
    split.add_argument('--workers', type=int, default=2)
    split.add_argument('--solver', default='cadical195')
    split.add_argument('--conflicts', type=int, default=10000)
    split.add_argument('--strengthen', action='store_true')
    split.add_argument('--retry', type=Path, help='search only UNKNOWNWORD records from this file')
    patterns = commands.add_parser('patterns')
    patterns.add_argument('orders', nargs='+', type=int)
    patterns.add_argument('--workers', type=int, default=4)
    patterns.add_argument('--conflicts', type=int, default=12000)
    commands.add_parser('small')
    commands.add_parser('invariants')
    commands.add_parser('merge-control')
    args = parser.parse_args()
    if args.action == 'sat':
        sat_search(args)
    elif args.action == 'split':
        split_search(args)
    elif args.action == 'patterns':
        patterned_orders(args)
    elif args.action == 'audit':
        audit_file(args.path)
    elif args.action == 'merge-control':
        merge_control()
    elif args.action == 'invariants':
        check_invariants()
    elif args.action == 'one':
        rain, missed = inspect(args.n, args.code, args.colors)
        print(f"rain={rain} missed={missed}")
    else:
        for n in range(1, 5):
            total = clean = bad = 0
            for digits in product('012345', repeat=n*(n-1)//2):
                rain, missed = inspect(n, ''.join(digits))
                total += 1
                clean += rain == 0
                bad += rain == 0 and all(missed)
            print(f"PY-EXACT n={n} total={total} clean={clean} counterexamples={bad}")


if __name__ == '__main__':
    main()

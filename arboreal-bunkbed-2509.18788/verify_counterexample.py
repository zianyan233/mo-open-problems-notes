#!/usr/bin/env python3
"""Independent exact forest enumeration, endpoint audit, and reproducible target list."""
import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
import random


def pairs(n):
    return combinations_with_replacement(range(n), 2)


def edge(x, y):
    return (min(x, y), max(x, y))


def encode(n, edges):
    digits = [0] * ((n*(n-1)//2+5)//6)
    for x, y in edges:
        i, j = edge(x, y)
        if not 0 <= i < j < n:
            raise ValueError("edge outside simple graph")
        k = j*(j-1)//2+i
        digits[k//6] |= 1 << (5-k%6)
    return ''.join(chr(63+t) for t in [n]+digits)


def decode(s):
    n = ord(s[0])-63
    if not 0 <= n <= 14 or len(s) != 1+(n*(n-1)//2+5)//6:
        raise ValueError("expected graph6 on 0..14 vertices")
    bits = ''.join(format(ord(c)-63, '06b') for c in s[1:])
    edges = {(i, j) for j in range(n) for i in range(j) if bits[j*(j-1)//2+i] == '1'}
    if encode(n, edges) != s:
        raise ValueError("invalid graph6")
    return n, edges


def lifted(n, edges):
    return ([(v, n+v) for v in range(n)] + sorted(edges)
            + [(n+i, n+j) for i, j in sorted(edges)])


def enumerate_forests(n, edges, requested):
    """Include/delete DFS; in-place DSU with exact undo. No contractions of terminals."""
    H = lifted(n, edges)
    parent = list(range(2*n))
    polys = {p: [0]*(2*n) for p in requested}

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    def visit(i, k):
        if i == len(H):
            roots = [root(v) for v in range(2*n)]
            for (u, v), coeff in polys.items():
                coeff[k] += (roots[u] == roots[v]) - (roots[u] == roots[n+v])
            return
        visit(i+1, k)
        a, b = map(root, H[i])
        if a != b:
            parent[a] = b
            visit(i+1, k+1)
            parent[a] = a
    visit(0, 0)
    return polys


def direct_transfer(n, edges, u, v, posts=None, rim=None):
    """Track the three terminals explicitly in blocks of actual vertex bitmasks.

    A Python integer stores an unsigned polynomial in base 2^(|E(H)|+1).
    Extract the two events separately before subtraction so a borrow cannot
    corrupt a coefficient. Uses no contraction identity or C++ output.
    """
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    # Grow a narrow boundary, preferring to finish adjacent vertices.
    seen = set()
    moves = []
    while len(seen) < n:
        def score(x):
            part = seen | {x}
            return sum(bool(adj[i]-part) for i in part), -len(adj[x]&seen), len(adj[x]), x
        x = min(set(range(n))-seen, key=score)
        for j in sorted(adj[x]&seen):
            moves.extend([(x, j), (x+n, j+n)])
        if posts is None or posts & (1 << x):
            moves.append((x, n+x))
        seen.add(x)
    stride = len(moves)+1
    terminals = (1 << u) | (1 << v) | (1 << (n+v))
    remaining = [terminals] * (len(moves)+1)
    for i in reversed(range(len(moves))):
        a, b = moves[i]
        remaining[i] = remaining[i+1] | (1 << a) | (1 << b)
    table = {(): 1}
    for i, (a, b) in enumerate(moves):
        x, y = 1 << a, 1 << b
        keep = remaining[i+1]
        is_rung = b == a+n
        forced = posts is not None and is_rung
        digit = 1
        if rim is not None and not is_rung and edge(a % n, b % n) in rim:
            digit += 2*n
        shift = 0 if forced else stride*digit
        nxt = defaultdict(int)
        for blocks, count in table.items():
            ax = next((t for t in blocks if t & x), x)
            by = next((t for t in blocks if t & y), y)
            other = [t & keep for t in blocks if t != ax and t != by and t & keep]
            parts = other + [ax & keep] if ax & keep else other.copy()
            if ax != by and by & keep:
                parts.append(by & keep)
            if not forced:
                nxt[tuple(sorted(parts))] += count
            if ax != by:
                merged = (ax | by) & keep
                if merged:
                    other.append(merged)
                nxt[tuple(sorted(other))] += count << shift
        table = nxt
    same = cross = 0
    for blocks, count in table.items():
        source = next(t for t in blocks if t & (1 << u))
        if source & (1 << v):
            same += count
        if source & (1 << (n+v)):
            cross += count
    mask = (1 << stride)-1
    def coefficient(k, r):
        offset = stride*(k+2*n*r)
        return ((same >> offset) & mask) - ((cross >> offset) & mask)
    if rim is None:
        return [coefficient(k, 0) for k in range(2*n)]
    # Coefficients of x^i y^r; i+r is the total number of optional edges.
    return {(k-r, r): c for r in range(min(2*len(rim)+1, 2*n))
            for k in range(r, 2*n) if (c := coefficient(k, r))}



def evaluate(poly, lam):
    total = Fraction(0)
    for c in reversed(poly):
        total = total*lam+c
    return total


def negative_witness(coeff):
    """A positive rational where D<0, or None if D>=0 on the positive axis."""
    if all(c >= 0 for c in coeff):
        return None
    p = list(map(Fraction, coeff))
    while p[-1] == 0:
        p.pop()
    while p[0] == 0:
        p.pop(0)
    if p[0] < 0:
        x = Fraction(1)
        while evaluate(p, x) >= 0:
            x /= 2
        return x
    # Cauchy's bound places every positive root strictly below right.
    right = Fraction(2+int(max(abs(c/p[-1]) for c in p)))
    if evaluate(p, right) < 0:
        return right

    def remainder(a, b):
        a = a.copy()
        while len(a) >= len(b):
            scale = a[-1]/b[-1]
            shift = len(a)-len(b)
            for i, c in enumerate(b):
                a[i+shift] -= scale*c
            while a and a[-1] == 0:
                a.pop()
        return a

    # The signed remainder sequence of p,p' counts distinct real roots
    # between endpoints where p is nonzero, also when p has repeated roots.
    chain = [p, [i*p[i] for i in range(1, len(p))]]
    while True:
        rem = remainder(chain[-2], chain[-1])
        if not rem:
            break
        chain.append([-c/abs(rem[-1]) for c in rem])

    def variation(x):
        values = [evaluate(poly, x) for poly in chain]
        signs = [c > 0 for c in values if c]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    intervals = [(Fraction(0), right, variation(0), variation(right))]
    while intervals:
        a, b, va, vb = intervals.pop()
        if va-vb <= 1:
            continue  # Positive endpoints and at most one distinct root.
        mid = (a+b)/2
        val = evaluate(p, mid)
        while val == 0:  # Keep all subdivision endpoints off the roots.
            mid = (a+mid)/2
            val = evaluate(p, mid)
        if val < 0:
            return mid
        vm = variation(mid)
        intervals.extend([(a, mid, va, vm), (mid, b, vm, vb)])
    return None


def cycle(vertices):
    return {edge(vertices[i-1], x) for i, x in enumerate(vertices)}


def replace_edge(n, edges, e, count=1, length=2):
    """Delete e and insert internally vertex-disjoint paths."""
    out = edges-{e}
    for _ in range(count):
        path = [e[0], *range(n, n+length-1), e[1]]
        n += length-1
        out.update(edge(i, j) for i, j in zip(path, path[1:]))
    return n, out


# GPZ Eq. (triangleleft), shifted to zero-based labels and reordered
# within each triple as (post, b, c).
TRIPLES = [(1, 0, 2), (8, 2, 5), (6, 4, 5), (1, 3, 4), (6, 3, 7), (8, 7, 9)]


def fan_edges(expanded=(), stars=()):
    n, es, rim = 10, set(), set()
    for i, (a, b, c) in enumerate(TRIPLES):
        row = [b, c]
        if i in expanded:
            row.insert(1, n)
            n += 1
        es.update(edge(a, x) for x in row)
        if i not in stars:
            rim.update(edge(x, y) for x, y in zip(row, row[1:]))
    return n, es | rim, rim


def fans(expanded=(), stars=()):
    return fan_edges(expanded, stars)[:2]


def targets():
    """Eight-vertex families, then genuine base-graph replacements through 14."""
    k8 = set(combinations(range(8), 2))
    c8 = cycle(list(range(8)))
    cube = {(i, j) for i, j in k8 if (i^j) in (1, 2, 4)}
    wheel = cycle(list(range(1, 8))) | {(0, j) for j in range(1, 8)}
    ladder = {(i, i+4) for i in range(4)} | {(i, i+1) for i in (0, 1, 2, 4, 5, 6)}
    families = dict(K8=k8, C8=c8, cube=cube, wheel8=wheel,
                    wheel8_chords=wheel | {(1, 4), (2, 5)}, ladder=ladder,
                    Wagner=c8 | {(i, i+4) for i in range(4)},
                    barbell={(3, 4)} | set(combinations(range(4), 2))
                    | set(combinations(range(4, 8), 2)))
    for r in range(1, 5):
        families[f'K{r}_{8-r}'] = {(i, j) for i in range(r) for j in range(r, 8)}
        families[f'K8_minus_matching{r}'] = k8 - {(2*i, 2*i+1) for i in range(r)}
    for name in ('C8', 'cube', 'wheel8', 'ladder', 'barbell'):
        families['complement_'+name] = k8-families[name]
    rng = random.Random(18788)
    for m in (8, 12, 16, 20, 24):
        for i in range(5):
            families[f'sample8_m{m}_{i}'] = set(rng.sample(sorted(k8), m))
    for name, edges in families.items():
        yield name, 8, edges, None

    k4 = set(combinations(range(4), 2))
    for k in (1, 2, 4, 6, 10):
        n, es = replace_edge(4, k4, (0, 1), k)
        yield f'K4_bundle{k}', n, es, None
    n, es = 4, k4
    for e in sorted(k4):
        n, es = replace_edge(n, es, e)
    yield 'K4_subdivide_all', n, es, None
    for k in (1, 2, 3):
        n, es = replace_edge(4, k4, (0, 1), k, 3)
        n, es = replace_edge(n, es, (2, 3), 2)
        yield f'K4_opposite_bundles{k}', n, es, None

    pet = (cycle(list(range(5))) | {(i, i+5) for i in range(5)}
           | {edge(i+5, (i+2)%5+5) for i in range(5)})
    yield 'Petersen', 10, pet, None
    for e in ((0, 1), (0, 5)):
        for k in (1, 2, 4):
            n, es = replace_edge(10, pet, e, k)
            yield f'Petersen_edge{e[1]}_bundle{k}', n, es, (0, 7)
    for e in ((0, 1), (1, 2), (1, 4)):
        for k in (1, 2, 4, 6):
            n, es = replace_edge(8, families['wheel8_chords'], e, k)
            yield f'wheel_edge{e[0]}_{e[1]}_bundle{k}', n, es, (1, 5)

    n, core = fans()
    yield 'Hollom_triangles', n, core, None
    for size in range(1, 5):
        for selected in combinations(range(6), size):
            n, es = fans(selected)
            label = ''.join(str(i) for i in selected)
            yield f'GPZ_fan_{label}', n, es, (0, 9)
    for mask in range(1, 64):
        n, es = fans(stars={i for i in range(6) if mask & (1 << i)})
        yield f'Hollom_wedges_{mask}', n, es, (0, 9)
    for i, (a, b, c) in enumerate(TRIPLES):
        for tag, e in [('spoke', edge(a, b)), ('rim', edge(b, c))]:
            for k in (1, 2, 4):
                n, es = replace_edge(10, core, e, k)
                yield f'Hollom_{i}_{tag}_bundle{k}', n, es, (0, 9)
    for extra in ((1,), (1, 6), (1, 6, 8), (1, 6, 8, 1), (1, 6, 8, 6), (1, 6, 8, 8)):
        es = core | {(a, 10+i) for i, a in enumerate(extra)}
        yield 'Hollom_leaves_'+''.join(map(str, extra)), 10+len(extra), es, (0, 9)


POST_CASES = {'Hollom_triangles', 'GPZ_fan_0', 'GPZ_fan_0123'}


def weighted_cases():
    for name, expanded in [('Hollom_triangles', ()), ('GPZ_fan_0', (0,)),
                           ('GPZ_fan_0123', (0, 1, 2, 3))]:
        n, edges, rim = fan_edges(expanded)
        eligible = set(range(n))-{0, 9} if not expanded else {1, 6, 8}
        masks = [sum(1 << i for i in subset) for k in range(len(eligible)+1)
                 for subset in combinations(sorted(eligible), k)]
        yield name, n, edges, rim, sorted(masks)


def weighted_records():
    for name, n, edges, rim, masks in weighted_cases():
        print('W', name, encode(n, edges), encode(n, rim), 0, 9, flush=True)
        for mask in masks:
            coeff = direct_transfer(n, edges, 0, 9, mask, rim)
            print('B', mask, *(f'{i},{r},{c}' for (i, r), c in sorted(coeff.items())))


def determinant(a):
    """Fraction-free Gaussian elimination, including sign for row swaps."""
    a = [row.copy() for row in a]
    if not a:
        return 1
    prev = sign = 1
    for j in range(len(a)-1):
        t = next((i for i in range(j, len(a)) if a[i][j]), None)
        if t is None:
            return 0
        if j != t:
            a[t], a[j] = a[j], a[t]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1, len(a)):
            fac = a[i][j]
            for k in range(j+1, len(a)):
                a[i][k] = (pivot*a[i][k]-fac*a[j][k])//prev
        prev = pivot
    return sign*a[-1][-1]


def cofactor(a, i, j):
    return (-1)**(i+j)*determinant([r[:j]+r[j+1:] for k, r in enumerate(a) if k != i])


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    return adj


def components(vertices, adj):
    left = set(vertices)
    groups = []
    while left:
        reached = {left.pop()}
        queue = list(reached)
        for v in queue:
            new = adj[v] & left
            left -= new
            reached.update(new)
            queue.extend(new)
        groups.append(sorted(reached))
    return groups


def endpoint_audit(n, edges, polys):
    adj = adjacency(n, edges)
    groups = components(range(n), adj)
    rank = 2*n-len(groups)
    leading = {}
    trees = []
    for vs in groups:
        lap = [[len(adj[i]) if i == j else -int(j in adj[i]) for j in vs] for i in vs]
        tree = cofactor(lap, 0, 0)
        for i in range(len(vs)):
            lap[i][i] += 2
        trees.append(tree*determinant(lap)//2)
        for i, j in pairs(len(vs)):
            p = vs[i], vs[j]
            if p in polys:
                leading[p] = len(trees)-1, tree*cofactor(lap, i, j)
    walks = {}
    for u, v in polys:
        if u not in walks:
            counts = [int(i == u) for i in range(n)]
            walks[u] = []
            for _ in range(n+1):
                walks[u].append(counts)
                counts = [sum(counts[j] for j in adj[i]) for i in range(n)]
        p = polys[u, v]
        if (u, v) not in leading:
            assert not any(p), (u, v, 'different components')
            continue
        d = next(k for k, counts in enumerate(walks[u]) if counts[v])
        count = walks[u][d][v]
        M = n+2*len(edges)
        assert not any(p[:d]) and p[d] == count, (u, v, 'shortest paths')
        assert p[d+1] == (M-2*d-1)*count+walks[u][d+1][v], (u, v, 'second low coefficient')
        h, coeff = leading[u, v]
        assert p[rank-1] == coeff*prod(trees[:h]+trees[h+1:]), (u, v, 'two-forest coefficient')
        assert not any(p[rank:]), (u, v, 'maximal forests')


def fixed_endpoint_audit(n, edges, u, v, polys):
    adj = adjacency(n, edges)
    lap = [[len(adj[i]) if i == j else -int(j in adj[i]) for j in range(n)] for i in range(n)]
    tau = cofactor(lap, 0, 0)
    for mask, p in polys.items():
        free = [i for i in range(n) if not mask & (1 << i)]
        dist, count = {u: 0}, Counter({u: 1})
        queue = deque([u])
        while queue:
            i = queue.popleft()
            for j in adj[i]:
                if mask & (1 << j):
                    continue
                if j not in dist:
                    dist[j] = 1+dist[i]
                    queue.append(j)
                if dist[j] == 1+dist[i]:
                    count[j] += count[i]
        if v not in dist:
            assert not any(p), ('separating posts', mask)
            continue
        assert not any(p[:dist[v]]) and p[dist[v]] == count[v], ('post-free geodesics', mask)
        if mask:
            dirichlet = [[lap[i][j] for j in free] for i in free]
            lead = (1 << mask.bit_count())*tau*cofactor(dirichlet, free.index(u), free.index(v))
        else:
            lead = tau*tau
        degree = 2*n-mask.bit_count()-2
        assert p[degree] == lead and not any(p[degree+1:]), ('Dirichlet cofactor', mask)


def multiply(left, right):
    result = [0]*(len(left)+len(right)-1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i+j] += x*y
    while len(result)>1 and result[-1] == 0:
        result.pop()
    return result


def bridge_audit(n, edges, polys, smaller):
    """Check the bridge-path formula directly on every eligible distinct pair."""
    adj = adjacency(n, edges)
    checked = 0
    for u, v in polys:
        if u == v:
            continue
        pred = {u: None}
        queue = [u]
        for i in queue:
            for j in adj[i]:
                if j not in pred:
                    pred[j] = i
                    queue.append(j)
        if v not in pred or len(pred) != n:
            continue
        path = [v]
        while path[-1] != u:
            path.append(pred[path[-1]])
        bridges = {edge(a, b) for a, b in zip(path, path[1:])}
        groups = components(range(n), adjacency(n, edges-bridges))
        if len(groups) != len(path):
            continue
        expected = [1]
        for _ in bridges:
            expected = multiply(expected, [0, 1, 1])
        for vs in groups:
            (w,) = set(path).intersection(vs)
            relabel = {x: i for i, x in enumerate(vs)}
            sub = {(relabel[a], relabel[b]) for a, b in edges if a in relabel and b in relabel}
            code, _, order = canonical(len(vs), sub)
            i = order.index(relabel[w])
            expected = multiply(expected, smaller[len(vs), code][i])
        assert expected+[0]*(2*n-len(expected)) == polys[u, v], ('bridge path', u, v)
        checked += 1
    return checked


def canonical(n, edges):
    """Canonical degree-ordered code and stabilizer size, independent of C++ orbits."""
    degrees = Counter(x for e in edges for x in e)
    classes = defaultdict(list)
    for i in range(n):
        classes[degrees[i]].append(i)
    best, multiplicity, best_order = None, 0, []
    adj = adjacency(n, edges)
    for blocks in product(*(permutations(classes[d]) for d in sorted(classes))):
        order = [i for block in blocks for i in block]
        code = sum(1 << (j*(j-1)//2+i) for j, v in enumerate(order)
                   for i in range(j) if order[i] in adj[v])
        if best is None or code < best:
            best, multiplicity, best_order = code, 1, order
        elif code == best:
            multiplicity += 1
    return best, multiplicity, best_order


def read_records(path):
    record = None
    with open(path, encoding='ascii') as file:
        for line in file:
            if not line.strip() or line.startswith('#'):
                continue
            kind, *data = line.split()
            if kind in ('G', 'H', 'W'):
                if record is not None:
                    yield record
                record = (kind, data, {})
            elif record is not None and record[0] == 'W' and kind == 'B':
                mask = int(data[0])
                if mask in record[2]:
                    raise ValueError(f'duplicate mask {mask}')
                coeff = {}
                for entry in data[1:]:
                    i, r, c = map(int, entry.split(','))
                    if min(i, r) < 0 or (i, r) in coeff or not c:
                        raise ValueError(f'invalid bivariate entry {entry}')
                    coeff[i, r] = c
                record[2][mask] = coeff
            elif record is not None and kind == ('D' if record[0] == 'G' else 'P'):
                nums = list(map(int, data))
                key = tuple(nums[:2]) if kind == 'D' else nums[0]
                if key in record[2]:
                    raise ValueError(f'duplicate key {key}')
                record[2][key] = nums[2:] if kind == 'D' else nums[1:]
            else:
                raise ValueError(f'unexpected record {line!r}')
    if record is not None:
        yield record


def audit(path):
    if not __debug__:
        raise RuntimeError('run Python without -O for the audit')
    targets_by_name = {name: (n, edges, p) for name, n, edges, p in targets()}
    cases_seen, posts_seen = set(), set()
    ordinary_post_cases = {}
    post_polys = {}
    weighted = {name: (n, edges, rim, masks) for name, n, edges, rim, masks in weighted_cases()}
    weighted_seen = set()
    weighted_masks = weighted_terms = weighted_negative = 0
    canon = defaultdict(set)
    diagonal = {}
    bridge_checks = 0
    labels = Counter()
    stats = defaultdict(Counter)
    spanning_checks = tree_checks = brute_checks = direct_checks = fixed_checks = 0
    for kind, header, polys in read_records(path):
        name, s, *witness = header
        n, edges = decode(s)
        if kind == 'W':
            wn, es, rim, masks = weighted[name]
            assert (n, edges) == (wn, es) and witness == [encode(n, rim), '0', '9']
            assert name not in weighted_seen and set(polys) == set(masks)
            weighted_seen.add(name)
            for mask, poly in polys.items():
                collapsed = [0]*(2*n)
                for (i, r), c in poly.items():
                    collapsed[i+r] += c
                    weighted_negative += c < 0
                assert collapsed == post_polys[name][mask], (name, mask, 'weighted specialization')
                weighted_masks += 1
                weighted_terms += len(poly)
            continue
        if kind == 'H':
            assert name in POST_CASES and name not in posts_seen and witness == ['0', '9']
            assert (n, edges) == targets_by_name[name][:2]
            posts_seen.add(name)
            post_polys[name] = polys
            u, v = map(int, witness)
            assert set(polys) == {t for t in range(1 << n) if not t & ((1 << u) | (1 << v))}
            fixed_endpoint_audit(n, edges, u, v, polys)
            aggregate = [0]*(2*n)
            for mask, p in polys.items():
                assert len(p) == 2*n
                stats['fixed'][n] += 1
                stats['fixed_negative'][n] += sum(c < 0 for c in p)
                for k, c in enumerate(p):
                    if c:
                        aggregate[mask.bit_count()+k] += c
            assert aggregate == ordinary_post_cases[name]
            original_posts = (1 << 1) | (1 << 6) | (1 << 8)
            for mask in (0, original_posts):
                assert polys[mask] == direct_transfer(n, edges, u, v, mask), (name, mask)
                fixed_checks += 1
            continue
        assert not witness
        census = name.startswith('census-')
        if census:
            assert n <= 7
            rep, aut, order = canonical(n, edges)
            diagonal[n, rep] = [polys[i, i] for i in order]
            bridge_checks += bridge_audit(n, edges, polys, diagonal)
            assert rep not in canon[n], (name, 'repeated isomorphism class')
            canon[n].add(rep)
            labels[n] += factorial(n)//aut
            expected_pairs = set(pairs(n))
        else:
            assert name not in cases_seen and (n, edges) == targets_by_name[name][:2]
            cases_seen.add(name)
            query = targets_by_name[name][2]
            expected_pairs = {query} if query else set(pairs(n))
        assert set(polys) == expected_pairs, name
        assert all(len(p) == 2*n for p in polys.values()), name
        group = 'census' if census else 'targets'
        st = stats[group, n]
        st['graphs'] += 1
        st['pairs'] += len(polys)
        for p in polys.values():
            st['zero'] += not any(p)
            st['negative'] += sum(c < 0 for c in p)
            nz = [i for i, c in enumerate(p) if c]
            st['interior_zeros'] += (nz[-1]-nz[0]+1-len(nz)) if nz else 0
        try:
            endpoint_audit(n, edges, polys)
        except AssertionError as exc:
            raise AssertionError((name, s, exc.args)) from exc
        spanning_checks += len(polys)
        if name in POST_CASES:
            ordinary_post_cases[name] = polys[0, 9]
        if census and (n <= 4 or name in ('census-5-12', 'census-6-30', 'census-7-65')):
            assert enumerate_forests(n, edges, polys) == polys, name
            brute_checks += len(polys)
        if census and n >= 1 and len(edges) == n-1 and len(components(range(n), adjacency(n, edges))) == 1:
            for (u, v), p in polys.items():
                assert direct_transfer(n, edges, u, v) == p, (name, u, v)
                tree_checks += 1
        for example, uv in [('cube', (0, 7)), ('K4_bundle10', (0, 1)),
                            ('Petersen', (0, 7)), ('Hollom_triangles', (0, 9)),
                            ('GPZ_fan_0123', (0, 9)), ('Hollom_2_rim_bundle4', (0, 9))]:
            if name == example:
                assert direct_transfer(n, edges, *uv) == polys[uv], (name, uv)
                direct_checks += 1
    assert cases_seen == targets_by_name.keys() and posts_seen == weighted_seen == POST_CASES
    for n, count in enumerate([1, 1, 2, 4, 11, 34, 156, 1044]):
        assert len(canon[n]) == count and labels[n] == 1 << (n*(n-1)//2)
    print('# Ordinary rows summarized by base order')
    print('# group n graphs pairs zero_polynomials negative_coefficients interior_zeros')
    for (group, n), st in sorted((k, v) for k, v in stats.items() if isinstance(k, tuple)):
        print('#', group, n, *(st[x] for x in ('graphs', 'pairs', 'zero', 'negative', 'interior_zeros')))
    print('# Fixed-rung sets by n (n, sets, negative coefficients)')
    for n in sorted(stats['fixed']):
        print('# fixed', n, stats['fixed'][n], stats['fixed_negative'][n])
    print('# Bivariate fixed-post rows, nonzero coefficients, negative coefficients:',
          weighted_masks, weighted_terms, weighted_negative)
    print('# Each bivariate row specializes to the independent C++ fixed-post polynomial.')
    print('# Canonical classes and labelled orbit totals validated for orders 0..7.')
    print('# Endpoint polynomial checks:', spanning_checks)
    print('# Full polynomial checks by Python edge DFS:', brute_checks)
    print('# Full polynomial checks by Python transfer on census trees:', tree_checks)
    print('# Full polynomial checks by Python transfer on selected targets:', direct_checks)
    print('# Full polynomial checks by Python transfer on selected fixed post sets:', fixed_checks)
    print('# Bridge-path factorizations on distinct pairs in connected census graphs:', bridge_checks)
    print('# Fixed-post separation, geodesic and leading-coefficient checks:', sum(stats['fixed'].values()))
    print('# Fixed-post polynomial sums reconstruct all three ordinary witness polynomials.')


def hunt(path):
    count = 0
    for kind, (name, code, *_), polys in read_records(path):
        if kind != 'G':
            continue
        for (u, v), p in polys.items():
            count += 1
            lam = negative_witness(p)
            if lam is not None:
                n, edges = decode(code)
                independent = direct_transfer(n, edges, u, v)
                if p != independent or evaluate(independent, lam) >= 0:
                    raise ValueError(f'candidate failed independent check in {name}')
                print(name, code, u, v, f'lambda={lam}', f'D={evaluate(p, lam)}')
                return
    print(f'No negative value on (0,infinity) for {count} ordinary pair polynomials.')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    cmd = ap.add_subparsers(dest='action', required=True)
    cmd.add_parser('targets')
    cmd.add_parser('post-targets')
    cmd.add_parser('weights')
    check = cmd.add_parser('audit')
    check.add_argument('results')
    cmd.add_parser('hunt').add_argument('results')
    verify = cmd.add_parser('verify')
    verify.add_argument('graph6')
    verify.add_argument('u', type=int)
    verify.add_argument('v', type=int)
    verify.add_argument('--lambda', dest='lam', type=Fraction, default=Fraction(1))
    verify.add_argument('--method', choices=('transfer', 'dfs'), default='transfer')
    args = ap.parse_args()
    if args.action == 'audit':
        audit(args.results)
    elif args.action == 'weights':
        weighted_records()
    elif args.action == 'hunt':
        hunt(args.results)
    elif args.action in ('targets', 'post-targets'):
        for name, n, edges, query in targets():
            if args.action == 'post-targets':
                if name not in POST_CASES:
                    continue
                query = (0, 9)
            print(name, encode(n, edges), *(query or ()))
    else:
        n, edges = decode(args.graph6)
        if not (0 <= args.u < n and 0 <= args.v < n and args.lam > 0):
            ap.error('need positive lambda and vertices in 0..n-1')
        uv = args.u, args.v
        if args.method == 'dfs':
            p = enumerate_forests(n, edges, [uv])[uv]
        else:
            p = direct_transfer(n, edges, *uv)
        value = evaluate(p, args.lam)
        print('coefficients', *p)
        print(f'D({args.lam}) = {value}')
        print('counterexample' if value < 0 else 'inequality holds at this fugacity')


if __name__ == '__main__':
    main()

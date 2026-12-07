#!/usr/bin/env python3
"""Independent Fraction-based audit of recorded rational witnesses. Standard library only."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import comb, gcd, lcm
from pathlib import Path


@lru_cache(maxsize=512)
def probability(p, weights):
    """Normalize positive rational weights and propagate exact mass with an absorbing threshold."""
    if not 0 <= p <= 1 or not weights or min(weights) <= 0:
        raise ValueError('Expected p in [0,1] and positive weights')
    common = lcm(*(x.denominator for x in weights))
    numerators = [int(x*common) for x in weights]
    divisor = gcd(*numerators)
    numerators = [x//divisor for x in numerators]
    a,b = p.as_integer_ratio()
    cutoff = -(-a*sum(numerators)//b)
    states = {0: 1}
    for w in numerators:
        updated = {}
        for s,v in states.items():
            t = min(cutoff,s+w)
            updated[s] = updated.get(s,0)+(b-a)*v
            updated[t] = updated.get(t,0)+a*v
        states = updated
    assert sum(states.values()) == b**len(weights)
    return F(states.get(cutoff,0),b**len(weights))


def binomial_tail(n, k, p):
    return sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(k,n+1))


def extremal_witnesses(rows):
    """Find small-integer realizations of the exact fixed-slice optima."""
    count = 0
    largest = 0
    for m in range(2,9):
        pending = {(q,kind): target for (support,q), (upper,light) in rows.items() if support==m
                   for kind,target in [('max',upper),('light_min',light)] if target is not None}
        for large in range(1,129):
            for h in range(1,m+1):
                w = (1,)*(m-h)+(large,)*h
                for (q,kind),target in list(pending.items()):
                    if kind=='light_min' and w[-1]>=q*sum(w):
                        continue
                    if probability(q,w) == target:
                        del pending[q,kind]
                        count += 1
                        largest = max(largest,sum(w))
                        print(f"attained m={m} p={q} {kind}={target} w={','.join(map(str,w))}")
            if not pending:
                break
        if pending:
            raise ArithmeticError(f"integer witness search exhausted for {m}: {pending}")
    print(f"extrema_audit rational_witnesses={count} largest_total={largest}")


def audit(path):
    grid = {F(a,b) for b in range(3,49) for a in range(1,b//3+1)}
    for k in [1,2,3,4,6,9,12]:
        grid.add(F(1,3)-F(1,10**k))
        if k>=2:
            grid.add(F(1,4)+F(1,10**k))
    focus = {q for q in grid if q.denominator>48} | set(map(F,['1/3','1/4','1/5','2/7','3/10']))
    cases, hunt_supports, fixed_cases = set(), set(), {}
    checked = probes = light_probes = 0
    spots = set()
    chambers = {}
    intervals = {}
    for line in path.read_text().splitlines():
        kind, *fields = line.split()
        if kind not in ('C++', 'bias', 'hunt', 'fixed', 'NEGATIVE', 'spot', 'full', 'two', 'bound'):
            continue
        d = dict(z.split('=',1) for z in fields)
        if kind in ('full','two'):
            m = int(d['m'])
            assert (kind,m) not in chambers
            assert int(d['patterns'])==(1 if kind=='full' else m-1)
            assert int(d['upper_inconclusive'])==int(d['strong_inconclusive'])==0
            assert int(d['base_pieces'])>=int(d['cells'])>0
            assert int(d['strong_pieces'])>=int(d['light'])>=0
            chambers[kind,m] = int(d['cells'])
            continue
        if kind=='bound':
            m = int(d['m'])
            assert int(d['nodes'])==2*int(d['leaves'])-int(d['slabs'])
            assert F(d['light_surplus'])==F(3,256)
            intervals.setdefault(m,[]).append((F(d['lo']),F(d['hi'])))
            continue
        if kind=='C++':
            steps = int(d['steps'])
            assert int(d['biases']) == len(grid)
            continue
        m = int(d['m'])
        if kind=='spot':
            q = F(d['p'])
            w = tuple(map(F,d['w'].split(',')))
            assert len(w)==m and q==F(3,10) and probability(q,w)==F(d['probability'])
            key = m,int(d['generation'])
            assert key not in spots
            spots.add(key)
            continue
        if kind=='fixed':
            q = F(d['p'])
            assert (m,q) not in fixed_cases
            fixed_cases[m,q] = F(d['max']), (None if d['light_min']=='None' else F(d['light_min']))
            assert F(d['min']) == q <= F(d['max']) <= 1-(1-q)**m
            if d['light_min']=='None':
                assert m*q <= 1
            else:
                assert m*q > 1 and F(d['light_min']) >= q+F(3,256)
            continue
        if kind=='hunt':
            assert m not in hunt_supports
            hunt_supports.add(m)
            expected = sum(1+3*m+(steps*(3 if q in focus else 1) if m*q>1 else 30) for q in grid)
            assert int(d['probes'])==expected and int(d['biases'])==len(grid)
            assert int(d['negatives'])==0
            probes += expected
            light_probes += int(d['light'])
        if 'p' in d:
            q = F(d['p'])
            assert 0 < q <= F(1,3)
        if kind=='bias':
            assert (m,q) not in cases and F(d['min_gap'])==0
            cases.add((m,q))
            assert ('w' in d) == (m*q>1)
        if 'w' in d:
            weights = tuple(map(F,d['w'].split(',')))
            assert len(weights)==m and min(weights)>0
            gap = probability(q, weights)-q
            if kind=='NEGATIVE':
                raise ArithmeticError(f'Candidate at {q}, weights {weights}, recomputed gap {gap}')
            assert max(weights) < q*sum(weights)
            assert gap == F(d.get('light_gap', d.get('best_light_gap')))
            checked += 1
    assert set(fixed_cases) == {(m,q) for m in range(2,9)
                           for q in map(F,['1/3','1/4','1/5','2/7','3/10'])}
    assert cases=={(m,q) for m in range(2,19) for q in focus}
    assert hunt_supports==set(range(2,19))
    assert chambers.keys()==({('full',m) for m in range(2,9)} | {('two',m) for m in range(2,19)})
    assert set(intervals)==set(range(9,16))
    for m, rows in intervals.items():
        end = F(1,m)
        for lower,upper in sorted(rows):
            assert end == lower < upper
            end = upper
        assert end==F(1,3)
    assert spots=={(m,j) for m in range(2,19) for j in [5,10,20,25]}
    print(f"audit independent_witness_rows={checked} additional_spot_checks={len(spots)} "
          f"probes={probes} light_probes={light_probes}")
    extremal_witnesses(fixed_cases)
    q = F(1,3)
    assert probability(q,(1,1,1))==F(19,27)
    assert probability(F(1,3)+F(1,10**6),(1,1,1)) < F(1,3)+F(1,10**6)
    assert probability(F(0),(1,2,3))==1
    assert binomial_tail(4,2,F(1,4))-F(1,4) == F(3,256)
    # With n light weights, normalization gives one weight (n-1)/(3n).
    n = 39
    gap = probability(q, (n*(n-1),)+(2*n+1,)*n)-q
    assert gap==(1-q)*binomial_tail(n,(n+1)//2,q)-q*(1-q)**n
    assert 0 < gap < F(3,256)
    print(f"controls equal_three_at_third=19/27 equal_three_right_limit=7/27 "
          f"equal_four_right_limit_surplus_at_quarter=3/256 m40_light_surplus_at_third={gap}")


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('results',type=Path,nargs='?',default=Path(__file__).with_name('results.txt'))
    parser.add_argument('--witness',nargs=2,metavar=('P','WEIGHTS'))
    args = parser.parse_args()
    if args.witness:
        q, raw = args.witness
        q = F(q)
        weights = tuple(map(F,raw.split(',')))
        prob = probability(q,weights)
        print(f'p={q} probability={prob} gap={prob-q} normalized_sum={sum(x/sum(weights) for x in weights)}')
    else:
        audit(args.results)

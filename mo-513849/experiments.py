#!/usr/bin/env python3
"""MO 513849. Standard library; optional python-sat for the unrestricted K42 upper bound. All optimization checks use integers or Fractions."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
import random

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def graph(n, edge):
    return [sum(1 << j for j in range(n) if i != j and edge(i,j)) for i in range(n)]

def trianglefree(g):
    return all(not g[i] & g[j] for i,row in enumerate(g) for j in bits(row))

def proper(g, p, q):
    return len(p)==len(g) and all(0<=c<q for c in p) and all(
        p[i]!=p[j] for i,row in enumerate(g) for j in bits(row))

def dsatur(g,q=3):
    # Exact decision, no heuristic cutoff. Saturation only orders branches.
    n=len(g); p=[-1]*n; parts=[0]*q
    def rec(left):
        if not left: return True
        def dom(v): return [c for c in range(q) if not parts[c]&g[v]]
        v=min(bits(left),key=lambda v:(len(dom(v)),-(g[v]&left).bit_count(),v))
        for c in dom(v):
            was_empty=not parts[c]
            parts[c] |= 1<<v; p[v]=c
            if rec(left ^ (1<<v)): return True
            parts[c] ^= 1<<v; p[v]=-1
            if was_empty: break
        return False
    if rec((1<<n)-1):
        assert proper(g,p,q)
        return p

def maximal_independent(g):
    # Pivoted Bron-Kerbosch in the complement.
    full=(1<<len(g))-1; h=[full ^ (r | 1<<i) for i,r in enumerate(g)]
    def visit(r,p,x):
        if not (p|x):
            yield r; return
        u=max(bits(p|x),key=lambda u:(h[u]&p).bit_count())
        for v in bits(p & ~h[u]):
            yield from visit(r | 1<<v,p & h[v],x & h[v])
            p ^= 1<<v; x |= 1<<v
    return list(visit(0,full,0))

def frac_lp(n,sets):
    # Dictionary simplex on max sum(y_v), y>=0, sum_{v in I} y_v <= 1.
    # Basic slack start. Bland's variable-index rules avoid cycling.
    D=[[Q((I>>v)&1) for v in range(n)]+[Q(1)] for I in sets]
    D.append([Q(-1)]*n+[Q(0)])
    non=list(range(n)); base=list(range(n,n+len(sets)))
    while True:
        cols=[j for j in range(n) if D[-1][j]<0]
        if not cols: break
        s=min(cols,key=non.__getitem__)
        r=min((i for i in range(len(sets)) if D[i][s]>0),
              key=lambda i:(D[i][-1]/D[i][s],base[i]))
        pivot=D[r][s]; D[r][s]=1; row=D[r]=[x/pivot for x in D[r]]
        for i in range(len(D)):
            if i==r or not (a:=D[i][s]): continue
            D[i][s]=0
            D[i]=[x-a*y for x,y in zip(D[i],row)]
        non[s],base[r]=base[r],non[s]
    y=[Q(0)]*n; w=[Q(0)]*len(sets)
    for i,v in enumerate(base):
        if v<n: y[v]=D[i][-1]
    for j,v in enumerate(non):
        if v>=n: w[v-n]=D[-1][j]
    assert min(w)>=0 and min(y)>=0 and sum(y)==sum(w)==D[-1][-1]
    assert all(sum(y[v] for v in bits(I))<=1 for I in sets)
    assert all(sum(a for a,I in zip(w,sets) if I>>v&1)>=1 for v in range(n))
    return sum(y)

def measure(g):
    assert trianglefree(g)
    sets=maximal_independent(g)
    return max(I.bit_count() for I in sets),frac_lp(len(g),sets),dsatur(g) is not None

def entropy_tests():
    def log(name,g):
        a,f,c=measure(g)
        print(f'{name:23} n={len(g):2} alpha={a:2} chi_f={str(f):>5} 3col={c}')
        return a,f,c
    for t in range(2,9):
        n=3*t-1
        g=graph(n,lambda u,v:t<=(v-u)%n<=2*t-1)
        assert log(f'Andrasfai({t})',g)==(t,Q(n,t),True)
    pairs=list(combinations(range(5),2))
    log('Petersen',graph(10,lambda u,v:set(pairs[u]).isdisjoint(pairs[v])))
    C=graph(16,lambda u,v:(u^v).bit_count() in (1,4))
    assert log('Clebsch',C)==(5,Q(16,5),False)
    def myc(u,v):
        if u>v:u,v=v,u
        if v==10:return u>=5
        return u<5 and (v-u)%5 in (1,4)
    G=graph(11,myc)
    log('Groetzsch',G)
    for deleted in (0,5,10): # one vertex per displayed construction type
        keep=[v for v in range(11) if v!=deleted]
        log(f'Groetzsch minus {deleted}',graph(10,lambda i,j:myc(keep[i],keep[j])))
    # Independent finite certificate for attainment on K3 x Clebsch.
    # M = base vertices with at least two representatives; N(M) must be empty.
    valid=[]
    for M in range(1<<16):
        N=0
        for v in bits(M): N |= C[v]
        if not M&N: valid.append(16+2*M.bit_count()-N.bit_count())
    assert max(valid)==16
    print('K3 x Clebsch: n=48 alpha=16 chi_f=3; independent M checked:',len(valid))
    for n in (9,12,15,18,21):
        res=[]
        for seed in range(8):
            rng=random.Random(1000*n+seed); g=[0]*n
            edges=[(i,j) for i,j in combinations(range(n),2) if i%3!=j%3]
            rng.shuffle(edges)
            for i,j in edges:
                if rng.random()<0.45 and not g[i]&g[j]:
                    g[i]|=1<<j; g[j]|=1<<i
            a,f,c=measure(g); assert c
            res.append((f,seed,a,sum(map(int.bit_count,g))//2))
        f,seed,a,m=max(res)
        print(f'random n={n}: range [{min(res)[0]}, {f}]; max seed={seed} alpha={a} m={m}')

def cyclic(k):
    n=(3**k+1)//2; p=[pow(3,i,n) for i in range(k)]
    colors=[None]+[next(i for i,h in enumerate(p) if n<3*((h*d)%n)<2*n) for d in range(1,n)]
    assert all(colors[d]==colors[-d] for d in range(1,n))
    if k<=6:
        labels=[[3*((h*v)%n)//n for v in range(n)] for h in p]
        for i in range(k):
            g=graph(n,lambda u,v:colors[(v-u)%n]==i)
            assert trianglefree(g) and proper(g,labels[i],3)
    return n

def circulant_search(n,k):
    # No preselected graph/vertex labels. Assign the undirected distances to
    # colors. Every forbidden monochromatic signed sum d+e+f=0 forbids a triangle.
    m=n//2; dist=lambda x:min(x%n,(-x)%n)
    forb={tuple(sorted({a,b,dist(a+b)})) for a in range(1,m+1) for b in range(1,m+1) if dist(a+b)}
    forb.update(tuple(sorted({a,b,dist(a-b)})) for a in range(1,m+1) for b in range(1,a))
    groups=[0]*k; used={}; nodes=0
    def rec(d):
        nonlocal nodes
        nodes+=1
        if d==m+1:
            gs=[graph(n,lambda u,v:used[dist(u-v)]==c) for c in range(k)]
            return all(trianglefree(g) and dsatur(g) is not None for g in gs)
        for c in range(k):
            empty=not groups[c]; used[d]=c
            if not any(all(used[v]==c for v in t) for t in ending[d]):
                groups[c]+=1
                if rec(d+1):return True
                groups[c]-=1
            del used[d]
            if empty:break
        return False
    ending=defaultdict(list)
    for t in sorted(forb): ending[max(t)].append(t)
    ok=rec(1)
    print('circulant',n,k,('SAT '+''.join(str(used[d]) for d in range(1,m+1))) if ok else 'UNSAT (circulants only)', 'nodes',nodes)
    return ok

if __name__=='__main__':
    entropy_tests()
    for k in range(1,12):
        print('cyclic',k,cyclic(k),'verified', 'all edges and triangles' if k<=6 else 'all nonzero differences')
    for n in range(9,13):
        g0='0110220'  # also independently rediscovered by circulant_search(14,3)
        sub=[graph(n,lambda u,v:int(g0[min(abs(u-v),14-abs(u-v))-1])==i) for i in range(3)]
        assert all(trianglefree(g) and dsatur(g) is not None for g in sub)
        print(f'K{n}: 3-color restriction SAT; triangle and proper-label checks passed')
    for n,k in [(14,3),(15,3),(41,4),(42,4)]:
        circulant_search(n,k)

def type_feasible(points):
    """Exhaustive list-edge-coloring for fixed product labels. No triangle allowed."""
    n=len(points); k=len(points[0])
    gs=[[0]*n for _ in range(k)]
    es=[(u,v,tuple(i for i in range(k) if points[u][i]!=points[v][i])) for u,v in combinations(range(n),2)]
    def solve(start):
        if start==len(es): return True
        best=k+1
        for t in range(start,len(es)):
            u,v,D=es[t]; choices=[i for i in D if not gs[i][u]&gs[i][v]]
            if not choices:return False
            if len(choices)<best:
                best,idx,L=len(choices),t,choices
                if best==1:break
        es[idx],es[start]=es[start],es[idx]; u,v,_=es[start]
        for i in L:
            gs[i][u] |= 1<<v; gs[i][v] |= 1<<u
            if solve(start+1):return True
            gs[i][u] ^= 1<<v; gs[i][v] ^= 1<<u
        es[idx],es[start]=es[start],es[idx]
        return False
    return solve(0)

def slices(mask,dim):
    """Coordinate-major sections, with the fixed ternary digit deleted."""
    w=[0]*(dim*3)
    for x in bits(mask):
        p=1
        for i in range(dim):
            h,r=divmod(x,p); h,a=divmod(h,3)
            w[3*i+a] |= 1<<(h*p+r); p*=3
    return tuple(w)

def grid_census():
    two={s for s in range(512) if 4<=s.bit_count()<=5 and
         type_feasible([divmod(v,3) for v in bits(s)])}
    p4,p5=([s for s in sorted(two) if s.bit_count()==t] for t in (4,5))
    print('plane shapes 4,5:',len(p4),len(p5))
    # Slice a 14/15-set along the most significant digit; sort slice sizes WLOG.
    # For 14, all other slices have size >=4 since two together have at most 10.
    sections={s:slices(s,2) for s in two}
    def pre(a,b,c):
        return all((u | (v<<3) | (w<<6)) in two for u,v,w in zip(sections[a],sections[b],sections[c]))
    digit=list(product(range(3),repeat=3))
    perms=list(permutations(range(3)))
    group=[]
    for pi in perms:
        for f in product(perms,repeat=3):
            group.append([1<<(9*f[0][x[pi[0]]]+3*f[1][x[pi[1]]]+f[2][x[pi[2]]]) for x in digit])
    def orbit(s):
        pos=list(bits(s))
        return {sum(g[x] for x in pos) for g in group}
    shapes=set(); reps=[]
    for n in (15,14):
        seen=set(); good=0; tested=0
        for a,b,c in combinations_with_layers(p5,p5,p5 if n==15 else p4):
            s=a|(b<<9)|(c<<18)
            if s in seen or not pre(a,b,c):continue
            orb=orbit(s); seen.update(orb); tested+=1
            if not type_feasible([digit[x] for x in bits(s)]):continue
            good+=1
            if n==14:reps.append(s); shapes.update(orb)
            else:raise AssertionError('15-set exists!')
        print('3D size',n,'plane-admissible orbits',tested,'feasible orbits',good)
    return sorted(shapes),reps

def combinations_with_layers(A,B,C):
    # Permuting levels of the last coordinate changes no feasibility.
    for i,a in enumerate(A):
        for j in range(i,len(B)):
            for c in (C[j:] if C is B else C):yield a,B[j],c

def grid42(shapes,reps):
    # All twelve 3D sections must be legal 14-sets. Start with one layer up to symmetry.
    sec=[slices(s,3) for s in shapes]; pos={s:i for i,s in enumerate(shapes)}
    completions=defaultdict(set)
    for s in shapes:completions[s&511,(s>>9)&511].add(s>>18)
    # Map a restriction on the final layer to a bitset of compatible shape IDs.
    bytecount=(len(shapes)+7)//8
    raw=[defaultdict(lambda:bytearray(bytecount)) for _ in range(9)]
    for i,t in enumerate(sec):
        for axis,h in enumerate(t):raw[axis][h][i//8] |= 1<<(i%8)
    inv=[{h:int.from_bytes(b,'little') for h,b in d.items()} for d in raw]
    @lru_cache(None)
    def compatible(axis,a,b):
        return sum(inv[axis].get(c,0) for c in completions.get((a,b),()))
    # For fixed axis and (A,B), different allowed masks c select disjoint IDs.
    from pysat.solvers import Solver
    from time import monotonic
    candidates=0
    for case,a in enumerate(reps,1):
        start=monotonic(); sa=sec[pos[a]]; options=[]
        for ib,b in enumerate(shapes):
            sb=sec[ib]
            ids=compatible(0,sa[0],sb[0])
            for axis in range(1,9):
                if not ids:break
                ids &= compatible(axis,sa[axis],sb[axis])
            options.extend((b,shapes[ic]) for ic in bits(ids) if ic>=ib)
        candidates+=len(options)
        # One SAT problem for all remaining support pairs of this orbit.
        with Solver(name='cadical195') as sol:
            nv=81   # 1+x = site x is selected
            def fresh():
                nonlocal nv
                nv+=1
                return nv
            def add(c):sol.add_clause(c)
            left={}; right={}
            for offset,D,side in [(27,left,0),(54,right,1)]:
                for b in sorted({pair[side] for pair in options}):
                    t=D[b]=fresh()
                    for v in bits(b):add([-t,1+offset+v])
            pairs=[]
            for b,c in options:
                t=fresh(); pairs.append(t); add([-t,left[b]]); add([-t,right[c]])
            add(pairs)
            for x in bits(a): add([x+1])
            pts=list(bits(a))+list(range(27,81)); E={}
            for x,y in combinations(pts,2):
                d={i:fresh() for i in range(4) if x//(3**i)%3!=y//(3**i)%3}
                E[x,y]=d; add([-x-1,-y-1,*d.values()])
            for x,y,z in combinations(pts,3):
                d,e,f=E[x,y],E[x,z],E[y,z]
                for i in d.keys() & e.keys() & f.keys():add([-d[i],-e[i],-f[i]])
            if sol.solve():raise AssertionError('42-set exists!')
        print(f'K42 case {case}/{len(reps)}: {len(options)} supports UNSAT ({monotonic()-start:.2f}s)',flush=True)
    print('K42: all',candidates,'section-compatible placements excluded; unrestricted UNSAT')

if __name__=='__main__':
    import sys
    shapes,reps=grid_census()
    print('3D feasible 14-sets',len(shapes),'reps',len(reps),flush=True)
    if '--k42' in sys.argv:grid42(shapes,reps)

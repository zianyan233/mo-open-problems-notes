"""Green function via Poissonization and the one-dimensional heat-kernel Fourier coefficients.
With h_j(t)=exp(-t)*I_j(t), the n-dimensional Green value is
n*integral_0^infty product_i h_|x_i|(t) dt. This follows by interleaving
the coordinate steps in the exponential generating function of walks and
integrating each power of t against exp(-n*t).
Compare every pair of signed increments of l1 norm <= R. Coordinate
permutations and reflections preserve the Green values. Different pairs
with the same three coordinate shapes require only a single comparison.
Decimal quadrature is for discovery. The certify_*.py scripts give exact
certificates for specific witnesses.
"""
from decimal import Decimal as D, getcontext
from itertools import combinations_with_replacement
from functools import lru_cache
import sys

getcontext().prec = 43
pi = D('3.1415926535897932384626433832795028841971693993751')
radius = int(sys.argv[1]) if len(sys.argv) > 1 else 4
mesh = int(sys.argv[2]) if len(sys.argv) > 2 else 12
dims = list(map(int, sys.argv[3:])) or [3,4,5,6,7,8,10,20]

def points(n):
    yield ()
    for k in range(1,min(n,radius)+1):
        for s in combinations_with_replacement(range(1,radius+1), k):
            if sum(s) <= radius:
                yield s

def sums(a,b,n):
    def rec(i, rem, ab):
        if i == len(a):
            if len(a)+len(rem) <= n:
                yield tuple(sorted(x for x in ab+rem if x))
            return
        yield from rec(i+1, rem, ab+(a[i],))
        for v in set(rem):
            j=rem.index(v)
            rest=rem[:j]+rem[j+1:]
            for x in {a[i]+v,abs(a[i]-v)}:
                yield from rec(i+1, rest, ab+(x,))
    return set(rec(0,b,()))

def scaled_bessel(t, kmax):
    if t < 72:
        fac=(-t).exp()
        out=[]
        for k in range(kmax+1):
            if k:
                fac=fac*t/(2*k)
            term=s=fac
            j=0
            while True:
                j+=1
                term *= t*t/(4*j*(j+k))
                new=s+term
                if new==s:
                    break
                s=new
            out.append(s)
        return out
    normal=1/(2*pi*t).sqrt()
    out=[]
    for k in range(kmax+1):
        v=s=D(1)
        for m in range(1,115):
            v=v*((2*m-1)**2-4*k*k)/(8*m*t)
            new=s+v
            if s==new:
                break
            s=new
        out.append(s*normal)
    return out

def main():
    cases={}
    green={}
    for n in dims:
        pts=list(points(n))
        cases[n]=[(a,b,c) for i,a in enumerate(pts) for b in pts[i:] for c in sorted(sums(a,b,n))]
        green[n]={v:D(0) for triple in cases[n] for v in triple}
    # t = exp(u). The slowest tail at +infinity is O(exp(-u/2)) for n=3.
    for j in range(-76*mesh,148*mesh+1):
        t=(D(j)/mesh).exp()
        I=scaled_bessel(t,2*radius)
        ratios=[v/I[0] for v in I]
        @lru_cache(None)
        def weight(s):
            return weight(s[:-1])*ratios[s[-1]] if s else D(1)
        for n in dims:
            f=D(n)*t*I[0]**n/mesh
            for s in green[n]:
                green[n][s]+=f*weight(s)
    for n in dims:
        g=green[n]
        d={k:v**(-D(1)/(n-2)) if k else D(0) for k,v in g.items()}
        rows=[(d[c]-d[a]-d[b],a,b,c) for a,b,c in cases[n] if a and b]
        pos=[row for row in rows if row[0]>D('1e-25')]
        worst=max(rows)
        print('n',n,'distinct increment/total shapes',len(cases[n]),'violations',len(pos),'max deficit (d(a+b)-d(a)-d(b))',worst)
        print('  G(0), G(e), G(2e), G(e1+e2):',*(str(g[k])[:32] for k in [(),(1,),(2,),(1,1)]))
        print('  collinear e,e:', d[(2,)]-2*d[(1,)],'2e,2e:',d[(4,)]-2*d[(2,)],flush=True)
        if pos: print('  first violations', sorted(pos,key=lambda s:sum(s[1])+sum(s[2]))[:3],flush=True)
if __name__=='__main__':
    main()

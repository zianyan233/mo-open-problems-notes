"""Exact finite walk counts and outward rational Fourier tail bounds on the cubic lattice.

Proof of the tail estimate.  Write phi(theta)=sum_i cos(theta_i)/3 on the
cube [-pi,pi]^3, with Lebesgue measure divided by (2*pi)^3. Fourier inversion
gives p_k(m e1) as the integral of phi^k cos(m theta_1). Translation by
(pi,pi,pi) on the torus makes the two signs of phi contribute equally when
k and m have the same parity. Other times have zero probability.

Put r=|theta|, y=r^2/6, J_k=(3/(2*pi*k))^(3/2), the full normalized Gaussian
integral of exp(-k*y) over R^3. On r<=1 the cosine Taylor bounds give
1-y <= phi <= 1-y+y^2/2 <= exp(-11*y/12). The same polynomial bounds enclose
exp(-y). Thus for k>=1024 and m<=2 the integrated absolute error between
phi^k cos(m theta_1) and exp(-k*y) on this ball is at most the full-space
integral of
  (k/2)*y^2*exp(-3*k*y/4) + (m^2/2)*theta_1^2*exp(-k*y).
The Gaussian moments (differentiate J_k twice for the first integral) give
at most (15/8*(4/3)^(7/2) + 3*m^2/2)*J_k/k < 12*J_k/k.

For r>1 and phi>=0, the chord bound 1-cos(t)>=2*t^2/pi^2 implies
phi^k <= exp(-2*k*r^2/(3*pi^2)) <= exp(-k/15). The torus has normalized
volume 1. Its total contribution there is <= J_k/k, since J_k>k^(-3/2)/5
and exp(k/15)>=(k/15)^8/8! >= 5*k^(5/2) for k>=1024. The full Gaussian
outside the unit ball contributes <= exp(-k/12)*J_(k/2) <= J_k/k,
using exp(k/12)>=(k/12)^2/2 >= 3*k. Combining the three estimates and
restoring the parity factor two gives |p_k(m e1)-2*J_k|<=2*J_k*14/k.

For the allowed parity, monotone integral comparison bounds the sum of
k^(-3/2) over k>K between 1/sqrt(K+2) and 1/sqrt(K-1). The rational
roundings below therefore bound the full remainder on either side.
"""
from fractions import Fraction as F
from math import comb
from decimal import Decimal as D, getcontext

def axial_walks(k,m):
    # j pairs of transverse steps.  The two transverse coordinates rotate
    # to two independent sign walks, giving binom(2j,j)^2 transverse loops.
    if k<m or (k-m)%2: return 0
    hi,lo=(k+m)//2,(k-m)//2
    term=comb(k,lo)
    total=term
    for j in range(lo):
        term,rem=divmod(term*(2*j+2)*(2*j+1)*(hi-j)*(lo-j),(j+1)**4)
        assert not rem
        total+=term
    return total

def bounds(m):
    K=1024
    numerator=0
    for k in range(K+1):
        numerator=numerator*6+axial_walks(k,m)
    partial=F(numerator,6**K)
    # 2*(3/(2*pi))^(3/2) is in [659/1000,661/1000].
    # First omitted time of the matching parity is K+1 or K+2.
    # 32.04^2 > K+2, and 31.98^2 < K-1.
    # See the Fourier error estimate in the report below.
    assert F(1602,50)**2>K+2 and F(1599,50)**2<K-1
    assert F(659,1000)**2 < 4*(3/(2*F(22,7)))**3
    assert 4*(3/(2*F(314,100)))**3 < F(661,1000)**2
    lower=F(659,1000)*(1-F(14,K))/F(1602,50)
    upper=F(661,1000)*(1+F(14,K))/F(1599,50)
    return partial, partial+lower, partial+upper

def dec(f): return D(f.numerator)/D(f.denominator)
if __name__=='__main__':
    getcontext().prec=25
    a=bounds(1); b=bounds(2)
    for m,(s,lo,hi) in enumerate([a,b],1):
        print(f'm={m}, S_1024={dec(s)}, G within [{dec(lo)}, {dec(hi)}]')
    assert a[1]>2*b[2]
    print('rigorous lower bound for G(e)-2G(2e):', dec(a[1]-2*b[2]))

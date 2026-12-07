"""Independent rational verification of the dimension-four certificate, including its boundary."""
from fractions import Fraction as F
from make_cert import solve, sq, adj, zero

_,_,lows,highs=solve(42,.25)
def L(a):return F(lows.get(a,0),10**9)
def U(a):return F(highs[a],10**9) if a in highs else F(1,4*(sq(a)+2))
def mean(f,a):return sum(map(f,adj(a)))/8
shell={b for a in highs for b in adj(a)}-highs.keys()
for a in highs.keys()|shell:
    assert 0<=L(a)<=2 and U(a)>=0
    assert U(a)>=(a==zero)+mean(U,a)
    if L(a):
        assert L(a)+F(1,10**7)<=(a==zero)+mean(L,a)
# For the entire exterior (beyond the shell), r=|x|^2, v=x_i.
# Each neighbor pair's sum for the unscaled kernel 1/(r+2) is at most
# 2/(r+3)*(1+4*v^2/((r+3)^2-4*r)), by v^2<=r. Summing and averaging
# gives <=1/(r+2) since (r+3)^2-4*r - r*(r+2) = 9.
print(len(highs),'interior classes and',len(shell),'boundary classes checked')
for a in [(0,0,0,2),(0,0,0,4)]:print(a,L(a),U(a))
assert L((0,0,0,2))>4*U((0,0,0,4))

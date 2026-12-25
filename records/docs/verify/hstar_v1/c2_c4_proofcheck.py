# Checks the explicit analytic bounds used in hstar_verify_1.md for C2 and C4 (cheap, exact rationals / mpmath).
import math
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 30
def ff(a,k):
    r=1
    for i in range(k): r*=a-i
    return r
print("== C2: crude neighbour bound M <= 720n p1 + 8(2n-1)K p2 ; condition (1+eta)M/(1-(1+eta)p1) <= ln(1+eta)")
for n in [1000,1001,1500,2000,10**4,10**6,10**9]:
    p1=Fr(1,6*n*(6*n-1)); p2=Fr(1,ff(6*n,6)); K=6*n*(6*n-6)*(6*n-12)*750
    m=max(60*n*p1+(2*n-1)*K*p2, 60*n*p1+math.comb(2*n,2)*6*(6*n)**2*750*p2); eta=24*m
    M=720*n*p1+8*(2*n-1)*K*p2
    e=mp.mpf(eta.numerator)/eta.denominator; Mm=mp.mpf(M.numerator)/M.denominator; P1=mp.mpf(p1.numerator)/p1.denominator
    lhs=(1+e)*Mm/(1-(1+e)*P1); rhs=mp.log(1+e)
    S=180*n*n*p1+math.comb(2*n,2)*K*p2; Sm=mp.mpf(S.numerator)/S.denominator
    L=mp.e**(-(1+e)*Sm/(1-(1+e)*P1))
    print(n, "n*eta=%s n*M=%s n*lhs=%s n*ln(1+eta)=%s ok=%s L(n)=%s" % (mp.nstr(n*e,8),mp.nstr(n*Mm,8),mp.nstr(n*lhs,8),mp.nstr(n*rhs,8),lhs<=rhs,mp.nstr(L,10)))
print("\n== C4: analytic constant  c_B = 3ln5-ln2-1 + 2t/(1-t) + 2/(2n-w),  t=w/(2n)<=0.005, n>=1000")
c0=3*math.log(5)-math.log(2)-1
cB=c0+2*0.005/0.995+2/(2*1000*0.995)
print("3ln5-ln2-1 =",c0," worst c_B <=",cB," (claim 3.1682)  slack per w/2 =",3.1682-cB)
print("0.5*ln3 =",0.5*math.log(3)," excess over 0.5493 =",0.5*math.log(3)-0.5493)
# exact A_w vs claim for some (n,w), and the analytic bound
def coef(n,d):
    h=d//2; tot=0
    for c in range(h//3+1):
        for b in range((h-3*c)//2+1):
            a=h-3*c-2*b
            if a+b+c<=n: tot+=math.factorial(n)//(math.factorial(a)*math.factorial(b)*math.factorial(c)*math.factorial(n-a-b-c))*15**(a+b)
    return tot
def lnfr(x): return math.log(x.numerator)-math.log(x.denominator)
for n,w in [(1400,14),(2000,20),(3000,14),(3000,30),(5000,50)]:
    A=Fr(math.comb(2*n,w)*coef(n,3*w),math.comb(6*n,3*w))
    t=w/(2*n)
    claim=0.5493+1/(36*w)+(w/2)*(3.1682+math.log(w/n))
    anal=0.5*math.log(3)+1/(36*w)-1/(12*w+1)+(w/2)*(math.log(w/n)+c0+2*t/(1-t)+2/(2*n-w))
    print(f"n={n} w={w}: lnA={lnfr(A):.6f}  analytic bound={anal:.6f}  claim={claim:.6f}")
# large n, w=0.01n: saddle-point upper bound inf_x on exact binomials (log-gamma), effective constant
print("\nlarge-n check via saddle bound  ln A_w <= lnC(2n,w)-lnC(6n,3w)+inf_x[n ln g(x)-3w ln x]:")
for n in [10**4,10**5,10**6,10**8]:
    for w in [14, int(0.001*n)//2*2, int(0.01*n)//2*2]:
        if w<14: continue
        f=lambda s: n*mp.log(1+15*mp.e**(2*s)+15*mp.e**(4*s)+mp.e**(6*s))-3*w*s
        s0=mp.log(mp.sqrt(w/(10*n)))
        s=mp.findroot(lambda s: mp.diff(f,s), s0)
        lb=mp.log(mp.binomial(2*n,w))-mp.log(mp.binomial(6*n,3*w))+f(s)
        c=(lb-0.5493-1/(36*w))/(w/2)-mp.log(mp.mpf(w)/n)
        print(f"  n={n} w={w}: effective constant of saddle bound = {mp.nstr(c,7)} (claim 3.1682)")

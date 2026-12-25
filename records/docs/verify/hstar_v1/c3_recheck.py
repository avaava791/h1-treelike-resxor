# independent recomputation of n^2 * sum_{w=4..12 even} RHS_C3(n,w) at n=1000 (exact rationals) and exponent check
from fractions import Fraction as Fr
from math import factorial as f
def rhs(n,w):
    h=3*w//2; s=Fr(0)
    for c in range(h//3+1):
        for b in range((h-3*c)//2+1):
            a=h-3*c-2*b; s+=Fr(n**(a+b+c)*15**(a+b), f(a)*f(b)*f(c))
    return Fr((2*n)**w,f(w))*Fr(f(3*w),(6*n-3*w+1)**(3*w))*s
v=sum(1000**2*rhs(1000,w) for w in range(4,13,2))
print("n^2*sum RHS at n=1000 =", float(v), " <= 3477:", v<=3477)
print("max exponent 2+w+3w/2 vs 3w:", [(w,2+w+3*w//2,3*w) for w in range(4,13,2)])

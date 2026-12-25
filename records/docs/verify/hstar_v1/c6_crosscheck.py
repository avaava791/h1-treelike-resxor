# Independent cross-check of C6 without scipy optimizers: brute-force minimisation over dense grids in
# s=ln x and t=ln y (Psi is convex in (s,t) for fixed kappa,omega, so a dense grid + local refinement suffices),
# then max over a (kappa, omega) grid.  Float only (the rigorous part is c6_rigorous.py).
import numpy as np, math
L2=math.log(2)
def H(p): return 0.0 if p<=0 or p>=1 else -(p*math.log2(p)+(1-p)*math.log2(1-p))
C=np.array([math.comb(20,j) for j in range(1,20)],float)
def fx_min(w):
    s=np.linspace(-12,3,30001)
    v=(np.log1p(15*np.exp(2*s)+15*np.exp(4*s)+np.exp(6*s)) - 6*w*s)/L2
    i=v.argmin(); s2=np.linspace(s[max(i-2,0)],s[min(i+2,len(s)-1)],2001)
    v2=(np.log1p(15*np.exp(2*s2)+15*np.exp(4*s2)+np.exp(6*s2)) - 6*w*s2)/L2
    return v2.min()
def gy_min(k,w):
    t=np.linspace(-14,2,32001)
    lnnc=np.logaddexp.reduce(np.log(C)[:,None]+np.arange(1,20)[:,None]*t[None,:],axis=0)
    v=(k*lnnc+(1-k)*np.logaddexp(0,20*t))/(10*L2) - 2*w*t/L2
    i=v.argmin()
    if i==0: return -math.inf
    t2=np.linspace(t[i-2],t[min(i+2,len(t)-1)],2001)
    lnnc=np.logaddexp.reduce(np.log(C)[:,None]+np.arange(1,20)[:,None]*t2[None,:],axis=0)
    v2=(k*lnnc+(1-k)*np.logaddexp(0,20*t2))/(10*L2) - 2*w*t2/L2
    return v2.min()
def infpsi(k,w): return H(k)/10+gy_min(k,w)+fx_min(w)-6*H(w)
best=(-9,)
for k in np.linspace(0,0.3,31):
    for w in np.concatenate([np.linspace(0.005,0.05,91),np.linspace(0.05,0.5,46)[1:]]):
        v=infpsi(k,w)
        if v>best[0]: best=(v,k,w)
print("coarse max inf Psi = %.6f at kappa=%.3f omega=%.4f"%best)
best=(-9,)
for k in np.linspace(0.28,0.3,11):
    for w in np.linspace(0.017,0.023,61):
        v=infpsi(k,w)
        if v>best[0]: best=(v,k,w)
print("refined max inf Psi = %.7f at kappa=%.4f omega=%.5f"%best)
for k in [0.0,0.1,0.2,0.3]:
    print("kappa=%.1f: max over omega grid = %.6f"%(k,max(infpsi(k,w) for w in np.linspace(0.005,0.5,496))))

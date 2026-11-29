# C6: numerical grid of inf_{x,y} Psi(kappa, omega; x, y); independent code.
# Psi separates: Psi = H(k)/10 + Gy(k,w) + Fx(w) - 6H(w), with
#   Fx(w) = inf_x log2 g(x) - 6 w log2 x        (convex in s=ln x)
#   Gy(k,w) = inf_y [k log2 nc(y) + (1-k) log2(1+y^20)]/10 - 2 w log2 y   (convex in s=ln y)
import numpy as np, math, sys, time
from scipy.optimize import minimize_scalar
LN2 = math.log(2)
def H(p):
    if p <= 0 or p >= 1: return 0.0
    return -(p*math.log2(p) + (1-p)*math.log2(1-p))
def log2g(s):  # s = ln x ; log2(1+15x^2+15x^4+x^6), stable
    x2 = math.exp(2*s)
    if s < 0:
        return math.log1p(15*x2 + 15*x2*x2 + x2**3)/LN2
    # factor x^6
    u = math.exp(-2*s)
    return (6*s + math.log1p(15*u + 15*u*u + u**3))/LN2
def log2nc(s):  # log2((1+y)^20 - 1 - y^20) = log2(sum_{j=1}^{19} C(20,j) y^j)
    # sum C(20,j) e^{js}, j=1..19, logsumexp
    terms = [math.log(math.comb(20,j)) + j*s for j in range(1,20)]
    m = max(terms)
    return (m + math.log(sum(math.exp(t-m) for t in terms)))/LN2
def log2_1py20(s):
    t = 20*s
    if t < 0: return math.log1p(math.exp(t))/LN2
    return (t + math.log1p(math.exp(-t)))/LN2
def Fx(w):
    f = lambda s: log2g(s) - 6*w*s/LN2
    r = minimize_scalar(f, bounds=(-40, 10), method='bounded', options={'xatol':1e-12})
    return r.fun, math.exp(r.x)
def Gy(k, w):
    if k > 20*w: return -math.inf, 0.0
    f = lambda s: (k*log2nc(s) + (1-k)*log2_1py20(s))/10 - 2*w*s/LN2
    r = minimize_scalar(f, bounds=(-60, 10), method='bounded', options={'xatol':1e-12})
    return r.fun, math.exp(r.x)
def infPsi(k, w):
    gy, y = Gy(k, w); fx, x = Fx(w)
    return H(k)/10 + gy + fx - 6*H(w), x, y
if __name__ == '__main__':
    t0 = time.time()
    K = np.linspace(0, 0.30, 61); W = np.linspace(0.005, 0.5, 199)
    best = (-1e9,)
    rows = []
    for k in K:
        for w in W:
            v, x, y = infPsi(k, w)
            rows.append((k, w, v, x, y))
            if v > best[0]: best = (v, k, w, x, y)
    print("coarse grid 61x199: max inf Psi = %.6f at kappa=%.4f omega=%.4f (x=%.6f, y=%.6f)" % best)
    # profile: for each kappa max over omega
    for k in [0, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3]:
        vals = [(infPsi(k, w)[0], w) for w in np.linspace(0.005, 0.5, 991)]
        v, w = max(vals)
        print("kappa=%.2f: max_omega inf Psi = %.6f at omega=%.4f" % (k, v, w))
    # refine near best
    k0, w0 = best[1], best[2]
    vals = []
    for k in np.linspace(max(0,k0-0.01), min(0.3,k0+0.01), 41):
        for w in np.linspace(max(0.005,w0-0.01), min(0.5,w0+0.01), 201):
            vals.append((infPsi(k,w)[0], k, w))
    v,k,w = max(vals)
    _, x, y = infPsi(k,w)
    print("refined: max inf Psi = %.8f at kappa=%.5f omega=%.5f x=%.6f y=%.6f" % (v,k,w,x,y))
    # values at boundary omega=0.005 and omega=0.5
    for k in [0, 0.1, 0.3]:
        print("kappa=%.2f omega=0.005: %.6f ; omega=0.5: %.6f" % (k, infPsi(k,0.005)[0], infPsi(k,0.5)[0]))
    print("time %.1fs" % (time.time()-t0))

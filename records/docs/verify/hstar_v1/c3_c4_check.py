# C1 (small brute force), C3 (exact rationals), C4 (exact / log-space evaluation of A_w vs claimed bound)
import math, itertools, sys, time
from fractions import Fraction as Fr
from math import comb, factorial, lgamma, log, exp
def coef_g_pow(n, d):
    """[x^d] g(x)^n, exact integer; g = 1+15x^2+15x^4+x^6"""
    if d % 2: return 0
    h = d // 2; tot = 0
    for c in range(h//3 + 1):
        for b in range((h - 3*c)//2 + 1):
            a = h - 3*c - 2*b
            if a + b + c > n: continue
            tot += factorial(n) // (factorial(a)*factorial(b)*factorial(c)*factorial(n-a-b-c)) * 15**(a+b)
    return tot
def A_exact(n, w):
    return Fr(comb(2*n, w) * coef_g_pow(n, 3*w), comb(6*n, 3*w))
# ---- C1 brute force: P_w via subsets of stubs, and via random bijections (small n) ----
print("== C1 brute force ==")
for n, w in [(2, 2), (3, 2), (3, 4), (4, 2)]:
    S = 6*n; k = 3*w
    cnt = 0
    for sub in itertools.combinations(range(S), k):
        c = [0]*n
        for t in sub: c[t//6] += 1
        if all(x % 2 == 0 for x in c): cnt += 1
    print(f"n={n} w={w}: #even {3*w}-subsets = {cnt}, [x^{3*w}]g^n = {coef_g_pow(n, 3*w)}")
# ---- C3 ----
def rhs_C3(n, w):
    h = 3*w//2; s = Fr(0)
    for c in range(h//3 + 1):
        for b in range((h - 3*c)//2 + 1):
            a = h - 3*c - 2*b
            s += Fr(n**(a+b+c) * 15**(a+b), factorial(a)*factorial(b)*factorial(c))
    return Fr((2*n)**w, factorial(w)) * Fr(factorial(3*w), (6*n - 3*w + 1)**(3*w)) * s
print("\n== C3 ==")
for n in [1000, 1001, 1500, 2000, 10**4, 10**5]:
    tot_rhs = Fr(0); tot_A = Fr(0); line = []
    for w in range(4, 13, 2):
        r = rhs_C3(n, w); A = A_exact(n, w)
        assert A <= r
        tot_rhs += r; tot_A += A
        line.append(f"w={w}: n^2 A={float(n*n*A):.4f} n^2 RHS={float(n*n*r):.4f}")
    print(f"n={n}: n^2*sum A_w = {float(n*n*tot_A):.5f} ; n^2*sum RHS = {float(n*n*tot_rhs):.5f}")
    if n in (1000, 10**5): print("   " + "; ".join(line))
# monotonicity check (numerical, exact rationals) for n=1000..1100 and some larger
prev = None; ok = True
for n in list(range(1000, 1101)) + [2000, 5000, 10**4, 10**6]:
    v = sum(n*n*rhs_C3(n, w) for w in range(4, 13, 2))
    if prev is not None and v > prev: ok = False; print("NOT monotone at", n)
    prev = v
print("n^2*sum RHS nonincreasing on checked n:", ok)
print("exact n^2*sum RHS at n=1000 as decimal:", f"{float(sum(1000**2*rhs_C3(1000, w) for w in range(4,13,2))):.6f}", "(claimed bound 3477)")
# ---- C4 ----
print("\n== C4 ==")
def logA(n, w):
    """ln A_w in floating point via log-sum-exp over (a,b,c); w even"""
    h = 3*w//2; terms = []
    # truncated sum: for fixed c the terms in b are log-concave (unimodal); stop once 80 nats below the
    # running maximum after the peak (neglected tail < 1e-30 relative); same for c.
    best = -1e300
    for c in range(h//3 + 1):
        cbest = -1e300
        for b in range((h - 3*c)//2 + 1):
            a = h - 3*c - 2*b
            if a+b+c > n: continue
            t = lgamma(n+1) - lgamma(a+1) - lgamma(b+1) - lgamma(c+1) - lgamma(n-a-b-c+1) + (a+b)*log(15)
            terms.append(t); cbest = max(cbest, t)
            if t < cbest - 80: break
        if cbest < best - 80: break
        best = max(best, cbest)
    m = max(terms); lc = m + log(sum(exp(t-m) for t in terms))
    lC2n = lgamma(2*n+1) - lgamma(w+1) - lgamma(2*n-w+1)
    lC6n = lgamma(6*n+1) - lgamma(3*w+1) - lgamma(6*n-3*w+1)
    return lC2n + lc - lC6n
def logclaim(n, w):
    return 0.5493 + 1/(36*w) + (w/2)*(3.1682 + log(w/n))
# exact rational spot checks against the float routine
for n, w in [(1400, 14), (2000, 20), (3000, 30)]:
    A = A_exact(n, w)
    print(f"exact check n={n} w={w}: ln A exact={math.log(A.numerator)-math.log(A.denominator):.10f} float={logA(n,w):.10f} claim={logclaim(n,w):.6f}")
worst = (-1e9,)
for n in [1400, 2000, 3000, 5000, 10**4, 3*10**4, 10**5, 10**6]:
    ws = list(range(14, int(0.01*n)+1, 2))
    if len(ws) > 60:
        ws = sorted(set(ws[:20] + ws[::max(1, len(ws)//30)] + ws[-10:]))
    for w in ws:
        d = logA(n, w) - logclaim(n, w)
        if d > worst[0]: worst = (d, n, w)
    dl = logA(n, ws[-1]) - logclaim(n, ws[-1])
    print(f"n={n}: max over sampled w of [ln A_w - ln claim] so far = {worst[0]:.5f} (at n={worst[1]}, w={worst[2]}); at w={ws[-1]}: {dl:.4f}, per (w/2): {dl/(ws[-1]/2):.5f}")
# effective exponent: c(n,w) such that A_w = sqrt(3) e^{1/36w} (e^c w/n)^{w/2}
print("\neffective exponent c with A_w = exp(0.5493+1/(36w))*(e^c*w/n)^(w/2):")
for n, w in [(10**4, 14), (10**4, 100), (10**5, 1000), (10**6, 10000)]:
    c = (logA(n, w) - 0.5493 - 1/(36*w)) / (w/2) - log(w/n)
    print(f"  n={n} w={w}: c={c:.5f} (claim 3.1682)")

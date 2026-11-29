# 著者：avaava791 / 2026-11-25 / independent verifier (Claude Opus 5.5)
# F2: compare log A_w with log RHS for even w in [14, 0.01 n].
# Exact big-integer coefficient for n <= 20000; lgamma/logsumexp (float64) for larger n.
# Also evaluates the analytic upper bound U_w used in the proof (see hstar_verify_2.md).
import sys, math
import numpy as np
from math import comb, lgamma, log
from scipy.special import gammaln, logsumexp

C0 = 0.5494; C1 = 3.1682

def log_rhs(n, w):
    return C0 + 1/(36*w) + (w/2)*(C1 + log(w/n))

def coeff_exact(n, w):
    # [x^{3w}](1+15x^2+15x^4+x^6)^n = sum over a,b,c: 2a+4b+6c=3w of multinomial * 15^{a+b}
    k = 3*w//2                      # a + 2b + 3c = k
    tot = 0
    f = math.factorial
    for c in range(k//3 + 1):
        for b in range((k-3*c)//2 + 1):
            a = k - 3*c - 2*b
            if a + b + c > n: continue
            tot += comb(n, a) * comb(n-a, b) * comb(n-a-b, c) * 15**(a+b)
    return tot

def logA_exact(n, w):
    num = comb(2*n, w) * coeff_exact(n, w)
    den = comb(6*n, 3*w)
    # log of a big rational
    return (math.log(num) if num < 1e300 else _biglog(num)) - _biglog(den)

def _biglog(x):
    s = x.bit_length() - 60
    if s <= 0: return math.log(x)
    return math.log(x >> s) + s*math.log(2)

def logA_float(n, w):
    k = 3*w//2
    cs, bs = [], []
    for c in range(k//3 + 1):
        b = np.arange((k-3*c)//2 + 1)
        cs.append(np.full_like(b, c)); bs.append(b)
    c = np.concatenate(cs).astype(float); b = np.concatenate(bs).astype(float)
    a = k - 3*c - 2*b
    terms = gammaln(n+1) - gammaln(a+1) - gammaln(b+1) - gammaln(c+1) - gammaln(n-a-b-c+1) + (a+b)*log(15)
    lc = logsumexp(terms)
    lb = lambda N, K: lgamma(N+1) - lgamma(K+1) - lgamma(N-K+1)
    return lb(2*n, w) + lc - lb(6*n, 3*w)

def log_U(n, w):
    # analytic bound of the proof: sqrt3 e^{1/(36w)} (62.5 w/(e n))^{w/2} exp(E), E as below
    k = 1.5*w
    E = k*k/(15*n) + k**3/(3375*n*n) + sum(-math.log1p(-i/(6*n)) - i/(6*n) for i in range(3*w)) + 3*w*(3*w-1)/(12*n)
    return 0.5*log(3) + 1/(36*w) + (w/2)*(log(62.5) - 1 + log(w/n)) + E

if __name__ == "__main__":
    out = []
    worst = (1e9, None)
    for n in [1400, 1600, 2000, 5000, 20000]:
        mn = (1e9, None)
        for w in range(14, int(0.01*n) + 1, 2):
            la = logA_exact(n, w); lr = log_rhs(n, w); lu = log_U(n, w)
            if abs(la - logA_float(n, w)) > 1e-8: print("float/exact mismatch", n, w)
            assert la <= lu + 1e-9, (n, w, la, lu)
            assert lu <= lr, (n, w, lu, lr)
            mn = min(mn, (lr - la, w))
        print(f"n={n} exact: min over w of logRHS-logA = {mn[0]:.4f} at w={mn[1]}"); sys.stdout.flush()
        worst = min(worst, (mn[0], (n, mn[1])))
    for n in [10**5, 10**6]:
        mn = (1e9, None); ws = list(range(14, int(0.01*n) + 1, 2))
        if n == 10**6: ws = ws[:200] + ws[-50:]
        for w in ws:
            la = logA_float(n, w); lr = log_rhs(n, w); lu = log_U(n, w)
            assert la <= lu + 1e-6 and lu <= lr, (n, w)
            mn = min(mn, (lr - la, w))
        print(f"n={n} float: min logRHS-logA = {mn[0]:.4f} at w={mn[1]} ({len(ws)} values of w)"); sys.stdout.flush()
    # per-(w/2) exponent: (2/w)(logA - log sqrt3 - 1/(36w)) - log(w/n) vs 3.1682, at w/n = 0.01
    for n in [2000, 20000]:
        w = int(0.01*n); w -= w % 2
        la = logA_exact(n, w)
        print(f"n={n}, w={w}: effective constant (2/w)(logA-log sqrt3)-log(w/n) = {(2/w)*(la-0.5*log(3)-1/(36*w))-log(w/n):.5f}  (claim 3.1682; leading ln62.5-1={log(62.5)-1:.5f})")
    print("all asserts passed; worst margin", worst)

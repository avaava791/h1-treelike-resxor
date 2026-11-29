# 著者：avaava791 / 2026-11-25 / independent verifier (Claude Opus 5.5)
# F1: exact rational evaluation of p1, p2, K, S1, S2, m, M, eta, check (iii), L(n).
from fractions import Fraction as Fr
from math import comb
import mpmath as mp
mp.mp.dps = 40

def ff(x, k):
    r = 1
    for i in range(k):
        r *= x - i
    return r

def quantities(n):
    p1 = Fr(1, 6*n*(6*n-1))
    p2 = Fr(1, ff(6*n, 6))
    K = 6*n*(6*n-6)*(6*n-12)*750
    S1 = 180*n*n*p1
    S2 = comb(2*n, 2)*K*p2
    seat = 60*n*p1 + (2*n-1)*K*p2
    stub_def = 60*n*p1 + comb(2*n, 2)*6*(6*n)**2*750*p2
    stub_exact = 60*n*p1 + comb(2*n, 2)*K*p2 / n      # by symmetry: 6*K*C(2n,2)/(6n)
    m = max(seat, stub_def)
    M = 12*m
    eta = 2*M
    iii = (1+eta)*(1-(1+eta)*M)
    expo = (1+eta)*(S1+S2)/(1-(1+eta)*p1)
    return dict(p1=p1, p2=p2, K=K, S1=S1, S2=S2, seat=seat, stub_def=stub_def,
                stub_exact=stub_exact, m=m, M=M, eta=eta, iii=iii, expo=expo)

if __name__ == "__main__":
    for n in [1000, 2000, 5000, 20000, 10**5, 10**6]:
        q = quantities(n)
        assert q['stub_exact'] <= q['stub_def']
        assert q['iii'] >= 1
        L = mp.exp(-mp.mpf(q['expo'].numerator)/q['expo'].denominator)
        print(f"n={n}: S1={float(q['S1']):.10f} S2={float(q['S2']):.3e} seat={float(q['seat']):.6e} "
              f"stub_def={float(q['stub_def']):.6e} m={float(q['m']):.6e} M={float(q['M']):.6e} "
              f"(iii)-1={float(q['iii']-1):.4e} exponent={float(q['expo']):.12f}")
        print(f"   L(n) = {mp.nstr(L, 20)}   exponent exact = {q['expo'].numerator}/{q['expo'].denominator}" if n <= 1000 else
              f"   L(n) = {mp.nstr(L, 20)}")
    # (iii) holds iff M <= (sqrt2-1)/2; scan M over n>=1000 (monotone check on a grid)
    prev = None
    for n in list(range(1000, 3001)) + [5000, 10**4, 10**5]:
        M = quantities(n)['M']
        if prev is not None and n <= 3000:
            assert M < prev
        prev = M
    print("M decreasing on n=1000..3000; max M at n=1000:", float(quantities(1000)['M']),
          " threshold (sqrt2-1)/2 =", (2**0.5-1)/2)

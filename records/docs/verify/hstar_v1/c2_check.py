# C2: (i) brute-force the conflict counts for small n (type-1 vs type-1, type-2 vs type-1),
# (ii) exact rational evaluation of S1, S2, m, eta, p1, L(n), true neighbour sum bound M(n),
#      and the LLL condition (1+eta) M / (1-(1+eta)p1) <= ln(1+eta), for many n >= 1000,
# (iii) Monte Carlo estimate of Pr[S] at n=1000 for comparison with L(1000).
import itertools, math, sys, time
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 40
def ff(a, k):
    r = 1
    for i in range(k): r *= (a - i)
    return r
# ---------- (i) brute force conflict counts ----------
def type1_events(n):
    # seats: row r has seats 3r,3r+1,3r+2 ; stubs: var v has stubs 6v..6v+5
    ev = []
    for r in range(2*n):
        for (a, b) in [(0,1),(0,2),(1,2)]:
            s, s2 = 3*r+a, 3*r+b
            for v in range(n):
                for t in range(6):
                    for t2 in range(6):
                        if t != t2: ev.append(((s, 6*v+t), (s2, 6*v+t2)))
    return ev
def conflict(A, B):
    dA = dict(A); dB = dict(B)
    for s in dA:
        if s in dB and dA[s] != dB[s]: return True
    iA = {t: s for s, t in A}; iB = {t: s for s, t in B}
    for t in iA:
        if t in iB and iA[t] != iB[t]: return True
    return False
print("== brute-force conflict counts ==")
for n in [3, 4, 5, 6]:
    ev = type1_events(n)
    assert len(ev) == 180*n*n
    A = ev[0]
    c11 = sum(1 for B in ev if B != A and conflict(A, B))
    # a type-2 event: rows 0 and 1, variables 0,1,2; row0 seats -> stubs 0,6,12 ; row1 seats -> 1,7,13
    D = ((0,0),(1,6),(2,12),(3,1),(4,7),(5,13))
    c21 = sum(1 for B in ev if conflict(D, B))
    print(f"n={n}: type1-type1 conflicts={c11} (formula 198n-63={198*n-63}); type2-type1 conflicts={c21} (formula 504n-324={504*n-324})")
# ---------- (ii) exact quantities ----------
def quantities(n):
    p1 = Fr(1, 6*n*(6*n-1))
    p2 = Fr(1, ff(6*n, 6))
    K = 6*n*(6*n-6)*(6*n-12)*750          # type-2 events per row pair
    N2 = math.comb(2*n, 2)*K
    S1 = 180*n*n*p1
    S2 = N2*p2
    m = max(60*n*p1 + (2*n-1)*K*p2, 60*n*p1 + math.comb(2*n,2)*6*(6*n)**2*750*p2)
    eta = 24*m
    # rigorous upper bounds for the true neighbour sums
    stub_cnt2 = Fr(N2, n)       # type-2 events containing a given stub (exact, by symmetry 6*N2/(6n))
    M1 = (198*n-63)*p1 + ((2*n-1)*K + 2*stub_cnt2)*p2       # for a type-1 event
    M2 = (504*n-324)*p1 + (2*(2*n-1)*K + 6*stub_cnt2)*p2    # for a type-2 event
    M = max(M1, M2)
    return dict(p1=p1, p2=p2, S1=S1, S2=S2, m=m, eta=eta, M1=M1, M2=M2, M=M)
def L_of(Q):
    e = Q['eta']; return mp.e**(-(1+mp.mpf(e.numerator)/e.denominator)*mp.mpf((Q['S1']+Q['S2']).numerator)/(Q['S1']+Q['S2']).denominator / (1-(1+mp.mpf(e.numerator)/e.denominator)*mp.mpf(Q['p1'].numerator)/Q['p1'].denominator))
def fr2mp(x): return mp.mpf(x.numerator)/x.denominator
print("\n== exact quantities ==")
print("n, n*m(given), n*M1, n*M2, n*eta, S1, S2, LLL slack ln(1+eta)-(1+eta)M/(1-(1+eta)p1), L(n), L(n)*e^5")
worst = None
ns = list(range(1000, 1201)) + [1500, 2000, 5000, 10**4, 10**5, 10**6, 10**8, 10**12]
for n in ns:
    Q = quantities(n)
    eta = fr2mp(Q['eta']); M = fr2mp(Q['M']); p1 = fr2mp(Q['p1'])
    slack = mp.log(1+eta) - (1+eta)*M/(1-(1+eta)*p1)
    # also the same check if one (wrongly) took M = m
    slack_m = mp.log(1+eta) - (1+eta)*fr2mp(Q['m'])/(1-(1+eta)*p1)
    rel = slack / eta
    if worst is None or rel < worst[0]: worst = (rel, n)
    if n in (1000, 1001, 1100, 1200, 1500, 2000, 5000, 10**4, 10**5, 10**6, 10**8, 10**12):
        L = L_of(Q)
        print(n, mp.nstr(n*fr2mp(Q['m']),8), mp.nstr(n*fr2mp(Q['M1']),8), mp.nstr(n*fr2mp(Q['M2']),8), mp.nstr(n*eta,8),
              mp.nstr(fr2mp(Q['S1']),10), mp.nstr(fr2mp(Q['S2']),8), mp.nstr(slack,8), mp.nstr(L,10), mp.nstr(L*mp.e**5,8))
    assert slack > 0
print("min over checked n of slack/eta =", mp.nstr(worst[0],8), "at n =", worst[1])

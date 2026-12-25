# 著者：avaava791 / 2026-11-25 / independent verifier (Claude Opus 5.5)
# F1(i): brute-force event counts for small n (no use of the K formula), plus Monte Carlo of S1, S2.
import itertools, numpy as np, sys
from math import comb

def type2_counts(n):
    """Rows e (seats 0,1,2) and e' (seats 3,4,5); stubs 0..6n-1, var(a)=a//6.
    Count injective maps of the 6 seats meeting the type-2 condition; also count those using stub 0."""
    N = 6*n
    trip = np.array(list(itertools.permutations(range(N), 3)), dtype=np.int32)
    var = trip // 6
    distinct = (var[:, 0] != var[:, 1]) & (var[:, 0] != var[:, 2]) & (var[:, 1] != var[:, 2])
    vs = np.sort(var, axis=1)
    tot = 0; with0 = 0
    for i in np.nonzero(distinct)[0]:
        a = trip[i]
        ok = distinct & (vs == vs[i]).all(axis=1)
        # disjoint stubs
        ok &= ~np.isin(trip, a).any(axis=1)
        c = int(ok.sum())
        tot += c
        with0 += c if 0 in a else int((ok & (trip == 0).any(axis=1)).sum())
    return tot, with0

def type1_counts(n):
    # events = sets {(s,a),(s',b)}, s != s' in one row, a != b stubs of one variable
    ev = set()
    rows = 2*n
    for r in range(rows):
        seats = [3*r, 3*r+1, 3*r+2]
        for s, t in itertools.permutations(seats, 2):
            for v in range(n):
                for a, b in itertools.permutations(range(6*v, 6*v+6), 2):
                    ev.add(frozenset([(s, a), (t, b)]))
    tot = len(ev)
    seat0 = sum(1 for e in ev if any(x[0] == 0 for x in e))
    stub0 = sum(1 for e in ev if any(x[1] == 0 for x in e))
    return tot, seat0, stub0

for n in [3, 4]:
    K = 6*n*(6*n-6)*(6*n-12)*750
    t1, s0, b0 = type1_counts(n)
    print(f"n={n} type1: total={t1} (180n^2={180*n*n}), seat0={s0} (60n={60*n}), stub0={b0} (60n={60*n})")
    t, w0 = type2_counts(n)
    # per pair: all K events contain every seat of e,e'; events containing stub 0 summed over all C(2n,2) pairs
    print(f"n={n} type2 per pair: brute={t} K={K};  per pair with stub0={w0}; "
          f"over all pairs={comb(2*n,2)*w0}, formula C(2n,2)K/n={comb(2*n,2)*K//n}, bound C(2n,2)*6*(6n)^2*750={comb(2*n,2)*6*(6*n)**2*750}")
    sys.stdout.flush()

# Monte Carlo of E[#occurring type-1 events]=S1, E[#type-2]=S2 at n=1000
rng = np.random.default_rng(12345)
n = 1000; T = 400
c1 = c2 = 0
for _ in range(T):
    sig = rng.permutation(6*n)
    v = (sig // 6).reshape(2*n, 3)
    c1 += int((v[:, 0] == v[:, 1]).sum() + (v[:, 0] == v[:, 2]).sum() + (v[:, 1] == v[:, 2]).sum())
    d = (v[:, 0] != v[:, 1]) & (v[:, 0] != v[:, 2]) & (v[:, 1] != v[:, 2])
    vs = np.sort(v[d], axis=1)
    _, cnt = np.unique(vs, axis=0, return_counts=True)
    c2 += int((cnt*(cnt-1)//2).sum())
print(f"MC n=1000, T={T}: mean type1={c1/T:.4f} (S1=5.0008), mean type2={c2/T:.4f} (S2=0.0069)")

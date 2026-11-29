#!/usr/bin/env python3
"""s2b_profile.py : s2_firstmoment.py と同じ期待値 E_k を、双対語の重み w の範囲ごとに分けて出す。
  E_k[w<=wsmall] : 小さい双対語（重み wsmall 以下。配置モデルでは重複した式なども含む）
  E_k[w>wsmall]  : それ以外
使い方: python3 s2b_profile.py h wsmall n1 n2 ..."""
import sys
from math import comb, log2
from s2_firstmoment import gpow_coeffs, KPoly

def profile(n, h, wsmall):
    mp = 2 * n
    t = mp // 20 if h == 20 else int(mp / h)
    Bp = min(t, (mp - 1) // h)
    r0 = mp - (h + 1) - h * (Bp - 1)
    g = gpow_coeffs(n)
    logP = [None] * (mp + 1)
    for w in range(0, mp + 1, 2):
        num = g[3 * w // 2]
        logP[w] = (log2(num) - log2(comb(6 * n, 3 * w))) if num > 0 else None
    kp = KPoly(mp + Bp + 80)
    binpoly = lambda m: [comb(m, i) for i in range(m + 1)]
    def ncpoly(m):
        c = binpoly(m); c[0] -= 1; c[m] -= 1; return c
    one_h = [0] * (h + 1); one_h[0] = 1; one_h[h] = 1
    one_h1 = [0] * (h + 2); one_h1[0] = 1; one_h1[h + 1] = 1
    NC = kp.pack(ncpoly(h)); NC1 = kp.pack(ncpoly(h + 1))
    ONE = kp.pack(one_h); ONE1 = kp.pack(one_h1); R0P = kp.pack(binpoly(r0))
    onepow = [1]
    for j in range(1, Bp):
        onepow.append(onepow[-1] * ONE)
    ncpow = 1; ncpow_prev = None
    small = []; large = []; argw = []
    for k in range(0, Bp + 1):
        Q = 0
        if k >= 1:
            Q += NC1 * comb(Bp - 1, k - 1) * ncpow_prev * onepow[Bp - k]
        if k <= Bp - 1:
            Q += ONE1 * comb(Bp - 1, k) * ncpow * onepow[Bp - 1 - k]
        Q *= R0P
        coef = kp.unpack(Q, mp)
        s = l = 0.0; best = (-1e9, None)
        for w in range(0, mp + 1, 2):
            c = coef[w]
            if k == 0 and (w == 0 or w == mp):
                c -= 1
            if c > 0 and logP[w] is not None:
                lg = log2(c) + logP[w]
                # 補集合（u と u+1）は同じ nc を持つ。小さい側の重み min(w, m'-w) で分ける
                val = 2.0 ** lg if lg < 1000 else float('inf')   # 大きすぎる項は inf（n >= 2000 で起きる）
                if min(w, mp - w) <= wsmall:
                    s += val
                else:
                    l += val
                    if lg > best[0]:
                        best = (lg, w)
        small.append(s); large.append(l); argw.append(best[1])
        ncpow_prev = ncpow; ncpow = ncpow * NC
    return Bp, r0, small, large, argw

if __name__ == "__main__":
    h = int(sys.argv[1]); wsmall = int(sys.argv[2])
    for a in sys.argv[3:]:
        n = int(a)
        Bp, r0, small, large, argw = profile(n, h, wsmall)
        print(f"n={n} m'={2*n} h={h} B'={Bp} |R0|={r0} wsmall={wsmall}")
        print("  小さい双対語 (min(w,m'-w) <= wsmall) の E_k: " + " ".join(f"{k}:{e:.1e}" for k, e in enumerate(small) if e > 1e-12))
        cum = 0.0; D = -1
        line = []
        for k, e in enumerate(large):
            line.append(f"{k}:{e:.1e}(w={argw[k]})")
        print("  それ以外の E_k（最大項の重み）: " + " ".join(line[:min(len(line), 60)]))
        for thr in (1e-6, 1e-3, 1e-1):
            cum = 0.0; D = -1
            for k, e in enumerate(large):
                if cum + e < thr:
                    cum += e; D = k
                else:
                    break
            print(f"  和が {thr:g} 未満に収まる最大の D = {D}  (D/B' = {D/Bp:.3f}, 幅 floor(D/3) = {D//3})")

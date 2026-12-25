#!/usr/bin/env python3
"""s2_firstmoment.py : 仮定 (H*) の一次モーメントの見積もり（配置モデルでの厳密な期待値）。
設定：(3,6)-正則、m' = 2n。列 0 の処理順のブロック（s1_locality.py の make_blocks と同じ切り方：
  ブロック 1 は h+1 個、あとは h 個、B' 個、残り R0）。
双対語 u in C^perp = ker A^T について nc(u) := u が一定（全 0 か全 1）でないブロックの数。
 E_k := E[ #{u in C^perp : nc(u) = k} ]（k = 0 は u = 0, 1 を除く）を配置モデルで厳密に計算する。
   P_w = [x^{3w}] (1 + 15x^2 + 15x^4 + x^6)^n / C(6n, 3w)   （重み w の決まった集合が双対語になる確率）
   Q_k(y) = 「nc = k」の集合の重みの母関数
 D(delta) := max{ D : sum_{k=0}^{D} E_k < delta }。regular_xor は「単純」の条件つきなので
 delta には 1/P(単純) ~ e^5 の余裕を見る（下で delta = 1e-4 を使う）。
使い方: python3 s2_firstmoment.py h n1 n2 ...   （wt(b) の偶奇は B' が t と同じになる側で計算）
"""
import sys
from math import comb, log2


def gpow_coeffs(n):
    """(1 + 15y + 15y^2 + y^3)^n の係数（整数、厳密）。P G' = n P' G の漸化式"""
    p = [1, 15, 15, 1]
    g = [0] * (3 * n + 1)
    g[0] = 1
    for s in range(0, 3 * n):
        acc = 0
        for i in (1, 2, 3):
            if s + 1 - i >= 0:
                acc += (n * i - (s + 1 - i)) * p[i] * g[s + 1 - i]
        q, r = divmod(acc, s + 1)
        assert r == 0
        g[s + 1] = q
    return g


class KPoly:
    """係数が非負整数の多項式を、1 個の整数に詰めて掛け算する（Kronecker 置換）"""

    def __init__(self, K):
        self.K = K; self.mask = (1 << K) - 1

    def pack(self, c):
        x = 0
        for i, a in enumerate(c):
            x |= a << (i * self.K)
        return x

    def unpack(self, x, deg):
        return [(x >> (i * self.K)) & self.mask for i in range(deg + 1)]


def run(n, h, delta=1e-4, verbose=True):
    mp = 2 * n
    t = mp // 20 if h == 20 else int(mp / h)       # h = 20 のとき t = floor(0.05 m')
    Bp = min(t, (mp - 1) // h)
    r0 = mp - (h + 1) - h * (Bp - 1)
    g = gpow_coeffs(n)
    C6 = [None] * (mp + 1)
    logP = [None] * (mp + 1)
    for w in range(0, mp + 1, 2):
        num = g[3 * w // 2]
        logP[w] = (log2(num) - log2(comb(6 * n, 3 * w))) if num > 0 else None
    K = mp + Bp + 80
    kp = KPoly(K)
    def binpoly(m):
        return [comb(m, i) for i in range(m + 1)]
    def ncpoly(m):
        c = binpoly(m); c[0] -= 1; c[m] -= 1; return c
    one_h = [0] * (h + 1); one_h[0] = 1; one_h[h] = 1          # 1 + y^h
    one_h1 = [0] * (h + 2); one_h1[0] = 1; one_h1[h + 1] = 1    # 1 + y^{h+1}
    NC = kp.pack(ncpoly(h)); NC1 = kp.pack(ncpoly(h + 1))
    ONE = kp.pack(one_h); ONE1 = kp.pack(one_h1); R0P = kp.pack(binpoly(r0))
    # (1+y^h)^j を j = 0..Bp-1 まで
    onepow = [1]
    for j in range(1, Bp):
        onepow.append(onepow[-1] * ONE)
    Es = []
    ncpow = 1                                      # nc(y)^k
    ncpow_prev = None                              # nc(y)^{k-1}
    cum = 0.0; D = -1
    kmax = Bp
    for k in range(0, kmax + 1):
        # Q_k = [第1ブロックが非一定] nc1 * C(Bp-1,k-1) nc^{k-1} (1+y^h)^{Bp-k}
        #     + [第1ブロックが一定]   (1+y^{h+1}) * C(Bp-1,k) nc^k (1+y^h)^{Bp-1-k}
        Q = 0
        if k >= 1:
            Q += NC1 * comb(Bp - 1, k - 1) * ncpow_prev * onepow[Bp - k]
        if k <= Bp - 1:
            Q += ONE1 * comb(Bp - 1, k) * ncpow * onepow[Bp - 1 - k]
        Q *= R0P
        coef = kp.unpack(Q, mp)
        tot = 0.0
        for w in range(0, mp + 1, 2):
            c = coef[w]
            if k == 0 and (w == 0 or w == mp):
                c -= 1                              # u = 0, u = 1 を除く
            if c > 0 and logP[w] is not None:
                tot += 2.0 ** (log2(c) + logP[w])
        Es.append(tot)
        if cum + tot < delta and D == k - 1:
            cum += tot; D = k
        elif D == k - 1:
            pass
        ncpow_prev = ncpow
        ncpow = ncpow * NC
        if D < k and k > D + 3:
            break
    if verbose:
        print(f"n={n} m'={mp} h={h} t={t} B'={Bp} |R0|={r0}  delta={delta}")
        print("   k : E_k = " + "  ".join(f"{k}:{e:.2e}" for k, e in enumerate(Es)))
        print(f"   D(delta) = {D}   D/B' = {D/Bp:.3f}   幅 w = floor(D/3) = {D//3}   下界 2^(w-3) の指数 = {D//3-3}")
    return D, Bp, Es


if __name__ == "__main__":
    h = int(sys.argv[1])
    for a in sys.argv[2:]:
        run(int(a), h)

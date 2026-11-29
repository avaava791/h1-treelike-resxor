#!/usr/bin/env python3
"""e55 (I)・(III)：小さい重みの期待数の厳密な上界と、全体の上界 U(n)、n_0。
A_w := C(2n,w)·P_w、P_w = [x^{3w}]g(x)^n / C(6n,3w)、g = 1+15x²+15x⁴+x⁶（配置モデル）。
(Ia) w = 4..12（偶数）：A_w ≤ (2n)^w/w! · (3w)!/(6n−3w+1)^{3w} · Σ_{a+2b+3c=3w/2} n^{a+b+c}15^{a+b}/(a!b!c!)。n²·(右辺) は n について非増加（w ≥ 4）
(Ia′) 14 ≤ w ≤ 0.01n：A_w ≤ e^{0.5494+1/(36w)}·(e^{3.1682}·w/n)^{w/2}（½ln3 = 0.5493061 を切り上げ）（x² = w/(10n) の鞍点の評価＋Robbins の Stirling、w/n ≤ 0.01）
(II) cover.py の箱：E_{k,w} ≤ (6n+1)·(1+y)^{40}·2^{2|Q|}·2^{n·U_box}
U(n) := 2·[S_Ia + S_Ia′ + S_II]（2 は補集合 u ↦ u+1）。Pr_単純[事象] ≤ U(n)/Pr_配置[単純]"""
import json, sys, math
from fractions import Fraction
from math import comb, factorial, lgamma, log, log2, exp
def Ia_bound(w, n):
    """厳密な有理数で"""
    s = Fraction(0); half = 3*w//2
    for c in range(half//3 + 1):
        for b in range((half - 3*c)//2 + 1):
            a = half - 3*c - 2*b
            s += Fraction(n**(a+b+c) * 15**(a+b), factorial(a)*factorial(b)*factorial(c))
    return Fraction((2*n)**w, factorial(w)) * Fraction(factorial(3*w), (6*n - 3*w + 1)**(3*w)) * s
def gpow_coeffs(n):
    p = [1, 15, 15, 1]; g = [0]*(3*n+1); g[0] = 1
    for s in range(0, 3*n):
        acc = 0
        for i in (1, 2, 3):
            if s+1-i >= 0: acc += (n*i - (s+1-i)) * p[i] * g[s+1-i]
        q, r = divmod(acc, s+1); assert r == 0; g[s+1] = q
    return g
def A_exact(w, n, g=None):
    g = g or gpow_coeffs(n)
    return Fraction(comb(2*n, w) * g[3*w//2], comb(6*n, 3*w))
def S_Ia(n):
    return sum(Ia_bound(w, n) for w in range(4, 13, 2))
def S_Iap(n):
    """14 ≤ w ≤ 0.01n の和の上界：項の対数は w について凸なので端点の最大 × 項の数"""
    wmax = int(0.01*n)
    if wmax < 14: return 0.0
    f = lambda w: 0.5494 + 1/(36*14) + (w/2)*(3.1682 + log(w/n))   # ½ln3 = 0.5493061… を 0.5494 に切り上げ
    return (wmax//2) * exp(max(f(14), f(wmax)))
def load_boxes(fn):
    B = json.load(open(fn))['boxes']
    return [(b['U'], 40*log2(1+b['y']) + 2*b['Qabs']) for b in B]
def log2_S_II(n, boxes):
    m = max(n*U + c for U, c in boxes)
    return log2((n/2+1)*(0.03*n+1)*(6*n+1)) + m
if __name__ == "__main__":
    boxes = load_boxes(sys.argv[1])
    print("照合：A_w の厳密値（配置モデル）と (Ia) の上界")
    for n in (1000, 2000):
        g = gpow_coeffs(n)
        tot = 0
        for w in (4, 6, 8):
            ex = float(A_exact(w, n, g)); ub = float(Ia_bound(w, n)); tot += ex
            print(f"  n={n} w={w}: A_w = {ex:.4e}  上界 {ub:.4e}  n^(w/2)·A_w = {ex*n**(w/2):.1f}")
        print(f"  n={n}: Σ_{{w=4,6,8}} A_w = {tot:.4e}（補集合込み ×2 = {2*tot:.4e}）")
    n0 = 1000
    c_Ia = float(S_Ia(n0)) * n0**2
    print(f"(Ia) n0={n0} での n²·S_Ia = {c_Ia:.1f}（n ≥ {n0} で S_Ia ≤ {c_Ia:.1f}/n²）")
    print(" n        2·S_Ia      2·S_Ia'     log2(2·S_II)   U(n)")
    for n in (2000, 5000, 10000, 20000, 30000, 50000, 100000, 200000):
        a = 2*c_Ia/n**2; b = 2*S_Iap(n); l2 = 1 + log2_S_II(n, boxes)
        U = a + b + (2**l2 if l2 > -1000 else 0)
        print(f" {n:7d}  {a:.3e}  {b:.3e}  {l2:9.2f}   {U:.3e}")

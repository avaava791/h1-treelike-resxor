#!/usr/bin/env python3
"""s3_exponent.py : (H*) の一次モーメントの指数（n -> 無限大での 1 次の指数。数値の最適化）。
 設定：(3,6)-正則、m' = 2n、ブロックの長さ h、ブロック数 B' = m'/h（R0 と第 1 ブロックの +1 は無視）。
 重み w = omega*m' の双対語で、非一定のブロックが k = kappa*B' 個、全 1 のブロックが j = iota*B' 個のものの
 期待数の指数（n あたり、log2）：
   Phi = (2/h) * [ H(kappa, iota, 1-kappa-iota) + kappa * inf_y( log2 nc(y) - sigma*log2 y ) ]
         + inf_x( log2 g(x) - 6*omega*log2 x ) - 6*H(omega)
   nc(y) = (1+y)^h - 1 - y^h,  g(x) = 1 + 15x^2 + 15x^4 + x^6,  sigma = h*(omega - iota)/kappa （非一定ブロック 1 個あたりの重み）
 出力：kappa ごとの max_{iota, omega} Phi（omega >= omega_min）と、それが負である最大の kappa。
使い方: python3 s3_exponent.py h [omega_min]"""
import sys
import numpy as np

def H2(p):
    p = np.clip(p, 1e-300, 1)
    return -p * np.log2(p)

def inf_log(fun_log2, s, lo=-40.0, hi=40.0):
    """inf over y>0 of fun_log2(log y) - s*log2(y)。log y について凸なので三分探索"""
    f = lambda ly: fun_log2(ly) - s * ly / np.log(2)
    for _ in range(200):
        a = lo + (hi - lo) / 3; b = hi - (hi - lo) / 3
        if f(a) < f(b): hi = b
        else: lo = a
    return f((lo + hi) / 2)

def log2g(lx):       # log2 g(x), x = e^{lx}
    v = np.logaddexp.reduce([0.0, np.log(15) + 2 * lx, np.log(15) + 4 * lx, 6 * lx])
    return v / np.log(2)

def make_log2nc(h):
    from math import lgamma
    lc = np.array([lgamma(h + 1) - lgamma(i + 1) - lgamma(h - i + 1) for i in range(1, h)])
    idx = np.arange(1, h)
    def f(ly):
        return np.logaddexp.reduce(lc + idx * ly) / np.log(2)
    return f

def main():
    h = int(sys.argv[1]); omin = float(sys.argv[2]) if len(sys.argv) > 2 else 0.01
    log2nc = make_log2nc(h)
    omegas = np.concatenate([np.linspace(omin, 0.1, 46), np.linspace(0.105, 0.5, 40)])
    # 双対語の側の項（omega だけの関数）
    Pterm = {}
    for om in omegas:
        Pterm[om] = inf_log(log2g, 6 * om) - 6 * (H2(om) + H2(1 - om))
    print(f"h={h}  omega_min={omin}")
    print(" kappa   max Phi    (omega, iota, sigma) at max")
    last_neg = None
    for kappa in np.arange(0.02, 0.62, 0.02):
        best = (-1e9, None)
        for om in omegas:
            # iota の範囲：sigma = h*(om - iota)/kappa in [1, h-1]
            lo_i = max(0.0, om - kappa * (h - 1) / h); hi_i = min(1 - kappa, om - kappa / h)
            if hi_i < lo_i: continue
            for iota in np.linspace(lo_i, hi_i, 25):
                sigma = h * (om - iota) / kappa
                if sigma < 1 - 1e-9 or sigma > h - 1 + 1e-9: continue
                rest = 1 - kappa - iota
                ent = H2(kappa) + H2(iota) + H2(max(rest, 0))
                val = (2.0 / h) * (ent + kappa * inf_log(log2nc, sigma)) + Pterm[om]
                if val > best[0]:
                    best = (val, (om, iota, sigma))
        om, iota, sigma = best[1]
        print(f"  {kappa:.2f}  {best[0]:+.5f}   ({om:.4f}, {iota:.4f}, {sigma:.2f})")
        if best[0] < 0 and (last_neg is None or abs(kappa - last_neg - 0.02) < 1e-9):
            last_neg = kappa
    print(f"max Phi < 0 が続く最大の kappa（刻み 0.02）= {last_neg}")

if __name__ == "__main__":
    main()

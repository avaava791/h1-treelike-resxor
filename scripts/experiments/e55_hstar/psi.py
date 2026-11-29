#!/usr/bin/env python3
"""e55：(II) の指数 Ψ（manuscript.md の付録B の (II) の式、h = 20 で 2/h = 1/10）と Φ = inf_{x,y} Ψ（浮動小数点。照合用）
 Ψ(κ,ω;x,y) = (1/10)[H(κ) + κ log2 nc(y) + (1−κ) log2(1+y^h)] − 2ω log2 y + log2 g(x) − 6ω log2 x − 6H(ω)
 nc(y) = (1+y)^h − 1 − y^h,  g(x) = 1 + 15x² + 15x⁴ + x⁶。Ψ は y の部分と x の部分に分かれ、それぞれ log y・log x について凸"""
import numpy as np
from math import log, log2, comb
H_BLK = 20
LC = np.array([log(comb(H_BLK, i)) for i in range(1, H_BLK)]); IDX = np.arange(1, H_BLK)
def H2(p):
    return 0.0 if p <= 0 or p >= 1 else -p*log2(p) - (1-p)*log2(1-p)
def log2nc(ly): return np.logaddexp.reduce(LC + IDX*ly) / log(2)
def log2g(lx): return np.logaddexp.reduce([0.0, log(15)+2*lx, log(15)+4*lx, 6*lx]) / log(2)
def log2_1yh(ly): return np.logaddexp(0.0, H_BLK*ly) / log(2)
def tern(f, lo=-60.0, hi=20.0, it=200):
    for _ in range(it):
        a = lo + (hi-lo)/3; b = hi - (hi-lo)/3
        if f(a) < f(b): hi = b
        else: lo = a
    m = (lo+hi)/2; return f(m), m
def ypart(kappa, omega, ly):
    return 0.1*(H2(kappa) + kappa*log2nc(ly) + (1-kappa)*log2_1yh(ly)) - 2*omega*ly/log(2)
def xpart(omega, lx):
    return log2g(lx) - 6*omega*lx/log(2)
def Phi(kappa, omega):
    vy, ly = tern(lambda l: ypart(kappa, omega, l))
    vx, lx = tern(lambda l: xpart(omega, l))
    return vy + vx - 6*H2(omega), np.exp(lx), np.exp(ly)
def Lambda(omega):
    """(I) 用：全ての語の数 C(2n,w) ≤ 2^{2nH(ω)} を使った指数"""
    vx, lx = tern(lambda l: xpart(omega, l))
    return 2*H2(omega) + vx - 6*H2(omega), np.exp(lx)
if __name__ == "__main__":
    import sys
    omin = float(sys.argv[1]) if len(sys.argv) > 1 else 0.01
    oms = np.concatenate([np.linspace(omin, 0.1, 451), np.linspace(0.1, 0.5, 401)])
    print(f"omega_min={omin}\n kappa  max_omega Phi  (omega at max)")
    for kappa in np.arange(0.02, 0.44, 0.02):
        vals = [(Phi(kappa, om)[0], om) for om in oms]
        v, om = max(vals)
        print(f"  {kappa:.2f}  {v:+.5f}  ({om:.4f})", flush=True)
    for om in (0.002, 0.005, 0.01, 0.015, 0.02, 0.022, 0.0227, 0.023):
        print(f"Lambda({om}) = {Lambda(om)[0]:+.6f}")

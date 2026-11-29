#!/usr/bin/env python3
"""psi.py の Φ を s3_exponent.py と同じ ω の格子（0.01〜0.1 を 46 点、0.105〜0.5 を 40 点）で最大にして、s3 の表と照合"""
import numpy as np, re
from psi import Phi
oms = np.concatenate([np.linspace(0.01, 0.1, 46), np.linspace(0.105, 0.5, 40)])
s3 = {}
for ln in open('s3_exponent_h20.out'):
    m = re.match(r'\s+(0\.\d\d)\s+([+-]\d\.\d+)', ln)
    if m: s3[m.group(1)] = float(m.group(2))
mx = 0
for kappa in np.arange(0.02, 0.44, 0.02):
    v = max(Phi(kappa, om)[0] for om in oms); k = f"{kappa:.2f}"
    d = v - s3[k]; mx = max(mx, abs(d))
    print(f"  {k}  psi.py {v:+.5f}  s3 {s3[k]:+.5f}  差 {d:+.1e}")
print(f"最大の差 {mx:.1e}")

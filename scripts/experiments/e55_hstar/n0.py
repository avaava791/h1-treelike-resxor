#!/usr/bin/env python3
"""e55 (III)：Pr_単純[事象] ≤ U(n)/L(n)（U は bounds.py、L は lll.py）が 0.01 以下になる最小の n（100 刻み）と、各段の値。
n ≥ 20000 で各段が単調（S_Ia は n² 倍が非増加、S_Ia′ は減少、S_II は全ての箱で U_box ≤ −0.005 なので減少、L は増加）なので、
n0 以上の全ての n で成り立つ（n0 < 20000 になった場合は 20000 までの全ての n を直接確かめる）"""
from bounds import S_Ia, S_Iap, load_boxes, log2_S_II
from lll import lower
import sys
boxes = load_boxes(sys.argv[1])
c_Ia = float(S_Ia(1000))*1000**2
def ratio(n):
    U = 2*c_Ia/n**2 + 2*S_Iap(n) + 2**(1 + log2_S_II(n, boxes))
    return U, lower(n)[0], U/lower(n)[0]
first = None
for n in range(10000, 40001, 100):
    U, L, r = ratio(n)
    if r <= 0.01 and first is None: first = n
    if first is not None and r > 0.01: print("単調でない:", n, r); first = None
print(f"U(n)/L(n) ≤ 0.01 となる最小の n（100 刻み、10000〜40000）= {first}")
for n in (first, 20000, 30000, 50000, 100000):
    U, L, r = ratio(n); print(f"  n={n}: U={U:.3e}  L={L:.6f}  上界 {r:.3e}")
print(f"漸近：上界 ≈ 2·{c_Ia:.0f}/n² / e^-5 = {2*c_Ia*148.413:.3e}/n²")

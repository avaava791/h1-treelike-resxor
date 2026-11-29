#!/usr/bin/env python3
"""s2c_table.py : s2b_profile.py の E_k から、重み 4 以上（min(w, m'-w) >= 4）の双対語だけの累積和の表を作る。
（regular_xor は重複した式を除くので、重み 2 の双対語は実際の式には無い。）
  cum(D) := sum_{k=0}^{D} E_k[min(w,m'-w) >= 4]   （配置モデルでの期待数。Pr[D_* < D] の上界の目安）
使い方: python3 s2c_table.py h n1 n2 ..."""
import sys
from s2b_profile import profile
h = int(sys.argv[1])
for a in sys.argv[2:]:
    n = int(a)
    Bp, r0, small, large, argw = profile(n, h, 2)
    print(f"n={n} m'={2*n} h={h} B'={Bp} |R0|={r0}   重み 2 の双対語の期待数（配置モデル、実際の式では除かれる）= {sum(small):.3e}")
    cum = 0.0; rows = []
    for k, e in enumerate(large):
        cum += e
        rows.append((k, e, cum))
    print("   D : E_D , cum(D)")
    for k, e, c in rows:
        if c > 50: break
        print(f"  {k:3d} : {e:.3e} , {c:.3e}")
    for thr in (1e-2, 1e-1, 0.5):
        D = max([k for k, e, c in rows if c < thr], default=-1)
        print(f"   cum(D) < {thr:g} となる最大の D = {D}  (D/B' = {D/Bp:.3f},  floor(D/2)-2 = {D//2-2},  floor(D/3)-3 = {D//3-3})")

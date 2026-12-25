#!/usr/bin/env python3
"""e55 (II)：区間演算（python-flint の arb）で Ψ の上界を箱ごとに計算し、全ての箱で ≤ −δ を確かめる。
箱 [κa,κb]×[ωa,ωb]（0 ≤ κa < κb ≤ γ ≤ 1/2、ω1 ≤ ωa < ωb ≤ 1/2）。(x, y) は箱の中心での数値の最適値を 2 進の有限小数に丸めたもの
（inf の上界はどの (x, y) でもよいので、これで厳密な上界になる）。固定した (x, y) で
  Ψ = 0.1·[H(κ) + κ·L1 + L2] + ω·M + G − 6H(ω),  L1 = log2 nc(y) − log2(1+y^h), L2 = log2(1+y^h), M = −2log2 y − 6log2 x, G = log2 g(x)
箱の上での最大：κ の部分 H(κ)+κL1 は凹なので中心の接線で（κa = 0 の箱は H(κb) + max(κa L1, κb L1)）、ω の部分 ωM − 6H(ω) は凸なので端点の大きい方。全て arb で計算し、上端を取る。
定数の因子の評価用に、箱ごとに |Q| の上界（Q = H(κ)+κL1+L2）と y も記録する。
使い方: cover.py gamma omega1 delta_target max_depth  → cover_<gamma>.json と標準出力"""
import sys, json, math
import numpy as np
from flint import arb, ctx
from psi import tern, ypart, xpart
ctx.prec = 120
h = 20
LN2 = arb(2).log()
def lg2(a): return a.log() / LN2
def Harb(p):
    p = arb(p)
    if p == 0: return arb(0)
    return -(p*lg2(p) + (1-p)*lg2(1-p))
def dyadic(v, bits=30):
    """v > 0 を 2^-bits 刻みの有限小数（float で正確に表せる）に丸める"""
    e = math.floor(math.log2(v)); q = 2.0**(e - bits)
    return round(v / q) * q
def box_bound(ka, kb, oa, ob):
    kc, oc = (ka+kb)/2, (oa+ob)/2
    _, ly = tern(lambda l: ypart(kc, oc, l))
    _, lx = tern(lambda l: xpart(oc, l))
    y = dyadic(math.exp(ly)); x = dyadic(math.exp(lx))
    Y, X = arb(y), arb(x)
    nc = (1+Y)**h - 1 - Y**h
    L2 = lg2(1 + Y**h); L1 = lg2(nc) - L2
    M = -2*lg2(Y) - 6*lg2(X)
    G = lg2(1 + 15*X**2 + 15*X**4 + X**6)
    Hk = Harb(kb)
    # κ の部分 f(κ) = H(κ) + κ·L1 は凹：κa > 0 なら中心での接線 f(κc) + |f'(κc)|·(κb−κa)/2 で上から押さえる
    # （f'(κ) = log2((1−κ)/κ) + L1）。κa = 0 なら H(κb) + max(κa L1, κb L1)（H は [0,1/2] で増加）
    if ka > 0:
        Kc = arb(kc)
        fk = Harb(kc) + Kc*L1 + abs(lg2((1-Kc)/Kc) + L1) * arb((kb-ka)/2)
    else:
        fk = Hk + arb(max((arb(ka)*L1).upper(), (arb(kb)*L1).upper()))
    # ω の部分 ω·M − 6H(ω) は凸（−H は凸）：区間の上の最大は端点
    fo = arb(max((arb(oa)*M - 6*Harb(oa)).upper(), (arb(ob)*M - 6*Harb(ob)).upper()))
    U = (arb(0.1)*(fk + L2) + fo + G).upper()
    Qabs = (Hk + arb(max(abs(float(ka)), abs(float(kb))))*abs(L1) + abs(L2)).upper()
    return float(U), float(Qabs), y, x
def cover(gamma, om1, delta, maxd, nk=30, no=99):
    out = []; nboxes = 0; worst = (-1e9, None)
    stack = []
    ks = np.linspace(0, gamma, nk+1); os_ = np.linspace(om1, 0.5, no+1)
    for i in range(nk):
        for j in range(no):
            stack.append((float(ks[i]), float(ks[i+1]), float(os_[j]), float(os_[j+1]), 0))
    fails = []
    while stack:
        ka, kb, oa, ob, d = stack.pop()
        U, Q, y, x = box_bound(ka, kb, oa, ob); nboxes += 1
        if U <= -delta:
            out.append(dict(ka=ka, kb=kb, oa=oa, ob=ob, U=U, Qabs=Q, y=y, x=x))
            if U > worst[0]: worst = (U, (ka, kb, oa, ob))
        elif d < maxd:
            km, om = (ka+kb)/2, (oa+ob)/2
            stack += [(ka, km, oa, om, d+1), (km, kb, oa, om, d+1), (ka, km, om, ob, d+1), (km, kb, om, ob, d+1)]
        else:
            fails.append(dict(ka=ka, kb=kb, oa=oa, ob=ob, U=U))
    return out, fails, nboxes, worst
if __name__ == "__main__":
    gamma, om1, delta, maxd = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    out, fails, nb, worst = cover(gamma, om1, delta, maxd)
    print(f"gamma={gamma} omega in [{om1}, 0.5] delta_target={delta} max_depth={maxd}")
    print(f"評価した箱 {nb}、採用した箱（上界 ≤ −δ）{len(out)}、失敗した箱 {len(fails)}")
    print(f"採用した箱の上界の最大 {worst[0]:.6f}  箱 κ∈[{worst[1][0]:.5f},{worst[1][1]:.5f}] ω∈[{worst[1][2]:.6f},{worst[1][3]:.6f}]" if out else "")
    if out:
        print(f"|Q| の上界の最大 {max(b['Qabs'] for b in out):.4f}、y の最大 {max(b['y'] for b in out):.6f}、y の最小 {min(b['y'] for b in out):.3e}")
    for f in fails[:20]: print("失敗:", f)
    json.dump(dict(gamma=gamma, omega1=om1, delta=delta, boxes=out, fails=fails), open(f"cover_{gamma}_{om1}_{delta}.json", "w"))

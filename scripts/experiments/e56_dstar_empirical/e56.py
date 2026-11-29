#!/usr/bin/env python3
"""e56：個々の式での D_* の上界（探索は上界しか与えない）。h = 20、ε = 0.05、satlab/t1lib.py の生成（seed 5600+1000n+i、b は random_b）。
 ブロックは s1_locality.py の make_blocks（中身は変えない）。nc(u) は第 1 ブロック（h+1 個）込みの正確な値。
 (a) 重み ≤ 10 の双対語（u ∈ ker A^T）の全数探索：最小の奇数回の変数を含む式で分岐（重みの上限と「奇数の変数 ≤ 3×残りの式」で枝刈り）
 (b) 線形代数：ブロックの集合 T について W_T := {u ∈ C^⊥ : T の外の各ブロックで u は一定}。W_∅ は nc = 0 の語（0 と 1 なら V″ ≠ ∅ の条件）。
     dim W_T > dim W_∅ なら nc(u) ≤ |T| の語がある。T = 全ブロックから貪欲に 1 個ずつ外し（外しても余りの次元が残るものを選ぶ）、
     止まった T の語を 1 つ取り出して nc を数える ⇒ D_* ≤ nc − 1
 出力：e56_results.jsonl"""
import sys, os, json, time, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'satlab'))
import numpy as np
from satlab import t1lib
from s1_locality import make_blocks

def gf2_nullspace(rows_int, N):
    """rows_int：制約（N ビットの整数）。解空間の基底を返す"""
    piv = {}
    for r in rows_int:
        while r:
            p = r.bit_length() - 1
            if p in piv: r ^= piv[p]
            else: piv[p] = r; break
    # 完全に簡約
    for p in sorted(piv):
        for q in list(piv):
            if q != p and (piv[q] >> p) & 1: piv[q] ^= piv[p]
    free = [c for c in range(N) if c not in piv]
    basis = []
    for f in free:
        v = 1 << f
        for p, r in piv.items():
            if (r >> f) & 1: v |= 1 << p
        basis.append(v)
    return basis

def rank(rows_int):
    piv = {}; rk = 0
    for r in rows_int:
        while r:
            p = r.bit_length() - 1
            if p in piv: r ^= piv[p]
            else: piv[p] = r; rk += 1; break
    return rk

def nc_of(u, blocks):
    c = 0
    for B in blocks:
        s = sum((u >> e) & 1 for e in B)
        if 0 < s < len(B): c += 1
    return c

def low_weight(rows, n, wmax=10, tlim=600):
    mp = len(rows); occ = [[] for _ in range(n)]
    for e, r in enumerate(rows):
        for v in r: occ[v].append(e)
    found = []; t0 = time.time()
    def rec(start, chosen, odd, w):
        if time.time() - t0 > tlim: raise TimeoutError
        if not odd:
            if w >= 1: found.append(sum(1 << e for e in chosen))
            return
        if w >= wmax or len(odd) > 3 * (wmax - w): return
        v = min(odd)
        for e in occ[v]:
            if e <= start or e in chosen: continue
            nodd = set(odd)
            for x in rows[e]: nodd ^= {x}
            rec(start, chosen + [e], nodd, w + 1)
    for s in range(mp):
        rec(s, [s], set(rows[s]), 1)
    return found

def main(n, ninst, wmax):
    h = 20; mp = 2*n; t = int(0.05*mp + 1e-9)
    out = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'e56_results.jsonl'), 'a')
    for i in range(ninst):
        rng = np.random.default_rng(5600 + 1000*n + i)
        rows = t1lib.regular_xor(n, 6, rng); b = t1lib.random_b(rows, rng)
        blocks, R0 = make_blocks(mp, h, t, int(b.sum()))
        Bp = len(blocks)
        t0 = time.time()
        # (a)
        try:
            lw = low_weight(rows, n, wmax, tlim=900); lw_ok = True
        except TimeoutError:
            lw = []; lw_ok = False
        lw_info = sorted((bin(u).count('1'), nc_of(u, blocks)) for u in lw)
        ta = time.time() - t0
        # (b)
        At = []   # A^T u = 0：変数ごとの制約
        for v in range(n): At.append(0)
        for e, r in enumerate(rows):
            for v in r: At[v] |= 1 << e
        def block_cons(Bs):
            cons = []
            for B in Bs:
                for j in range(1, len(B)): cons.append((1 << B[0]) | (1 << B[j]))
            return cons
        dim_all = mp - rank(At)
        dim0 = mp - rank(At + block_cons(blocks))
        T = set(range(Bp))
        def dimT(T):
            return mp - rank(At + block_cons([blocks[j] for j in range(Bp) if j not in T]))
        order = list(range(Bp)); random.Random(i).shuffle(order)
        changed = True
        while changed:
            changed = False
            for j in order:
                if j in T and dimT(T - {j}) > dim0:
                    T.discard(j); changed = True
        # T の語を 1 つ：W_T の基底から W_∅ に入らないもの
        cons = At + block_cons([blocks[j] for j in range(Bp) if j not in T])
        basis = gf2_nullspace(cons, mp)
        best = None
        for u in basis:
            k = nc_of(u, blocks)
            if k >= 1 and (best is None or k < best[0]): best = (k, bin(u).count('1'))
        rec = dict(n=n, inst=i, Bp=Bp, R0=len(R0), dim_Cperp=dim_all, dim_nc0=dim0, lowweight_complete=lw_ok, wmax=wmax,
                   lowweight=lw_info, greedy_T=len(T), greedy_word=best,
                   Dstar_upper=(best[0]-1) if best else None, time_a=round(ta,1), time=round(time.time()-t0,1))
        out.write(json.dumps(rec) + '\n'); out.flush()
        print(json.dumps(rec), flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 10)

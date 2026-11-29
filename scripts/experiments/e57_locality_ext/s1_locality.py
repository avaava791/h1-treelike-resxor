#!/usr/bin/env python3
"""s1_locality.py : 符号化の構造の点検（補題S：局所性）。
式 F = gap_xor_cnf(rows, b, n, t)（t1lib.py）について、列 0 の処理順（v の添字の逆順）を
  ブロック 1 = 位置 1..h+1、ブロック i>=2 = 続く h 個、…、ブロック B'、残りは零の領域 R0
に切り、「各ブロックにちょうど 1 個の 1、R0 は全部 0」の仮想のパターン（世界）の族を考える。
点検すること：
 (1) 加算器の木を世界の上で正直に評価すると、どの変数（和・桁上げ・比較器）も
     高々 1 個のブロックの 1 の位置だけに依存する（加法性を乱数の世界で確認）
 (2) 桁上げ k をブロック内の線形形式 rho(k)（世界の上で k と一致）に置き換えると、
     F の各節の 3 つのリテラルは「ブロック和の組合せ + R0 の形式 + 1 個のブロック i の中の形式」になり、
     その i は節ごとに共通（高々 1 個）
 (3) 全ブロックが奇パリティで R0 = 0 の任意の v（実の点でなくてよい）について、
     節 C のブロック i(C) が one-hot なら C は rho の下で真。i(C) が無い節は常に真
使い方: python3 s1_locality.py n [h] [eps] [seed]
"""
import sys, random
import numpy as np
from t1lib import regular_xor, random_b, gap_xor_cnf, CNF3


def build(rows, b, n, t):
    """gap_xor_cnf と同じ手順で式を作りつつ、変数の定義を記録する。
    返り値: F, vlits, defs
      defs['xor'][y] = (a, b)  : y = a xor b（リテラル）
      defs['maj'][k] = (a, b, c) : 全加算器の桁上げ。half は (a, b, None)
      defs['and'][ne] = (eq, bp)
      defs['bits'] : 各列の最後に残ったリテラル
      defs['col_inputs'][w] : 列 w の入力リテラル（作られた順）"""
    F = CNF3(n)
    defs = {'xor': {}, 'maj': {}, 'and': {}, 'bits': [], 'col_inputs': {}, 'gates': {}}

    def xor2(a, bb):
        y = F.xor2(a, bb); defs['xor'][y] = (a, bb); return y

    v = []
    for e, (i, j, k) in enumerate(rows):
        y = F.xor2(i + 1, j + 1)
        ve = F.xor2(y, k + 1)
        v.append(-ve if b[e] else ve)
    cols = {0: list(v)}
    defs['col_inputs'][0] = list(v)
    w = 0
    bits = []
    while w in cols:
        col = cols[w]
        defs['gates'][w] = []
        while len(col) >= 3:
            a, bb, c = col.pop(), col.pop(), col.pop()
            p = xor2(a, bb); s = xor2(p, c)
            k = F.new()
            F.add(-a, -bb, k); F.add(-a, -c, k); F.add(-bb, -c, k)
            F.add(a, bb, -k); F.add(a, c, -k); F.add(bb, c, -k)
            defs['maj'][k] = (a, bb, c)
            defs['gates'][w].append((k, a, bb, c))
            col.append(s)
            cols.setdefault(w + 1, []).append(k)
            defs['col_inputs'].setdefault(w + 1, []).append(k)
        if len(col) == 2:
            a, bb = col.pop(), col.pop()
            s = xor2(a, bb)
            k = F.new()
            F.add(-a, -bb, k); F.add(a, -k); F.add(bb, -k)
            defs['maj'][k] = (a, bb, None)
            defs['gates'][w].append((k, a, bb, None))
            col.append(s)
            cols.setdefault(w + 1, []).append(k)
            defs['col_inputs'].setdefault(w + 1, []).append(k)
        bits.append(col[0] if col else None)
        w += 1
    defs['bits'] = bits
    L = len(bits)
    tb = [(t >> p) & 1 for p in range(L)]
    eq = None
    for p in range(L - 1, -1, -1):
        bp = bits[p]
        if bp is None:
            if tb[p] == 1:
                eq = False
            continue
        if eq is False:
            break
        if tb[p] == 0:
            if eq is None:
                F.add(-bp)
            else:
                F.add(-eq, -bp)
        else:
            if eq is None:
                eq = bp
            else:
                ne = F.new()
                F.add(-eq, -bp, ne); F.add(eq, -ne); F.add(bp, -ne)
                defs['and'][ne] = (eq, bp)
                eq = ne
    return F, v, defs


def make_blocks(mp, h, t, wtb):
    """列 0 の処理順（位置 1..m'）でのブロック。位置 p（1 始まり）の式の添字は e = m' - p。
    B' は t 以下で wt(b) と同じ偶奇の最大。返り値: blocks（各ブロックは式の添字のリスト、処理順）, R0"""
    Bmax = (mp - 1) // h           # 1 + h*B' <= m'
    Bp = min(t, Bmax)
    if (Bp - wtb) % 2:
        Bp -= 1
    blocks = []
    p = 1
    for i in range(Bp):
        ln = h + 1 if i == 0 else h
        blocks.append([mp - q for q in range(p, p + ln)])
        p += ln
    R0 = [mp - q for q in range(p, mp + 1)]
    return blocks, R0


def honest_eval(F, vlits, defs, vvals):
    """v（長さ m' の 0/1）から、和・桁上げ・比較器の変数を正直に評価。x, y は未定義のまま"""
    val = {}
    for lit, x in zip(vlits, vvals):
        val[abs(lit)] = int(x) ^ (1 if lit < 0 else 0)

    def lv(l):
        return val[abs(l)] ^ (1 if l < 0 else 0)
    n0 = max(abs(l) for l in vlits)
    for z in range(n0 + 1, F.nv + 1):
        if z in defs['xor']:
            a, bb = defs['xor'][z]; val[z] = lv(a) ^ lv(bb)
        elif z in defs['maj']:
            a, bb, c = defs['maj'][z]
            val[z] = (lv(a) & lv(bb)) if c is None else int(lv(a) + lv(bb) + lv(c) >= 2)
        elif z in defs['and']:
            a, bb = defs['and'][z]; val[z] = lv(a) & lv(bb)
    return val


def main():
    n = int(sys.argv[1]); h = int(sys.argv[2]) if len(sys.argv) > 2 else 20
    eps = float(sys.argv[3]) if len(sys.argv) > 3 else 0.05
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    rng = np.random.default_rng(seed); R = random.Random(seed)
    rows = regular_xor(n, 6, rng); mp = len(rows); b = random_b(rows, rng)
    t = int(np.floor(eps * mp + 1e-9))
    F0, v0 = gap_xor_cnf(rows, b, n, t)
    F, vl, defs = build(rows, b, n, t)
    assert F.cls == F0.cls and vl == v0 and F.nv == F0.nv, "instrumented generator differs"
    blocks, R0 = make_blocks(mp, h, t, int(b.sum()))
    Bp = len(blocks)
    blk_of = {}
    for i, bl in enumerate(blocks):
        for e in bl:
            blk_of[e] = i
    nvar_adder = [z for z in range(1, F.nv + 1) if z in defs['xor'] or z in defs['maj'] or z in defs['and']]
    vvar = {abs(l) for l in vl}
    # 世界：pos[i] = ブロック i の中の位置（0..len-1）
    def world(pos):
        v = np.zeros(mp, dtype=np.uint8)
        for i, bl in enumerate(blocks):
            v[bl[pos[i]]] = 1
        return v
    base = [0] * Bp
    vb = honest_eval(F, vl, defs, world(base))
    zs = sorted(z for z in vb if z not in vvar)
    # 依存するブロック：base からの 1 ブロックの移動で値が変わるか
    dep = {z: set() for z in zs}
    table = {}          # table[(i,o)][z] = 値
    for i, bl in enumerate(blocks):
        for o in range(len(bl)):
            pos = list(base); pos[i] = o
            val = honest_eval(F, vl, defs, world(pos)); table[(i, o)] = val
            for z in zs:
                if val[z] != vb[z]:
                    dep[z].add(i)
    maxdep = max((len(s) for s in dep.values()), default=0)
    # (1) 加法性：乱数の世界で、値 = base の値 xor (依存ブロックの移動の効果)
    bad_add = 0; ntest = 300
    comp_ok = True
    for _ in range(ntest):
        pos = [R.randrange(len(bl)) for bl in blocks]
        val = honest_eval(F, vl, defs, world(pos))
        for z in zs:
            pred = vb[z]
            for i in dep[z]:
                pred ^= table[(i, pos[i])][z] ^ vb[z]
            if pred != val[z]:
                bad_add += 1
        # 世界は全ての節（x, y を含まないもの）を満たす
        for cl in F.cls:
            if all(abs(l) in val for l in cl):
                if not any(val[abs(l)] ^ (1 if l < 0 else 0) for l in cl):
                    comp_ok = False
    # (2) rho：桁上げ・比較器の変数 -> v の上のアフィン形式（係数ベクトル m' ビットの整数, 定数）
    form = {}
    for e, l in enumerate(vl):
        form[abs(l)] = (1 << e, 1 if l < 0 else 0)        # 変数 ve = v_e xor b_e
    def lform(l):
        f, c = form[abs(l)]
        return f, c ^ (1 if l < 0 else 0)
    n0 = max(vvar)
    for z in range(n0 + 1, F.nv + 1):
        if z in defs['xor']:
            a, bb = defs['xor'][z]; fa, ca = lform(a); fb, cb = lform(bb); form[z] = (fa ^ fb, ca ^ cb)
        elif z in defs['maj'] or z in defs['and']:
            if len(dep[z]) == 0:
                form[z] = (0, vb[z])
            else:
                i = min(dep[z]); f = 0
                for o, e in enumerate(blocks[i]):
                    if table[(i, o)][z]:
                        f |= 1 << e
                form[z] = (f, 0)
    bmask = [sum(1 << e for e in bl) for bl in blocks]
    r0mask = sum(1 << e for e in R0)
    def mixed_blocks(f):
        return {i for i, m in enumerate(bmask) if (f & m) not in (0, m)}
    clause_block = []      # 節ごとの「混ざったブロック」の集合
    worst = 0; n_gate_cl = 0
    for cl in F.cls:
        if not all(abs(l) in form for l in cl):
            clause_block.append(None); continue      # x, y を含む XOR の定義節
        n_gate_cl += 1
        mb = set()
        for l in cl:
            mb |= mixed_blocks(form[abs(l)][0])
        clause_block.append(mb); worst = max(worst, len(mb))
    # (3) 意味の点検：全ブロック奇・R0 = 0 の乱数の v。i(C) が one-hot なら C は真
    bad_sem = 0; n_sem = 0
    def evalf(l, vint):
        f, c = lform(l)
        return (bin(f & vint).count("1") + c) & 1
    for _ in range(200):
        vint = 0
        onehot = set()
        for i, bl in enumerate(blocks):
            if R.random() < 0.5:
                vint |= 1 << bl[R.randrange(len(bl))]; onehot.add(i)
            else:                                      # 奇数個（3 個以上もあり）
                k = R.choice([x for x in (1, 3, 3, 5) if x <= len(bl)])
                for e in R.sample(bl, k):
                    vint |= 1 << e
                if k == 1:
                    onehot.add(i)
        for cl, mb in zip(F.cls, clause_block):
            if mb is None:
                continue
            if len(mb) == 0 or (len(mb) == 1 and next(iter(mb)) in onehot):
                n_sem += 1
                if not any(evalf(l, vint) for l in cl):
                    bad_sem += 1
    # (3') 全数の点検：O の上では、各リテラルの値 = 定数 + (丸ごと入るブロックの数) + [i(C) の 1 の位置が形式に入るか]
    bad_exh = 0; n_exh = 0
    for cl, mb in zip(F.cls, clause_block):
        if mb is None:
            continue
        i = next(iter(mb)) if mb else None
        lit_info = []
        for l in cl:
            f, c = lform(l)
            wb = sum(1 for m in bmask if (f & m) == m)
            lit_info.append((c ^ (wb & 1), (f & bmask[i]) if (i is not None and (f & bmask[i]) != bmask[i]) else 0))
        positions = blocks[i] if i is not None else [None]
        for e in positions:
            n_exh += 1
            if not any(c0 ^ ((g >> e) & 1 if e is not None else 0) for c0, g in lit_info):
                bad_exh += 1
    ncar = len(defs['maj'])
    print(f"n={n} m'={mp} t={t} h={h} B'={Bp} |R0|={len(R0)} wt(b)={int(b.sum())} 変数={F.nv} 節={len(F.cls)} "
          f"列の数={len(defs['bits'])} 桁上げ={ncar}")
    print(f"  (1) 依存するブロックの数の最大 = {maxdep}（1 以下なら良い）  加法性の不一致 = {bad_add}/{ntest*len(zs)}  "
          f"世界が節を満たす = {comp_ok}")
    print(f"  (2) 節ごとの混ざったブロックの数の最大 = {worst}（1 以下なら良い）  点検した節 = {n_gate_cl}")
    print(f"  (3) 意味の点検（乱択の v）の不一致 = {bad_sem}/{n_sem}   (3') 全数の点検（節 x 位置）の不一致 = {bad_exh}/{n_exh}")
    depcount = {}
    for z in defs['maj']:
        depcount[len(dep[z])] = depcount.get(len(dep[z]), 0) + 1
    print(f"  桁上げの依存ブロック数の分布 = {dict(sorted(depcount.items()))}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""t1lib.py : 試金石 T1（雑音つき疎 3-XOR、(3,6)-正則）の生成器と基本の道具。
  rows  : 式のリスト。各式は変数 3 個の組 (i,j,k)。m' = n*deg/3（deg = 6 なら m' = 2n）
  b     : 右辺。長さ m' の 0/1 の numpy 配列
  判定  : wt(Ax+b) <= t の x があるか（t = floor(eps*m')）
"""
import numpy as np


def regular_xor(n, deg, rng):
    """(3,deg)-正則の単純な 3-XOR 系（同じ式の重複なし、式の中の変数は相異なる）"""
    assert (n * deg) % 3 == 0
    mp = n * deg // 3
    for _ in range(20000):
        stubs = np.repeat(np.arange(n), deg)
        rng.shuffle(stubs)
        rows = stubs.reshape(mp, 3)
        if all(len(set(r)) == 3 for r in rows) and len({tuple(sorted(r)) for r in rows}) == mp:
            return [tuple(sorted(int(v) for v in r)) for r in rows]
    raise RuntimeError("no simple regular system found")


def rows_to_int(rows):
    return [sum(1 << v for v in r) for r in rows]


def gf2_rank(vecs):
    """vecs : 整数（ビット列）のリスト。GF(2) の階数"""
    piv = {}
    rk = 0
    for v in vecs:
        while v:
            p = v.bit_length() - 1
            if p in piv:
                v ^= piv[p]
            else:
                piv[p] = v
                rk += 1
                break
    return rk


def left_kernel(rows):
    """ker A^T = {u in F_2^{m'} : sum_{e in u} row_e = 0} の基底（m' ビットの整数のリスト）"""
    piv = {}
    basis = []
    for e, r in enumerate(rows):
        v = sum(1 << x for x in r)
        c = 1 << e
        while v:
            p = v.bit_length() - 1
            if p in piv:
                pv, pc = piv[p]
                v ^= pv
                c ^= pc
            else:
                piv[p] = (v, c)
                break
        if v == 0:
            basis.append(c)
    return basis


def apply_A(rows, x):
    """x : 0/1 配列（長さ n）。Ax を返す"""
    x = np.asarray(x)
    r = np.asarray(rows)
    return (x[r[:, 0]] ^ x[r[:, 1]] ^ x[r[:, 2]]).astype(np.uint8)


def planted_b(rows, n, eps, rng, t=None):
    """b = A x0 + e、wt(e) = t（既定は floor(eps*m')）。(b, x0, e) を返す"""
    mp = len(rows)
    if t is None:
        t = int(np.floor(eps * mp + 1e-9))
    x0 = rng.integers(0, 2, n).astype(np.uint8)
    e = np.zeros(mp, dtype=np.uint8)
    e[rng.choice(mp, size=t, replace=False)] = 1
    return apply_A(rows, x0) ^ e, x0, e


def random_b(rows, rng):
    return rng.integers(0, 2, len(rows)).astype(np.uint8)


def violation_counts(rows, b, n):
    """全ての x in F_2^n について wt(Ax+b)。長さ 2^n の int16 配列（n <= 26 程度）"""
    x = np.arange(1 << n, dtype=np.uint32)
    cnt = np.zeros(1 << n, dtype=np.int16)
    for e, r in enumerate(rows):
        par = ((x >> r[0]) ^ (x >> r[1]) ^ (x >> r[2])) & 1
        cnt += (par ^ int(b[e])).astype(np.int16)
    return cnt


def min_violation(rows, b, n):
    return int(violation_counts(rows, b, n).min())


def dual_min_distance(rows, limit=22):
    """d_perp = ker A^T の最小重み（基底の全列挙。次元が limit 以下のときだけ）"""
    basis = left_kernel(rows)
    if len(basis) > limit:
        return None
    vecs = [0]
    for bv in basis:
        vecs += [v ^ bv for v in vecs]
    w = [bin(v).count("1") for v in vecs[1:]]
    return min(w) if w else None


# ---------- 3-CNF 化（全加算器の木で基数制約を書く） ----------
class CNF3:
    """幅 3 以下の節だけを作る。変数は 1 始まり。x_i は i+1"""

    def __init__(self, n):
        self.nv = n
        self.cls = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        assert 1 <= len(lits) <= 3
        self.cls.append(tuple(lits))

    def xor2(self, a, b):
        """y = a xor b（a, b はリテラル）"""
        y = self.new()
        self.add(-a, -b, -y); self.add(a, b, -y); self.add(a, -b, y); self.add(-a, b, y)
        return y

    def full_adder(self, a, b, c):
        p = self.xor2(a, b)
        s = self.xor2(p, c)
        k = self.new()
        self.add(-a, -b, k); self.add(-a, -c, k); self.add(-b, -c, k)
        self.add(a, b, -k); self.add(a, c, -k); self.add(b, c, -k)
        return s, k

    def half_adder(self, a, b):
        s = self.xor2(a, b)
        k = self.new()
        self.add(-a, -b, k); self.add(a, -k); self.add(b, -k)
        return s, k


def gap_xor_cnf(rows, b, n, t):
    """「wt(Ax+b) <= t の x がある」と同値な 3-CNF。返り値：(CNF3, 違反の変数 v_e のリスト)"""
    F = CNF3(n)
    v = []
    for e, (i, j, k) in enumerate(rows):
        y = F.xor2(i + 1, j + 1)
        ve = F.xor2(y, k + 1)          # ve = x_i + x_j + x_k
        v.append(-ve if b[e] else ve)   # 違反 = (Ax)_e xor b_e
    # 重みごとの列を全加算器でたたむ
    cols = {0: list(v)}
    w = 0
    bits = []
    while w in cols:
        col = cols[w]
        while len(col) >= 3:
            a, bb, c = col.pop(), col.pop(), col.pop()
            s, k = F.full_adder(a, bb, c)
            col.append(s)
            cols.setdefault(w + 1, []).append(k)
        if len(col) == 2:
            a, bb = col.pop(), col.pop()
            s, k = F.half_adder(a, bb)
            col.append(s)
            cols.setdefault(w + 1, []).append(k)
        bits.append(col[0] if col else None)
        w += 1
    # 2 進数 bits（下位から）<= t：上位から比較。t のビットが 0 の位置 p ごとに
    #   「p より上位が t と一致し、bits[p] = 1」を禁止する
    L = len(bits)
    assert t < (1 << L)
    tb = [(t >> p) & 1 for p in range(L)]
    eq = None   # eq = 「p より上位が全て t と一致」を表すリテラル（None は真）
    for p in range(L - 1, -1, -1):
        bp = bits[p]
        if bp is None:
            assert tb[p] == 0 or True
            if tb[p] == 1:
                # ビットが 0 固定で t のビットが 1：以降は必ず小さい。一致は崩れる
                eq = False
            continue
        if eq is False:
            break
        if tb[p] == 0:
            if eq is None:
                F.add(-bp)
            else:
                F.add(-eq, -bp)
            # 一致を保つ：新しい eq = eq and not bp。上の節で bp = 0 が強制されるので eq はそのまま
        else:
            # 一致を保つ：新しい eq = eq and bp
            if eq is None:
                eq = bp
            else:
                ne = F.new()
                F.add(-eq, -bp, ne); F.add(eq, -ne); F.add(bp, -ne)
                eq = ne
    return F, v


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    rng = np.random.default_rng(1)
    rows = regular_xor(n, 6, rng)
    b, x0, e = planted_b(rows, n, 0.05, rng)
    print("n", n, "m'", len(rows), "rank", gf2_rank(rows_to_int(rows)), "dim ker A^T", len(left_kernel(rows)),
          "d_perp", dual_min_distance(rows), "min viol planted", min_violation(rows, b, n),
          "min viol random", min_violation(rows, random_b(rows, rng), n))

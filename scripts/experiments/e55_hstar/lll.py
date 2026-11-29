#!/usr/bin/env python3
"""e55 (0)：Pr_配置[単純] の下界（ランダムな全単射 σ：席 6n 個 → 足 6n 本 の上の lopsided LLL。出典は RESULTS を参照）。
悪い標準事象（canonical events）：
 型1：式 r の席の対 {s,s′} と、同じ変数の相異なる足の順序対 (a,b)：{σ(s)=a, σ(s′)=b}。数 N1 = 2n·3·n·30 = 180n²、確率 p1 = 1/((6n)(6n−1))
 型2：式の対 r<r′ で、r の 3 席が相異なる 3 変数の足、r′ の 3 席が同じ 3 変数の（r で使っていない）足：数 ≤ C(2n,2)·(6n)(6n−6)(6n−12)·3!·5³、確率 p2 = 1/(6n)_6
 全ての標準事象を避ける ⇔ 単純（式の中の変数が相異なり、同じ式が無い）
m = 1 つの席（または足）を含む事象の確率の和の最大。各事象 A の衝突する事象（席か足を共有）の確率の和 ≤ M := 12m（A は席 ≤ 6、足 ≤ 6）。
（m 自体は近傍の和の上界ではないので M を明記。独立検証の上界 720n·p1 + 8(2n−1)K·p2 以上であることも assert）
x_A = (1+η)Pr[A]、η = 2M とすると、(1+η)(1 − (1+η)M) ≥ 1 で LLL の条件が成り立ち、
Pr[単純] ≥ Π(1 − x_A) ≥ exp(−(1+η)(S1+S2)/(1 − (1+η)p1))"""
from fractions import Fraction as Fr
from math import comb, exp
import sys
def lower(n):
    N = 6*n
    p1 = Fr(1, N*(N-1))
    S1 = 180*n*n*p1
    fall6 = 1
    for i in range(6): fall6 *= (N - i)
    p2 = Fr(1, fall6)
    N2 = comb(2*n, 2) * N*(N-6)*(N-12) * 6 * 125
    S2 = N2 * p2
    m_seat = 60*n*p1 + (2*n - 1) * N*(N-6)*(N-12) * 750 * p2
    m_stub = 60*n*p1 + comb(2*n, 2) * 6 * N*N * 750 * p2
    m = max(m_seat, m_stub)          # 1 つの席（または足）を含む事象の確率の和の上界
    M = 12*m                          # 近傍の確率の和の上界（A は席 ≤ 6・足 ≤ 6、近傍の事象はそのどれかを含む）
    Mv = 720*n*p1 + 8*(2*n - 1)*N*(N-6)*(N-12)*750*p2   # 独立検証役の上界（照合用。M ≥ Mv）
    assert M >= Mv
    eta = 2*M                         # = 24m
    assert (1 + eta) * (1 - (1 + eta)*M) >= 1     # LLL の条件 Pr[A] ≤ x_A Π_{B∈Γ(A)}(1 − x_B) の十分条件
    expo = (1 + eta)*(S1 + S2) / (1 - (1 + eta)*p1)
    return exp(-float(expo)), float(S1), float(S2), float(M), float(eta)
if __name__ == "__main__":
    for n in [int(a) for a in sys.argv[1:]] or [1000, 10000, 20000, 50000, 100000]:
        L, S1, S2, M, eta = lower(n)
        print(f"n={n}: S1={S1:.6f} S2={S2:.3e} 近傍の和の上界 M={M:.3e}（n·M={n*M:.2f}） eta={eta:.3e}  Pr[単純] ≥ {L:.6f}  (e^-5 = {exp(-5):.6f})")

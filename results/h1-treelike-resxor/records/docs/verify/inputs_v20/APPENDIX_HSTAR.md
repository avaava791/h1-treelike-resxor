# Appendix A (v20): definitions and claims for the first-moment bound (H*)

Pure mathematics (probabilistic combinatorics / coding theory over F_2). Only definitions and claims are given, no
derivations. For each claim: give a complete proof, or a counterexample, or state exactly which step you cannot
justify. Independent numerical checks (your own code) are welcome; exact rational arithmetic or interval arithmetic
where a rigorous number is claimed.

## Definitions
- n ≥ 1000. Configuration model: 6n "stubs" (6 per variable, variables 1..n) and 6n "seats" (3 per row, rows 1..2n);
  σ: seats → stubs a uniformly random bijection. Row e "contains" the variables of the stubs at its 3 seats.
- S (simple): every row contains 3 distinct variables, and no two rows contain the same set of variables.
- For a set u of w rows: the event Even(u) = "every variable occurs an even number of times among the 3w stubs at the
  seats of u". P_w := Pr[Even(u)] (depends only on w). g(x) := 1 + 15x² + 15x⁴ + x⁶. A_w := C(2n, w)·P_w.
- Blocks: h = 20, an integer B' with n/10 − 2 ≤ B' ≤ n/10, B' blocks of 20 rows each, r' := 2n − 20B' (so 0 ≤ r' ≤ 40)
  remaining rows. For u ⊆ rows: nc'(u) := number of blocks on which u is neither empty nor full.
- H(p) = −p log2 p − (1−p) log2(1−p); nc(y) := (1+y)^20 − 1 − y^20;
  Q(κ, y) := H(κ) + κ log2 nc(y) + (1−κ) log2(1 + y^20);
  Ψ(κ, ω; x, y) := Q(κ, y)/10 − 2ω log2 y + log2 g(x) − 6ω log2 x − 6H(ω).

## Claims
C1. P_w = [x^{3w}] g(x)^n / C(6n, 3w). If the realised system is simple, Even(u) holds iff Σ_{e∈u} a_e = 0 over F_2
    (a_e = indicator vector of the variables of row e).
C2. Let L(n) := exp(−(1+η)(S1+S2)/(1 − (1+η)p1)) with p1 = 1/(6n(6n−1)), S1 = 180n²p1,
    S2 = C(2n,2)·6n(6n−6)(6n−12)·750 / (6n)_6, m = max(60n·p1 + (2n−1)·6n(6n−6)(6n−12)·750/(6n)_6,
    60n·p1 + C(2n,2)·6·(6n)²·750/(6n)_6), η = 24m. Then Pr[S] ≥ L(n) for all n ≥ 1000.
    (You may use: L. Lu, L. Székely, Electron. J. Combin. 14 (2007) #R63, Theorem 1 — in the uniform space of injections,
    for canonical events {σ(i) = f(i) ∀ i ∈ S_A}, the graph joining two events whose partial matchings conflict is a negative
    dependency graph — and the lopsided local lemma: if Pr(A_i) ≤ x_i Π_{ij∈E}(1 − x_j) for all i then
    Pr(∧ Ā_i) ≥ Π(1 − x_i).)
C3. For even w ∈ {4, …, 12} and n ≥ 1000:
    A_w ≤ (2n)^w/w! · (3w)!/(6n−3w+1)^{3w} · Σ_{a+2b+3c = 3w/2} n^{a+b+c} 15^{a+b}/(a! b! c!),
    and n² times the right-hand side is nonincreasing in n. Consequently Σ_{w=4,6,…,12} A_w ≤ 3477/n² for n ≥ 1000.
C4. For even w with 14 ≤ w ≤ 0.01n: A_w ≤ exp(0.5493 + 1/(36w))·(e^{3.1682}·w/n)^{w/2}.
C5. For even w with 0.01n ≤ w ≤ n, every k with 0 ≤ k ≤ 0.3B', and all x, y > 0, with κ = k/B', ω = w/(2n):
    #{u : |u| = w, nc'(u) = k} · P_w ≤ (6n+1)·(1+y)^{40}·2^{2|Q(κ,y)|}·2^{n·Ψ(κ, ω; x, y)}.
C6. sup over κ ∈ [0, 0.30], ω ∈ [0.005, 0.5] of inf_{x,y>0} Ψ(κ, ω; x, y) ≤ −0.005.
C7. (Assembly) Let E := "some u ∉ {∅, all rows} with Σ_{e∈u} a_e = 0 has nc(u) ≤ 0.3B'", where nc uses the same blocks
    except that block 1 has 21 rows (one extra row, which is moved to the remainder in nc'). Then
    Pr[E | S] ≤ 2·( Σ_{w=4}^{0.01n} A_w + Σ_{0.01n ≤ w ≤ n, k ≤ 0.3B'} #{|u|=w, nc'(u)=k}·P_w ) / Pr[S].

## Requested output
For each of C1–C7: 成立 / 不成立 / 訂正つきで成立, with proof or counterexample, and the exact correction if needed.
For C6 report your own independent computation (method, grid or rigorous covering, the value you obtain for the maximum
of inf Ψ and where it is attained). Keep each computation under 30 minutes and 4 GB; no network except reading the cited
paper if you wish; never guess citations.

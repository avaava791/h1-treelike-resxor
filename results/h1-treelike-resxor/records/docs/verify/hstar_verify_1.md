# Independent verification of APPENDIX_HSTAR (v20), claims C1–C7

Verifier: independent role (run 1, continued after the machine restart). Only
`docs/verify/inputs_v20/APPENDIX_HSTAR.md` and the folder `docs/verify/hstar_v1/` (partial work of this same role)
were read. All scripts/logs are in `docs/verify/hstar_v1/`.

## Summary

| Claim | Verdict | Note |
|---|---|---|
| C1 | 成立 | The stubs at the seats of u are a uniform 3w-subset; even-count subsets are counted by g^n. The second part needs only "3 distinct variables per row". |
| C2 | 成立 | The LLL with x_i=(1+η)Pr(A_i) works. Caveat: m is **not** the neighbour mass (the true mass is ≈14/n; a crude bound is ≤20.06/n), but η=24m≥40/n is still large enough. |
| C3 | 成立 | Proved with C(2n,w)≤(2n)^w/w!, (6n)_{3w}≥(6n−3w+1)^{3w} and multinomial ≤ n^{a+b+c}/(a!b!c!). Each term of n²·RHS is n^p/(6n−3w+1)^{3w} with p≤3w, so it is nonincreasing. Exact value 3476.776 at n=1000. |
| C4 | 成立 | Analytic proof gives the constant 3.1463 (<3.1682). ½ln3 = 0.5493061 slightly exceeds 0.5493, but the margin absorbs this. |
| C5 | 成立 | Generating function in (y,z), C(B',k)≤2^{B'H(κ)}, B'≥n/10−2 ⇒ the factor 2^{2|Q|}, saddle bound on P_w, and C(6n,3w)≥2^{6nH(ω)}/(6n+1). |
| C6 | 成立 | Rigorous arb box covering certifies sup inf Ψ ≤ −0.0052 (and ≤ −0.005). The numerical maximum is −0.0052848 at κ=0.30, ω≈0.0196 (x≈0.0643, y≈0.0301). |
| C7 | 成立 | nc'(u)≤nc(u). The even sets are closed under complement on S and nc is complement-invariant, so |u|≤n suffices; w=2 is impossible on S. The factor 2 is not needed (harmless). |

---

## C1 — 成立

*First part.* σ is a uniform bijection, so the image of the fixed set of 3w seats of u is a uniformly random
3w-subset T of the 6n stubs. Even(u) holds iff T meets every variable's 6-stub block in an even number of stubs.
The number of such T is [x^{3w}] Π_{v=1}^n (Σ_{j even} C(6,j) x^j) = [x^{3w}] (1+15x²+15x⁴+x⁶)^n = [x^{3w}] g^n.
Hence P_w = [x^{3w}]g^n / C(6n,3w). For odd w both sides are 0.
(Small-n brute force agrees: `c3_c4_check.log`, "C1 brute force".)

*Second part.* If every row has 3 distinct variables, then the number of occurrences of v among the stubs of row e
equals a_e(v) ∈ {0,1}. So the number of occurrences of v among the 3w stubs of u is Σ_{e∈u} a_e(v) (an integer sum),
and its parity is the v-coordinate of Σ_{e∈u} a_e over F_2. Only the first half of the definition of S is used.

## C2 — 成立 (with a remark on m)

Bad events (all canonical in the sense of Lu–Székely):
* Type 1: {σ(s)=t, σ(s')=t'} with s≠s' seats of the same row and t≠t' stubs of the same variable. There are
  2n·3·n·30 = 180n² such events, each with probability p1 = 1/(6n(6n−1)). Their total mass is S1 = 180n²p1.
* Type 2: for rows e<e', the six seats of e and e' are mapped to six stubs so that row e gets three distinct
  variables and row e' gets the same three variables. Per pair of rows there are K = 6n(6n−6)(6n−12)·3!·5³ = 6n(6n−6)(6n−12)·750
  such events, each with probability p2 = 1/(6n)_6. Their total mass is S2 = C(2n,2)K p2, as stated.

¬S holds iff some event of type 1 or type 2 occurs, so Pr[S] = Pr[∧Ā_i].

*Dependency graph.* L. Lu, L. Székely, "Using Lovász Local Lemma in the space of random injections",
Electron. J. Combin. 14 (2007) #R63, Theorem 1 (checked in the local copy `hstar_v1/paper/`). For canonical events,
the conflict graph is a negative dependency graph. The local lemma used is Lemma 3 of the same paper:
if Pr(A_i) ≤ x_i Π_{ij∈E}(1−x_j), then Pr(∧Ā_i) ≥ Π(1−x_i).
(Remark: the article URL is v14i1r63, i.e. vol. 14. The running header of the PDF reads "13 (2007)", which appears to be a typo in the PDF.)

*Neighbour mass.* Let M_i := Σ_{j∼i} Pr(A_j). Events containing a given seat: 2·6n·5 = 60n of type 1 and at most
(2n−1)K of type 2 (all events touching that row). Events containing a given stub: 60n of type 1 (by symmetry,
360n² incidences over 6n stubs) and (2n−1)K of type 2 (6·N2/(6n), with N2 = C(2n,2)K).
* A type-1 event has 2 seats in one row and 2 stubs. So M ≤ 240n p1 + 3(2n−1)K p2.
* A type-2 event has 6 seats in two rows and 6 stubs. So M ≤ 720n p1 + 8(2n−1)K p2.

Hence for every i, M_i ≤ M := 720n p1 + 8(2n−1)K p2 = 120/(6n−1) + 8(2n−1)Kp2. Since Kp2 ≤ 750/(6n−5)³, this gives
nM ≤ 20.004 + 0.056 ≤ 20.06 for n ≥ 1000.
(The exact type-1 conflict counts are 198n−63 and 504n−324, giving max_i M_i ≈ 14.05/n; see `c2_check.log`.)

**Remark.** The quantity m in the claim (n·m ≈ 1.674) is *not* an upper bound on the neighbour mass.
If a derivation uses "Σ_{j∼i}Pr(A_j) ≤ m", that step is false. The claim nevertheless holds, because only the size of η matters.

*LLL condition.* Take x_i = (1+η)Pr(A_i) ≤ (1+η)p1 < 1. The condition Pr(A_i) ≤ x_iΠ(1−x_j) is equivalent to
Σ_{j∼i} −ln(1−x_j) ≤ ln(1+η). Using −ln(1−x) ≤ x/(1−x), it suffices that (1+η)M/(1−(1+η)p1) ≤ ln(1+η). For n ≥ 1000:
* η = 24m ≥ 24·60n p1 = 240/(6n−1) > 40/n.
* m ≤ 10/(6n−1) + 6.98/n² (both second terms are ≤ 324000n⁴/(6n−5)⁶ ≤ 6.98/n²). So η ≤ 40.18/n ≤ 0.0402.
* Therefore (1+η)M/(1−(1+η)p1) ≤ 1.0402·20.06/n·(1+10⁻⁷) ≤ 20.87/n,
  while ln(1+η) ≥ ln(1+40/n) ≥ 40/n − 800/n² ≥ 39.2/n.

So the LLL applies, and Pr[S] ≥ Π(1−x_i) ≥ exp(−Σ x_i/(1−x_i)) ≥ exp(−(1+η)(S1+S2)/(1−(1+η)p1)) = L(n).
Exact-rational check of these inequalities: `c2_c4_proofcheck.log`. For example, at n=1000, n·LHS = 20.86 and n·ln(1+η) = 39.39,
and L(1000) = 0.0054674.

## C3 — 成立

A_w = C(2n,w)·[x^{3w}]g^n / C(6n,3w), where [x^{3w}]g^n = Σ_{a+2b+3c=3w/2} n!/(a!b!c!(n−a−b−c)!)·15^{a+b}.
Each multinomial is ≤ n^{a+b+c}/(a!b!c!). Also C(2n,w) ≤ (2n)^w/w! and 1/C(6n,3w) = (3w)!/(6n)_{3w} ≤ (3w)!/(6n−3w+1)^{3w}.
This gives the first inequality.

*Monotonicity.* n²·RHS is a positive combination of terms n^p/(6n−3w+1)^{3w} with p = 2+w+a+b+c ≤ 2+w+3w/2 ≤ 3w
(for w ≥ 4). Then d/dn log = p/n − 18w/(6n−3w+1) ≤ 3w(1−3w)/(n(6n−3w+1)) < 0.

*Constant.* Recomputed with exact rationals: Σ_{w=4,…,12} n²RHS at n=1000 equals 3476.77597… ≤ 3477
(`c3_recheck.log`, which agrees with `c3_c4_check.log`). Hence Σ A_w ≤ 3477/n² for every n ≥ 1000.

## C4 — 成立 (proof; the constant can be improved to 3.1463)

Let w be even with 14 ≤ w ≤ 0.01n, t := w/(2n) ≤ 0.005, n ≥ 1000. Fix any x>0. Then:
1. [x^{3w}]g^n ≤ g(x)^n x^{−3w}, and g(x) ≤ e^{15x²} (compare coefficients of e^{15x²} = 1+15x²+112.5x⁴+562.5x⁶+…).
   Choose x² = t/5. Then n ln g(x) − 3w ln x ≤ 1.5w − 1.5w ln(t/5).
2. (6n)_{3w} = Π_{i<w} m_i(3m_i−1)(3m_i−2)·3 with m_i = 2n−i, and 3m(3m−1)(3m−2) ≥ 27m³(1−1/m). Hence
   (2n)_w/(6n)_{3w} ≤ 3^{−3w} Π_{i<w} m_i^{−2}(1−1/m_i)^{−1}.
   Using −ln(1−u) ≤ u/(1−u) we get −2Σ ln m_i ≤ −2w ln(2n) + wt/(1−t) and −Σ ln(1−1/m_i) ≤ w/(2n−w).
3. Robbins' Stirling bounds give ln((3w)!/w!) ≤ 3w ln3 + 2w ln w − 2w + ½ln3 + 1/(36w) − 1/(12w+1).

Adding these, with A_w = (2n)_w/w!·(3w)!/(6n)_{3w}·[x^{3w}]g^n:

  ln A_w ≤ ½ln3 + 1/(36w) − 1/(12w+1) + (w/2)[ln(w/n) + c_B],
  where c_B = 3ln5 − ln2 − 1 + 2t/(1−t) + 2/(2n−w) ≤ 3.13517 + 0.01005 + 0.00101 = 3.1462.

Since ½ln3 − 0.5493 = 6.1·10⁻⁶ ≤ (w/2)(3.1682−3.1462) (and w ≥ 14), the claim follows with room to spare.
Numerics (`c2_c4_proofcheck.log`, `c3_c4_check.log`):
* exact ln A_w is about 2.5–3.6 nats below the claim, e.g. n=1400, w=14: −12.25 vs −9.51;
* the effective constant of the saddle bound is ≈ 3.134 for small w/n and 3.1256 at w = 0.01n, for n up to 10⁸.

(The earlier run's `c3_c4_check.py` timed out on its large-n loop. That loop is now replaced by the analytic proof
and the saddle-bound check.)

## C5 — 成立

Σ_u y^{|u|} z^{nc'(u)} = (1 + y^{20} + z·nc(y))^{B'}(1+y)^{r'}. Therefore, for every y>0:

  #{|u|=w, nc'(u)=k} = C(B',k)[y^w] nc(y)^k(1+y^{20})^{B'−k}(1+y)^{r'} ≤ C(B',k) nc(y)^k (1+y^{20})^{B'−k} (1+y)^{40} y^{−w}.

Using C(B',k) ≤ 2^{B'H(κ)}, the right-hand side is (1+y)^{40} 2^{B'Q(κ,y)} y^{−w}. Since n/10−2 ≤ B' ≤ n/10,
B'Q ≤ nQ/10 + 2|Q|. Also y^{−w} = 2^{n(−2ω log2 y)}.

For P_w: P_w ≤ g(x)^n x^{−3w}/C(6n,3w), and C(6n,3w) ≥ 2^{6nH(ω)}/(6n+1) since 3w/(6n) = ω.
So P_w ≤ (6n+1)·2^{n(log2 g(x) − 6ω log2 x − 6H(ω))}. Multiplying the two bounds gives exactly the claimed bound.
The bound holds for all x,y>0 and all k, w; the restrictions k ≤ 0.3B' and 0.01n ≤ w ≤ n are not needed.

## C6 — 成立 (rigorous)

**Method.** Ψ separates as H(κ)/10 + κD(y)/10 + log2(1+y^{20})/10 + log2 g(x) + ωE(x,y) − 6H(ω), with
D = log2 nc − log2(1+y^{20}) and E = −2log2 y − 6log2 x.

*Rigorous step* (`c6_rigorous.py`, python-flint `arb`, 160 bits). The rectangle [0,0.3]×[0.005,0.5] is split into
exact-rational boxes, refined adaptively. On each box, fix one (x₀,y₀), taken from a float optimiser at the box centre;
any choice is valid because inf ≤ Ψ(x₀,y₀). Then bound Ψ(·,·;x₀,y₀) over the box from above, using:
* H is increasing on [0,½], so H(κ) ≤ H(κ₁) and −6H(ω) ≤ −6H(ω₀);
* the κD and ωE terms are linear, so their maximum is at an endpoint.

A box is accepted only if the arb upper bound is certainly < thr.

*Float cross-checks.*
* `c6_grid.py`: scipy bounded 1-D minimisation in ln x and ln y separately (Ψ splits into an x-part and a y-part, each convex).
* `c6_crosscheck.py` (new, written in this continuation): brute-force dense grids in ln x and ln y, no optimiser.

**Results.**
* thr = −0.005: 46 200 boxes, 0 failures, 89 s. Reproduces the earlier `c6_rigorous.log`; new log `c6_rigorous_rerun.log`.
* thr = −0.0052: 85 662 boxes, 0 failures, depth ≤ 20, 164 s (`c6_rigorous_m0052.log`). The earlier
  `c6_rigorous_tight.log` had stopped with exit 124 (timeout); this run continues from there and succeeds.
  The comparison is against the double nearest −0.0052, i.e. −0.0052 + 2.4·10⁻¹⁹.
* Rigorous conclusion: **sup_{κ∈[0,0.3], ω∈[0.005,0.5]} inf_{x,y} Ψ ≤ −0.0051999 < −0.005.**
* Numerical maximum: **−0.0052848**, attained on the boundary κ = 0.30 at ω ≈ 0.0196, with optimiser x ≈ 0.0643,
  y ≈ 0.0301. The two float methods agree (−0.00528483 vs −0.0052848).

Profile of the maximum over ω for fixed κ:

| κ | max over ω of inf Ψ |
|---|---|
| 0 | −0.0970 (at ω=0.005) |
| 0.1 | ≈ −0.0113…−0.0129 |
| 0.2 | −0.0111 |
| 0.3 | −0.0053 |

At ω = 0.5 the values are much lower (−0.24 to −0.90). At κ = 0.3, ω = 0.005, inf Ψ = −∞, because the coefficient of
log2 y as y → 0 is κ/10 − 2ω > 0.

## C7 — 成立 (the factor 2 is superfluous)

Pr[E|S] = Pr[E∧S]/Pr[S], and Pr[S] ≥ L(n) > 0 by C2. On S:
1. By C1, Σ_{e∈u}a_e = 0 ⇔ Even(u).
2. Every variable occurs 6 times in total, so Σ_{all e}a_e = 0. Hence u is even ⇔ its complement is even.
   Moreover nc(u) = nc(complement), since a block is neither empty nor full for u iff the same holds for the complement.
   So if E holds, it holds for some u with 1 ≤ |u| ≤ n.
3. nc'(u) ≤ nc(u). Block 1 of nc' is block 1 of nc minus one row; if u is neither empty nor full on the 20-row block,
   it is neither on the 21-row block. So nc(u) ≤ 0.3B' ⇒ nc'(u) ≤ 0.3B'.
4. Odd w gives P_w = 0. For w = 2, Even(u) means the two rows contain the same variable set, which S forbids.

Union bound: Pr[E∧S] ≤ Σ_{u: 4≤|u|≤n, nc'(u)≤0.3B'} Pr[Even(u)]. Split this at w = 0.01n: for w ≤ 0.01n drop the
nc' condition, giving ≤ Σ_{w=4}^{0.01n} A_w; for larger w, group by k = nc'(u) ≤ 0.3B' and use P_w. Overlap at
w = 0.01n only enlarges the bound. This proves the inequality even without the factor 2; with the factor 2 it holds
a fortiori. The factor 2 would be what one gets by bounding the bad u of size > n via the injection u ↦ complement.

## Scripts and logs (all in <work>/docs/verify/hstar_v1/)

| File | Content |
|---|---|
| `c2_check.py` / `c2_check.log` | earlier run: brute-force conflict counts, exact LLL slack using exact neighbour bounds |
| `c2_c4_proofcheck.py` / `c2_c4_proofcheck.log` | new: crude-bound LLL check (C2), analytic constant and spot/large-n checks (C4) |
| `c3_c4_check.py` / `c3_c4_check.log` | earlier run: C1 brute force, C3 exact, C4 partial (timed out in the large-n loop) |
| `c3_recheck.py` / `c3_recheck.log` | new: exact recomputation of the C3 constant 3476.776 |
| `c6_grid.py` / `c6_grid.log` | earlier run: float grid with scipy |
| `c6_crosscheck.py` / `c6_crosscheck.log` | new: optimiser-free brute-force cross-check |
| `c6_rigorous.py` | arb box covering (threshold given as argument) |
| `c6_rigorous.log`, `c6_rigorous_rerun.log` | thr −0.005 (earlier run; reproduced here) |
| `c6_rigorous_tight.log` | earlier run, timed out |
| `c6_rigorous_m0052.log` | new: thr −0.0052, certified |
| `paper/` | local copy of Lu–Székely (EJC v14i1r63) |

All processes started in this run have terminated.

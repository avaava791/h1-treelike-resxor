# Appendix A (v23): the two corrected steps of the first-moment bound (H*)

Pure mathematics (probabilistic combinatorics). Definitions and claims only. For each claim: proof, counterexample, or the
exact step you cannot justify. Light numerical checks are welcome (each under 1 minute and 1 GB; no heavy computation).

## Definitions (same as before)
Configuration model: 6n stubs (6 per variable), 6n seats (3 per row, 2n rows), σ a uniform bijection seats → stubs.
Bad canonical events: type 1 = {σ(s)=a, σ(s')=b} for two seats s≠s' of one row and two distinct stubs a≠b of one variable
(180n² events, probability p1 = 1/(6n(6n−1)) each); type 2 = for rows e<e', the six seats of e, e' mapped so that e gets
three stubs of three distinct variables and e' gets three further stubs of the same three variables
(K := 6n(6n−6)(6n−12)·750 events per pair of rows, probability p2 = 1/(6n)_6 each). S1 = 180n²p1, S2 = C(2n,2)·K·p2.
m := max(60n·p1 + (2n−1)·K·p2, 60n·p1 + C(2n,2)·6·(6n)²·750·p2). M := 12m. η := 2M.
Lu–Székely (Electron. J. Combin. 14 (2007) #R63), Theorem 1: canonical events in the uniform space of injections with the
conflict graph form a negative dependency graph; Lemma 3 there: if Pr(A_i) ≤ x_i Π_{ij∈E}(1−x_j) for all i then
Pr(∧Ā_i) ≥ Π(1−x_i).

## Claims
F1. For every n ≥ 1000: (i) m ≥ the sum of probabilities of all bad events containing any fixed seat, and also ≥ the sum over
    all bad events containing any fixed stub; (ii) for every bad event A, the sum of Pr[B] over bad events B ≠ A that conflict
    with A (share a seat or a stub) is ≤ M; (iii) (1+η)(1 − (1+η)M) ≥ 1; (iv) hence with x_A = (1+η)Pr[A] the hypothesis of
    Lemma 3 holds and Pr[S] ≥ exp(−(1+η)(S1+S2)/(1−(1+η)p1)) =: L(n), where S = "avoid all bad events".
F2. For even w with 14 ≤ w ≤ 0.01n and n ≥ 1000: A_w := C(2n,w)·[x^{3w}](1+15x²+15x⁴+x⁶)^n / C(6n,3w)
    ≤ exp(0.5494 + 1/(36w))·(e^{3.1682}·w/n)^{w/2}.

## Requested output
For F1 (each part) and F2: 成立 / 不成立 / 訂正つきで成立 with proof or counterexample. Report L(1000), L(20000), L(10^5)
computed by your own code (exact rationals where possible).

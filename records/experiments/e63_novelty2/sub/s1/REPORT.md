# s1: GOR arXiv:2404.08370 extensibility vs theorem TL; Itsykson-Sokolov PDF
Checker: sonnet, 2026-11-25. Levels: 【原文】=page text fetched (via WebFetch summarizer, not full manual read), 【要旨】, 【検索の要約】.

## Verdicts
(b) CANNOT DECIDE from what is available (leaning: GOR does not give TL "directly"; a reduction would have to be supplied). Reasons below. No computation done.
(a) Itsykson-Sokolov PDF: not opened (HTTP 404) -- the user will place the PDF by hand.

## (b) GOR facts 【原文】(https://arxiv.org/html/2404.08370v2, title "Resolution Over Linear Equations: Combinatorial Games for Tree-like Size and Space")
- Definition (Sect. 3): phi unsat linear CNF, F a subset of its clauses. A solution of Av=b is F-proper if it satisfies every clause in F. phi is m-extensible w.r.t. F if for every F_2 linear system with fewer than m equations that has an F-proper solution, and every C in phi\F, some F-proper solution satisfies C.
- Theorem 3.1 (as stated there, "cf. Itsykson-Sokolov"): m-extensible w.r.t. some F => every tree-like Res(+) refutation has size >= 2^m. Proof: Prover-Delayer game, Delayer answers constant if the queried form is constant on F-proper solutions of current system, else "*" (earns a coin); invariant: <m coins => system has an F-proper solution.
- Examples: PHP (Lemma 3.3, (n-1)-extensible wrt hole clauses, Thm 3.4), Ordering (Lemma 3.5, Thm 3.6), DLO (Lemma 3.7, Thm 3.9). No general structural criterion (no blocks / no Hall-type statement); no "k-extensible" variant, k is just m. Systems are over F_2 linear systems (not affine subspaces), but equivalent.
- Nothing on error-tolerant linear systems, counters, or cardinality constraints in what I saw.

## Does F fit? (my analysis from the brief only; F's exact clause list not seen)
- GOR's variables may include auxiliary (carry) variables, and the equations in the system may involve them. So the carry-affine substitution is not needed to *apply* the theorem; one only needs to choose F and prove m-extensibility.
- Natural choice: F = clauses defining the counter (full-adder consistency), outside clauses = those asserting the final "at most t" condition (and/or the parity/equation-defining clauses). Then m-extensibility asks: any system with < m equations having a counter-consistent solution extends to one satisfying a given outside clause. That is a statement of the same kind as TL's stages 1-5 (locality of adder tree, width game, Hall => one-hot). It would need to be PROVED; it does not come out of Thm 3.1 for free. I cannot verify that it holds, nor that it fails; depends on which clauses are in F and on the condition h>=6 even, V''!=0 (not in GOR).
- Quantitative: if extensibility held with m ~ D_*/2 - 2, GOR would give 2^m, matching TL's exponent form. So TL is plausibly an instance of GOR's Thm 3.1 once extensibility is proved; the novelty would then sit in the extensibility proof (reduction + Hall/Rado lemma), not in the PDT-to-size step. Stages 2-3 (V9 substitution monotone, width game) would be replaced by the game inside Thm 3.1.
- Conditions satisfied/failed: cannot be certified either way without the exact F and the proof of TL stage 3-6. Not a "fails" either: no condition of GOR's definition is structurally violated (formula is unsat, CNF, F subset of clauses).
- Verdict wording for the checker's list: "cannot decide (why)": the definition is generic and F is not excluded, but extensibility of F is exactly the unproven content; so GOR gives the *tree-like-size-from-extensibility* step, not TL itself. Weaker/different only in that it needs the extensibility lemma.

## (a) Itsykson-Sokolov
- https://www.csc.kth.se/~sokolovd/files/papers/splitting.pdf -> HTTP 404 (not opened). Same as previous report n2. Not opened -- the user will place the PDF by hand.
- Only secondary: GOR Thm 3.1 is labelled "cf. Itsykson and Sokolov" 【原文】; so IS's lower-bound method is the Prover-Delayer / proper-solution argument. n2 reports (via Itsykson-Knop 【原文】) that IS's PHP lemma uses a minimal-number-of-ones argument, no Hall/Rado. IS theorem numbers: unconfirmed (n2 said "Thm 5.1", unverified).

## Not done
- Did not read GOR full proofs of Lemmas 3.3/3.5/3.7 line by line (summary-level extraction only); the Lemma 3.3 PHP proof is the closest analog to claim (2) (extension step) and should be read by hand.

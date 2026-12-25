# Tree-like Res(⊕) lower bound for sparse linear systems with errors, encoded with a counter

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24644947.svg)](https://doi.org/10.5281/zenodo.24644947)

Author: avaava791. Version 0.1.0. Not peer-reviewed.
Japanese version: [README_ja.md](README_ja.md). The manuscript (`manuscript.md`) is in Japanese, with an English abstract and an English claims table at the top.

## Abstract

For a (3,6)-regular sparse matrix A over F_2 with m′ = 2n rows and a right-hand side b, let F be the 3-CNF that states, via a full-adder tree counter and a comparator, that some x has wt(Ax + b) ≤ t (t = ⌊0.05 m′⌋).
Every parity decision tree for Search_F, and hence every tree-like Res(⊕) refutation of F, has more than 2^{⌊D_*/2⌋−2} leaves (Theorem TL; hypotheses: h ≥ 6 even, V″ ≠ ∅, D_* ≥ 2). Here D_* is an integer determined by a block partition of the rows and the dual code C^⊥.
For A drawn from the configuration model conditioned on simplicity, V″ ≠ ∅ and D_* ≥ ⌊0.3B′⌋ (B′ ≈ n/10) hold with probability 1 − O(1/n²) (Theorem H, computer-assisted).
Hence, with probability 1 − O(1/n²), tree-like Res(⊕) refutations of F (if any exist) have size 2^{0.015n − O(1)}. This is a lower bound in this proof system (tree-like Res(⊕)) only. Unsatisfiability of F is not proved here.
The key steps are an affine substitution that eliminates the counter's auxiliary variables on block "worlds" (Lemma S) and a Hall-type lemma for one-hot blocks (a special case of Efremenko–Garlík–Itsykson, Theorem 3.1).

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Theorem TL (deterministic lower bound in terms of D_*) | Proved on paper. Its claims were split among three independent Claude verifier instances, all of which accepted them. **The verifiers' full reports are not in this repository.** | manuscript Appendix A (table A.5), Appendix D |
| From parity decision trees to tree-like Res(⊕) | Cites Itsykson–Sokolov, Lemma 6.2, **via a summary only** (the original was not opened) | manuscript §2, §4 |
| Theorem H (probability that D_* ≥ ⌊0.3B′⌋) | Proved on paper, computer-assisted (interval and exact rational arithmetic). Independent checks covered the individual bounds C1–C7 and the fixes F1–F2. **The final summations (II), (Ia′) and the table/monotonicity argument (III) for n_0 = 20000 were not independently checked; the numbers 3.4×10⁻³ and 0.9966 are not independently verified.** | manuscript Appendix B, `scripts/experiments/e55_hstar/` |
| Unsatisfiability of F | **Not proved** (the bounds are vacuous if F is satisfiable, e.g. for a planted b) | manuscript §2 |
| Corollary (2^{0.015n − O(1)} w.p. 1 − O(1/n²)) | Combination of TL and H; meaningful only when F is unsatisfiable | manuscript §2 |
| "F is m-extensible" (rewriting via Gryaznov–Ovcharov–Riazanov, Theorem 3.1) | **Not proved**; moved to the open-questions section | manuscript §9 |
| Relation to Pang (arXiv:2610.00837, Cor. 1.3) | If the PC_{F_2} degree of F is ≥ n^{1/2+ε}, Pang's result gives a superpolynomial DAG-like Res(⊕) lower bound that subsumes Theorem TL. **The degree is open.** Small-case numerics (n ≤ 26) give degree 3–4, far below Pang's condition D ≥ 96, and do not decide the question | manuscript §0.1, §9 |
| Lemma S (a), part of (b) | Proved in Lean 4 over a specification of the adder tree (agreement of the specification with the generator is checked numerically only) | `lean/STATUS.md` |
| Theorem TL in Lean | **Statement only (`sorry`)** | `lean/AXIOMS.md` |

## Limitations
- The result concerns tree-like Res(⊕) (equivalently, parity decision trees) only. Nothing is claimed for DAG-like, regular, or depth-restricted Res(⊕), or for other proof systems.
- The constant in the exponent is small (0.015n). The explicit failure bound 3.4×10⁻³ is for n ≥ 20000, and its final summation was not independently checked.
- All checks were done by separate Claude instances, not by human referees.

## Use of AI
The derivations, computations, checks, Lean formalization and documents were produced with Anthropic's Claude; the author (avaava791) set the direction and made the decisions (manuscript §7). The work has not been reviewed by human experts.

## Contents
- `manuscript.md`: the manuscript (Japanese; English abstract and claims table at the top)
- `verify_notes.md`: notes from the manuscript check and the list of fixes
- `lean/`: Lean 4 sources (`src/`), build instructions (`BUILD.md`), `#print axioms` output (`AXIOMS.md`, `axioms_raw.log`), status table (`STATUS.md`)
- `scripts/`: Python scripts for the computer-assisted parts of Theorem H (`experiments/e55_hstar/`, including `n0.py`), the exhaustive checks of Lemma S (`experiments/e57_locality_ext/`, `experiments/e55_hstar/fable/s1_locality.py`), the empirical D_* search (`experiments/e56_dstar_empirical/`), and the generator (`satlab/t1lib.py`)
- `records/`: records of the verification and of the literature checks (working records of the process, not edited or organized)

## Building the Lean part
Requires elan. The toolchain is pinned in `lean/src/lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`); Mathlib is pinned by commit in `lean/src/lakefile.toml`.
```
cd lean/src
lake update mathlib
lake exe cache get
lake build
lake build TL.Rado TL.LemmaSAudit
lake env lean ../PrintAxioms.lean   # should reproduce lean/AXIOMS.md
```
This standalone build has been run successfully, and the `#print axioms` output matched `lean/axioms_raw.log` (about 3.5 minutes with the Mathlib cache, peak memory 1.9 GB); see `lean/STATUS.md`.

## Reproducing the computer-assisted parts
See `scripts/REPRODUCE.md`. Python 3.12 with numpy and python-flint.

## How to cite
See [`CITATION.cff`](../../CITATION.cff). Suggested: avaava791, *Exponential lower bound for tree-like Res(⊕) refutations of sparse linear systems with errors encoded by a counter*, version 0.1.0, 2026.

## License
Lean sources and scripts (`lean/`, `scripts/`, `records/**/*.py`): Apache-2.0 ([`LICENSE`](../../LICENSE)). Manuscript and documentation (`manuscript.md`, all `*.md` files, and the non-code files of `records/`): CC BY 4.0 ([`LICENSE-TEXT`](../../LICENSE-TEXT)). Where the two overlap, code files (`*.lean`, `*.py`, `*.sh`, `*.toml`, `*.json` configuration) are under Apache-2.0 and text files (`*.md`) are under CC BY 4.0; data and logs produced by the scripts (`*.out`, `*.log`, `*.json` outputs, `*.jsonl`) are under CC BY 4.0.

Archived on Zenodo: this version (v0.1.1), DOI [10.5281/zenodo.24644947](https://doi.org/10.5281/zenodo.24644947); all versions, DOI [10.5281/zenodo.24644946](https://doi.org/10.5281/zenodo.24644946).

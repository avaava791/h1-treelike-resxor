# Reproducing the computer-assisted parts / 計算機援用の部分の再現

Author: avaava791. Python 3.12, numpy, python-flint 0.9.x (arb). Run from the directory of each script.

## Theorem H (Appendix B) — `experiments/e55_hstar/`
| Step | Command | Expected output (stored) |
|---|---|---|
| (II) interval-arithmetic cover of the large-weight range (γ = 0.30, ω ≥ 0.005, δ = 0.005, depth 7) | `python cover.py 0.30 0.005 0.005 7` | `cover_0.30_0.005_0.005.out`, `cover_0.3_0.005_0.005.json` (3454 boxes, 0 failures) |
| (I) small-weight bounds vs exact A_w | `python bounds.py cover_0.3_0.005_0.005.json` | `bounds.out` |
| Probability of simplicity (lower bound) | `python lll.py 1000 20000 100000` | `lll_v23.out` |
| (III) U(n)/L(n) table and n_0 = 20000 | `python n0.py cover_0.3_0.005_0.005.json` | `n0_v23.out` (n = 20000: bound 3.388×10⁻³) — re-running reproduced this output |
| Ψ vs the first-moment exponent | `python psi_vs_s3.py` | `psi_vs_s3.out` |
Note: the summations in (II), (Ia′) and (III) were **not independently checked** (see the claims table in `README.md`).

## Lemma S (exhaustive checks) — `experiments/e57_locality_ext/`, `experiments/e55_hstar/fable/`
- `python s1_locality.py <n> <h> <eps> <seed>` prints checks (1), (2), (3), (3′); all mismatch counts should be 0 for even h ≥ 6. `run_e57.sh` runs n = 300 with h ∈ {6, 8, 12, 16, 32} (edit `PY=` to your python).

## Empirical D_* search — `experiments/e56_dstar_empirical/`
- `run_e56.sh` (edit `PY=`). Gives upper bounds on D_* only (see its RESULTS.md).

## Generator
- `satlab/t1lib.py`: `regular_xor`, `random_b`, `gap_xor_cnf`. Scripts import it via relative paths; copy or symlink it next to the script if needed.

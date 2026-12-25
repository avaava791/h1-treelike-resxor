/-
著者：avaava791
定理TL の文（証明はこのリポジトリには無い（sorry））。manuscript.md の付録A の A.3.2
-/
import TL.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Even

namespace TL

/-- 式の形の前提：各行は相異なる 3 変数で、変数は 0..n−1。b の長さは行の数 -/
def WellFormed (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n : ℕ) : Prop :=
  b.length = rows.length ∧ ∀ r ∈ rows, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n ∧
    r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2

/-- **定理TL**：t ≤ m′（gap_xor_cnf の比較器の前提 t < 2^L を保証する。独立検証の指摘で追加）、h ≥ 6 が偶数、
B′ はブロックの数、V″ ≠ ∅、2 ≤ D ≤ D_* なら、
Search_F を解くパリティ決定木の葉の数は 2^{⌊D/2⌋ − 2} より多い -/
theorem theoremTL (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n t h B D : ℕ)
    (hwf : WellFormed rows b n) (ht : t ≤ rows.length) (hh : 6 ≤ h) (heven : Even h)
    (hB : Bprime rows.length h t (b.count true) = B) (hB1 : 1 ≤ B)
    (hV : VppNonempty rows b h B) (hD : 2 ≤ D) (hDs : DstarAtLeast rows n h B D)
    (T : PDT) (hT : T.SolvesSearch (gapXorCnf rows b n t)) :
    (2 : ℝ) ^ ((D / 2 : ℕ) - 2 : ℤ) < T.leaves := by
  sorry

end TL

/-
著者：avaava791
文だけ（証明はこのリポジトリには無い（sorry）。このリポジトリの他の証明では使わない）。
Rado（Rado–Perfect）の定理の F_2^r の形。manuscript.md の付録A の A.3.3 の段4（主張 V3 の証明で使う）。
有限の添字の集合 J の上の有限集合の族 Δ_i ⊆ F_2^r について、全ての T ⊆ J で
rank(⋃_{i∈T} Δ_i) ≥ r − |J ∖ T| なら、相異なる i_1, …, i_r と δ_k ∈ Δ_{i_k} があって、δ_1, …, δ_r は F_2^r の基底。
（r 個の一次独立なベクトルは F_2^r の基底なので、結論は一次独立で書く。引き算を避けて r ≤ rank + |J ∖ T| と書く）
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Basic

namespace TL

theorem rado_sorry {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ)
    (Δ : ι → Finset (Fin r → ZMod 2))
    (hHall : ∀ T : Finset ι,
      r ≤ Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (⋃ i ∈ T, ((Δ i : Finset (Fin r → ZMod 2)) : Set (Fin r → ZMod 2)))) +
        (Finset.univ \ T).card) :
    ∃ (f : Fin r → ι) (δ : Fin r → (Fin r → ZMod 2)),
      Function.Injective f ∧ (∀ k, δ k ∈ Δ (f k)) ∧ LinearIndependent (ZMod 2) δ := by
  sorry

end TL

/-
著者：avaava791
補題S の点検（TL.lean には入れない）
仮定の非空性・定義の検算・仮定を外したときの反例探し・使っている公理。
-/
import TL.LemmaS
import TL.Rado

namespace TL.ColSpec

/-! ## 仮定の非空性：h = 6、B = 2、m′ = 13、o i = ブロック i の左端 -/

theorem world_example : World 6 2 (blo 6) := by
  intro i h1 h2
  have : i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl <;> decide

example : 1 + 6 * 2 ≤ 13 ∧ 6 % 2 = 0 := by decide

/-- 補題S (a) の仮定を全て満たす例で、結論が使える -/
example (c : ℕ) := lemmaS_a 13 2 6 (by decide) (by decide) (by decide) (by decide) (blo 6) world_example c

/-! ## 定義の検算 -/
#eval (List.range 5).map (colI 13)          -- 区間の列（処理順）
#eval (List.range 4).map (blk 2)             -- 𝔅_c
#eval (List.range 4).map (blk 8)             -- B = 8：[1..8]、[8,6,4,2]、[2,6]、[6]（公差 2^c）
-- 世界 o i = ブロック i の左端（位置 1, 8）の正直な値と、補題S (a) の右辺
#eval (List.range 4).map fun c => evalCol ((List.range' 1 13).map (wv 2 (blo 6))) c
#eval (List.range 4).map fun c => (colI 13 c).map (fun I => ∑ e ∈ Sset 6 2 c I, wv 2 (blo 6) e)

/-! ## 仮定を外したときの反例探し（#eval、h 奇数・h 小さい）
全ての世界（各ブロックの 1 の位置の全ての組）について、全ての列で補題S (a) の等式を点検し、破れる世界の数を返す -/
def worlds (h : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | B + 1 => (worlds h B).flatMap fun w => ((List.range' (blo h (B + 1)) (bhi h (B + 1) + 1 - blo h (B + 1))).map
      fun p => w ++ [p])

def okWorld (m B h : ℕ) (w : List ℕ) : Bool :=
  let o : ℕ → ℕ := fun i => w.getD (i - 1) 0
  (List.range 6).all fun c =>
    evalCol ((List.range' 1 m).map (wv B o)) c == (colI m c).map (fun I => ∑ e ∈ Sset h B c I, wv B o e)

def violations (m B h : ℕ) : ℕ := ((worlds h B).filter fun w => !okWorld m B h w).length

#eval [violations 16 3 5, violations 19 3 6, violations 22 3 7, violations 13 3 4, violations 25 4 6,
  violations 21 4 5, violations 31 5 6, violations 26 5 5, violations 10 3 3]

-- 補題S (b) の仮定（ゲートの範囲にかかる 𝔅_c のブロックは高々 1 個）が破れる例の数（世界によらない性質）
def twoBlockGates (m B h : ℕ) : ℕ :=
  ((List.range 8).flatMap fun c => (gates (colI m c)).filter fun G =>
    ((blk B c).filter fun i => decide (blo h i ≤ G.2 ∧ G.1 ≤ bhi h i)).length ≥ 2).length

#eval [twoBlockGates 16 3 5, twoBlockGates 22 3 7, twoBlockGates 13 3 4, twoBlockGates 21 4 5,
  twoBlockGates 10 3 3, twoBlockGates 19 3 6, twoBlockGates 31 5 6, twoBlockGates 200 30 6, twoBlockGates 401 40 10]

/-! ## 使っている公理 -/
#print axioms colI_chain
#print axioms colI_len_le
#print axioms world_invariant
#print axioms chunk_in_iv
#print axioms separation
#print axioms lemmaS_a
#print axioms lemmaS_a_F2
#print axioms Sset_one_block
#print axioms lemmaS_b
#print axioms prefix_count
#print axioms TL.rado_sorry

end TL.ColSpec

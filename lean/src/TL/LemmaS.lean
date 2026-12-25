/-
著者：avaava791
補題S の S2〜S5。manuscript.md の付録A の A.3.4。仕様は TL/ColSpec.lean。
* 列の値（処理順、0/1）を正直に評価する：ゲート g の桁上げ = ⌊(走っている和 + 新しい入力の和)/2⌋。
  全加算器の最初のゲートは走っている和 0・入力 3 個、以後は走っている和 + 2 個、最後の半加算器は走っている和 + 1 個で、
  どれも maj・and と同じ値（Gen.lean の節との一致は S6、このリポジトリでは扱わない）
* 世界の 1 の位置の「かたまり」（chunk）：列 c の各入力に、その入力が数えている 1 の持ち主（ブロックの番号）の列を対応させる。
  かたまりの列を処理順に並べてつなぐと 𝔅_c（`blk c`）。`blk 0` = 全ブロック（位置の順）、
  `blk (c+1)` = `blk c` の偶数番目（2, 4, …番目）を、列 c+1 の処理順（逆順）に並べたもの
-/
import TL.ColSpec
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Flatten
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Defs

namespace TL.ColSpec

/-! ## 正直な評価 -/

/-- 走っている和 p から、ゲートの新しい入力の組ごとに桁上げを出す -/
def carries : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | p, g :: gs => (p + g.sum) / 2 :: carries ((p + g.sum) % 2) gs

/-- 次の列の値（処理順） -/
def evalNext (x : List ℕ) : List ℕ := (carries 0 (grp x)).reverse

/-- 列 c の値（処理順）。x0 は列 0 の値（位置 1..m′ の順） -/
def evalCol (x0 : List ℕ) : ℕ → List ℕ
  | 0 => x0
  | c + 1 => evalNext (evalCol x0 c)

/-! ## 偶数番目を取る -/

/-- p = それまでに数えた個数の偶奇。偶数番目（それまでが奇数個）の要素を取る -/
def eo {α : Type} : ℕ → List α → List α
  | _, [] => []
  | p, a :: r => if p % 2 = 1 then a :: eo 0 r else eo 1 r

/-- ゲートの順に、各ゲートのかたまり（新しい入力のかたまりをつないだもの）から偶数番目を取る -/
def pick {α : Type} : ℕ → List (List (List α)) → List (List α)
  | _, [] => []
  | p, G :: Gs => eo p G.flatten :: pick ((p + G.flatten.length) % 2) Gs

/-- 次の列のかたまり（処理順） -/
def nextCh {α : Type} (Ch : List (List α)) : List (List α) := (pick 0 (grp Ch)).reverse

/-- 𝔅_c：ブロックの番号の列（列 c の処理順）。blk 0 = 1..B -/
def blk (B : ℕ) : ℕ → List ℕ
  | 0 => List.range' 1 B
  | c + 1 => (eo 0 (blk B c)).reverse

/-- 列 c のかたまり（世界から決まる列 0 のかたまり Ch0 から） -/
def chIter {α : Type} (Ch0 : List (List α)) : ℕ → List (List α)
  | 0 => Ch0
  | c + 1 => nextCh (chIter Ch0 c)

/-! ## S2 の核：かたまりの長さと正直な評価 -/

theorem eo_length_le_one {α : Type} (p : ℕ) (hp : p < 2) :
    ∀ l : List α, l.length ≤ 1 → (eo p l).length = (p + l.length) / 2
  | [], _ => by simp [eo]; omega
  | [a], _ => by
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      all_goals simp [eo]
  | _ :: _ :: _, h => by simp at h

theorem eo_append {α : Type} : ∀ (p : ℕ) (A B : List α), p < 2 →
    eo p (A ++ B) = eo p A ++ eo ((p + A.length) % 2) B
  | p, [], B, hp => by simp [eo, Nat.mod_eq_of_lt hp]
  | p, a :: A, B, hp => by
      obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      · have e1 : eo 0 (a :: (A ++ B)) = eo 1 (A ++ B) := by simp [eo]
        have e2 : eo 0 (a :: A) = eo 1 A := by simp [eo]
        rw [List.cons_append, e1, e2, eo_append 1 A B (by omega)]
        simp only [List.length_cons]
        congr 2; omega
      · have e1 : eo 1 (a :: (A ++ B)) = a :: eo 0 (A ++ B) := by simp [eo]
        have e2 : eo 1 (a :: A) = a :: eo 0 A := by simp [eo]
        rw [List.cons_append, e1, e2, eo_append 0 A B (by omega)]
        simp only [List.length_cons, List.cons_append]
        congr 3; omega

theorem eo_sublist {α : Type} : ∀ (p : ℕ) (l : List α), (eo p l).Sublist l
  | _, [] => by simp [eo]
  | p, a :: r => by
      simp only [eo]
      split
      · exact (eo_sublist 0 r).cons_cons a
      · exact (eo_sublist 1 r).cons a

theorem carries_pick {α : Type} : ∀ (Gs : List (List (List α))) (p : ℕ), p < 2 →
    (∀ G ∈ Gs, G.flatten.length ≤ 1) →
    carries p (Gs.map (List.map List.length)) = (pick p Gs).map List.length
  | [], _, _, _ => by simp [carries, pick]
  | G :: Gs, p, hp, h => by
      have hG := h G (by simp)
      have hs : (G.map List.length).sum = G.flatten.length := (List.length_flatten).symm
      simp only [List.map_cons, carries, pick, hs, List.cons.injEq]
      refine ⟨(eo_length_le_one p hp _ hG).symm, ?_⟩
      exact carries_pick Gs _ (Nat.mod_lt _ (by omega)) (fun G' hG' => h G' (by simp [hG']))

/-- **S2 の核**：ゲートの新しい入力のかたまりが高々 1 個の要素しか持たなければ、
次の列の正直な値 = 次の列のかたまりの大きさ -/
theorem evalNext_nextCh {α : Type} (Ch : List (List α))
    (h : ∀ G ∈ grp Ch, G.flatten.length ≤ 1) :
    evalNext (Ch.map List.length) = (nextCh Ch).map List.length := by
  simp only [evalNext, nextCh, grp_map, List.map_reverse]
  rw [carries_pick _ 0 (by omega) h]

theorem pick_flatten {α : Type} : ∀ (Gs : List (List (List α))) (p : ℕ), p < 2 →
    (pick p Gs).flatten = eo p Gs.flatten.flatten
  | [], _, _ => by simp [pick, eo]
  | G :: Gs, p, hp => by
      simp only [pick, List.flatten_cons, List.flatten_append]
      rw [eo_append p _ _ hp, pick_flatten Gs _ (Nat.mod_lt _ (by omega))]

theorem pick_length_le {α : Type} : ∀ (Gs : List (List (List α))) (p : ℕ), p < 2 →
    (∀ G ∈ Gs, G.flatten.length ≤ 1) → ∀ ch ∈ pick p Gs, ch.length ≤ 1
  | [], _, _, _ => by simp [pick]
  | G :: Gs, p, hp, h => by
      intro ch hch
      simp only [pick, List.mem_cons] at hch
      rcases hch with rfl | hch
      · have := eo_length_le_one p hp _ (h G (by simp)); have := h G (by simp); omega
      · exact pick_length_le Gs _ (Nat.mod_lt _ (by omega)) (fun G' hG' => h G' (by simp [hG'])) ch hch

/-- かたまりが全て高々 1 個なら、つないだものの逆順 = 逆順につないだもの -/
theorem flatten_reverse_of_le_one {α : Type} : ∀ (L : List (List α)), (∀ ch ∈ L, ch.length ≤ 1) →
    L.reverse.flatten = L.flatten.reverse
  | [], _ => by simp
  | ch :: L, h => by
      have h1 := h ch (by simp)
      have ih := flatten_reverse_of_le_one L (fun c hc => h c (by simp [hc]))
      have hch : ch.reverse = ch := by
        match ch, h1 with
        | [], _ => rfl
        | [a], _ => rfl
      simp [List.reverse_cons, List.flatten_append, ih, List.reverse_append, hch]

/-- **S2（世界の不変量、かたまりの形）**：列 0 のかたまり Ch0 が各々高々 1 個で、つなぐと 1..B（ブロックの番号の順）とする。
列 c' < c の全てで「どのゲートの新しい入力のかたまりも高々 1 個」（S3 で示す分離）なら、列 c について
(i) 正直な値 = かたまりの大きさ、(ii) かたまりは各々高々 1 個、(iii) つなぐと 𝔅_c（世界によらない） -/
theorem world_invariant (B : ℕ) (Ch0 : List (List ℕ)) (h1 : ∀ ch ∈ Ch0, ch.length ≤ 1)
    (h2 : Ch0.flatten = List.range' 1 B) :
    ∀ c, (∀ c' < c, ∀ G ∈ grp (chIter Ch0 c'), G.flatten.length ≤ 1) →
      evalCol (Ch0.map List.length) c = (chIter Ch0 c).map List.length ∧
      (∀ ch ∈ chIter Ch0 c, ch.length ≤ 1) ∧ (chIter Ch0 c).flatten = blk B c
  | 0, _ => ⟨rfl, h1, h2⟩
  | c + 1, hs => by
      obtain ⟨ih1, ih2, ih3⟩ := world_invariant B Ch0 h1 h2 c (fun c' hc' => hs c' (by omega))
      have hsc := hs c (by omega)
      have hle : ∀ ch ∈ chIter Ch0 (c + 1), ch.length ≤ 1 := by
        intro ch hch
        simp only [chIter, nextCh, List.mem_reverse] at hch
        exact pick_length_le _ 0 (by omega) hsc ch hch
      refine ⟨?_, hle, ?_⟩
      · simp only [evalCol, chIter, ih1]
        exact evalNext_nextCh _ hsc
      · simp only [chIter, blk, nextCh]
        rw [flatten_reverse_of_le_one _ (pick_length_le _ 0 (by omega) hsc), pick_flatten _ 0 (by omega),
          ← ih3]
        congr 1
        by_cases hl : (chIter Ch0 c).length = 1
        · match hc : chIter Ch0 c, hl with
          | [ch], _ =>
              have := ih2 ch (by rw [hc]; simp)
              match ch, this with
              | [], _ => simp [grp, eo]
              | [a], _ => simp [grp, eo]
        · rw [grp_flatten _ hl]


/-! ## S2b：かたまりは区間の中にある -/

section chunks

variable (o : ℕ → ℕ)

/-- かたまり ch の持ち主の 1 の位置が全て区間 I に入る -/
def InIv (ch : List ℕ) (I : Iv) : Prop := ∀ i ∈ ch, I.1 ≤ o i ∧ o i ≤ I.2

theorem forall₂_pairs {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, List.Forall₂ R A B → List.Forall₂ (List.Forall₂ R) (pairs A) (pairs B)
  | _, _, .cons h1 (.cons h2 h) => by
      simp only [pairs]
      exact .cons (.cons h1 (.cons h2 .nil)) (forall₂_pairs h)
  | _, _, .cons h1 .nil => by simp only [pairs]; exact .cons (.cons h1 .nil) .nil
  | _, _, .nil => by simp only [pairs]; exact .nil

theorem forall₂_grp {α β : Type} {R : α → β → Prop} {A : List α} {B : List β}
    (h : List.Forall₂ R A B) : List.Forall₂ (List.Forall₂ R) (grp A) (grp B) := by
  match A, B, h with
  | _, _, .cons h1 (.cons h2 (.cons h3 h)) =>
      simp only [grp]
      exact .cons (.cons h1 (.cons h2 (.cons h3 .nil))) (forall₂_pairs h)
  | _, _, .cons h1 (.cons h2 .nil) => simp only [grp]; exact .cons (.cons h1 (.cons h2 .nil)) .nil
  | _, _, .cons h1 .nil => simp only [grp]; exact .nil
  | _, _, .nil => simp only [grp]; exact .nil

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {A : List α} {B : List β}, List.Forall₂ R A B → ∀ a ∈ A, ∃ b ∈ B, R a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons (a := x) (b := y) hxy h, a, ha => by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨y, by simp, hxy⟩
      · obtain ⟨b, hb, hab⟩ := forall₂_mem h a ha
        exact ⟨b, by simp [hb], hab⟩

/-- 組の各区間は組の範囲に入る（2 個以下の組は向きによらない） -/
theorem pairs_sub : ∀ (l : List Iv), ∀ g ∈ pairs l, ∀ I ∈ g, (span g).1 ≤ I.1 ∧ I.2 ≤ (span g).2
  | a :: b :: r, g, hg, I, hI => by
      simp only [pairs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
        simp only [span, List.headD_cons, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.getD_some]
        rcases hI with rfl | rfl <;> omega
      · exact pairs_sub r g hg I hI
  | [a], g, hg, I, hI => by
      simp [pairs] at hg; subst hg; simp at hI; subst hI; simp [span]
  | [], g, hg, _, _ => by simp [pairs] at hg

theorem grp_sub (l : List Iv) (s e : ℕ) (hl : Up s e l ∨ Down s e l) :
    ∀ g ∈ grp l, ∀ I ∈ g, (span g).1 ≤ I.1 ∧ I.2 ≤ (span g).2 := by
  intro g hg I hI
  match l, hl, hg with
  | a :: b :: c :: r, hl, hg =>
      simp only [grp, List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp only [span, List.headD_cons, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
          List.getLast?_singleton, Option.getD_some]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
        rcases hl with hl | hl
        · simp only [Up] at hl; rcases hI with rfl | rfl | rfl <;> omega
        · simp only [Down] at hl; rcases hI with rfl | rfl | rfl <;> omega
      · exact pairs_sub r g hg I hI
  | [a, b], _, hg =>
      simp only [grp, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      exact pairs_sub [a, b] [a, b] (by simp [pairs]) I hI
  | [a], _, hg => simp [grp] at hg
  | [], _, hg => simp [grp] at hg

/-- かたまりの関係はゲートを通って次の列へ移る -/
theorem forall₂_pick : ∀ (Gs : List (List (List ℕ))) (gl : List (List Iv)) (p : ℕ),
    List.Forall₂ (List.Forall₂ (InIv o)) Gs gl →
    (∀ g ∈ gl, ∀ I ∈ g, (span g).1 ≤ I.1 ∧ I.2 ≤ (span g).2) →
    List.Forall₂ (InIv o) (pick p Gs) (gl.map span)
  | [], [], _, .nil, _ => by simp [pick]
  | G :: Gs, g :: gl, p, .cons hG h, hsub => by
      simp only [pick, List.map_cons]
      refine .cons ?_ (forall₂_pick Gs gl _ h (fun g' hg' => hsub g' (by simp [hg'])))
      intro i hi
      have hi' := (eo_sublist p _).subset hi
      obtain ⟨ch, hch, hich⟩ := List.mem_flatten.mp hi'
      obtain ⟨I, hI, hchI⟩ := forall₂_mem hG ch hch
      have := hchI i hich
      have := hsub g (by simp) I hI
      omega

theorem chunk_step (Ch : List (List ℕ)) (l : List Iv) (s e : ℕ) (hl : Up s e l ∨ Down s e l)
    (h : List.Forall₂ (InIv o) Ch l) : List.Forall₂ (InIv o) (nextCh Ch) (nextCol l) := by
  simp only [nextCh, nextCol, gates]
  rw [List.forall₂_reverse_iff]
  exact forall₂_pick o _ _ 0 (forall₂_grp h) (grp_sub l s e hl)

/-- 列 0 のかたまり：位置 p に、1 の位置が p であるブロックの番号 -/
def ch0 (m B : ℕ) : List (List ℕ) := (List.range' 1 m).map fun p => (List.range' 1 B).filter fun i => o i = p

theorem chunk0 (m B : ℕ) : List.Forall₂ (InIv o) (ch0 o m B) (col0 m) := by
  rw [ch0, col0_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro p _ i hi
  simp only [List.mem_filter, decide_eq_true_eq] at hi
  omega

/-- **S2b**：列 c のかたまりの持ち主の 1 の位置は、その入力の区間 ρ^c(p) に入る -/
theorem chunk_in_iv (m B : ℕ) (hm : 1 ≤ m) :
    ∀ c, List.Forall₂ (InIv o) (chIter (ch0 o m B) c) (colI m c)
  | 0 => chunk0 o m B
  | c + 1 => by
      have ih := chunk_in_iv m B hm c
      rcases colI_chain m hm c with h | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h] at ih
        have : chIter (ch0 o m B) c = [] := List.forall₂_nil_right_iff.mp ih
        simp only [chIter, colI, this, h, nextCh, nextCol, gates, grp, pick, List.map_nil,
          List.reverse_nil]
        exact .nil
      · exact chunk_step o _ _ 1 m (Or.inl h) ih
      · exact chunk_step o _ _ m 1 (Or.inr h) ih

end chunks


/-! ## S3：分離 -/

/-- ブロック i（1 始まり）の位置：E_1 = [1, h+1]、E_i = [(i−1)h + 2, ih + 1]（Defs.block と同じ） -/
def blo (h i : ℕ) : ℕ := if i = 1 then 1 else (i - 1) * h + 2
def bhi (h i : ℕ) : ℕ := i * h + 1
def InBlock (h i p : ℕ) : Prop := blo h i ≤ p ∧ p ≤ bhi h i

/-- 番号が離れたブロックの位置は (j − 1 − i)h + 1 以上離れる -/
theorem block_gap {h i j p q : ℕ} (hi : 1 ≤ i) (hij : i < j) (hp : InBlock h i p) (hq : InBlock h j q) :
    p + (j - 1 - i) * h + 1 ≤ q := by
  obtain ⟨_, hp2⟩ := hp
  obtain ⟨hq1, _⟩ := hq
  simp only [blo, bhi] at *
  have hj : j ≠ 1 := by omega
  simp only [hj, if_false] at hq1
  have : (j - 1) * h = (j - 1 - i) * h + i * h := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-! ### 𝔅_c は公差 2^c の等差数列 -/

theorem eo0_chain_aux {R : ℕ → ℕ → Prop} : ∀ (b : ℕ) (r : List ℕ), List.IsChain R (b :: r) →
    List.IsChain (fun a c => ∃ x, R a x ∧ R x c) (b :: eo 0 r)
  | b, [], _ => by simp [eo]
  | b, [c], _ => by simp [eo]
  | b, c :: e :: r, h => by
      simp only [List.isChain_cons_cons] at h
      obtain ⟨h1, h2, h3⟩ := h
      have : eo 0 (c :: e :: r) = e :: eo 0 r := by simp [eo]
      rw [this, List.isChain_cons_cons]
      exact ⟨⟨c, h1, h2⟩, eo0_chain_aux e r h3⟩

theorem eo0_chain {R : ℕ → ℕ → Prop} (l : List ℕ) (h : List.IsChain R l) :
    List.IsChain (fun a c => ∃ x, R a x ∧ R x c) (eo 0 l) := by
  match l, h with
  | [], _ => simp [eo]
  | [a], _ => simp [eo]
  | a :: b :: r, h =>
      have : eo 0 (a :: b :: r) = b :: eo 0 r := by simp [eo]
      rw [this]
      exact eo0_chain_aux b r (List.isChain_cons_cons.mp h).2

theorem range'_chain : ∀ (B s : ℕ), List.IsChain (fun a b => b = a + 1) (List.range' s B)
  | 0, _ => by simp
  | 1, _ => by simp
  | B + 2, s => by
      rw [List.range'_succ, List.range'_succ, List.isChain_cons_cons]
      refine ⟨rfl, ?_⟩
      have := range'_chain (B + 1) (s + 1)
      rw [List.range'_succ] at this
      exact this

theorem blk_chain (B : ℕ) : ∀ c,
    (c % 2 = 0 → List.IsChain (fun a b => b = a + 2 ^ c) (blk B c)) ∧
    (c % 2 = 1 → List.IsChain (fun a b => a = b + 2 ^ c) (blk B c))
  | 0 => by
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      simp only [blk, Nat.pow_zero]
      exact range'_chain B 1
  | c + 1 => by
      obtain ⟨ih0, ih1⟩ := blk_chain B c
      have hp : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · have := eo0_chain _ (ih1 (by omega))
        simp only [blk]
        rw [List.isChain_reverse]
        refine this.imp ?_
        rintro a b ⟨x, h1, h2⟩; omega
      · have := eo0_chain _ (ih0 (by omega))
        simp only [blk]
        rw [List.isChain_reverse]
        refine this.imp ?_
        rintro a b ⟨x, h1, h2⟩; omega

theorem pw_or {R : ℕ → ℕ → Prop} : ∀ (l : List ℕ), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: l, h, a, ha, b, hb, hab => by
      rw [List.pairwise_cons] at h
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact Or.inl (h.1 b hb)
      · exact Or.inr (h.1 a ha)
      · exact pw_or l h.2 a ha b hb hab

theorem blk_pairwise (B c : ℕ) : (blk B c).Pairwise (fun a b => a + 2 ^ c ≤ b ∨ b + 2 ^ c ≤ a) := by
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · have h1 := ((blk_chain B c).1 hc).imp (S := fun a b => a + 2 ^ c ≤ b) (fun a b h => by omega)
    have : Trans (fun a b : ℕ => a + 2 ^ c ≤ b) (fun a b : ℕ => a + 2 ^ c ≤ b)
        (fun a b : ℕ => a + 2 ^ c ≤ b) := ⟨fun h1 h2 => by have := Nat.two_pow_pos c; omega⟩
    exact h1.pairwise.imp (fun h => Or.inl h)
  · have h1 := ((blk_chain B c).2 hc).imp (S := fun a b => b + 2 ^ c ≤ a) (fun a b h => by omega)
    have : Trans (fun a b : ℕ => b + 2 ^ c ≤ a) (fun a b : ℕ => b + 2 ^ c ≤ a)
        (fun a b : ℕ => b + 2 ^ c ≤ a) := ⟨fun h1 h2 => by have := Nat.two_pow_pos c; omega⟩
    exact h1.pairwise.imp (fun h => Or.inr h)

/-- 𝔅_c の相異なる 2 個の番号は 2^c 以上離れる -/
theorem blk_sep (B c : ℕ) : ∀ i ∈ blk B c, ∀ j ∈ blk B c, i ≠ j → i + 2 ^ c ≤ j ∨ j + 2 ^ c ≤ i := by
  intro i hi j hj hij
  rcases pw_or _ (blk_pairwise B c) i hi j hj hij with h | h
  · exact h
  · omega

theorem blk_nodup (B c : ℕ) : (blk B c).Nodup :=
  (blk_pairwise B c).imp (fun h => by have := Nat.two_pow_pos c; omega)

theorem blk_mem (B : ℕ) : ∀ c, ∀ i ∈ blk B c, 1 ≤ i ∧ i ≤ B
  | 0, i, hi => by simp [blk, List.mem_range'] at hi; omega
  | c + 1, i, hi => by
      simp only [blk, List.mem_reverse] at hi
      exact blk_mem B c i ((eo_sublist 0 _).subset hi)

/-! ### 列 0 のかたまりの性質 -/

theorem flatten_filter_pos (o : ℕ → ℕ) : ∀ (k a : ℕ) (I : List ℕ), I.Pairwise (fun x y => o x < o y) →
    (∀ x ∈ I, a ≤ o x ∧ o x < a + k) →
    ((List.range' a k).map fun p => I.filter fun i => o i = p).flatten = I
  | 0, a, I, _, hI => by
      cases I with
      | nil => simp
      | cons x I => have := hI x (by simp); omega
  | k + 1, a, I, hpw, hI => by
      rw [List.range'_succ, List.map_cons, List.flatten_cons]
      match I, hpw, hI with
      | [], _, _ =>
          simp only [List.filter_nil, List.nil_append]
          exact flatten_filter_pos o k (a + 1) [] List.Pairwise.nil (by simp)
      | x :: I', hpw, hI =>
          rw [List.pairwise_cons] at hpw
          by_cases hx : o x = a
          · have h1 : (x :: I').filter (fun i => o i = a) = [x] := by
              rw [List.filter_cons_of_pos (by simpa using hx), List.filter_eq_nil_iff.mpr]
              intro y hy; have := hpw.1 y hy; simp; omega
            have h2 : ((List.range' (a + 1) k).map fun p => (x :: I').filter fun i => o i = p) =
                ((List.range' (a + 1) k).map fun p => I'.filter fun i => o i = p) := by
              apply List.map_congr_left
              intro p hp
              rw [List.mem_range'] at hp
              rw [List.filter_cons_of_neg (by simp; omega)]
            rw [h1, h2, flatten_filter_pos o k (a + 1) I' hpw.2 ?_]
            · rfl
            · intro y hy; have := hpw.1 y hy; have := hI y (by simp [hy]); omega
          · have hx' := hI x (by simp)
            have h1 : (x :: I').filter (fun i => o i = a) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · simpa using hx
              · have := hpw.1 y hy; simp; omega
            rw [h1, List.nil_append, flatten_filter_pos o k (a + 1) (x :: I') ?_ ?_]
            · exact List.pairwise_cons.mpr hpw
            · intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hy
              · omega
              · have := hpw.1 y hy; have := hI y (by simp [hy]); omega

theorem filter_len_le_one (o : ℕ → ℕ) (p : ℕ) : ∀ (I : List ℕ), I.Pairwise (fun x y => o x < o y) →
    (I.filter fun i => o i = p).length ≤ 1 := by
  intro I hI
  have h2 := hI.sublist (List.filter_sublist (p := fun i => decide (o i = p)))
  have hall : ∀ y ∈ I.filter (fun i => o i = p), o y = p := by
    intro y hy; simpa using (List.mem_filter.mp hy).2
  match hF : I.filter (fun i => o i = p), h2, hall with
  | [], _, _ => simp
  | [x], _, _ => simp
  | x :: y :: _, h2, hall =>
      rw [List.pairwise_cons] at h2
      have := h2.1 y (by simp); have := hall x (by simp); have := hall y (by simp); omega

/-- 世界：ブロック i（1 ≤ i ≤ B）の 1 の位置 o i はブロック i に入る -/
def World (h B : ℕ) (o : ℕ → ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ B → InBlock h i (o i)

theorem world_pairwise {h B : ℕ} {o : ℕ → ℕ} (hw : World h B o) :
    (List.range' 1 B).Pairwise (fun x y => o x < o y) := by
  apply (List.pairwise_lt_range' (s := 1) (n := B)).imp_of_mem
  intro a b ha hb hab
  rw [List.mem_range'] at ha hb
  have := block_gap (by omega) hab (hw a (by omega) (by omega)) (hw b (by omega) (by omega))
  omega

theorem ch0_le_one {h B m : ℕ} {o : ℕ → ℕ} (hw : World h B o) : ∀ ch ∈ ch0 o m B, ch.length ≤ 1 := by
  intro ch hch
  simp only [ch0, List.mem_map] at hch
  obtain ⟨p, _, rfl⟩ := hch
  exact filter_len_le_one o p _ (world_pairwise hw)

theorem ch0_flatten {h B m : ℕ} {o : ℕ → ℕ} (hw : World h B o) (_hh : 1 ≤ h) (hB : 1 + h * B ≤ m) :
    (ch0 o m B).flatten = List.range' 1 B := by
  rw [ch0]
  apply flatten_filter_pos o m 1 _ (world_pairwise hw)
  intro x hx
  rw [List.mem_range'] at hx
  obtain ⟨h1, h2⟩ := hw x (by omega) (by omega)
  have : x * h ≤ B * h := Nat.mul_le_mul_right h (by omega)
  simp only [blo, bhi] at h1 h2
  rw [Nat.mul_comm h B] at hB
  constructor
  · split at h1 <;> omega
  · omega

/-! ### 列 0 のゲートの範囲の形 -/

theorem pairs_range'_span : ∀ (n s : ℕ), ∀ g ∈ (pairs ((List.range' s n).map fun p => (p, p))).map span,
    ∃ q, g.1 = s + 2 * q ∧ g.2 ≤ g.1 + 1
  | 0, s, g, hg => by simp [pairs] at hg
  | 1, s, g, hg => by
      simp [pairs, span] at hg; subst hg; exact ⟨0, by simp⟩
  | n + 2, s, g, hg => by
      rw [List.range'_succ, List.range'_succ] at hg
      simp only [List.map_cons, pairs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · refine ⟨0, ?_, ?_⟩ <;> simp [span]
      · obtain ⟨q, hq1, hq2⟩ := pairs_range'_span n (s + 1 + 1) g hg
        exact ⟨q + 1, by omega, hq2⟩

theorem col0_gates (m : ℕ) : ∀ g ∈ gates (col0 m),
    g = (1, 3) ∨ g = (1, 2) ∨ (g.1 % 2 = 0 ∧ g.2 ≤ g.1 + 1) := by
  intro g hg
  rw [col0_eq] at hg
  match m, hg with
  | 0, hg => simp [gates, grp] at hg
  | 1, hg => simp [gates, grp] at hg
  | 2, hg => simp [gates, grp, span, List.range'_succ] at hg; right; left; rw [hg]
  | m + 3, hg =>
      rw [List.range'_succ, List.range'_succ, List.range'_succ] at hg
      simp only [List.map_cons, gates, grp, List.mem_cons] at hg
      rcases hg with rfl | hg
      · left; simp [span]
      · obtain ⟨q, hq1, hq2⟩ := pairs_range'_span m _ g hg
        right; right; omega

/-! ### 分離 -/

/-- 幾何の核：𝔅_c の番号が 2^c 以上離れた 2 個のブロックの位置 p, q が、同じゲートの範囲 [lo, hi] に入ることはない。
c = 0 はゲートの範囲の形（ブロックの境目 ih + 1 は奇数、h が偶数なので）、c ≥ 1 は長さ < 2^{c+2} と h ≥ 6 から -/
theorem geom {h i j c p q lo hi : ℕ} (hh : 6 ≤ h) (he : h % 2 = 0) (hi1 : 1 ≤ i) (hij : i + 2 ^ c ≤ j)
    (hp : InBlock h i p) (hq : InBlock h j q) (hpI : lo ≤ p ∧ p ≤ hi) (hqI : lo ≤ q ∧ q ≤ hi)
    (hform : (c = 0 ∧ ((lo = 1 ∧ hi ≤ 3) ∨ (lo % 2 = 0 ∧ hi ≤ lo + 1))) ∨
      (1 ≤ c ∧ hi + 1 - lo < 2 ^ (c + 2))) : False := by
  have hpos := Nat.two_pow_pos c
  have hgap := block_gap hi1 (by omega) hp hq
  rcases hform with ⟨rfl, hf⟩ | ⟨hc, hlen⟩
  · simp only [Nat.pow_zero] at hij
    obtain ⟨_, hp2⟩ := hp
    obtain ⟨hq1, _⟩ := hq
    simp only [blo, bhi] at hp2 hq1
    have hj : j ≠ 1 := by omega
    simp only [hj, if_false] at hq1
    have h1 : i * h ≤ (j - 1) * h := Nat.mul_le_mul_right h (by omega)
    have h2 : (i * h) % 2 = 0 := by rw [Nat.mul_mod, he]; simp
    have h3 : 1 * h ≤ i * h := Nat.mul_le_mul_right h hi1
    rcases hf with ⟨hl, hh3⟩ | ⟨hl, hh1⟩ <;> omega
  · have h1 : (2 ^ c - 1) * 6 ≤ (j - 1 - i) * h := Nat.mul_le_mul (by omega) hh
    have h4 : 2 ^ (c + 2) = 4 * 2 ^ c := by rw [Nat.pow_add]; omega
    have h5 : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc
    rw [Nat.pow_one] at h5
    omega

/-- **S3（分離）**：h ≥ 6 が偶数、1 + hB ≤ m′、世界 o のもとで、どの列のどのゲートの新しい入力のかたまりも高々 1 個 -/
theorem separation (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (hB : 1 + h * B ≤ m)
    (o : ℕ → ℕ) (hw : World h B o) :
    ∀ c, ∀ G ∈ grp (chIter (ch0 o m B) c), G.flatten.length ≤ 1 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro G hG
  obtain ⟨_, _, hflat⟩ := world_invariant B (ch0 o m B) (ch0_le_one hw) (ch0_flatten hw (by omega) hB) c ih
  have hf := chunk_in_iv o m B hm c
  set Ch := chIter (ch0 o m B) c with hCh
  by_cases hl1 : Ch.length = 1
  · match hc : Ch, hl1 with
    | [x], _ => simp [grp] at hG
  have hsub : G.flatten.Sublist (blk B c) := by
    rw [← hflat, ← grp_flatten Ch hl1]
    exact (List.sublist_flatten_of_mem hG).flatten
  have hnd : G.flatten.Nodup := (blk_nodup B c).sublist hsub
  obtain ⟨g, hg, hGg⟩ := forall₂_mem (forall₂_grp hf) G hG
  have hchain : Up 1 m (colI m c) ∨ Down 1 m (colI m c) ∨ Down m 1 (colI m c) := by
    rcases colI_chain m hm c with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h] at hg; simp [grp] at hg
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hgs : ∀ I ∈ g, (span g).1 ≤ I.1 ∧ I.2 ≤ (span g).2 := by
    rcases hchain with h | h | h
    · exact grp_sub _ 1 m (Or.inl h) g hg
    · exact grp_sub _ 1 m (Or.inr h) g hg
    · exact grp_sub _ m 1 (Or.inr h) g hg
  have hin : ∀ i ∈ G.flatten, (span g).1 ≤ o i ∧ o i ≤ (span g).2 := by
    intro i hi
    obtain ⟨ch, hch, hich⟩ := List.mem_flatten.mp hi
    obtain ⟨I, hI, hchI⟩ := forall₂_mem hGg ch hch
    have := hchI i hich; have := hgs I hI; omega
  have hspan : span g ∈ colI m (c + 1) := by
    simp only [colI, nextCol, gates, List.mem_reverse]
    exact List.mem_map_of_mem hg
  match hF : G.flatten, hnd, hsub, hin with
  | [], _, _, _ => simp
  | [x], _, _, _ => simp
  | i :: j :: rest, hnd, hsub, hin =>
      exfalso
      have hij : i ≠ j := by
        intro e; subst e; simp at hnd
      have hi := hsub.subset (by simp : i ∈ i :: j :: rest)
      have hj := hsub.subset (by simp : j ∈ i :: j :: rest)
      have hpi := hin i (by simp)
      have hpj := hin j (by simp)
      obtain ⟨hi1, hi2⟩ := blk_mem B c i hi
      obtain ⟨hj1, hj2⟩ := blk_mem B c j hj
      have hform : (c = 0 ∧ (((span g).1 = 1 ∧ (span g).2 ≤ 3) ∨
          ((span g).1 % 2 = 0 ∧ (span g).2 ≤ (span g).1 + 1))) ∨
          (1 ≤ c ∧ (span g).2 + 1 - (span g).1 < 2 ^ (c + 2)) := by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc
          left; refine ⟨rfl, ?_⟩
          have : span g ∈ gates (col0 m) := List.mem_map_of_mem hg
          rcases col0_gates m _ this with e | e | e
          · left; rw [e]; simp
          · left; rw [e]; simp
          · right; exact e
        · right; exact ⟨hc, colI_len_le m hm (c + 1) _ hspan⟩
      rcases blk_sep B c i hi j hj hij with hd | hd
      · exact geom hh he hi1 hd (hw i hi1 hi2) (hw j hj1 hj2) hpi hpj hform
      · exact geom hh he hj1 hd (hw j hj1 hj2) (hw i hi1 hi2) hpj hpi hform

/-! ## S4：補題S (a) -/

instance (h i p : ℕ) : Decidable (InBlock h i p) := inferInstanceAs (Decidable (_ ∧ _))

/-- 世界 o の列 0 の値：位置 e に 1 があれば 1（w_e） -/
def wv (B : ℕ) (o : ℕ → ℕ) (e : ℕ) : ℕ := if ∃ i ∈ List.range' 1 B, o i = e then 1 else 0

/-- S_I：区間 I の位置のうち 𝔅_c のブロックに入るもの（世界によらない） -/
def Sset (h B c : ℕ) (I : Iv) : Finset ℕ :=
  (Finset.Icc I.1 I.2).filter (fun e => ∃ i ∈ blk B c, InBlock h i e)

theorem inBlock_unique {h i j p : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h1 : InBlock h i p) (h2 : InBlock h j p) :
    i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := block_gap hi hlt h1 h2; omega
  · have := block_gap hj hlt h2 h1; omega

theorem x0_eq {h B m : ℕ} {o : ℕ → ℕ} (hw : World h B o) :
    (ch0 o m B).map List.length = (List.range' 1 m).map (wv B o) := by
  simp only [ch0, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, wv]
  have hle := filter_len_le_one o p _ (world_pairwise hw)
  split
  · rename_i hex
    obtain ⟨i, hi, hoi⟩ := hex
    have : (List.filter (fun i => decide (o i = p)) (List.range' 1 B)) ≠ [] := by
      intro e; rw [List.filter_eq_nil_iff] at e; exact e i hi (by simpa using hoi)
    have := List.length_pos_iff.mpr this
    omega
  · rename_i hex
    have : (List.filter (fun i => decide (o i = p)) (List.range' 1 B)) = [] := by
      rw [List.filter_eq_nil_iff]; intro i hi hoi; exact hex ⟨i, hi, by simpa using hoi⟩
    rw [this]; rfl

theorem up_ge : ∀ (l : List Iv) (s e : ℕ), Up s e l → ∀ J ∈ l, s ≤ J.1 ∧ J.1 ≤ J.2
  | [], _, _, _, J, hJ => by simp at hJ
  | I :: r, s, e, h, J, hJ => by
      simp only [Up] at h
      simp only [List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · omega
      · have := up_ge r _ e h.2.2 J hJ; omega

theorem down_le : ∀ (l : List Iv) (s e : ℕ), Down s e l → ∀ J ∈ l, J.2 ≤ s ∧ J.1 ≤ J.2
  | [], _, _, _, J, hJ => by simp at hJ
  | I :: r, s, e, h, J, hJ => by
      simp only [Down] at h
      simp only [List.mem_cons] at hJ
      rcases hJ with rfl | hJ
      · omega
      · have := down_le r _ e h.2.2.2 J hJ; omega

/-- 鎖の区間は互いに交わらない -/
theorem up_disjoint : ∀ (l : List Iv) (s e : ℕ), Up s e l → l.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1)
  | [], _, _, _ => List.Pairwise.nil
  | I :: r, s, e, h => by
      simp only [Up] at h
      refine List.pairwise_cons.mpr ⟨fun J hJ => ?_, up_disjoint r _ e h.2.2⟩
      have := up_ge r _ e h.2.2 J hJ; omega

theorem down_disjoint : ∀ (l : List Iv) (s e : ℕ), Down s e l →
    l.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1)
  | [], _, _, _ => List.Pairwise.nil
  | I :: r, s, e, h => by
      simp only [Down] at h
      refine List.pairwise_cons.mpr ⟨fun J hJ => ?_, down_disjoint r _ e h.2.2.2⟩
      have := down_le r _ e h.2.2.2 J hJ; omega

/-- かたまりが区間に入り、区間が互いに交わらなければ、かたまりの大きさ = つないだ列のうち区間に入る個数 -/
theorem chunks_count (o : ℕ → ℕ) : ∀ (Ch : List (List ℕ)) (l : List Iv), List.Forall₂ (InIv o) Ch l →
    l.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) →
    Ch.map List.length = l.map (fun I => Ch.flatten.countP (fun i => decide (I.1 ≤ o i ∧ o i ≤ I.2)))
  | [], [], .nil, _ => rfl
  | ch :: Ch, I :: l, .cons hI h, hpw => by
      rw [List.pairwise_cons] at hpw
      have hrest : ∀ J ∈ l, ∀ i ∈ ch, ¬(J.1 ≤ o i ∧ o i ≤ J.2) := by
        intro J hJ i hi hJi; have := hI i hi; have := hpw.1 J hJ; omega
      have hrest2 : ∀ i ∈ Ch.flatten, ¬(I.1 ≤ o i ∧ o i ≤ I.2) := by
        intro i hi hIi
        obtain ⟨ch', hch', hich'⟩ := List.mem_flatten.mp hi
        obtain ⟨J, hJ, hJch'⟩ := forall₂_mem h ch' hch'
        have := hJch' i hich'; have := hpw.1 J hJ; omega
      simp only [List.map_cons, List.flatten_cons, List.countP_append, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [List.countP_eq_length.mpr (fun i hi => by simpa using hI i hi),
          List.countP_eq_zero.mpr (fun i hi => by simpa using hrest2 i hi), Nat.add_zero]
      · rw [chunks_count o Ch l h hpw.2]
        apply List.map_congr_left
        intro J hJ
        have h0 : List.countP (fun i => decide (J.1 ≤ o i ∧ o i ≤ J.2)) ch = 0 :=
          List.countP_eq_zero.mpr (fun i hi => by simpa using hrest J hJ i hi)
        rw [h0, Nat.zero_add]

/-- 数え上げ：𝔅_c のブロックで 1 の位置が I に入るものの個数 = Σ_{e ∈ S_I} w_e -/
theorem count_eq_sum {h B : ℕ} {o : ℕ → ℕ} (hw : World h B o) (c : ℕ) (I : Iv) :
    (blk B c).countP (fun i => decide (I.1 ≤ o i ∧ o i ≤ I.2)) = ∑ e ∈ Sset h B c I, wv B o e := by
  have hsum : ∑ e ∈ Sset h B c I, wv B o e =
      ((Sset h B c I).filter (fun e => ∃ i ∈ List.range' 1 B, o i = e)).card := by
    rw [Finset.card_filter]; rfl
  rw [hsum]
  have hset : (Sset h B c I).filter (fun e => ∃ i ∈ List.range' 1 B, o i = e) =
      ((blk B c).filter (fun i => decide (I.1 ≤ o i ∧ o i ≤ I.2))).toFinset.image o := by
    ext e
    simp only [Sset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, List.mem_toFinset,
      List.mem_filter, decide_eq_true_eq, List.mem_range'_1]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, j, hj, hje⟩, i, hi, rfl⟩
      have hj1 := blk_mem B c j hj
      have := inBlock_unique (by omega) hj1.1 (hw i (by omega) (by omega)) hje
      subst this
      exact ⟨i, ⟨hj, h1, h2⟩, rfl⟩
    · rintro ⟨i, ⟨hi, h1, h2⟩, rfl⟩
      have hi1 := blk_mem B c i hi
      exact ⟨⟨⟨h1, h2⟩, i, hi, hw i hi1.1 hi1.2⟩, i, ⟨by omega, by omega⟩, rfl⟩
  rw [hset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup ((blk_nodup B c).filter _),
    List.countP_eq_length_filter]
  intro a ha b hb hab
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
  have ha1 := blk_mem B c a ha.1
  have hb1 := blk_mem B c b hb.1
  have h1 := hw a ha1.1 ha1.2
  have h2 := hw b hb1.1 hb1.2
  rw [hab] at h1
  exact inBlock_unique ha1.1 hb1.1 h1 h2

/-- **S4 = 補題S (a)（値の形）**：h ≥ 6 偶数、1 + hB ≤ m′ のとき、どの世界 o でも、列 c の各入力（c ≥ 1 なら桁上げの変数）の
正直な値は Σ_{e ∈ S_I} w_e（S_I は世界によらない、I = ρ^c(p)）。整数の和（one-hot なので 0 か 1） -/
theorem lemmaS_a (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (hB : 1 + h * B ≤ m)
    (o : ℕ → ℕ) (hw : World h B o) (c : ℕ) :
    evalCol ((List.range' 1 m).map (wv B o)) c = (colI m c).map (fun I => ∑ e ∈ Sset h B c I, wv B o e) := by
  have hsep := separation m B h hm hh he hB o hw
  obtain ⟨h1, _, h3⟩ := world_invariant B (ch0 o m B) (ch0_le_one hw) (ch0_flatten hw (by omega) hB) c
    (fun c' _ => hsep c')
  rw [← x0_eq hw, h1]
  have hf := chunk_in_iv o m B hm c
  have hpw : (colI m c).Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) := by
    rcases colI_chain m hm c with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact List.Pairwise.nil
    · exact up_disjoint _ 1 m h
    · exact down_disjoint _ m 1 h
  rw [chunks_count o _ _ hf hpw, h3]
  apply List.map_congr_left
  intro I _
  exact count_eq_sum hw c I

/-- 補題S (a) の F_2 の形 -/
theorem lemmaS_a_F2 (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (hB : 1 + h * B ≤ m)
    (o : ℕ → ℕ) (hw : World h B o) (c : ℕ) :
    (evalCol ((List.range' 1 m).map (wv B o)) c).map (Nat.cast : ℕ → ZMod 2) =
      (colI m c).map (fun I => ∑ e ∈ Sset h B c I, (wv B o e : ZMod 2)) := by
  rw [lemmaS_a m B h hm hh he hB o hw c, List.map_map]
  apply List.map_congr_left
  intro I _
  simp [Nat.cast_sum]

/-- **S4（S_I は 1 個のブロックの部分集合）**：c ≥ 1 の列の各区間 I について、S_I は 1 個のブロックに含まれる（空でもよい） -/
theorem Sset_one_block (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (c : ℕ) :
    ∀ I ∈ colI m (c + 1), ∃ i, ∀ p ∈ Sset h B (c + 1) I, InBlock h i p := by
  intro I hI
  by_cases hne : (Sset h B (c + 1) I).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hp0' := hp0
    simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hp0'
    obtain ⟨hp0I, i0, hi0, hi0p⟩ := hp0'
    refine ⟨i0, fun p hp => ?_⟩
    simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨hpI, j, hj, hjp⟩ := hp
    by_cases hij : i0 = j
    · subst hij; exact hjp
    exfalso
    obtain ⟨hi1, _⟩ := blk_mem B (c + 1) i0 hi0
    obtain ⟨hj1, _⟩ := blk_mem B (c + 1) j hj
    have hIg : I ∈ gates (colI m c) := by simpa [colI, nextCol] using hI
    have hform : (c = 0 ∧ ((I.1 = 1 ∧ I.2 ≤ 3) ∨ (I.1 % 2 = 0 ∧ I.2 ≤ I.1 + 1))) ∨
        (1 ≤ c ∧ I.2 + 1 - I.1 < 2 ^ (c + 2)) := by
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc
        left; refine ⟨rfl, ?_⟩
        rcases col0_gates m I hIg with e | e | e
        · left; rw [e]; simp
        · left; rw [e]; simp
        · right; exact e
      · right; exact ⟨hc, colI_len_le m hm (c + 1) I hI⟩
    have hd : 2 ^ c ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rcases blk_sep B (c + 1) i0 hi0 j hj hij with hd' | hd'
    · exact geom hh he hi1 (by omega) hi0p hjp hp0I hpI hform
    · exact geom hh he hj1 (by omega) hjp hi0p hpI hp0I hform
  · refine ⟨0, fun p hp => absurd ⟨p, hp⟩ hne⟩

/-! ## S5：補題S (b)（仕様の上で）
ゲート g（列 c）の節のリテラルは、世界の上で (1) 新しい入力、(2) 桁上げ、(3) 走っている和・途中の和（列 c の接頭和の偶奇。
接頭の切れ目 β はゲートの範囲の中か左隣）。(1)(2) は S4 で Σ_{e∈S} w_e、S は 𝔅_c の 1 個のブロック E_{i₀} の中。
(3) は「世界によらない数 + [o i₀ が切れ目の内側]」（[o i₀ ≤ β] = Σ_{e ∈ E_{i₀}, e ≤ β} w_e）。i₀ はゲートの範囲に
かかる唯一の 𝔅_c のブロック。リテラルと Gen.lean の節の対応は S6（このリポジトリでは扱わない）。 -/

/-- ゲートの範囲にかかる 𝔅_c のブロックは高々 1 個 -/
theorem gate_one_block (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (c : ℕ)
    (G : Iv) (hG : G ∈ gates (colI m c)) (i j p q : ℕ) (hi : i ∈ blk B c) (hj : j ∈ blk B c)
    (hip : InBlock h i p) (hjq : InBlock h j q) (hp : G.1 ≤ p ∧ p ≤ G.2) (hq : G.1 ≤ q ∧ q ≤ G.2) :
    i = j := by
  by_contra hij
  obtain ⟨hi1, _⟩ := blk_mem B c i hi
  obtain ⟨hj1, _⟩ := blk_mem B c j hj
  have hGc : G ∈ colI m (c + 1) := by simpa [colI, nextCol] using hG
  have hform : (c = 0 ∧ ((G.1 = 1 ∧ G.2 ≤ 3) ∨ (G.1 % 2 = 0 ∧ G.2 ≤ G.1 + 1))) ∨
      (1 ≤ c ∧ G.2 + 1 - G.1 < 2 ^ (c + 2)) := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      left; refine ⟨rfl, ?_⟩
      rcases col0_gates m G hG with e | e | e
      · left; rw [e]; simp
      · left; rw [e]; simp
      · right; exact e
    · right; exact ⟨hc, colI_len_le m hm (c + 1) G hGc⟩
  rcases blk_sep B c i hi j hj hij with hd | hd
  · exact geom hh he hi1 hd hip hjq hp hq hform
  · exact geom hh he hj1 hd hjq hip hq hp hform

theorem countP_split_cut {h : ℕ} {o : ℕ → ℕ} (β : ℕ) : ∀ (L : List ℕ), (∀ i ∈ L, InBlock h i (o i)) →
    L.countP (fun i => decide (o i ≤ β)) = L.countP (fun i => decide (bhi h i ≤ β)) +
      L.countP (fun i => decide (blo h i ≤ β ∧ β < bhi h i ∧ o i ≤ β))
  | [], _ => by simp
  | i :: L, hL => by
      have := hL i (by simp)
      have ih := countP_split_cut β L (fun j hj => hL j (by simp [hj]))
      obtain ⟨h1, h2⟩ := this
      simp only [List.countP_cons, ih, decide_eq_true_eq]
      split_ifs <;> omega

theorem countP_split_cut' {h : ℕ} {o : ℕ → ℕ} (β : ℕ) : ∀ (L : List ℕ), (∀ i ∈ L, InBlock h i (o i)) →
    L.countP (fun i => decide (β ≤ o i)) = L.countP (fun i => decide (β ≤ blo h i)) +
      L.countP (fun i => decide (blo h i < β ∧ β ≤ bhi h i ∧ β ≤ o i))
  | [], _ => by simp
  | i :: L, hL => by
      have := hL i (by simp)
      have ih := countP_split_cut' β L (fun j hj => hL j (by simp [hj]))
      obtain ⟨h1, h2⟩ := this
      simp only [List.countP_cons, ih, decide_eq_true_eq]
      split_ifs <;> omega

theorem countP_single {P : ℕ → Prop} [DecidablePred P] (i₀ : ℕ) : ∀ (L : List ℕ), L.Nodup →
    (∀ i ∈ L, P i → i = i₀) → L.countP (fun i => decide (P i)) = if i₀ ∈ L ∧ P i₀ then 1 else 0
  | [], _, _ => by simp
  | i :: L, hnd, hP => by
      rw [List.nodup_cons] at hnd
      have ih := countP_single i₀ L hnd.2 (fun j hj => hP j (by simp [hj]))
      rw [List.countP_cons, ih]
      by_cases hPi : P i
      · have := hP i (by simp) hPi
        subst this
        simp [hPi, hnd.1]
      · simp only [hPi, decide_false, Bool.false_eq_true, if_false, Nat.add_zero, List.mem_cons]
        by_cases hi : i = i₀
        · subst hi; simp [hPi, hnd.1]
        · simp [Ne.symm hi]

theorem straddle_meets {h i β G1 G2 : ℕ} (hb1 : blo h i ≤ β) (hb2 : β < bhi h i) (h1 : G1 ≤ β + 1)
    (h2 : β ≤ G2) (hG : G1 ≤ G2) : ∃ p, InBlock h i p ∧ G1 ≤ p ∧ p ≤ G2 := by
  by_cases hc : G1 ≤ β
  · refine ⟨β, ?_, hc, h2⟩; show blo h i ≤ β ∧ β ≤ bhi h i; omega
  · refine ⟨β + 1, ?_, by omega, by omega⟩; show blo h i ≤ β + 1 ∧ β + 1 ≤ bhi h i; omega

theorem straddle_meets' {h i β G1 G2 : ℕ} (hb1 : blo h i < β) (hb2 : β ≤ bhi h i) (h1 : G1 ≤ β)
    (h2 : β ≤ G2 + 1) (hG : G1 ≤ G2) : ∃ p, InBlock h i p ∧ G1 ≤ p ∧ p ≤ G2 := by
  by_cases hc : β ≤ G2
  · refine ⟨β, ?_, h1, hc⟩; show blo h i ≤ β ∧ β ≤ bhi h i; omega
  · refine ⟨β - 1, ?_, by omega, by omega⟩; show blo h i ≤ β - 1 ∧ β - 1 ≤ bhi h i; omega

theorem blk_succ_sub (B c : ℕ) : ∀ i ∈ blk B (c + 1), i ∈ blk B c := by
  intro i hi
  simp only [blk, List.mem_reverse] at hi
  exact (eo_sublist 0 _).subset hi

/-- **S5 = 補題S (b)（仕様の上で）**：列 c のゲート g（新しい入力の区間の組、範囲 G = span g）ごとに、ブロック i₀ があって
(1) 各入力の S_I ⊆ E_{i₀}、(2) 桁上げの S_G ⊆ E_{i₀}、(3) 切れ目 β が G の中か隣（偶数の列は [G.1 − 1, G.2] で接頭 = [1, β]、
奇数の列は [G.1, G.2 + 1] で接頭 = [β, m′]）なら、世界 o の 𝔅_c の 1 の接頭の個数 = 世界によらない数 + [i₀ が β をまたぎ o i₀ が接頭の側] -/
theorem lemmaS_b (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (c : ℕ)
    (g : List Iv) (hg : g ∈ grp (colI m c)) : ∃ i₀,
    (∀ I ∈ g, ∀ p ∈ Sset h B c I, InBlock h i₀ p) ∧
    (∀ p ∈ Sset h B (c + 1) (span g), InBlock h i₀ p) ∧
    (∀ o, World h B o → ∀ β, (span g).1 ≤ β + 1 → β ≤ (span g).2 →
      (blk B c).countP (fun i => decide (o i ≤ β)) = (blk B c).countP (fun i => decide (bhi h i ≤ β)) +
        (if i₀ ∈ blk B c ∧ (blo h i₀ ≤ β ∧ β < bhi h i₀ ∧ o i₀ ≤ β) then 1 else 0)) ∧
    (∀ o, World h B o → ∀ β, (span g).1 ≤ β → β ≤ (span g).2 + 1 →
      (blk B c).countP (fun i => decide (β ≤ o i)) = (blk B c).countP (fun i => decide (β ≤ blo h i)) +
        (if i₀ ∈ blk B c ∧ (blo h i₀ < β ∧ β ≤ bhi h i₀ ∧ β ≤ o i₀) then 1 else 0)) := by
  set G := span g with hGdef
  have hG : G ∈ gates (colI m c) := List.mem_map_of_mem hg
  have hgs : ∀ I ∈ g, G.1 ≤ I.1 ∧ I.2 ≤ G.2 := by
    rcases colI_chain m hm c with h0 | ⟨_, h0⟩ | ⟨_, h0⟩
    · rw [h0] at hg; simp [grp] at hg
    · exact grp_sub _ 1 m (Or.inl h0) g hg
    · exact grp_sub _ m 1 (Or.inr h0) g hg
  have hGne : G.1 ≤ G.2 := by
    have hl1 : (colI m c).length ≠ 1 := by
      intro hl; match hc : colI m c, hl with
      | [x], _ => rw [hc] at hg; simp [grp] at hg
    have hne : g ≠ [] := by
      intro e; subst e
      have := grp_flatten _ hl1
      match hc : colI m c, hl1 with
      | a :: b :: c' :: r, _ =>
          rw [hc] at hg; simp only [grp, List.mem_cons] at hg
          rcases hg with hg | hg
          · simp at hg
          · have := (mem_pairs_length r [] hg).1; simp at this
      | [a, b], _ => rw [hc] at hg; simp [grp] at hg
      | [], _ => rw [hc] at hg; simp [grp] at hg
    obtain ⟨I, hI⟩ := List.exists_mem_of_ne_nil g hne
    have hIl : I ∈ colI m c := by
      rw [← grp_flatten _ hl1]; exact List.mem_flatten.mpr ⟨g, hg, hI⟩
    have hII : I.1 ≤ I.2 := by
      rcases colI_chain m hm c with h0 | ⟨_, h0⟩ | ⟨_, h0⟩
      · rw [h0] at hIl; simp at hIl
      · exact (up_ge _ 1 m h0 I hIl).2
      · exact (down_le _ m 1 h0 I hIl).2
    have := hgs I hI; omega
  -- i₀：G にかかる 𝔅_c のブロック（無ければ 0）
  by_cases hex : ∃ i ∈ blk B c, ∃ p, InBlock h i p ∧ G.1 ≤ p ∧ p ≤ G.2
  swap
  · refine ⟨0, ?_, ?_, ?_, ?_⟩
    · intro I hI p hp
      simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨h1, h2⟩, j, hj, hjp⟩ := hp
      have := hgs I hI
      exact absurd ⟨j, hj, p, hjp, by omega, by omega⟩ hex
    · intro p hp
      simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨h1, h2⟩, j, hj, hjp⟩ := hp
      exact absurd ⟨j, blk_succ_sub B c j hj, p, hjp, h1, h2⟩ hex
    · intro o hw β h1 h2
      have hin : ∀ i ∈ blk B c, InBlock h i (o i) := fun i hi =>
        hw i (blk_mem B c i hi).1 (blk_mem B c i hi).2
      have hz : List.countP (fun i => decide (blo h i ≤ β ∧ β < bhi h i ∧ o i ≤ β)) (blk B c) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i hi hP
        simp only [decide_eq_true_eq] at hP
        obtain ⟨p, hp⟩ := straddle_meets hP.1 hP.2.1 h1 h2 hGne
        exact hex ⟨i, hi, p, hp⟩
      rw [countP_split_cut β _ hin, hz, if_neg (fun hc => by have := (blk_mem B c 0 hc.1).1; omega)]
    · intro o hw β h1 h2
      have hin : ∀ i ∈ blk B c, InBlock h i (o i) := fun i hi =>
        hw i (blk_mem B c i hi).1 (blk_mem B c i hi).2
      have hz : List.countP (fun i => decide (blo h i < β ∧ β ≤ bhi h i ∧ β ≤ o i)) (blk B c) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i hi hP
        simp only [decide_eq_true_eq] at hP
        obtain ⟨p, hp⟩ := straddle_meets' hP.1 hP.2.1 h1 h2 hGne
        exact hex ⟨i, hi, p, hp⟩
      rw [countP_split_cut' β _ hin, hz, if_neg (fun hc => by have := (blk_mem B c 0 hc.1).1; omega)]
  obtain ⟨i₀, hi₀, p₀, hi₀p, hp₀⟩ := hex
  have huniq : ∀ j ∈ blk B c, ∀ p, InBlock h j p → G.1 ≤ p → p ≤ G.2 → j = i₀ := fun j hj p hjp h1 h2 =>
    gate_one_block m B h hm hh he c G hG j i₀ p p₀ hj hi₀ hjp hi₀p ⟨h1, h2⟩ hp₀
  refine ⟨i₀, ?_, ?_, ?_, ?_⟩
  · intro I hI p hp
    simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, j, hj, hjp⟩ := hp
    have := hgs I hI
    rw [← huniq j hj p hjp (by omega) (by omega)]; exact hjp
  · intro p hp
    simp only [Sset, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, j, hj, hjp⟩ := hp
    rw [← huniq j (blk_succ_sub B c j hj) p hjp h1 h2]; exact hjp
  · intro o hw β h1 h2
    have hin : ∀ i ∈ blk B c, InBlock h i (o i) := fun i hi =>
      hw i (blk_mem B c i hi).1 (blk_mem B c i hi).2
    rw [countP_split_cut β _ hin, countP_single (P := fun i => blo h i ≤ β ∧ β < bhi h i ∧ o i ≤ β) i₀ _
      (blk_nodup B c)]
    intro i hi hP
    obtain ⟨p, hp, hp1, hp2⟩ := straddle_meets hP.1 hP.2.1 h1 h2 hGne
    exact huniq i hi p hp hp1 hp2
  · intro o hw β h1 h2
    have hin : ∀ i ∈ blk B c, InBlock h i (o i) := fun i hi =>
      hw i (blk_mem B c i hi).1 (blk_mem B c i hi).2
    rw [countP_split_cut' β _ hin, countP_single (P := fun i => blo h i < β ∧ β ≤ bhi h i ∧ β ≤ o i) i₀ _
      (blk_nodup B c)]
    intro i hi hP
    obtain ⟨p, hp, hp1, hp2⟩ := straddle_meets' hP.1 hP.2.1 h1 h2 hGne
    exact huniq i hi p hp hp1 hp2

theorem countP_or (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] : ∀ (L : List ℕ),
    (∀ x ∈ L, ¬(P x ∧ Q x)) →
    L.countP (fun x => decide (P x ∨ Q x)) = L.countP (fun x => decide (P x)) + L.countP (fun x => decide (Q x))
  | [], _ => by simp
  | x :: L, h => by
      have ih := countP_or P Q L (fun y hy => h y (by simp [hy]))
      have hx := h x (by simp)
      simp only [List.countP_cons, ih]
      by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq] at hx ⊢ <;> omega

/-- 接頭の個数：列 c の値の先頭 t 個の和 = 𝔅_c のうち 1 の位置が先頭 t 個の区間のどれかに入るものの個数 -/
theorem countP_or_disjoint (o : ℕ → ℕ) (L : List ℕ) : ∀ (l : List Iv),
    l.Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) →
    (l.map (fun I => L.countP (fun i => decide (I.1 ≤ o i ∧ o i ≤ I.2)))).sum =
      L.countP (fun i => decide (∃ I ∈ l, I.1 ≤ o i ∧ o i ≤ I.2))
  | [], _ => by simp
  | I :: l, hpw => by
      rw [List.pairwise_cons] at hpw
      rw [List.map_cons, List.sum_cons, countP_or_disjoint o L l hpw.2]
      have hfun : (fun i => decide (∃ J ∈ I :: l, J.1 ≤ o i ∧ o i ≤ J.2)) =
          (fun i => decide ((I.1 ≤ o i ∧ o i ≤ I.2) ∨ ∃ J ∈ l, J.1 ≤ o i ∧ o i ≤ J.2)) := by
        funext i
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨J, hJ, hJi⟩
          rcases List.mem_cons.mp hJ with rfl | hJ
          · exact Or.inl hJi
          · exact Or.inr ⟨J, hJ, hJi⟩
        · rintro (hJi | ⟨J, hJ, hJi⟩)
          · exact ⟨I, List.mem_cons_self, hJi⟩
          · exact ⟨J, List.mem_cons_of_mem _ hJ, hJi⟩
      rw [hfun, countP_or _ _ L]
      rintro i _ ⟨⟨a, b⟩, J, hJ, c, d⟩
      have := hpw.1 J hJ; omega

theorem prefix_count (m B h : ℕ) (hm : 1 ≤ m) (hh : 6 ≤ h) (he : h % 2 = 0) (hB : 1 + h * B ≤ m)
    (o : ℕ → ℕ) (hw : World h B o) (c t : ℕ) :
    ((evalCol ((List.range' 1 m).map (wv B o)) c).take t).sum =
      (blk B c).countP (fun i => decide (∃ I ∈ (colI m c).take t, I.1 ≤ o i ∧ o i ≤ I.2)) := by
  have hsep := separation m B h hm hh he hB o hw
  obtain ⟨h1, _, h3⟩ := world_invariant B (ch0 o m B) (ch0_le_one hw) (ch0_flatten hw (by omega) hB) c
    (fun c' _ => hsep c')
  rw [← x0_eq hw, h1]
  have hf := chunk_in_iv o m B hm c
  have hpw : (colI m c).Pairwise (fun I J => I.2 < J.1 ∨ J.2 < I.1) := by
    rcases colI_chain m hm c with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]; exact List.Pairwise.nil
    · exact up_disjoint _ 1 m h
    · exact down_disjoint _ m 1 h
  rw [chunks_count o _ _ hf hpw, h3, ← List.map_take]
  exact countP_or_disjoint o _ _ (hpw.sublist (List.take_sublist _ _))

end TL.ColSpec

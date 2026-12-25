/-
著者：avaava791
補題S（S0〜）のための、加算器の木の列の仕様（証明しやすい形）。manuscript.md の付録A の A.3.4・A.5。
列 c の入力の列を、処理順（Gen.foldCol が末尾から取る順）に並べた区間 ρ^c(p) ⊆ [1, m′]（列 0 の位置）の列として定める。
* 列の処理順の並び l から、ゲートの新しい入力の組は `grp l`：先頭 3 個（全加算器）、以後 2 個ずつ、
  最後に 1 個残れば半加算器（走っている和 + 1 個）。l の長さが 2 なら 2 個の組 1 つ（半加算器）、1 以下ならゲートなし。
* ゲート g の範囲 = 新しい入力の区間の和（`span`）。次の列（作った順）= ゲートの順の桁上げ、
  その処理順は逆順（`nextCol`）。列 0 の処理順の位置 p の式の添字は m′ − p。
-/
import Mathlib.Data.List.Basic

namespace TL.ColSpec

/-- 2 個ずつの組（最後に 1 個残れば 1 個の組） -/
def pairs {α : Type} : List α → List (List α)
  | a :: b :: r => [a, b] :: pairs r
  | [a] => [[a]]
  | [] => []

/-- 1 つの列のゲートの新しい入力の組（処理順） -/
def grp {α : Type} : List α → List (List α)
  | a :: b :: c :: r => [a, b, c] :: pairs r
  | [a, b] => [[a, b]]
  | _ => []

/-- 区間 [lo, hi]（列 0 の位置、1 始まり） -/
abbrev Iv := ℕ × ℕ

/-- 並んだ区間の組の和（向きによらない形：先頭と末尾の端の min・max） -/
def span (g : List Iv) : Iv :=
  (min (g.headD (0, 0)).1 (g.getLastD (0, 0)).1, max (g.headD (0, 0)).2 (g.getLastD (0, 0)).2)

/-- 列 c のゲートの範囲（ゲートの順）= 列 c + 1 の入力の区間（作った順） -/
def gates (l : List Iv) : List Iv := (grp l).map span

/-- 次の列の入力の区間（処理順 = 作った順の逆） -/
def nextCol (l : List Iv) : List Iv := (gates l).reverse

/-- 列 0：処理順の位置 1..m′ -/
def col0 (m : ℕ) : List Iv := (List.range m).map (fun i => (i + 1, i + 1))

/-- ρ^c：列 c の入力の区間（処理順） -/
def colI (m : ℕ) : ℕ → List Iv
  | 0 => col0 m
  | c + 1 => nextCol (colI m c)

/-- 長さだけの版：列の区間の長さ（処理順） -/
def lenStep (L : List ℕ) : List ℕ := ((grp L).map List.sum).reverse

def lens (m : ℕ) : ℕ → List ℕ
  | 0 => List.replicate m 1
  | c + 1 => lenStep (lens m c)

/-- 区間の長さ -/
def ivLen (I : Iv) : ℕ := I.2 + 1 - I.1

end TL.ColSpec

/-! ## S1：区間の補題 -/

namespace TL.ColSpec

/-! ### 組の基本 -/

theorem pairs_flatten {α : Type} : ∀ l : List α, (pairs l).flatten = l
  | a :: b :: r => by simp [pairs, pairs_flatten r]
  | [a] => by simp [pairs]
  | [] => by simp [pairs]

theorem grp_flatten {α : Type} : ∀ l : List α, l.length ≠ 1 → (grp l).flatten = l
  | a :: b :: c :: r, _ => by simp [grp, pairs_flatten r]
  | [a, b], _ => by simp [grp]
  | [a], h => absurd rfl h
  | [], _ => by simp [grp]

theorem pairs_map {α β : Type} (f : α → β) : ∀ l : List α, pairs (l.map f) = (pairs l).map (List.map f)
  | a :: b :: r => by simp [pairs, pairs_map f r]
  | [a] => by simp [pairs]
  | [] => by simp [pairs]

theorem grp_map {α β : Type} (f : α → β) : ∀ l : List α, grp (l.map f) = (grp l).map (List.map f)
  | a :: b :: c :: r => by simp [grp, pairs_map f r]
  | [a, b] => by simp [grp]
  | [a] => by simp [grp]
  | [] => by simp [grp]

theorem pairs_append_even {α : Type} : ∀ (l r : List α), l.length % 2 = 0 →
    pairs (l ++ r) = pairs l ++ pairs r
  | a :: b :: l, r, h => by
      simp only [List.cons_append, pairs, List.cons_append]
      rw [pairs_append_even l r (by simp at h; omega)]
  | [a], r, h => by simp at h
  | [], r, _ => by simp [pairs]

theorem mem_pairs_length {α : Type} : ∀ (l : List α), ∀ g ∈ pairs l, 1 ≤ g.length ∧ g.length ≤ 2
  | a :: b :: r, g, hg => by
      simp only [pairs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp
      · exact mem_pairs_length r g hg
  | [a], g, hg => by simp [pairs] at hg; subst hg; simp
  | [], g, hg => by simp [pairs] at hg

theorem mem_of_mem_pairs {α : Type} : ∀ (l : List α), ∀ g ∈ pairs l, ∀ x ∈ g, x ∈ l
  | a :: b :: r, g, hg, x, hx => by
      simp only [pairs, List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp at hx; rcases hx with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_of_mem_pairs r g hg x hx))
  | [a], g, hg, x, hx => by simp [pairs] at hg; subst hg; simpa using hx
  | [], g, hg, _, _ => by simp [pairs] at hg

/-! ### 鎖：区間の列が [s, e] を順に分割する -/

/-- 上向きの鎖：区間の列が [s, e] を左から順に分割する（各区間は空でない） -/
def Up : ℕ → ℕ → List Iv → Prop
  | s, e, [] => s = e + 1
  | s, e, I :: r => I.1 = s ∧ I.1 ≤ I.2 ∧ Up (I.2 + 1) e r

/-- 下向きの鎖：区間の列が [e, s] を右から順に分割する -/
def Down : ℕ → ℕ → List Iv → Prop
  | s, e, [] => s + 1 = e
  | s, e, I :: r => I.2 = s ∧ I.1 ≤ I.2 ∧ 1 ≤ I.1 ∧ Down (I.1 - 1) e r

theorem down_append : ∀ (l r : List Iv) (s t e : ℕ), Down s t l → 1 ≤ t → Down (t - 1) e r →
    Down s e (l ++ r)
  | [], r, s, t, e, h1, ht, h2 => by
      simp only [Down] at h1
      have : t - 1 = s := by omega
      simpa [this] using h2
  | I :: l, r, s, t, e, h1, ht, h2 => by
      simp only [Down] at h1
      obtain ⟨h1, h2', h3, h4⟩ := h1
      exact ⟨h1, h2', h3, down_append l r _ t e h4 ht h2⟩

theorem up_append : ∀ (l r : List Iv) (s t e : ℕ), Up s t l → Up (t + 1) e r → Up s e (l ++ r)
  | [], r, s, t, e, h1, h2 => by
      simp only [Up] at h1
      subst h1; simpa using h2
  | I :: l, r, s, t, e, h1, h2 => by
      simp only [Up] at h1
      obtain ⟨h1, h2', h4⟩ := h1
      exact ⟨h1, h2', up_append l r _ t e h4 h2⟩

theorem up_reverse : ∀ (l : List Iv) (s e : ℕ), 1 ≤ s → Up s e l → Down e s l.reverse
  | [], s, e, _, h => by simp only [Up] at h; simp only [List.reverse_nil, Down]; omega
  | I :: l, s, e, hs, h => by
      simp only [Up] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [List.reverse_cons]
      refine down_append _ _ e (I.2 + 1) s (up_reverse l _ e (by omega) h3) (by omega) ?_
      simp only [Down]
      refine ⟨by omega, h2, by omega, by omega⟩

theorem down_reverse : ∀ (l : List Iv) (s e : ℕ), Down s e l → Up e s l.reverse
  | [], s, e, h => by simp only [Down] at h; simp only [List.reverse_nil, Up]; omega
  | I :: l, s, e, h => by
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3⟩ := h
      rw [List.reverse_cons]
      refine up_append _ _ e (I.1 - 1) s (down_reverse l _ e h3) ?_
      simp only [Up]
      refine ⟨by omega, h2, by omega⟩

/-! ### ゲートの範囲も鎖になる -/

theorem up_pairs : ∀ (l : List Iv) (s e : ℕ), Up s e l → Up s e ((pairs l).map span)
  | a :: b :: r, s, e, h => by
      simp only [Up] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only [pairs, List.map_cons, Up, span, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      refine ⟨by omega, by omega, ?_⟩
      have := up_pairs r _ e h5
      have hmax : max a.2 b.2 = b.2 := by omega
      rw [hmax]; exact this
  | [a], s, e, h => by
      simp only [Up] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [pairs, List.map_cons, List.map_nil, Up, span, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_singleton, Option.getD_some, Nat.min_self, Nat.max_self]
      exact ⟨h1, h2, h3⟩
  | [], s, e, h => by simpa [pairs] using h

theorem down_pairs : ∀ (l : List Iv) (s e : ℕ), Down s e l → Down s e ((pairs l).map span)
  | a :: b :: r, s, e, h => by
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3, h4, h0', h5⟩ := h
      simp only [pairs, List.map_cons, Down, span, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have := down_pairs r _ e h5
      have hmin : min a.1 b.1 = b.1 := by omega
      rw [hmin]; exact this
  | [a], s, e, h => by
      simp only [Down] at h
      simp only [pairs, List.map_cons, List.map_nil, Down, span, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_singleton, Option.getD_some, Nat.min_self, Nat.max_self]
      exact h
  | [], s, e, h => by simpa [pairs] using h

theorem up_gates (l : List Iv) (s e : ℕ) (hl : l.length ≠ 1) (h : Up s e l) : Up s e (gates l) := by
  match l, hl, h with
  | a :: b :: c :: r, _, h =>
      simp only [Up] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp only [gates, grp, List.map_cons, Up, span, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      refine ⟨by omega, by omega, ?_⟩
      have hmax : max a.2 c.2 = c.2 := by omega
      rw [hmax]; exact up_pairs r _ e h7
  | [a, b], _, h =>
      simp only [Up] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only [gates, grp, List.map_cons, List.map_nil, Up, span, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      refine ⟨by omega, by omega, ?_⟩
      have hmax : max a.2 b.2 = b.2 := by omega
      rw [hmax]; exact h5
  | [], _, h => simpa [gates, grp] using h

theorem down_gates (l : List Iv) (s e : ℕ) (hl : l.length ≠ 1) (h : Down s e l) :
    Down s e (gates l) := by
  match l, hl, h with
  | a :: b :: c :: r, _, h =>
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3, h4, h0', h5, h6, h0'', h7⟩ := h
      simp only [gates, grp, List.map_cons, Down, span, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hmin : min a.1 c.1 = c.1 := by omega
      rw [hmin]; exact down_pairs r _ e h7
  | [a, b], _, h =>
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3, h4, h0', h5⟩ := h
      simp only [gates, grp, List.map_cons, List.map_nil, Down, span, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some]
      refine ⟨by omega, by omega, by omega, ?_⟩
      have hmin : min a.1 b.1 = b.1 := by omega
      rw [hmin]; exact h5
  | [], _, h => simpa [gates, grp] using h

theorem up_col0_aux : ∀ (k s : ℕ), Up (s + 1) (s + k) ((List.range' (s + 1) k).map fun p => (p, p))
  | 0, s => by simp [Up]
  | k + 1, s => by
      simp only [List.range'_succ, List.map_cons, Up]
      refine ⟨by simp, by simp, ?_⟩
      have := up_col0_aux k (s + 1)
      rwa [show s + 1 + k = s + (k + 1) by omega] at this

theorem col0_eq (m : ℕ) : col0 m = (List.range' 1 m).map fun p => (p, p) := by
  simp only [col0, List.range'_eq_map_range, List.map_map]
  congr 1; funext i; simp [Nat.add_comm]

theorem up_col0 (m : ℕ) : Up 1 m (col0 m) := by
  rw [col0_eq]; simpa using up_col0_aux m 0

/-- **S1 (a)**：各列の区間は [1, m′] を順に分割する。偶数の列は左から（上向き）、奇数の列は右から（下向き）。
ゲートの無くなった後の列は空 -/
theorem colI_chain (m : ℕ) (hm : 1 ≤ m) : ∀ c, colI m c = [] ∨
    (c % 2 = 0 ∧ Up 1 m (colI m c)) ∨ (c % 2 = 1 ∧ Down m 1 (colI m c))
  | 0 => Or.inr (Or.inl ⟨rfl, up_col0 m⟩)
  | c + 1 => by
      rcases colI_chain m hm c with h | ⟨hc, h⟩ | ⟨hc, h⟩
      · left; simp [colI, h, nextCol, gates, grp]
      · by_cases h1 : (colI m c).length = 1
        · left; simp only [colI, nextCol, gates]
          match hl : colI m c, h1 with
          | [a], _ => simp [grp]
        · right; right; refine ⟨by omega, ?_⟩
          exact up_reverse _ 1 m (Nat.le_refl 1) (up_gates _ 1 m h1 h)
      · by_cases h1 : (colI m c).length = 1
        · left; simp only [colI, nextCol, gates]
          match hl : colI m c, h1 with
          | [a], _ => simp [grp]
        · right; left; refine ⟨by omega, ?_⟩
          exact down_reverse _ m 1 (down_gates _ m 1 h1 h)


/-! ### 長さ：ゲートの範囲の長さは新しい入力の長さの和 -/

theorem up_pairs_len : ∀ (l : List Iv) (s e : ℕ), Up s e l →
    (pairs l).map (fun g => ivLen (span g)) = (pairs (l.map ivLen)).map List.sum
  | a :: b :: r, s, e, h => by
      simp only [Up] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only [List.map_cons, pairs, List.cons.injEq]
      refine ⟨?_, up_pairs_len r _ e h5⟩
      simp only [span, ivLen, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.sum_cons,
        List.sum_nil]
      omega
  | [a], s, e, h => by
      simp [pairs, span, ivLen]
  | [], s, e, h => by simp [pairs]

theorem down_pairs_len : ∀ (l : List Iv) (s e : ℕ), Down s e l →
    (pairs l).map (fun g => ivLen (span g)) = (pairs (l.map ivLen)).map List.sum
  | a :: b :: r, s, e, h => by
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3, h4, h0', h5⟩ := h
      simp only [List.map_cons, pairs, List.cons.injEq]
      refine ⟨?_, down_pairs_len r _ e h5⟩
      simp only [span, ivLen, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some, List.sum_cons,
        List.sum_nil]
      omega
  | [a], s, e, h => by
      simp [pairs, span, ivLen]
  | [], s, e, h => by simp [pairs]

theorem up_gates_len (l : List Iv) (s e : ℕ) (h : Up s e l) :
    (gates l).map ivLen = (grp (l.map ivLen)).map List.sum := by
  match l, h with
  | a :: b :: c :: r, h =>
      simp only [Up] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      simp only [gates, List.map_cons, grp, List.cons.injEq]
      refine ⟨?_, by simpa [List.map_map, Function.comp_def] using up_pairs_len r _ e h7⟩
      simp only [span, ivLen, List.headD_cons, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.getD_some, List.sum_cons, List.sum_nil]
      omega
  | [a, b], h =>
      simp only [Up] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only [gates, grp, List.map_cons, List.map_nil, span, ivLen, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.getD_some, List.sum_cons, List.sum_nil, List.cons.injEq, and_true]
      omega
  | [a], _ => simp [gates, grp]
  | [], _ => simp [gates, grp]

theorem down_gates_len (l : List Iv) (s e : ℕ) (h : Down s e l) :
    (gates l).map ivLen = (grp (l.map ivLen)).map List.sum := by
  match l, h with
  | a :: b :: c :: r, h =>
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3, h4, h0', h5, h6, h0'', h7⟩ := h
      simp only [gates, List.map_cons, grp, List.cons.injEq]
      refine ⟨?_, by simpa [List.map_map, Function.comp_def] using down_pairs_len r _ e h7⟩
      simp only [span, ivLen, List.headD_cons, List.getLastD_eq_getLast?, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.getD_some, List.sum_cons, List.sum_nil]
      omega
  | [a, b], h =>
      simp only [Down] at h
      obtain ⟨h1, h2, h0, h3, h4, h0', h5⟩ := h
      simp only [gates, grp, List.map_cons, List.map_nil, span, ivLen, List.headD_cons,
        List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.getD_some, List.sum_cons, List.sum_nil, List.cons.injEq, and_true]
      omega
  | [a], _ => simp [gates, grp]
  | [], _ => simp [gates, grp]

/-- 区間の長さの列は長さの版 `lens` と一致する -/
theorem colI_len (m : ℕ) (hm : 1 ≤ m) : ∀ c, (colI m c).map ivLen = lens m c
  | 0 => by
      simp only [colI, lens, col0, List.map_map, Function.comp_def, ivLen]
      simp
  | c + 1 => by
      simp only [colI, lens, nextCol, lenStep, List.map_reverse, ← colI_len m hm c]
      congr 1
      rcases colI_chain m hm c with h | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]; simp [gates, grp]
      · exact up_gates_len _ 1 m h
      · exact down_gates_len _ m 1 h

/-! ### 長さの上界 2^{c+1} − 1（検証役 C の形）
不変量：処理順の長さの列 a :: M ++ [z] について、端 a, z < 2^{c+1}、a + z < 3·2^c、内側 ≤ 2^c。
1 個だけの列は < 2^{c+1}。 -/

def LInv (c : ℕ) (L : List ℕ) : Prop :=
  (∀ a, L = [a] → a < 2 ^ (c + 1)) ∧
  (∀ a M z, L = (a :: M) ++ [z] → a < 2 ^ (c + 1) ∧ z < 2 ^ (c + 1) ∧ a + z < 3 * 2 ^ c ∧
    ∀ x ∈ M, x ≤ 2 ^ c)

theorem cons_concat_inj {a a' z z' : ℕ} {M M' : List ℕ} (h : (a :: M) ++ [z] = (a' :: M') ++ [z']) :
    a = a' ∧ M = M' ∧ z = z' := by
  have h1 := congrArg List.dropLast h
  have h2 := congrArg List.getLast? h
  simp only [List.dropLast_concat, List.cons.injEq] at h1
  simp only [List.getLast?_concat, Option.some.injEq] at h2
  exact ⟨h1.1, h1.2, h2⟩

theorem LInv.bound {c : ℕ} {L : List ℕ} (h : LInv c L) : ∀ x ∈ L, x < 2 ^ (c + 1) := by
  intro x hx
  have hp : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  match L, h, hx with
  | [a], h, hx => simp at hx; subst hx; exact h.1 _ rfl
  | a :: b :: r, h, hx =>
      obtain ⟨M, z, hMz⟩ : ∃ M z, b :: r = M ++ [z] := by
        rcases List.eq_nil_or_concat (b :: r) with h' | ⟨M, z, h'⟩
        · simp at h'
        · exact ⟨M, z, by simpa using h'⟩
      have hL : a :: b :: r = (a :: M) ++ [z] := by rw [hMz]; rfl
      obtain ⟨ha, hz, _, hM⟩ := h.2 a M z hL
      rw [hL] at hx
      simp at hx
      rcases hx with rfl | hx | rfl
      · exact ha
      · have := hM x hx; omega
      · exact hz

theorem sum_le_two {k : ℕ} : ∀ g : List ℕ, g.length ≤ 2 → (∀ x ∈ g, x ≤ k) → g.sum ≤ 2 * k
  | [], _, _ => by simp
  | [x], _, h => by simp at h ⊢; omega
  | [x, y], _, h => by simp at h ⊢; omega
  | _ :: _ :: _ :: _, hl, _ => by simp at hl

/-- 末尾の組の形：pairs (R ++ [z]) = pairs R′ ++ [g]、g = [z] か [y, z]（y ∈ R） -/
theorem pairs_concat (R : List ℕ) (z : ℕ) : ∃ R' g, pairs (R ++ [z]) = pairs R' ++ [g] ∧
    (∀ x ∈ R', x ∈ R) ∧ (g = [z] ∨ ∃ y ∈ R, g = [y, z]) := by
  rcases Nat.mod_two_eq_zero_or_one R.length with he | ho
  · refine ⟨R, [z], ?_, fun x hx => hx, Or.inl rfl⟩
    rw [pairs_append_even R [z] he]; simp [pairs]
  · rcases List.eq_nil_or_concat R with h' | ⟨R1, y, h'⟩
    · subst h'; simp at ho
    · rw [List.concat_eq_append] at h'; subst h'
      have he : R1.length % 2 = 0 := by simp at ho; omega
      refine ⟨R1, [y, z], ?_, fun x hx => by simp [hx], Or.inr ⟨y, by simp, rfl⟩⟩
      rw [List.append_assoc, pairs_append_even R1 _ he]; simp [pairs]

theorem LInv.step {c : ℕ} {L : List ℕ} (h : LInv c L) : LInv (c + 1) (lenStep L) := by
  have hp : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
  have hp2 : 2 ^ (c + 1 + 1) = 4 * 2 ^ c := by rw [Nat.pow_succ, hp]; omega
  match L, h with
  | [], _ => refine ⟨fun a ha => ?_, fun a M z ha => ?_⟩ <;> simp [lenStep, grp] at ha
  | [a], _ => refine ⟨fun a ha => ?_, fun a M z ha => ?_⟩ <;> simp [lenStep, grp] at ha
  | [a, z], h =>
      obtain ⟨_, _, haz, _⟩ := h.2 a [] z rfl
      refine ⟨fun x hx => ?_, fun a' M z' hx => ?_⟩
      · simp [lenStep, grp] at hx; omega
      · simp [lenStep, grp] at hx
  | [a, b, z], h =>
      obtain ⟨_, _, haz, hM⟩ := h.2 a [b] z rfl
      have hb := hM b (by simp)
      refine ⟨fun x hx => ?_, fun a' M z' hx => ?_⟩
      · simp [lenStep, grp, pairs] at hx; omega
      · simp [lenStep, grp, pairs] at hx
  | a :: b :: b' :: d :: r, h =>
      obtain ⟨R0, z, hR⟩ : ∃ R0 z, d :: r = R0 ++ [z] := by
        rcases List.eq_nil_or_concat (d :: r) with h' | ⟨M, z, h'⟩
        · simp at h'
        · exact ⟨M, z, by simpa using h'⟩
      have hL : a :: b :: b' :: d :: r = (a :: (b :: b' :: R0)) ++ [z] := by rw [hR]; rfl
      obtain ⟨ha, hz, haz, hM⟩ := h.2 a _ z hL
      have hb := hM b (by simp)
      have hb' := hM b' (by simp)
      obtain ⟨R', g, hpg, hR', hg⟩ := pairs_concat R0 z
      have hstep : lenStep (a :: b :: b' :: d :: r) =
          (g.sum :: ((pairs R').map List.sum).reverse) ++ [a + b + b'] := by
        simp only [lenStep, grp, hR, hpg, List.map_cons, List.map_append, List.map_nil,
          List.reverse_cons, List.reverse_append, List.sum_cons, List.sum_nil]
        simp [Nat.add_assoc]
      have hgs : g.sum < 2 ^ (c + 1) + 2 ^ c ∧ g.sum + a + b + b' < 6 * 2 ^ c := by
        rcases hg with rfl | ⟨y, hy, rfl⟩
        · simp; omega
        · have := hM y (by simp [hy]); simp; omega
      refine ⟨fun x hx => ?_, fun a' M z' hx => ?_⟩
      · rw [hstep] at hx; have := congrArg List.length hx; simp at this
      · rw [hstep] at hx
        obtain ⟨rfl, rfl, rfl⟩ := cons_concat_inj hx.symm
        refine ⟨by omega, by omega, by omega, fun x hx => ?_⟩
        simp only [List.mem_reverse, List.mem_map] at hx
        obtain ⟨g', hg', rfl⟩ := hx
        have h1 := (mem_pairs_length R' g' hg').2
        have h2 : ∀ x ∈ g', x ≤ 2 ^ c := fun x hx =>
          hM x (by simp [hR' x (mem_of_mem_pairs R' g' hg' x hx)])
        have := sum_le_two g' h1 h2
        omega

theorem LInv.zero (m : ℕ) : LInv 0 (List.replicate m 1) := by
  refine ⟨fun a ha => ?_, fun a M z ha => ?_⟩
  · have : a ∈ List.replicate m 1 := by rw [ha]; simp
    simp [List.mem_replicate] at this; omega
  · have h1 : a ∈ List.replicate m 1 := by rw [ha]; simp
    have h2 : z ∈ List.replicate m 1 := by rw [ha]; simp
    simp [List.mem_replicate] at h1 h2
    refine ⟨by omega, by omega, by omega, fun x hx => ?_⟩
    have : x ∈ List.replicate m 1 := by rw [ha]; simp [hx]
    simp [List.mem_replicate] at this; omega

theorem lens_inv (m : ℕ) : ∀ c, LInv c (lens m c)
  | 0 => LInv.zero m
  | c + 1 => (lens_inv m c).step

/-- **S1 (b)**：列 c の各区間の長さは 2^{c+1} − 1 以下。ゲートの範囲（= 列 c + 1 の区間）は 2^{c+2} − 1 以下 -/
theorem colI_len_le (m : ℕ) (hm : 1 ≤ m) (c : ℕ) : ∀ I ∈ colI m c, ivLen I < 2 ^ (c + 1) := by
  intro I hI
  have := (lens_inv m c).bound (ivLen I) (by rw [← colI_len m hm c]; exact List.mem_map_of_mem hI)
  exact this

end TL.ColSpec

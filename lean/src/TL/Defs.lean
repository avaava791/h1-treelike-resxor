/-
著者：avaava791
定理TL（manuscript.md の付録A の A.3.1・A.3.2）の文に要る定義（自前の定義、Mathlib の型だけ）。対応表は READABLE.md
-/
import TL.Gen
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace TL

/-- リテラル・節の値（割り当ては変数 ↦ Bool、変数は 1 始まり） -/
def litVal (σ : ℕ → Bool) (l : Int) : Bool := if 0 < l then σ l.toNat else !σ l.natAbs
def clauseVal (σ : ℕ → Bool) (c : Clause) : Bool := c.any (litVal σ)

/-- パリティ決定木：内部節点は変数の集合 S の和 ⊕_{i∈S} x_i を問う（0 なら左、1 なら右）。葉は節 -/
inductive PDT
  | leaf (c : Clause)
  | node (S : Finset ℕ) (t0 t1 : PDT)

def PDT.leaves : PDT → ℕ
  | .leaf _ => 1
  | .node _ t0 t1 => t0.leaves + t1.leaves

def PDT.reach (σ : ℕ → Bool) : PDT → Clause
  | .leaf c => c
  | .node S t0 t1 => if (S.sum fun i => if σ i then (1 : ZMod 2) else 0) = 0 then t0.reach σ else t1.reach σ

/-- Search_F を解く：どの割り当ても、F の節で、その割り当てで偽になるものの葉に着く -/
def PDT.SolvesSearch (T : PDT) (F : CNF) : Prop :=
  ∀ σ : ℕ → Bool, T.reach σ ∈ F ∧ clauseVal σ (T.reach σ) = false

variable (rows : List (ℕ × ℕ × ℕ)) (n : ℕ)

/-- 行 e が変数 j を含むか（rows の e 番目の 3 つ組） -/
def rowHas (e j : ℕ) : Bool :=
  match rows[e]? with
  | some (a, b, c) => a == j || b == j || c == j
  | none => false

/-- C^⊥ = ker A^T：u（式の添字 → F_2）で、各変数 j を含む式の u の和が 0 -/
def InDual (u : ℕ → ZMod 2) : Prop :=
  ∀ j < n, ((Finset.range rows.length).filter (fun e => rowHas rows e j)).sum u = 0

/-- B′：「1 + h·B ≤ m′、B ≤ t、B ≡ wt(b) (mod 2)」を満たす最大の B（make_blocks と同じ） -/
def Bprime (m h t wtb : ℕ) : ℕ :=
  let B := min t ((m - 1) / h)
  if (B + wtb) % 2 = 0 then B else B - 1

/-- 位置 p（1 始まり、列 0 の処理順）の式の添字は m′ − p。ブロック i（1 始まり）の位置の集合：
E_1 = {1..h+1}、E_i = {2+(i−1)h .. 1+ih}。ブロック i に入る式の添字の集合 -/
def block (m h i : ℕ) : Finset ℕ :=
  ((if i = 1 then Finset.Icc 1 (h + 1) else Finset.Icc (2 + (i - 1) * h) (1 + i * h))).image (fun p => m - p)

/-- nc(u)：u がブロックの上で全 0 でも全 1 でもないブロックの数（ブロック 1..B′） -/
def nc (m h B : ℕ) (u : ℕ → ZMod 2) : ℕ :=
  ((Finset.Icc 1 B).filter (fun i => ∃ e ∈ block m h i, ∃ e' ∈ block m h i, u e ≠ u e')).card

/-- D ≤ D_*：nc(u) ≥ 1 の双対語は全て nc(u) ≥ D + 1（D_* = min{nc(u) : u ∈ C^⊥, nc(u) ≥ 1} − 1） -/
def DstarAtLeast (h B D : ℕ) : Prop :=
  ∀ u, InDual rows n u → 1 ≤ nc rows.length h B u → D + 1 ≤ nc rows.length h B u

/-- v(x)_e = a_e·x + b_e（x は 0 始まりの変数 0..n−1 の上の割り当て） -/
def vval (b : List Bool) (x : ℕ → ZMod 2) (e : ℕ) : ZMod 2 :=
  match rows[e]? with
  | some (i, j, k) => x i + x j + x k + (if b.getD e false then 1 else 0)
  | none => 0

/-- V″ ≠ ∅：ある x について v(x) の全てのブロックが奇パリティで、R_0（どのブロックにも入らない式）は全部 0 -/
def VppNonempty (b : List Bool) (h B : ℕ) : Prop :=
  ∃ x : ℕ → ZMod 2,
    (∀ i ∈ Finset.Icc 1 B, (block rows.length h i).sum (vval rows b x) = 1) ∧
    (∀ e < rows.length, (∀ i ∈ Finset.Icc 1 B, e ∉ block rows.length h i) → vval rows b x e = 0)

end TL

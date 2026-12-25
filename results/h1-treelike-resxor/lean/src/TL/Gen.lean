/-
著者：avaava791
式 F = `gap_xor_cnf(rows, b, n, t)`（satlab/t1lib.py）を、節の列が同じになるように Lean に写したもの。
リテラルは DIMACS と同じ整数（正 = 変数、負 = 否定、変数は 1 始まり）。
-/
import Mathlib.Data.Nat.Notation

namespace TL

abbrev Clause := List Int
abbrev CNF := List Clause

/-- 生成の状態：使った変数の数と、作った節（作った順） -/
structure GenState where
  nv : ℕ
  cls : Array Clause

def GenState.new (s : GenState) : GenState × Int := ({ s with nv := s.nv + 1 }, (s.nv + 1 : ℕ))
def GenState.add (s : GenState) (c : Clause) : GenState := { s with cls := s.cls.push c }

/-- y = a xor b（t1lib の xor2） -/
def xor2 (s : GenState) (a b : Int) : GenState × Int :=
  let (s, y) := s.new
  let s := s.add [-a, -b, -y] |>.add [a, b, -y] |>.add [a, -b, y] |>.add [-a, b, y]
  (s, y)

def fullAdder (s : GenState) (a b c : Int) : GenState × Int × Int :=
  let (s, p) := xor2 s a b
  let (s, sm) := xor2 s p c
  let (s, k) := s.new
  let s := s.add [-a, -b, k] |>.add [-a, -c, k] |>.add [-b, -c, k]
    |>.add [a, b, -k] |>.add [a, c, -k] |>.add [b, c, -k]
  (s, sm, k)

def halfAdder (s : GenState) (a b : Int) : GenState × Int × Int :=
  let (s, sm) := xor2 s a b
  let (s, k) := s.new
  let s := s.add [-a, -b, k] |>.add [a, -k] |>.add [b, -k]
  (s, sm, k)

/-- 1 つの列をたたむ（Python の while と同じ：末尾から 3 個ずつ全加算器、残り 2 個なら半加算器）。
返り値：状態、残った列（0 か 1 個）、次の列へ送る桁上げ（作った順） -/
def foldCol : ℕ → GenState → Array Int → Array Int → GenState × Array Int × Array Int
  | 0, s, col, nxt => (s, col, nxt)
  | fuel + 1, s, col, nxt =>
    if 3 ≤ col.size then
      let a := col[col.size - 1]!; let b := col[col.size - 2]!; let c := col[col.size - 3]!
      let (s, sm, k) := fullAdder s a b c
      foldCol fuel s ((col.pop.pop.pop).push sm) (nxt.push k)
    else if col.size = 2 then
      let a := col[1]!; let b := col[0]!
      let (s, sm, k) := halfAdder s a b
      (s, #[sm], nxt.push k)
    else (s, col, nxt)

/-- 重みごとの列を順にたたみ、2 進数のビット（下位から。none は列が空）を返す -/
def foldAll : ℕ → GenState → Array Int → Array (Option Int) → GenState × Array (Option Int)
  | 0, s, _, bits => (s, bits)
  | fuel + 1, s, col, bits =>
    let (s, rest, nxt) := foldCol (col.size + 1) s col #[]
    let bits := bits.push rest[0]?
    if nxt.size = 0 then (s, bits) else foldAll fuel s nxt bits

/-- 比較器：bits ≤ t（上位から。t のビットが 0 の位置で「上位が一致かつ bit = 1」を禁止） -/
def comparator (s : GenState) (bits : Array (Option Int)) (t : ℕ) : GenState := Id.run do
  let mut s := s
  let mut eq : Option Int := none      -- none = 真（まだ上位は全て一致）
  let mut dead := false                -- true = 一致が崩れた（以降は常に小さい）
  for q in [0:bits.size] do
    let p := bits.size - 1 - q
    let tb := t.testBit p
    match bits[p]! with
    | none => if tb then dead := true
    | some bp =>
      if dead then break
      if !tb then
        s := match eq with | none => s.add [-bp] | some e => s.add [-e, -bp]
      else
        match eq with
        | none => eq := some bp
        | some e =>
          let (s', ne) := s.new
          s := s'.add [-e, -bp, ne] |>.add [e, -ne] |>.add [bp, -ne]
          eq := some ne
  return s

/-- 式 F の節の列。rows は (i, j, k)（変数は 0 始まり）、b は右辺、x は変数 1..n -/
def gapXorCnf (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n t : ℕ) : CNF :=
  let step : GenState × Array Int → (ℕ × ℕ × ℕ) × Bool → GenState × Array Int :=
    fun (s, v) ((i, j, k), be) =>
      let (s, y) := xor2 s (i + 1 : ℕ) (j + 1 : ℕ)
      let (s, ve) := xor2 s y (k + 1 : ℕ)
      (s, v.push (if be then -ve else ve))
  let (s, v) := (rows.zip b).foldl step ({ nv := n, cls := #[] }, #[])
  let (s, bits) := foldAll (v.size + 1) s v #[]
  (comparator s bits t).cls.toList

end TL

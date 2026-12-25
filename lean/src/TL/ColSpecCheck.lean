/-
著者：avaava791
補題S の S0 の点検
Gen.lean の出力（節の列）から「列の入力の変数 ↦ 区間」を独立に計算し、ColSpec.colI と一致するかを #eval で見る。
* 列 c の変数の並びは Gen.foldCol を foldAll と同じ順で回して得る（作った順）
* 桁上げの変数 k のゲートの入力 = k が最大の変数である節に現れる他の変数
* k の区間 = その入力のうち列 c の入力（区間が決まっている変数）の区間の和。走っている和の変数は区間を持たない
* 列 0：e 番目の式の変数の区間は {m′ − e}
-/
import TL.Check
import TL.LemmaS

namespace TL.ColSpecCheck
open TL TL.ColSpec

/-- gapXorCnf の前半（列 0 の変数）と同じ -/
def col0Vars (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n : ℕ) : GenState × Array Int :=
  let step : GenState × Array Int → (ℕ × ℕ × ℕ) × Bool → GenState × Array Int :=
    fun (s, v) ((i, j, k), be) =>
      let (s, y) := xor2 s (i + 1 : ℕ) (j + 1 : ℕ)
      let (s, ve) := xor2 s y (k + 1 : ℕ)
      (s, v.push (if be then -ve else ve))
  (rows.zip b).foldl step ({ nv := n, cls := #[] }, #[])

/-- foldAll と同じ順で列をたたみ、各列の変数の並び（作った順）と最後の状態を返す -/
def columns : ℕ → GenState → Array Int → List (Array Int) → GenState × List (Array Int)
  | 0, s, _, acc => (s, acc)
  | fuel + 1, s, col, acc =>
    let (s, _, nxt) := foldCol (col.size + 1) s col #[]
    if nxt.size = 0 then (s, acc ++ [col]) else columns fuel s nxt (acc ++ [col])

def maxVar (c : Clause) : ℕ := c.foldl (fun a l => max a l.natAbs) 0

/-- 変数 k のゲートの入力（k が最大の変数である節に現れる他の変数） -/
def gateInputs (cls : List Clause) (k : ℕ) : List ℕ :=
  ((cls.filter (fun c => maxVar c == k)).flatten.map Int.natAbs).filter (· ≠ k) |>.eraseDups

/-- 変数 ↦ 区間 の表を列ごとに作る -/
def ivTable (cls : List Clause) (m : ℕ) (cols : List (Array Int)) : List (List (Option Iv)) := Id.run do
  let mut tbl : List (ℕ × Iv) := []
  let mut out : List (List (Option Iv)) := []
  let mut first := true
  for col in cols do
    let mut newTbl : List (ℕ × Iv) := []
    let mut row : List (Option Iv) := []
    for e in [0:col.size] do
      let z := col[e]!.natAbs
      let iv : Option Iv :=
        if first then some (m - e, m - e)
        else
          let ins := (gateInputs cls z).filterMap (fun u => (tbl.lookup u))
          match ins with
          | [] => none
          | _ =>
            let lo := ins.foldl (fun a I => min a I.1) ins.head!.1
            let hi := ins.foldl (fun a I => max a I.2) ins.head!.2
            -- 区間が隙間なくつながっていること（長さの和 = 幅）
            if (ins.map ivLen).sum = hi + 1 - lo then some (lo, hi) else none
      row := row ++ [iv]
      match iv with
      | some I => newTbl := newTbl ++ [(z, I)]
      | none => pure ()
    tbl := newTbl
    out := out ++ [row]
    first := false
  return out

/-- 点検：Gen から得た区間（処理順 = 作った順の逆）が colI と一致するか -/
def check (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n : ℕ) : Bool × ℕ × List ℕ :=
  let m := rows.length
  let (s, v) := col0Vars rows b n
  let (s, cols) := columns (v.size + 1) s v []
  let tbl := ivTable s.cls.toList m cols
  let ok := (List.range tbl.length).all fun c =>
    (tbl[c]!).reverse == (colI m c).map some
  (ok && colI m tbl.length == [], tbl.length, cols.map Array.size)

#eval check rows12 b12 12
#eval check rows16 b16 16
#eval check rows20 b20 20
#eval colI 24 2
-- m′ が奇数・小さい場合も：rows20 の先頭 k 行（k = 0..40）
#eval (List.range 41).all fun k => (check (rows20.take k) (b20.take k) 20).1
-- 長さの版との一致（m′ = 1..300、全ての列）
#eval (List.range 300).all fun m => (List.range 12).all fun c => (colI m c).map ivLen == lens m c

/-! ## 正直な評価 evalCol と Gen.lean の節の意味の照合（S6 の数値の証拠）
列 0 の変数 ve に値（位置 p = m′ − e の値、否定のリテラルなら反転）を入れ、それより後の変数は
「その変数が最大の節（定義の節）を全て満たす値」を順に決める（比較器の前の節だけを使う）。
各列 c ≥ 1 の桁上げの変数の値（処理順）が evalCol と一致するかを見る。 -/

def honestVals (cls : List Clause) (nv0 nv : ℕ) (init : List (ℕ × Bool)) : Array Bool := Id.run do
  let mut val : Array Bool := Array.replicate (nv + 1) false
  for (z, b) in init do
    val := val.set! z b
  let byMax : Array (List Clause) := cls.foldl (fun acc c => acc.modify (maxVar c) (c :: ·))
    (Array.replicate (nv + 1) [])
  for z in [nv0 + 1 : nv + 1] do
    let defs := byMax[z]!
    let ok (b : Bool) : Bool := defs.all fun c => c.any fun l =>
      let v := if l.natAbs = z then b else val[l.natAbs]!
      if 0 < l then v else !v
    val := val.set! z (if ok false then false else true)
  return val

def semCheck (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n : ℕ) (w : ℕ → ℕ) : Bool :=
  let m := rows.length
  let (s, v) := col0Vars rows b n
  let (s, cols) := columns (v.size + 1) s v []
  let init := (List.range m).map fun e =>
    let l := v[e]!
    (l.natAbs, (w (m - e) == 1) != (l < 0))
  let val := honestVals s.cls.toList (n + 2 * m) s.nv init
  let x0 := (List.range' 1 m).map w
  (List.range cols.length).all fun c =>
    c == 0 || ((cols[c]!).toList.reverse.map (fun z => if val[z.natAbs]! then 1 else 0)) == evalCol x0 c

/-- 疑似乱数の 0/1 列 -/
def prand (seed k : ℕ) : ℕ := ((seed * 1103515245 + k * 12345 + 7) / 65536) % 2

-- 任意の 0/1 の列（世界に限らない）で、全ての列の桁上げの値が evalCol と一致するか（各 n で 200 個）
#eval (List.range 200).all fun sd => semCheck rows12 b12 12 (fun p => prand (sd + 1) (p * 31 + sd))
#eval (List.range 200).all fun sd => semCheck rows16 b16 16 (fun p => prand (sd + 7) (p * 17 + sd))
#eval (List.range 200).all fun sd => semCheck rows20 b20 20 (fun p => prand (sd + 3) (p * 13 + sd))
-- m′ が奇数の場合も
#eval (List.range 41).all fun k => (List.range 30).all fun sd =>
  semCheck (rows20.take k) (b20.take k) 20 (fun p => prand (sd + k) (p * 7 + sd))

end TL.ColSpecCheck

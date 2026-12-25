# READABLE：Lean の定義・文と、定理TL（manuscript.md 付録A の A.3.1・A.3.2）の記号の対応

著者：avaava791。状態：文だけ（証明は sorry）。自前の定義（Mathlib の型だけを使う）

| 付録A の A.3.1・A.3.2 | Lean | 注意 |
|---|---|---|
| F = gap_xor_cnf(rows, b, n, t) | `TL.gapXorCnf rows b n t : CNF`（TL/Gen.lean） | 節の列は Python（scripts/satlab/t1lib.py）と同じ順。リテラルは DIMACS の整数、変数は 1 始まり（x_1..x_n が元の変数、その先が補助変数）。TL/Check.lean で n = 12, 16, 20 の 3 例の一致を #eval で確かめる |
| 行列 A の行 a_e = rows[e]、v_e(x) = a_e·x + b_e | `TL.vval rows b x e`（x は 0 始まりの変数の上の F_2 の値） | rows は (i, j, k)、変数は 0 始まり |
| C^⊥ = ker A^T | `TL.InDual rows n u`：各変数 j < n について、j を含む式 e の u_e の和が 0 | u は式の添字 ℕ → ZMod 2（範囲外の値は使われない） |
| B′（1 + hB′ ≤ m′、B′ ≤ t、B′ ≡ wt(b) mod 2 の最大） | `TL.Bprime m h t wtb`（scripts/experiments/e55_hstar/fable/s1_locality.py の make_blocks と同じ計算）。文では `hB : Bprime rows.length h t (b.count true) = B` | |
| 位置 p（1 始まり、列 0 の処理順）の式は v_{m′−p} | `TL.block m h i`：位置の集合を p ↦ m − p で式の添字に写したもの | |
| E_1 = {1..h+1}、E_i = {2+(i−1)h .. 1+ih} | `block m h 1 = image (Icc 1 (h+1))`、`block m h i = image (Icc (2+(i−1)h) (1+ih))` | |
| R_0（残りの位置）、O、V″ = V ∩ O | `TL.VppNonempty rows b h B`：ある x で、全てのブロックの v(x) の和が 1、どのブロックにも入らない式の v(x)_e が 0 | V″ ≠ ∅ を直接書いた（V″ 自体は定義していない） |
| nc(u) | `TL.nc m h B u`：ブロック 1..B のうち、u がブロックの中で 2 つの異なる値を取るものの数 | 「全 0 でも全 1 でもない」と同じ |
| D_* = min{nc(u) : u ∈ C^⊥, nc(u) ≥ 1} − 1 | `TL.DstarAtLeast rows n h B D`：nc(u) ≥ 1 の双対語は全て nc(u) ≥ D + 1（＝ D ≤ D_*） | 定理は D について単調なので、「D_* ≥ 2 で 2^{⌊D_*/2⌋−2}」と「2 ≤ D ≤ D_* なら 2^{⌊D/2⌋−2}」は同じ内容 |
| Search_F のパリティ決定木、大きさ＝葉の数 | `TL.PDT`（葉＝節、内部節点＝変数の集合 S の和 ⊕_{i∈S} x_i を問う）、`PDT.leaves`、`PDT.SolvesSearch T F`：全ての割り当て σ で、着いた葉の節が F の節で、σ で偽 | 問いの定数項は省いた（ℓ と ℓ+1 を問うのは同じ木） |
| h ≥ 6 が偶数、V″ ≠ ∅、D_* ≥ 2 | `hh : 6 ≤ h`、`heven : Even h`、`hV`、`hD : 2 ≤ D`、`hDs` | B ≥ 1 も仮定（`hB1`。B′ = 0 では定理は意味を持たない） |
| 葉の数 > 2^{⌊D_*/2⌋ − 2} | `(2 : ℝ) ^ ((D / 2 : ℕ) - 2 : ℤ) < T.leaves` | 指数は整数（D = 2, 3 では 2^{−1}）。自然数の引き算の切り捨てを避けた |
| 式の形 | `TL.WellFormed rows b n`：b の長さ＝行の数、各行は相異なる 3 変数で < n | 定理TL は (3,6)-正則を仮定しない（A.3.1 にも無い）ので、正則は入れていない【要確認：証明が正則を使うか】 |
| （Python の assert t < 2^L） | `ht : t ≤ rows.length` | 独立検証（records/docs/verify/tl_lean_statement_verify.md）の指摘で追加。比較器は t の下位 L ビットしか読まないので、無いと文が偽になる反例がある。L は m′ の 2 進の桁数なので t ≤ m′ ⇒ t < 2^L。m′ < t < 2^L では（Python の）F は充足可能。t ≥ 2^L では Python の F は定義されず、Lean の式は重み ≤ t mod 2^L を表す（2 本目の検証の指摘で言い回しを直した） |

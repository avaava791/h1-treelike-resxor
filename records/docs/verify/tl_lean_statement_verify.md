# 定理TL の Lean の文（inputs_v22）の照合

著者：avaava791。2026-11-25 18:54 JST（Claude Code、Opus 5.5）。状態：完了。独立の照合役（Claude Code、Opus 5.5）。読んだもの：`docs/verify/inputs_v22/` の 5 ファイル、`satlab/t1lib.py` の `CNF3`・`gap_xor_cnf`、`experiments/e55_hstar/fable/s1_locality.py` の `make_blocks` だけ。作業ファイルは `docs/verify/tl_stmt_work/`。

## 判定：「食い違いあり」

食い違いは 1 件で、重い。**比較器の前提 t < 2^L（Python の `assert t < (1 << L)`）が Lean に無い。** このため Lean の `theoremTL` は**偽**になる（下に具体的な反例）。この 1 行を足せば、残りは定理TL と同じ内容になる（軽微な注意 2 件は下に）。

---

## 1. 食い違い（要修正）：t < 2^L が無い

### 何が起きるか
- Python の `gap_xor_cnf` は、ビット数 L に対して `assert t < (1 << L)` を置く。t ≥ 2^L のとき式 F は定義されない（定理TL の範囲外）。
- Lean の `comparator` は、t のビット p < L だけを `t.testBit p` で読む。t ≥ 2^L では、上位ビットが黙って捨てられ、**「重み ≤ t mod 2^L」** を表す式になる。Lean で `gapXorCnf rws bb 6 16 == gapXorCnf rws bb 6 0` と `… 17 == … 1` が両方 `true` になることを確かめた（m′ = 9、L = 4）。
- 一方 `Bprime` は t をそのまま使う。このため B′ が大きく、世界（重み B′）は比較器で弾かれ、証明の段1 の「違反数は B′ ≤ t なので全ての節が真」が成り立たない。

### 具体的な反例（Lean の文の仮定を全部満たし、結論が偽）
- n = 14、h = 6、t = 16、m′ = 13
- rows = [(7,0,3),(0,6,3),(0,4,5),(6,3,4),(0,4,7),(3,4,5),(1,13,10),(1,4,6),(11,5,6),(11,13,9),(7,13,12),(13,8,1),(8,12,13)]
- b = 1 が添字 0 と 12 だけ（wt(b) = 2）
- L = 4（m′ = 13 の 2 進の桁数）なので 2^L = 16 = t。Python では AssertionError、Lean では F(t=16) = F(t=0)（`FEQ true`）
- `WellFormed`：`decide` で成立。`Bprime 13 6 16 2 = 2`：`decide` で成立（hB1 も成立）
- ブロック（Lean の `block` を `#eval`）：E_1 = 式 {6..12}、E_2 = 式 {0..5}、R_0 = ∅
- ker A^T = {0, 1_{式0..5}}（Python のガウス消去）。どちらも全てのブロックの上で一定なので nc = 0。したがって `DstarAtLeast rows 14 6 2 D` は**全ての D で**成り立つ
- `VppNonempty`：証人 x を見つけ、Lean の `#eval` で両方のブロックの和が 1 になることを確かめた（R_0 = ∅）
- F(t=0) は充足不能（CaDiCaL、69 変数・241 節。理由：Σ_{式0..5} v = Σ b = 1 なので、重み 0 は不可能）
- F が充足不能なので、変数 1..69 を順に 1 つずつ問う完全な決定木 T は `SolvesSearch` を満たし、葉は 2^69 以下。D = 144 とすると、結論は 2^70 < T.leaves ≤ 2^69 を要求し、偽になる

（比較として、Python の正しい F で t = m′ = 13 にすると充足可能（CaDiCaL）。定理TL ではこの例は空虚に正しい。）

### 修正（どちらか一方）
- 推奨：`theoremTL` に仮定 `(ht : t ≤ rows.length)` を足す。
  - これで内容は失われない。L は m′ の 2 進の桁数なので（m′ = 0..41 の 60 例で確認）、t ≤ m′ ならば t < 2^L。m′ < t < 2^L では「wt ≤ m′ ≤ t」で F は充足可能になり、木は存在しないので、定理TL は空虚に正しい
- 厳密に写す形：`(ht : t < 2 ^ (foldAll …).2.size)` のように、Python の assert をそのまま仮定にする（式が長くなるので推奨しない）

足した後は、上の反例のように「どの双対語も全てのブロックの上で一定」（D_* = min ∅ − 1 = ∞）の場合も、V″ ≠ ∅ から F は充足可能になる。理由：世界 v*（各ブロックに 1 個、R_0 は 0）は、どの u ∈ C^⊥ についても u·v* = u·v″ = u·b を満たすので v* ∈ V、wt = B′ ≤ t。したがって Lean の「全ての D」は空虚に正しく、定理TL と食い違わない。

---

## 2. 一致を確かめた項目

| 項目 | 結果 |
|---|---|
| Gen.lean ↔ gap_xor_cnf（t < 2^L の範囲） | **一致**。ランダムな 60 例（m′ = 0〜41、n = 3〜14、t は 2^L 未満でランダム。m′ = 0 で bit が None になる場合も含む）で、節の列が完全に一致した（合計 12613 節）。xor2・全加算器・半加算器の節の順、pop の順（a = 末尾, bb, c）、桁上げを次の列へ送る順、`bits` の None、比較器（eq の None/False/リテラル、break の位置）もコードを読んで一致を確かめた |
| `Bprime` ↔ make_blocks | **一致**。936 点（m′ ∈ {0..60}、h ∈ {6,8,20}、t ∈ {0..10}、wt(b) ∈ {0..3}）で、B′ とブロックの式の添字の集合が一致した。Python で Bp = −1 になる場合、Lean は 0 になる（どちらもブロック無し）。hB1 で除かれるので問題は無い |
| ブロックの位置（§3.1） | E_1 = 位置 {1..h+1}、E_i = 位置 {2+(i−1)h..1+ih}、式の添字は m′ − p。make_blocks と同じ。位置 1 の式 v_{m′−1} が最初に pop されること、ゲート 1 が位置 1,2,3 を読み、ゲート j ≥ 2 が位置 2j, 2j+1 を読むことも Python と一致する。1 + hB′ ≤ m′ なので image は単射で、添字は 0..m′−1 に収まる |
| V″ ≠ ∅（R_0 を含む） | 正しい。ブロック 1..B の和が 1、どのブロックにも入らない e < m′ で v_e = 0 |
| C^⊥、nc、D ≤ D_* | 正しい。`InDual` は A^T u = 0（WellFormed のもとで）。`nc` は「2 つの異なる値を取る」＝「全 0 でも全 1 でもない」。`DstarAtLeast` は min{nc ≥ 1} ≥ D+1 ⇔ D ≤ D_*。定理は D について単調なので、「2 ≤ D ≤ D_*」の形でよい |
| 結論の指数 | `#check` の表示は `(2:ℝ) ^ (↑(D / 2) - (2:ℤ)) < ↑T.leaves`。指数は ℤ で、D = 3 で −1 を確かめた。⌊D/2⌋ − 2 と一致する |
| PDT・SolvesSearch | 空虚ではない（F が充足不能なら完全な決定木が満たす）。定数項を省くのは同値。F に無い変数（0 や nv より大きい変数）を問えるが、それらを固定する制限で葉は増えないので、大きさの下界は変わらない |
| h ≥ 6 偶数、hB1 | 一致。hB1（B′ ≥ 1）は余分だが、B′ = 0 では V″ ≠ ∅ ⇔ b ∈ C なので F は充足可能になり、定理TL は空虚に正しい。失うものは無い |
| (3,6)-正則、行が相異なること、階数の条件 | 定理TL の文（§3.1・3.2）に無いので、入れないのが正しい（証明が使うかどうかはこの照合の範囲外） |
| 仮定が矛盾していないか | 仮定に矛盾は無い（上の反例が全部を満たす。ただし t ≥ 2^L）。n ≤ 18 のランダムな (3,6)-正則の例（t ≤ m′）では D_* ≤ 1 で、D ≥ 2 の具体例は作れなかった（小さい n では期待どおり） |

## 3. 軽微な注意（直さなくてもよい）

1. **`WellFormed` の「各行は相異なる 3 変数」**は、定理TL の文言には無い。行の中に重複がある場合（例：i = j）、Lean は TL より狭い。実際の rows は相異なる 3 変数なので、実害は無い。TL に完全に合わせたいなら、`rowHas` を「変数 j の係数 mod 2」（`(if a = j then 1 else 0) + (if b = j then 1 else 0) + (if c = j then 1 else 0) : ZMod 2`）に替える。`InDual` は Σ_e u_e · coef(e, j) = 0 にして、相異なる条件を外す。「< n」と b の長さの条件は、Python が正しく動くための条件なので残す
2. READABLE.md の最後の行の【要確認：証明が正則を使うか】は、文の照合としては「TL の文に無いので入れない」が正しい。

## 4. 修正後の文（提案）

```lean
theorem theoremTL (rows : List (ℕ × ℕ × ℕ)) (b : List Bool) (n t h B D : ℕ)
    (hwf : WellFormed rows b n) (ht : t ≤ rows.length) (hh : 6 ≤ h) (heven : Even h)
    (hB : Bprime rows.length h t (b.count true) = B) (hB1 : 1 ≤ B)
    (hV : VppNonempty rows b h B) (hD : 2 ≤ D) (hDs : DstarAtLeast rows n h B D)
    (T : PDT) (hT : T.SolvesSearch (gapXorCnf rows b n t)) :
    (2 : ℝ) ^ ((D / 2 : ℕ) - 2 : ℤ) < T.leaves
```

READABLE.md の対応表にも 1 行足す：「F が定義される条件 t < 2^L（`assert`）｜`ht : t ≤ rows.length`｜t ≤ m′ ⇒ t < 2^L。m′ < t < 2^L では F は充足可能で空虚」。

## 作業ファイル（docs/verify/tl_stmt_work/）
- `Base.lean`（3 ファイルを 1 つにして型検査し、`#check` した）
- `gen_cases.py`・`Check.lean`・`tl_check.log`（生成器の 60 例の照合）
- `Grid.lean`・`tl_grid.log`（Bprime・block の 936 点の照合と、t mod 2^L になること）
- `cex.py`・`Cex.lean`・`tl_cex.log`（反例）
- `nonvac.py`・`nonvac2.py`（小さい例の D_*・V″ の計算）

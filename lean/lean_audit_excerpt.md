# Lean の監査の記録の抜粋（定理TL の文・補題S）

著者：avaava791。元：作業に使った Lean の監査の記録（このリポジトリに無い）の該当部分。監査の中身は変えていない（内部の参照と日時だけ外した）。

## 定理TL の文（lean/src/TL/）
状態：**文だけ**（`theoremTL` は sorry）。行った監査は、文だけで済む次の 3 点
- **仮定の非空性**：Lean の中では未構成（`decide` で扱える大きさではない）。Python で、全ての仮定（h = 20 偶数・t ≤ m′・V″ ≠ ∅・D_* ≥ 2・B′ = 6）を満たし、F が充足不能（Search_F を解く木が存在する）な例を確認：n = 70、t1lib の regular_xor・random_b のシード 6174（ログはこのリポジトリに無い。V″ ≠ ∅ は線形系の可解性、D_* ≥ 2 は |T| ≤ 2 の全てのブロック集合での次元の比較、充足不能は Cadical153）。n = 50, 60 の 10 例と n = 70 の 4 例は D_* ≥ 2 を満たさなかった
- **定義の検算**：生成器 `gapXorCnf` は Python の gap_xor_cnf と n = 12, 16, 20 の 3 例で節の列が完全に一致（lean/src/TL/Check.lean の #eval、483・660・829 節）。独立検証でさらにランダムな 60 例（m′ = 0〜41、12,613 節）で一致、`Bprime`・`block` は make_blocks と 936 点で一致を確かめた
- **主張の照合**：独立検証（Lean を書いていない Claude のインスタンス）の 1 本目で「t ≥ 2^L で文が偽になる反例」を指摘 → 仮定 `ht : t ≤ rows.length` を追加。それ以外（V″ ≠ ∅、InDual、nc、DstarAtLeast ⇔ D ≤ D_*、結論の整数の指数、SolvesSearch が空虚でないこと）は一致。1 本目は `records/docs/verify/tl_lean_statement_verify.md`、2 本目（修正後）は `records/docs/verify/tl_lean_statement_verify_2.md`
- 公理の確認：`#print axioms theoremTL` は sorryAx を含む（証明していないので想定どおり）。native_decide は使っていない
- 弱めた・強めた主張：`ht` を外すと偽（1 本目の反例）。WellFormed の「各行の 3 変数が相異なる」は TL の文より狭い（実際の rows では影響なし。TL に完全に合わせるなら rowHas を係数 mod 2 に替える）

## 補題S（lean/src/TL/ColSpec.lean・LemmaS.lean）
状態：S0〜S5 を**仕様（ColSpec）の上で**証明。S6（ColSpec と Gen.lean の一致）は未着手
- 主な定理：colI_chain・colI_len_le（S1）、world_invariant・chunk_in_iv（S2）、separation（S3）、**lemmaS_a**・lemmaS_a_F2・Sset_one_block（S4＝補題S (a)、整数と F_2 の両方）、lemmaS_b・prefix_count（S5）
- sorry：lemma S のファイルには無い。TL/Rado.lean の rado_sorry（文だけ、未使用）が 1 個
- 公理：上の定理は全て propext・Classical.choice・Quot.sound だけ（#print axioms）。native_decide・独自の axiom・Mathlib 全体の import は無い
- 仮定の非空性：TL/LemmaSAudit.lean の world_example（World 6 2 …）。n = 70（シード 6174）の例での点検は未
- 定義の検算：ColSpecCheck.lean の #eval で、Gen.lean の節から読んだ区間と colI が n = 12, 16, 20 と rows20 の先頭 k 行（k = 0..40）で全一致。blk 8 c の値も手計算と一致
- 弱めた・強めた主張：h が奇数（3, 5, 7）では「ゲートあたり高々 1 ブロック」が崩れる例がある（h = 6, 10 では崩れない）。値の等式 (a) 自体は h = 3..7 の小さい例の全ての世界で成り立った
- S6 の数値の証拠（証明ではない）：semCheck で Gen.lean の加算器の節を 0/1 の入力で評価し、全ての桁上げが evalCol と一致（n = 12, 16, 20 で各 200 個の乱択の入力）
- 主張の照合：独立検証の結果は `records/docs/verify/lemmaS_lean_statement_verify.md`（判定「部分的に同じ」：仕様の上では同じ、生成器との一致（S6）は未）

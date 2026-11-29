# 何が Lean で示され、何がまだ紙の上か（H1：定理TL）

著者：avaava791。元にしたもの：`lean/src/TL/LEMMA_S_PROGRESS.md`、`lean/lean_audit_excerpt.md`、`records/docs/verify/lemmaS_lean_statement_verify.md`・`tl_lean_statement_verify.md`・`tl_lean_statement_verify_2.md`、`lean/AXIOMS.md`

**要約：Lean で証明されているのは補題S (a) と (b) の一部（仕様の上）だけ。定理TL・定理H・extensible の言い換えは Lean では証明されていない。**

| 部分（manuscript.md の番号） | Lean | 紙の上の状態 | Lean の名前・備考 |
|---|---|---|---|
| 式 F の生成器 `gap_xor_cnf` | **定義**（Gen.lean） | — | Python と n = 12, 16, 20 で節の列が一致（Check.lean の #eval）。独立の照合でさらに 60 例＋40 例の一致を確認。一致は数値の照合で、証明ではない |
| ブロック・B′・nc・D_*・V″ ≠ ∅・パリティ決定木 | **定義**（Defs.lean・Statement.lean） | — | READABLE.md の対応表。独立の照合 2 本で「同じ」（2 本目の判定） |
| 定理TL の文 | **文だけ（sorry）** | 証明済み（主張ごとに分担した独立検証 3 本で成立。報告の全文はこのリポジトリに無い） | `TL.theoremTL`。sorryAx を含む。照合の 1 本目は「食い違いあり」（t ≥ 2^L で偽）→ `ht : t ≤ rows.length`（F が定義される条件を写したもの）を足して 2 本目で「同じ」 |
| 式の形の前提 `WellFormed` | 定義 | — | 各行の 3 変数が相異なることを要求し、定理TL の文より狭い（実際の rows では影響なし） |
| 段1：補題S (a)（桁上げは世界の上で 1 ブロックの和） | **証明済み（仕様の上）** | 証明済み（独立検証） | `lemmaS_a`・`lemmaS_a_F2`・`Sset_one_block`。公理は標準の 3 つだけ |
| 段1：補題S (a) の補助（区間の鎖・長さ・分離） | **証明済み（仕様の上）** | — | `colI_chain`・`colI_len`・`colI_len_le`・`world_invariant`・`chunk_in_iv`・`separation` |
| 段1：補題S (b)（ゲートの節のリテラル） | **一部（仕様の上）** | 証明済み（独立検証） | `gate_one_block`・`lemmaS_b`・`prefix_count`。節のリテラルとの対応は未 |
| 段1：仕様（colI・evalCol）＝生成器の変数・節（S6） | **未** | 手の照合＋数値 | ColSpecCheck.lean の `check`・`semCheck`（#eval）、独立の照合の gen_world_check.py（95 例で不一致 0。このスクリプトはこのリポジトリに無い）。数値の証拠だけ |
| 段1：補題S (c)（各節にブロック i(C)）と代入 ρ | 未 | 証明済み（独立検証）＋全数点検 | — |
| 段2：代入しても木は大きくならない（V9） | 未 | 証明済み（独立検証 C） | — |
| 段3：幅のゲーム（V1・V2） | 未 | 証明済み（独立検証 A）。既知の結果の言い換え | — |
| 段4：Hall ⇒ one-hot（V3）、Rado の定理 | **Rado は文だけ（sorry、未使用）** | 証明済み（独立検証 B）。EGI 定理 3.1 の特別な場合 | `TL.rado_sorry` |
| 段5：すき間の補題（V6b・V4′） | 未 | 証明済み（独立検証 B・C） | — |
| 段6：族 ℋ″ とまとめ（V5′・V6′） | 未 | 証明済み（独立検証 C） | — |
| パリティ決定木 ⇔ tree-like Res(⊕)（Itsykson–Sokolov の補題 6.2） | 未 | 引用（原文は開けていない。要約経由で節番号を確認） | Lean の文はパリティ決定木で書いてある |
| F が充足不能であること | 未 | **証明していない**（見積もりだけ） | 定理TL は F が充足可能なら空虚に正しい |
| 単体のプロジェクトとしてのビルド | **成功** | — | lean/BUILD.md の手順を新しいフォルダで実行：Mathlib を git（commit 31ce06ea…、公開の履歴にあった）で取得、`lake exe cache get` 成功、`lake build`（2001 jobs）と `lake build TL.Rado TL.LemmaSAudit`（2604 jobs）が成功（公開物の写しから、もう一度やり直しても同じ結果：Mathlib の commit 31ce06ea…、最大常駐 1.9 GB）。`#print axioms` は axioms_raw.log と同じ 14 行（axioms_standalone.log） |
| 定理H（D_* ≥ ⌊0.3B′⌋ の確率） | 未 | 証明（計算機援用：区間演算と有理数の計算）。独立検証は C1〜C7 と (0b)・(Ia′) の修正 F1・F2 で成立。(II)・(Ia′) の和、(III) の表と n_0 = 20000 は独立検証の対象外（数値 3.4×10⁻³ は未検証） | 対象外 |
| 「F は m-extensible」（GOR 定理 3.1 への言い換え） | 未 | **未証明**（manuscript.md の注意 G1） | — |

## 空虚さの点検（lean_audit_excerpt.md の要約）
- 補題S：`world_example : World 6 2 (blo 6)` で仮定を満たす例を Lean で構成。独立の照合で一般の h ≥ 1 について `World h B (blo h)` も確認。h 奇数では「ゲートあたり高々 1 ブロック」が破れる例を #eval で確認
- 定理TL の文：仮定を全て満たし F が充足不能な例は Python で確認（n = 70、シード 6174）。Lean の中では未構成
- 定理TL の文の 1 本目の照合で「t ≥ 2^L で偽になる反例」が見つかり、仮定 `ht : t ≤ rows.length` を足した（2 本目で「同じ」）

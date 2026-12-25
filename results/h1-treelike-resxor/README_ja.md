# 誤りつきの疎な線形方程式系＋カウンタの 3-CNF に対する tree-like Res(⊕) の下界

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24644947.svg)](https://doi.org/10.5281/zenodo.24644947)

著者：avaava791。版 0.1.0。未査読。
英語版：[README.md](README.md)。原稿（`manuscript.md`）は日本語で、冒頭に英語の要旨と「主張と状態」の表がある。

## 要旨
(3,6)-正則な疎な行列 A（F_2 上、m′ = 2n 行）と右辺 b に対し、「wt(Ax+b) ≤ t（t = ⌊0.05m′⌋）を満たす x がある」を全加算器の木のカウンタと比較器で書いた 3-CNF F を考える。
Search_F のパリティ決定木（したがって F の tree-like Res(⊕) の反駁）の葉の数は 2^{⌊D_*/2⌋−2} より大きい（定理TL。仮定 h ≥ 6 偶数・V″ ≠ ∅・D_* ≥ 2）。
A を配置モデルから単純な系に条件づけて引くと、確率 1 − O(1/n²) で V″ ≠ ∅ かつ D_* ≥ ⌊0.3B′⌋（定理H、計算機援用）。
よって確率 1 − O(1/n²) で、F の tree-like Res(⊕) の反駁は（存在すれば）2^{0.015n − O(1)} より大きい。**この証明系（tree-like Res(⊕)）での下界**で、この証明系では指数という主張である。F の充足不能性は証明していない。

## 主張と状態
| 主張 | 状態 | 場所 |
|---|---|---|
| 定理TL | 紙の上で証明。主張ごとに分担した独立検証 3 本（Claude の別のインスタンス）で成立。**独立検証の報告の全文はこのリポジトリに無い** | 原稿 付録A・付録D |
| パリティ決定木 → tree-like Res(⊕) | Itsykson–Sokolov の補題 6.2 の引用（**要約経由**、原文は開けていない） | 原稿 第2節・第4節 |
| 定理H | 紙の上で証明（計算機援用）。独立検証は C1〜C7 と F1・F2。**(II)・(Ia′) の和、(III) の表と n_0 = 20000 は対象外。数値 3.4×10⁻³・0.9966 は独立には未検証** | 原稿 付録B |
| F が充足不能であること | **証明していない** | 原稿 第2節 |
| 「F は m-extensible」（GOR 定理 3.1 への言い換え） | **未証明**。「未解決の問い」の節に移した | 原稿 第9節 |
| Pang（arXiv:2610.00837）系1.3 との関係 | F の PC_{F_2} 次数が n^{1/2+ε} 以上なら DAG 型 Res(⊕) の超多項式の下界が出て定理TL を包含する。**次数は未解決**。小さい例（n ≤ 26）の次数は 3〜4 で、Pang の条件 D ≥ 96 とは桁が違い判定材料にならない | 原稿 第0.1節・第9節 |
| 補題S (a) と (b) の一部 | Lean 4 で証明（加算器の木の仕様の上。生成器との一致は数値の照合だけ） | `lean/STATUS.md` |
| 定理TL の Lean | **文だけ（sorry）** | `lean/AXIOMS.md` |

## 限界
- 主張は tree-like Res(⊕)（パリティ決定木）だけ。DAG 型・正則・深さ制限の Res(⊕) やほかの証明系については何も主張しない
- 指数の定数は小さい（0.015n）。3.4×10⁻³ は n ≥ 20000 についてのもので、最後の和は独立に検証されていない
- 点検は全て Claude の別のインスタンスによるもので、人の査読ではない

## AI の使い方
導出・計算・点検・Lean の形式化・文書は Anthropic の Claude を使って作った。著者（avaava791）は方針と判断を行った（原稿の第7節）。人の専門家の査読は受けていない。

## 中身
- `manuscript.md`：原稿（日本語。冒頭に英語の要旨と「主張と状態」の表）
- `verify_notes.md`：原稿の点検のメモと、直した点の一覧
- `lean/`：Lean 4 のソース（`src/`）、ビルドの手順（`BUILD.md`）、`#print axioms` の出力（`AXIOMS.md`・`axioms_raw.log`）、状態の表（`STATUS.md`）
- `scripts/`：定理H の計算機援用の部分の Python のスクリプト（`experiments/e55_hstar/`、`n0.py` を含む）、補題S の全数点検（`experiments/e57_locality_ext/`、`experiments/e55_hstar/fable/s1_locality.py`）、D_* の経験的な探索（`experiments/e56_dstar_empirical/`）、生成器（`satlab/t1lib.py`）
- `records/`：検証と文献の確認の記録（作業の過程の記録で、整理していない）

## Lean の部分のビルド
elan が要る。ツールチェーンは `lean/src/lean-toolchain`（`leanprover/lean4:v4.37.0-rc1`）、Mathlib は `lean/src/lakefile.toml` で commit を固定。
```
cd lean/src
lake update mathlib
lake exe cache get
lake build
lake build TL.Rado TL.LemmaSAudit
lake env lean ../PrintAxioms.lean   # lean/AXIOMS.md と同じ出力になるはず
```
単体のプロジェクトとしてのこのビルドは成功し、`#print axioms` の出力は `lean/axioms_raw.log` と同じだった（`lean/STATUS.md`）。

## 計算機援用の部分の再現
`scripts/REPRODUCE.md`。Python 3.12、numpy、python-flint。

## 引用のしかた
[`CITATION.cff`](../../CITATION.cff)。例：avaava791, *Exponential lower bound for tree-like Res(⊕) refutations of sparse linear systems with errors encoded by a counter*, version 0.1.0, 2026.

## ライセンス
Lean のソースとスクリプト（`lean/`・`scripts/`・`records/**/*.py`）は Apache-2.0（[`LICENSE`](../../LICENSE)）。原稿と文書（`manuscript.md`・全ての `*.md`・`records/` のコードでないファイル）は CC BY 4.0（[`LICENSE-TEXT`](../../LICENSE-TEXT)）。重なる場合は、コードのファイル（`*.lean`・`*.py`・`*.sh`・`*.toml`・設定の `*.json`）は Apache-2.0、文書（`*.md`）は CC BY 4.0、スクリプトが出したデータとログ（`*.out`・`*.log`・出力の `*.json`・`*.jsonl`）は CC BY 4.0。

Zenodo に保存：この版（v0.1.1）の DOI [10.5281/zenodo.24644947](https://doi.org/10.5281/zenodo.24644947)、全ての版の DOI [10.5281/zenodo.24644946](https://doi.org/10.5281/zenodo.24644946)。

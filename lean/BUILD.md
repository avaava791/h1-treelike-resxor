# ビルドの手順（lean/：定理TL の文と補題S）

著者：avaava791。

## 中身
- `src/lean-toolchain`：`leanprover/lean4:v4.37.0-rc1`
- `src/lakefile.toml`：パッケージ名 `TLStatement`、ライブラリ `TL`、`autoImplicit = false`。Mathlib は git の依存で、commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` に固定
- `src/lake-manifest.json`：上の commit に合わせた manifest
- `src/TL.lean`：`TL.Gen`・`TL.Defs`・`TL.Statement`・`TL.ColSpec`・`TL.LemmaS` を import（`TL.Rado`・`TL.LemmaSAudit`・`TL.Check`・`TL.ColSpecCheck` は既定の対象に入っていない。点検用）
- `PrintAxioms.lean`：`#print axioms` の出力を取るためのファイル（`import TL`・`import TL.Rado`）
- `axioms_raw.log`：`#print axioms` の生の出力。`axioms_standalone.log`：下の手順で取り直した出力（同じ 14 行）
- `SHA256SUMS.txt`：Lean のソースの SHA-256

## 手順（単体のプロジェクトとして）
elan が要る。
```
cd lean/src
lake update mathlib
lake exe cache get
lake build
lake build TL.Rado TL.LemmaSAudit
lake env lean ../PrintAxioms.lean   # AXIOMS.md と同じ出力になるはず
```
- 上の commit は Mathlib の公開の履歴にあり、`lake exe cache get` が使えた。`lake build`・`lake build TL.Rado TL.LemmaSAudit`・PrintAxioms が成功し、出力は `axioms_raw.log` と同じ（`axioms_standalone.log`）。警告は module system についてのものだけ
- メモリ：Lean の 1 ファイルの点検は 1.8 GB 程度。Mathlib のキャッシュを使った上のビルドの最大常駐はおよそ 1.9 GB だった

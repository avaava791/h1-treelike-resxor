# `#print axioms` の出力

著者：avaava791。
コマンド：`cd lean/src && lake env lean ../PrintAxioms.lean`（終了コード 0）。生の出力は `axioms_raw.log`。単体のプロジェクトとしてのビルド（`BUILD.md`）で取り直した出力 `axioms_standalone.log` も同じ。

```
'TL.ColSpec.colI_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.colI_len' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.colI_len_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.world_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.chunk_in_iv' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.lemmaS_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.lemmaS_a_F2' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.Sset_one_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.gate_one_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.lemmaS_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.ColSpec.prefix_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'TL.rado_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'TL.theoremTL' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

## 読み方
- 補題S の側の 12 個は標準の 3 つ（propext・Classical.choice・Quot.sound）だけ。sorry・独自の axiom・native_decide は無い
- `TL.theoremTL`（定理TL の文）と `TL.rado_sorry`（Rado の定理の文）は **sorry で閉じた文だけ**で、sorryAx を含む。**定理TL は Lean では証明されていない**
- 補題S の Lean の文は「仕様（`ColSpec` の列の区間 `colI` と正直な評価 `evalCol`）」の上の主張で、生成器 `Gen.lean` の変数・節との一致（S6）は Lean では示していない（`STATUS.md`）

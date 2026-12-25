# 補題S（加算器の木の局所性）の形式化の進み具合
著者：avaava791。

## S0（完了）
- TL/ColSpec.lean：`pairs`・`grp`（ゲートの新しい入力の組）、`span`、`gates`、`nextCol`、`col0`、`colI m c`（ρ^c、処理順）、長さの版 `lenStep`・`lens`、`ivLen`
- TL/ColSpecCheck.lean（#eval、TL.lean には入れない）：Gen.lean の節の列から、桁上げの変数ごとにゲートの入力（その変数が最大の節に現れる他の変数）を読み、列 c の入力の区間の和として区間を作る。n = 12, 16, 20 と rows20 の先頭 k 行（k = 0..40、m′ 奇数を含む）で colI と全一致（true）。長さの版 lens と colI の長さは m′ ≤ 299・c ≤ 11 で一致

## S1（完了、sorry なし）
- 鎖の定義 `Up s e l`（区間の列が [s, e] を左から順に分割、各区間は空でない）・`Down s e l`（[e, s] を右から）
- `colI_chain`：m′ ≥ 1 なら、各列 c は空か、c 偶数で `Up 1 m′`、c 奇数で `Down m′ 1`（向きは列ごとに反転）
- `colI_len`：区間の長さの列 = `lens m c`（長さの版）
- `colI_len_le`：列 c の各区間の長さ < 2^{c+1}（つまり ≤ 2^{c+1} − 1。ゲートの範囲 = 列 c+1 の区間なので ≤ 2^{c+2} − 1）
  - 不変量 `LInv`：処理順の長さの列 a :: M ++ [z] で、端 a, z < 2^{c+1}、a + z < 3·2^c、内側 ≤ 2^c（Python で m′ < 6000 を点検してから証明）

## S2（核は完了、sorry なし。区間との対応は S2b）
- TL/LemmaS.lean：正直な評価 `carries`・`evalNext`・`evalCol`（ゲートの桁上げ = ⌊(走っている和 + 新しい入力の和)/2⌋）、
  偶数番目を取る `eo`、かたまり `pick`・`nextCh`・`chIter`、𝔅_c = `blk B c`（世界によらない）
- `evalNext_nextCh`：ゲートの新しい入力のかたまりが高々 1 個なら、次の列の正直な値 = かたまりの大きさ
- `world_invariant`：列 0 のかたまりが各々高々 1 個で、つなぐと 1..B なら、列 c' < c の分離の仮定のもとで、
  列 c の正直な値 = かたまりの大きさ、かたまりは各々高々 1 個、つなぐと 𝔅_c
- S2b（完了、sorry なし）：`chunk_in_iv`：列 0 のかたまり `ch0 o m B`（位置 p に、1 の位置 o i = p のブロック i）から始めると、
  列 c の各入力のかたまりの持ち主 i の 1 の位置 o i は、その入力の区間 ρ^c(p) に入る（`List.Forall₂ (InIv o)`）

## S3（完了、sorry なし）
- ブロック `blo`・`bhi`・`InBlock`（Defs.block と同じ E_1 = [1, h+1]、E_i = [(i−1)h+2, ih+1]）、世界 `World h B o`（1 ≤ i ≤ B で o i ∈ E_i）
- `block_gap`：i < j なら p + (j−1−i)h + 1 ≤ q
- `blk_chain`・`blk_sep`：𝔅_c は公差 2^c の等差数列（向きは列ごとに反転）、相異なる番号は 2^c 以上離れる。`blk_nodup`・`blk_mem`
- `ch0_le_one`・`ch0_flatten`：列 0 のかたまりは各々高々 1 個、つなぐと 1..B（1 + hB ≤ m′ のとき）
- `col0_gates`：列 0 のゲートの範囲は (1,3)、(1,2)、または「左端が偶数で長さ ≤ 2」
- `geom`：c = 0 は境目 ih+1 が奇数（h 偶数）、c ≥ 1 は (2^c − 1)h + 1 > 2^{c+2} − 2（h ≥ 6）
- `separation`：h ≥ 6 偶数、1 + hB ≤ m′、世界 o のもとで、全ての列の全てのゲートの新しい入力のかたまりは高々 1 個（S2 との強い帰納法）

## S4 = 補題S (a)（完了、sorry なし）
- `wv B o e`：世界の列 0 の値 w_e、`Sset h B c I`：S_I = I ∩ （𝔅_c のブロックの和）（世界によらない Finset）
- `lemmaS_a`：h ≥ 6 偶数・1 + hB ≤ m′・世界 o のもとで、全ての列 c について
  `evalCol (w の列) c = (colI m c).map (fun I => ∑ e ∈ S_I, w_e)`（整数の和）。c ≥ 1 の列の入力 = 列 c−1 の桁上げの変数
- `lemmaS_a_F2`：同じことを ZMod 2 で
- `Sset_one_block`：c ≥ 1 の列の各区間 I について、S_I は 1 個のブロックに含まれる（空でもよい）
- 補助：`inBlock_unique`、`x0_eq`、`up_disjoint`・`down_disjoint`、`chunks_count`、`count_eq_sum`

## 点検の追加（S6 の数値の証拠、証明ではない）
- TL/ColSpecCheck.lean の `semCheck`：Gen.lean の節（比較器の前）で、列 0 の変数に値を入れ、後の変数を定義の節から順に決めると、
  各列 c ≥ 1 の桁上げの変数の値（処理順）が `evalCol` と一致。n = 12, 16, 20 で 0/1 の列 200 個ずつ、rows20 の先頭 k 行（k = 0..40）で 30 個ずつ、全て true

## Rado（文だけ）
- TL/Rado.lean `TL.rado_sorry`（`:= by sorry`、使っていない）

## S5 = 補題S (b)（仕様の上で完了、sorry なし。節との対応は S6）
- `gate_one_block`：列 c のゲートの範囲にかかる 𝔅_c のブロックは高々 1 個
- `lemmaS_b`：列 c のゲート g（範囲 G = span g）ごとにブロック i₀ があって
  (1) 各新しい入力の S_I ⊆ E_{i₀}、(2) 桁上げの S_G ⊆ E_{i₀}（𝔅_{c+1} ⊆ 𝔅_c）、
  (3) 切れ目 β が G の中か隣なら、世界 o の 𝔅_c の 1 の接頭の個数（[1, β] 側・[β, m′] 側の両方）=
      世界によらない数 + [i₀ が β をまたぎ、o i₀ が接頭の側]（= Σ_{e ∈ E_{i₀} ∩ 接頭} w_e）
- `prefix_count`：列 c の値の先頭 t 個の和 = 𝔅_c のうち 1 の位置が先頭 t 個の区間に入るものの個数
- まだ：走っている和・途中の和の変数を、接頭の t とゲートの切れ目 β に結びつけて「節の各リテラル = 定数 + 同じブロックの和」と
  まとめる部分（Gen.lean のリテラルとの対応が要るので S6 と一緒に。今は数値の点検 `semCheck` のみ）

## 点検（TL/LemmaSAudit.lean、TL.lean には入れない）
- 仮定の非空性：`world_example : World 6 2 (blo 6)`、1 + 6·2 ≤ 13、h = 6 偶数で `lemmaS_a` が使える
- 定義の検算（#eval）：colI 13 c、blk 2 c、blk 8 c = [1..8]・[8,6,4,2]・[2,6]・[6]、上の世界での evalCol と補題S (a) の右辺が一致
- 仮定を外す：h 奇数（3, 5, 7）では「ゲートの範囲にかかる 𝔅_c のブロックは高々 1 個」が破れる例あり（`twoBlockGates` が 1〜2）。
  h ≥ 6 偶数（6, 10）では 0。補題S (a) の値の等式そのものは、調べた小さい例（h = 3..7、B ≤ 5、全ての世界）では破れなかった
- `#print axioms`：colI_chain・colI_len_le・world_invariant・chunk_in_iv・separation・lemmaS_a・lemmaS_a_F2・Sset_one_block・
  lemmaS_b・prefix_count は全て [propext, Classical.choice, Quot.sound] のみ。rado_sorry だけ sorryAx

## sorry の一覧
- TL/Rado.lean `TL.rado_sorry`（文だけ。補題S では使っていない）
- TL/ColSpec.lean・TL/LemmaS.lean：sorry なし

## 未着手
- S6：仕様（ColSpec の colI・evalCol）と Gen.lean（foldCol の変数・節）の一致の証明。今は数値の点検（ColSpecCheck の check・semCheck）のみ
- 補題S (b)(c) の節の形（Gen.lean の各節のリテラルが「定数 + 同じブロックの和」）：S6 の後、lemmaS_b・prefix_count・lemmaS_a を組み合わせる

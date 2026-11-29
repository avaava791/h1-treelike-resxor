# n2 one-hot 補題（Hall 型条件 ⇒ 各ブロックにちょうど 1 つ 1 の解）の文献確認
日付：2026-11-25（JST の時刻は取得せず）／担当：sonnet（literature checker）／状態：完了（Itsykson–Sokolov の原文は未開封）

## 判定（先に）
1. Hall 型条件 ⇒ 「ブロックごとに独立な列を 1 つ選べる」＝ EGI25 の定理 3.1（Welsh 1971 の拡張 Hall 定理に基づく）。claim(2) の前半（Hall ⇒ 各ブロックから 1 変数ずつ選ぶ）は【原文】で既出。→ **特別な場合／ほぼ同じ**。
2. 「ちょうど 1 つ 1 を持つ（one-hot）解の存在」は EGI25・AI の原文には見つからず。EGI の結論は「k 個の従属変数を各ブロック高々 1 つに取れる」であり、one-hot は含まない。→ **この結論部は別物（EGI より強い主張）**。ただし【未確認】：claim(2) の正確な文面は依頼文の要約のみで確認。
3. Itsykson–Sokolov の PHP 下界の補題は、rank ≤ (n−1)/2 ⇒ 任意の鳩に長い節を満たす proper 解がある、という最小個数の 1 を使う別論法。Hall/Rado は使わない（Itsykson–Knop 経由の【原文】で確認、IS 原文自体は未開封）。→ **別物（結論の型も違う）**。
総括：「Hall ⇒ ブロックごとに 1 変数選べる」部分は新規ではない（EGI 2023/24）。one-hot 解（ちょうど 1 つ 1）にする部分は、私が開いた原文には無い。ただし「Rado/matroid union 経由で one-hot 解」をそのまま述べた文献を見つけられなかったことは、不存在の証明ではない（網羅は不可）。

## 1. Efremenko–Garlík–Itsykson, "Lower bounds for regular resolution over parities"（ECCC TR23-187 の初版 PDF）【原文】
URL: https://eccc.weizmann.ac.il/report/2023/187/download（STOC 2024／SICOMP 54(4) 2025 の版は別。以下は ECCC 初版の節番号）
- §3 冒頭：ブロック（鳩）ごとの変数群。supp(f)＝f に現れるブロックの集合。「線形独立な F が dangerous ⇔ |F| > |supp(F)|」、「span が dangerous 集合を含まなければ safe」（短い言い換え）。
- 定理 3.1（原文で確認）：線形独立な f1..fk について次が同値。(1) safe、(2) 任意のブロック集合 T について、T に台をもつ変数に対応する M の列の階数 ≥ |T|−(m−k)、(3) k 個のブロックから 1 変数ずつ選び、その列が線形独立。
- §3.1：定理 3.2（Welsh 1971 の拡張 Hall。ベクトル集合の族 V_i に対し dim⟨∪_{A}V_i⟩≥|A| ⇒ 独立な代表系）、定理 3.3（欠陥 k 版）。証明は最小反例＋dim の劣モジュラ性。これは Rado の定理（線形マトロイドの独立横断集合）と同じ内容。
- §1.3.1（原文）：safe な系は「各鳩につき高々 1 ビットしか拘束しない」。解は「選んだ k 変数以外を任意に置けば残りが一意に決まる」。
- §4：閉包 Cl(F)（一意性、単調性、span 不変、|Cl(F)| ≤ dim⟨F⟩）。§5：局所無矛盾（閉包上で鳩→穴が単射になる解の存在）。
関係：claim(2) の Hall 型条件は定理 3.1(2)/(3) と同型（EGI は「T に台をもつ列の階数」、brief は「ブロック和で割った次元」で書き方が違うが、確認したのは書き方の違いのみで同値性の厳密な検証はしていない）。EGI の結論は「各ブロック高々 1 つの従属変数」であって one-hot 解ではない。

## 2. Alekseev–Itsykson, "Lifting to Bounded-Depth and Regular Resolutions over Parities via Games"（ECCC TR24-128 改訂 2）【原文（抜粋の grep）】
URL: https://eccc.weizmann.ac.il/report/2024/128/revision/2/download
- §2：dangerous／safe の定義は EGI と同じ。定理 2.4 は「[13] より」として EGI の同値 (1)⇔(2)（k ブロックから 1 変数ずつ、列が独立）をそのまま引用。閉包の定義（極小の S で F[∖S] が safe）、一意性は [13] より。
- 使い方：safe な系と「1-stifling ガジェット」を組み合わせ、未リフトの変数に任意の値を誘導する。one-hot 解は出てこない。
関係：EGI の定義の再掲＋応用。新しい Hall 型補題ではない。（本文は節単位でしか読んでいない。）

## 3. Itsykson–Sokolov（tree-like Res(⊕)／DPLL(⊕) の PHP 下界）【検索の要約】＋【原文】（Itsykson–Knop 経由）
- IS の原文（2014 年プレプリント splitting.pdf は 404、MFCS 2014 の Springer 版は閲覧制限、APAL 2020 版は未入手）→ **IS の定理 5.1 とその証明は開けず。定理番号の対応は未確認**。
- 代わりに Itsykson–Knop, "Hard satisfiable formulas for splittings by linear combinations"（ECCC TR17-117、https://eccc.weizmann.ac.il/report/2017/117/download と pdmi 版 https://logic.pdmi.ras.ru/~dmitrits/papers/dpllparity.pdf）を開いた【原文】。そこで補題 1 は「IS の論文で提案された補題」と明記。内容：PHP の変数 p_{i,j} 上の線形系が方程式 ≤ (n−1)/2 本で proper（同じ穴に 2 鳩なし）解をもてば、任意の鳩 i で長い節を満たす proper 解がある。証明は「1 の個数が最小の proper 解は 1 が ≤ k 個」という最小性の議論と、空き穴 k+1 個の列の従属性。Hall/Rado/マトロイドは出ない。
- 関係：別物。変数が (鳩,穴) 対で proper ＝穴の衝突回避が条件、ブロックごとの one-hot でも Hall でもない。rank 上界のみを使う。

## 4. 補足
- Byramji–Impagliazzo（arXiv:2511.20023）の公開本文は節の見出しまで確認（【原文】だが前半のみ）：safe 系と閉包を [EGI25] に帰属。Hall/Rado/matroid は見えた範囲に出ず。
- 未確認：EGI の STOC/SICOMP 版で定理番号が違う可能性。Welsh 1971 の原典は見ていない。

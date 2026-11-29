# 項目5：H1 の新規性の確認（第23版 addendum §3）

著者：avaava791。作成 2026-11-25 19:59 JST、Claude Code（Opus 5.5）。入力：sonnet 2 本の報告（sub/s1・s2/REPORT.md）。状態：完了（(a) は原文を開けず）

| 項目 | 結果 | 水準 |
|---|---|---|
| (a) Itsykson–Sokolov の原文 | **開けなかった**（著者のページの PDF は HTTP 404）。**本人が手で置く**。GOR の定理 3.1 は「cf. Itsykson and Sokolov」と書かれており、同じ「proper な解」の Prover–Delayer の議論 | 【原文】（GOR）／原文なし（IS） |
| (b) GOR arXiv:2404.08370 の extensible | 定理 3.1：φ が F に関して m-extensible（式が m 本未満の線形系で F-proper な解があれば、φ∖F のどの節も満たす F-proper な解がある）なら tree-like Res(⊕) の大きさ ≥ 2^m。PHP・Ordering・稠密な線形順序の例。**定理TL は GOR から直ちには出ない**：式 F が extensible であることの証明そのものが、定理TL の段1（補題S）〜段5（Hall ⇒ one-hot・すき間の補題）と同じ内容になる。GOR にはブロック・Hall/Rado・カウンタの扱いが無い。言い換えると、定理TL の段2・3（木と幅のゲーム）は GOR の定理 3.1 で置き換えられ、新しさは extensibility の証明（還元と one-hot の補題）にある | 【原文】（HTML v2、要約経由で逐語ではない） |
| (c) Braun arXiv:2609.23015 の一般の十分条件（定理 9.1） | 仮定は「次数 B で separated な（F の次数 B の帰結と交わらない）次数 ≤ k の多項式の空間 U」の存在で、最低限 F の PC の次数の下界が要る。Braun 自身が bit-PHP 以外で有用な例を知らないと書いている（注意 9.3）。F について未検証なので**決められない**。dag-like の先例にはなっていない | 【原文】 |
| (d) EGI（ECCC TR23-187）定理 3.1 との関係 | **特別な場合（実質同じ）**：ブロック和 β_i = 1 で各ブロックの最後の座標を消去すると、a(T) ≤ \|T\| ⇔ 消去後の系が EGI の意味で safe。EGI の (3)（各ブロックから 1 変数ずつ選んだ列が独立）から、選ばなかった座標を 0 にして消去した座標を戻すと one-hot の解になる。新しさは「β による消去で one-hot へ訳す」点だけで、核（Welsh–Rado）は EGI が先 | 【原文】（ECCC の初版。STOC・SICOMP 版は未確認） |

## 判定：**(N1) 維持**（範囲を絞る）
- 先例が見つからないまま残るのは (1) 桁上げのアフィンな代入による還元（＝式 F の extensibility の証明の核）と (3) カウンタつきの式の tree-like Res(⊕) の指数下界
- (2) Hall ⇒ one-hot は EGI 定理 3.1 の特別な場合（実質同じ）として書く。新しい主張にしない
- 原稿では、定理TL の段2・3 を GOR の定理 3.1（extensible ⇒ 2^m）で置き換えて書けるかを検討する価値がある（主張の比較がはっきりする）
- 未解決：Itsykson–Sokolov の原文（本人が置く）、Braun の条件が F に当てはまるか（F の PC の次数の下界の問題で、今回は判定できない）、ECCC TR26-316

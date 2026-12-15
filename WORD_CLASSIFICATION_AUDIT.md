# 語の分類と水準遷移の監査（Phase 07、優先度 C・D）

原典は凍結 v2.31 の notes/LEVELS_PREFIX_GRAMMAR.md、verifiers/verify_word_grammar.py、notes/S88.md、lib/core_d.py。Lean ファイルは EnzymeLoadingLean/Words.lean と Tails.lean。公理は標準 3 つのみ。

## 1. 定義（C1）

| 対象 | 定義 | 宣言 |
|---|---|---|
| 文字列（語） | 保存文字の番号の列 w(c)。段の種類は閉語で first, mid…, last、開始開放語で mid…, last | `tierType` |
| 状態経路 | 状態 s(c) の列で、各文字が s(c) → s(c+1) の保存成分（記号的に非零）を持つ。閉語は f（状態 1）から、開放語は水準 0 から、どちらも final（状態 19）へ | `StatePath` |
| 水準列 | ℓ(c) = 状態の水準 k + p + u。各段は字母 (種類, 入り水準, 出水準) の記号 | `LevelSeq`, `alphOf` |
| 連結 | 内部の切れ目（1 ≤ c ≤ T−1）に水準 0 も 3 もない（R0, R3 でない） | `R0`, `R3`, `Connected` |
| 跳ね返り | 最初でも最後でもない中間文字の 2 → 1 | `Bounce` |
| 上昇 | 最後でない文字の 1 → 2（段 r） | `Rise` |

文字列と状態経路は区別する。`levels_of_path` は状態経路から水準列を作る（各成分が字母の記号になる）。

## 2. 水準遷移（C2、Lemma S56）

保存文字 1,078 個の全成分についてカーネルで検査した（`s56_first`, `s56_mid`, `s56_last`）。

- 保存成分はすべて記号的に非零（`nonzeroOK`）。
- 単項式 vl から生成される文字のすべての成分は、水準 s を s + cols(vl) − 1 に移す（cols は 2 乗を 2 と数えた列数。ヒント 2,470 組すべて、`deltaOK`）。
- 下ブロック Lo = {水準 0, f} への成分は Lo からのみ来る。上ブロック Up = {g = (1,1,0;1,1,0), final} からの成分は Up へのみ行く。どちらも n ≥ 1, W ≥ 2n − 1 で厳密に正（`lo_up_pos`。代入 n = a+1, W = s+2a+1 の後、係数がすべて非負で定数項が正）。
- **記号的零と数値的零の区別:** 分類は記号的な成分（文字に載っているかどうか）だけを使う。値が正であることは Lo/Up の成分についてのみ証明した。
- 字母（`alph_ok`、両方向）: first {(1,0),(1,1),(1,2),(1,3)}、mid 13 記号（(2,1) を含む）、last {(0,3),(1,3),(2,3),(3,3)}。
- S61, S62 の個別の主張は今回は形式化していない（NOT-RUN）。

## 3. 分類（C3）

自動機械は使わず、任意長の水準列について帰納法で直接証明した（C4 の自動機械と実際の語の対応は不要になる）。

- `mono_levels`: 連結で跳ね返りのない語では、内部の水準は 1 または 2 で、減らない。
- `rise_unique`: そのような語の上昇は高々 1 つ（負例 X10: 跳ね返りを許すと 1,2,1,2,3 で上昇が 2 つ）。
- `closed_classification`（T ≥ 4、L = T − 1 を最終段の番号とする）: R0 / R3 / 連結で跳ね返りあり（S98）/ 連結で跳ね返りなしかつ「上昇なし（S137）・段 0 で上昇（S139）・1 ≤ r ≤ L−3 で上昇（S135）・段 L−2（S91/92）・段 L−1（S88）」のいずれか。
- `norise_level1`: 上昇なしなら内部の水準はすべて 1（S137 の仮定）。
- `closed_short_or_long`: 閉語は T = 2, 3（S150）か T ≥ 4。
- `open_classification`（開始開放語）: R0 / R3 / 跳ね返り / T = 1（S150）/ 最初の文字が 0 → 1（S149）または 0 → 2 で跳ね返りなし（S140）。
- **Z07 の維持:** `word_ratio` は単一変数クラスの外では使わない。中間文字には非 U 状態から U 状態への成分を持つものがある（負例 X08）。
- 負例 X09: 連結な閉語には上昇するものがある（1,2,2,2,3）。

## 4. S88 内部の分解（C5）と生成元テール（D）

- 上昇生成元（2 列の中間生成元で、水準 1 → 2 の成分を持つ）は 144 個、最終列（最終生成元で水準 2 → final の成分を持つ）は 33 個（`rise_count`, `lastcol_count`）。
- テール t_x = Σ_{m 水準 2} R_i(x, m)|_{n=b} · E_j(m, final)|_{n=c}（x は水準 1 の 9 状態）。ゲージ D は D(m)² = 1、水準 1 で D = 1 なので消える。U 部分は (t_f, t_e1, t_e2) で、変数 (a, b, c, W) の多項式（`tailAt`, `uPart`）。
- **U001** の U 部分は (mid-028, last-168) のテールの U 部分に等しい（`U001_tail`, `U001_tail_eval`、Phase 01 の `uKey` そのものと一致）。
- **44 件**（Phase 05 の `batch44_actual_C1` の対象）すべてについて、上昇生成元と最終列の組を明示し、U 部分の多項式としての一致をカーネルで確認した（`batch44_tail`。GENERATOR_TAIL_ALIGNMENT.tsv）。
- 個数 3,792（非零の積）、2,907（相異なるテール）、1,716（相異なる非零の U 部分。零の U 部分を含めると 1,717）、1,178（相異なる K 行 = P 行の鏡像）は、Phase 07 で DB だけから Python（sympy）で再計算して一致した。Lean ではこれらの個数を検査していない（PARTIAL）。
- U, K/P, 頂点型, 第 1 族, 零への分解（C5）は、U 部分の抽出まで。K/P 行の一般補題、32 頂点型、24 件の第 1 族は NOT-RUN。

## 5. 判定

| 判定項目 | 判定 |
|---|---|
| WORD-DEFINITION | PASS |
| LEVEL-TRANSITION-COVERAGE | PASS（S56 の (1)〜(3)。S61, S62 は NOT-RUN） |
| CONNECTED-WORD-CLASSIFICATION | PASS（閉語 T ≥ 4、T = 2,3、開始開放語。任意長） |
| S61-S62 | NOT-RUN |
| S82-DECOMPOSITION | PARTIAL（U 部分の抽出と U001・44 件の接続のみ） |
| GENERATOR-TAIL-ALIGNMENT | PARTIAL（144 / 33 は Lean。3,792 / 2,907 / 1,716 / 1,178 は Python 再計算のみ） |
| U001-TAIL-CONNECTION | PASS |
| BATCH44-TAIL-CONNECTION | PASS |
| LEVEL3B-COVERAGE | PARTIAL（文字の導出と DB の一致は完了。語のクラスを (C1) の対象に写す部分は 45 件のみ） |
| LEVEL3C-DETERMINANT-LINK | NOT-RUN（転送の積と元の行列式の一致） |

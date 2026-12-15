# 転送文字の完全性の監査（Phase 06）

すべてカーネルで検査済み、公理は propext、Classical.choice、Quot.sound のみ（axiom_audit.log）。原典は凍結 v2.31 の notes/EXTERIOR_TRANSFER_THEOREM.md、TRANSFER_SIGN_GAUGE.md、S64_STEP.md、lib/core_d.py、research/TIER_LETTER_DATABASE.json（SHA-256 02911ba3e2ad9b48946b9ee551150cfd6dc67a13fe57a3beab779fb06845c0ca）。

## 1. 20 状態の定義（A2、Transfer20.lean）

| 内容 | 宣言 |
|---|---|
| 状態 e_I ⊗ e_J（I ⊆ {U_t, K, P}、J ⊆ {P_t, z_K, z_P}、\|I\| = \|J\|）。ビットは (k,p,u; z_k,z_p,pi) で、番号は DB の順 | `stateList`, `stateBits` |
| 状態は相異なる | `stateBits_injective` |
| 法則側と行側の次数が等しい | `degrees_equal` |
| 次数の等しいビット列はすべて状態になる（20 状態で全部） | `states_complete` |
| level 0〜3 の個数は 1, 9, 9, 1 | `level_counts` |
| 初期状態 f = (0,0,1; 0,0,1)、終端状態 (1,1,1; 1,1,1)、U 状態 f, e1, e2 | `initial`, `final`, `isU`, `isU_spec` |

## 2. 局所外積（A3）

- 局所基底は prev < cur < K < P（行側は prev < cur < z_K < z_P）。
- 刃の外積 e_I ∧ e_J = wedgeSign(I, J)·e_{I∪J} を定義した。wedgeSign は反転数で、Lemma S52 の符号と同じ量である。
- 4 元基底の全部分集合について、次をカーネルで検査した（`decide`）。
  - e_i ∧ e_i = 0（`wedge_self`）。
  - 次数付き反対称性（`wedge_antisymm`）。
  - 結合律（`wedge_assoc`）。
  - 単位元（`wedge_unit`）。
  - 先頭元 prev の contraction は符号を生まない（`contract_leading`）。
- 係数関数への双線形な延長（`wedge`）と、基底刃での値（`wedge_blade`）も示した。
- **未完の点**：Mathlib の `ExteriorAlgebra` と同型であることは証明していない（普遍性による同一視）。LOCAL-EXTERIOR-SOUNDNESS を PARTIAL とした理由はここにある。

## 3. 符号ゲージ（A4）

- D(s) = (−1)^((j−1)(u+pi)) を定義した。
- D = −1 になるのは 4 状態だけ（`gauge_minus`）。level 1、初期状態、終端状態では D = 1（`gauge_level1`, `gauge_ends`）。
- 共役 D M D は積と両立する（`conj_mul`、語では `conj_word`）。
- 端点に残る因子を示した。
  - 成分 (a, b) は D(a)·D(b) 倍になる（`word_entry`）。
  - 完全語は一致する（`full_word`）。
  - 接頭語は D(s) 倍になる（`prefix_word`）。
- U・K・P ブロック（level 1）は規約に依らない（`level1_entry`）。
- 反証テスト：Z02（ゲージを省くと接頭語の値が変わる）、Z03（可換性は偽）、Z04（先頭以外の contraction には符号がある）。

## 4. H₀ と 37 文字の導出（B1〜B3、Derivation.lean）

DB の全 1,078 文字（20 状態の成分、(n, W) の整数係数多項式）を Lean に転記した（TierDBData.lean、converter/tierdb_to_lean.py、F5/F6 で凍結 ZIP と照合）。以下はすべて (n, W) の多項式恒等式としてカーネルで検査しており、任意の n, W で成り立つ。

| 内容 | 宣言 |
|---|---|
| 初段の 79 文字について：f から U 状態への行は 0 か、(1, p)（p は H₀ の 9 点のどれか）。9 点はすべて現れる。点は記号的候補で、相異なることは仮定していない（Finset） | `first_ok` |
| 中間段の 728 文字について：U→U ブロックは 0 か、37 写像のどれかのブロック（第 1 行 (1, a, b)、対角 (g, g)、他は 0）。後者の文字には非 U 状態から U 状態への成分がない。37 写像はすべて現れる | `mid_ok` |
| ブロックから写像への抽出：y ↦ g·y + v（任意の n, W） | `dataMatch_sound` |
| 必要な文字の欠落、H₀ の点の欠落、非 U からの流入（クラス制限の必要性）の反証 | Z05, Z06, Z07 |

## 5. 到達集合の対応（B4、B5）

- **到達集合の定義**（`Horig`）：初段の U 行（f 成分 1）から始め、各段でその段のサイズ n_{t+1} の文字の U ブロックを掛ける。W は任意である。
- **集合として等しい**（`Horig_eq`）：Horig n W t = Ht n t が、任意の t で成り立つ（Phase 05 の到達集合）。包含でも凸包でもなく、集合の等式である。
- **20 状態の積との対応**（`word_ratio`、`rowR_eq`、`row_step`）：単一変数クラスの語（U ブロックが非零の文字だけからなる語）について、20 状態の行列積の初期行は f 成分が 1 で、U 比は Horig に属する。
- **到達水準 3a**：`U001_level3a` と `batch44_level3a`（Level3a.lean）は、元の 20 状態の文字から得た U 比の支持関数 hO について、実経路の (C1) を示す。

## 6. 残っている完全性の問題

1. **DB の導出**：DB の文字がネットワークの局所単項式から外積転送で得られること（lib/letters.py、verify_letter_algebra.py）は、Lean では形式化していない。水準 3c の一部である。
2. **クラスの分解**：語の全体が、単一変数クラスと他のクラス（rise、dead、K/P、vertex）に分かれること（Lemma S61/S62 の分類、S82 の分解）。今回示したのは、単一変数クラスの U 比が Horig であることまでで、他のクラスの寄与は含まれていない（反証 Z07 のとおり、一般の語では U 比は自律しない）。
3. **位置領域の hull vertex**（POSITION_HULL_LEMMA）と、一般カーネル還元・行列式展開との接続（水準 3b・3c）。

## Phase 07 の追加（2026-12-15）

- **局所文字の独立導出:** 列テンプレートから Lean で文字を生成し（`EL.LGen`）、全 398 局所単項式について保存文字 1,078 個と双方向に一致することをカーネルで確認した（`forward_coverage`, `reverse_coverage`, `letEq_sound`）。Phase 06 で PARTIAL だった「DB の導出（水準 3b）」の文字の部分はこれで閉じた（LOCAL_LETTER_DERIVATION_AUDIT.md）。
- **符号:** 生成器の楔の符号は `wedgeSign` と全場合で一致（`sgn_eq_wedgeSign`, `msgn_eq_wedgeSign`）。
- **LOCAL-EXTERIOR-SOUNDNESS:** なお PARTIAL。Mathlib の ExteriorAlgebra との同型、または小行列式との一般的な一致は未証明。
- **水準と語:** Lemma S56 の (1)〜(3) と語の分類を任意長で証明した（WORD_CLASSIFICATION_AUDIT.md）。
- **未了:** 転送の積と元の行列式の一致（水準 3c）、ORIGINAL-TRANSFER-COMPLETENESS の行列式側。

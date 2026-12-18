# 実現可能性報告 Phase 11 — 乗数付き低次元証明と S88 の残存義務の縮約（2026-12-16）

- ブランチ：lean-phase11（lean-phase10 の 293a067 から派生）。
- v2.31、main、タグ、Zenodo は変更していない。

## 1. 要約

1. **残存集合の完全性（優先度 A）**
   - 1 本のラベル表と線形走査による照合だけで、カーネルで次を保証した（`EL.RemSet`）。
     - 残存 359 類の正確な所属
     - 件数：base 317、split 8、base4 2、vertex 32
     - 認証済み 1,333 類に重複がないこと
     - 分割としての完全性
   - 探索コードは、リポジトリの Lean データから入力を決定的に読む形に改めた。
2. **数学的な縮約（優先度 B）**
   - Phase 10 の sided 上界は粗すぎて、残存 317 類はすべて緩和領域内に負の点を持っていた。
   - 8 ピース上界は「成分の符号と大小の条件 g ≥ 0 のもとで」成り立つ。このため、乗数形式 D·p = r + Σλ·Πg が自然に当てはまる。
   - 実経路の新しい制約を 4 つ証明した：2Z ≥ Π、X − Π ≥ 1、偶奇ごとの z ≥ bL、奇数での W_link 強化。
   - これらを使い、変数 5 個のまま領域を強化した。
   - 健全性は `certOK_sound` から `C1U_of_uM` まで証明した。仮定は増えていない。
3. **適用（優先度 C・D）**
   - 限定試験：9 類中 8 類で証明書が揃った（U001 は 44 件で認証済み）。
   - その後、残存 base 317 類を探索した。
     - 厳密な有理数証明書：309 類
     - カーネル認証：309 類（31 チャンク、合計 CPU 368 秒）
   - hU は 359 類から 50 類に減った（`remaining_hU11`）。
   - 乗数なし・非 crude の 129 類はすべて閉じた。乗数ありは 180 / 188 類。
4. **閉じなかった類**
   - base 8 類：5 変数への射影では情報が足りない。元の 7 変数領域の標本では負の点がない。
   - split・base4・vertex：7 変数領域でも、8 ピース上界に対する負の点がある。上界の精密化が必要。
   - 第 1 族と vertex の鎖分解は NOT-RUN。

## 2. 判定一覧

| 項目 | 判定 | 根拠 |
|---|---|---|
| REMAINING-SET-EXACTNESS | PASS | `rem_iff`、`cover` |
| REMAINING-COUNT-359 | PASS | `rem_len` |
| REMAINING-BASE-317 | PASS | `rem_kinds` |
| CERTIFIED-SET-NODUP | PASS | `cert_len`、`cert_nodup`、`idsM_facts` |
| EXPLORATION-REPRODUCIBILITY | PASS | `converter/leandata.py`（1,716 類が一致）。一時ファイルへの依存を除いた |
| MULTIPLIER-SIGN-SOUNDNESS | PASS | `certOK` の規約。否定例 S01 |
| MULTIPLIER-CERTIFICATE-SOUNDNESS | PASS | `certOK_sound`。fail-closed は S02〜S06 |
| DOMAIN-CONSTRAINT-SOUNDNESS | PASS | `Zhalf`、`Xq_one`、`bL_even`、`bL_odd`、`W_link_odd`（DOMAIN_CONSTRAINT_AUDIT.md） |
| REFINED-SUPPORT-BOUND | PASS | 8 ピースの多項式化 `pbP_eval`（16 ケース） |
| RATIONAL-RECONSTRUCTION | PASS | LP の候補 309 類はすべて厳密な有理数に再構成できた（失敗 0、最大分母 741） |
| U-MULTIPLIER-PILOT | PASS | `pilot_m`（8 類）。U001 は不完全（記録のみ） |
| C1U-MULTIPLIER-CONNECTION | PASS | `C1U_of_uM` |
| PERFORMANCE-ASSESSMENT | PASS | 探索 0.33 s/類、カーネル 1.2 s/類（CPU） |
| BASE-MULTIPLIER-188 | PARTIAL | 180 / 188 |
| BASE-NONCRUDE-129 | PASS | 129 / 129 |
| BASE-REMAINING-CLOSURE | PARTIAL | 309 / 317 |
| SPLIT-DOMAIN-COVERAGE | NOT-RUN | — |
| SPLIT-C1U-8 | NOT-RUN | 乗数付き方式の試験では閉じない（診断済み） |
| BASE4-DOMAIN | NOT-RUN | — |
| BASE4-C1U-2 | NOT-RUN | 同上 |
| INTEGER-PATH-ASSEMBLY | NOT-RUN | 新しい制約はどれも整数性を使わない |
| FIRST-FAMILY-MAP-240 | NOT-RUN | — |
| FIRST-FAMILY-ALIVE | NOT-RUN | — |
| FIRST-FAMILY-DEAD | NOT-RUN | — |
| FIRST-FAMILY-FREE-PART | NOT-RUN | — |
| FIRST-FAMILY-COMPENSATION-24 | NOT-RUN | — |
| VERTEX-CHAIN-LEMMA | NOT-RUN | — |
| VERTEX-STOP-COVERAGE | NOT-RUN | — |
| VERTEX-C1U-32 | NOT-RUN | 乗数付きの試験では不能なケースが 62 |
| HU-REMAINING | PARTIAL | `remaining_hU11`：359 → 50 類 |
| HFF-REMAINING | NOT-RUN | 24 類で変化なし |
| S88-STORED-TRANSFER | 継承PASS（条件付き） | `S88_assembly` |
| S88-GENERAL-TRANSFER | 継承PASS（条件付き） | `S88_general`、`S88_letterAt` |
| LEVEL3C | NOT-RUN | — |
| S88-FULL | FAIL（未到達） | hU 50、hFF 24、水準 3c が残る |
| S151-FORMALIZATION | NOT-RUN | — |
| THEOREM25-FORMALIZATION | NOT-RUN | — |
| BASELINE-INTEGRITY | PASS | §5 |
| NEGATIVE-TESTS | PASS | 既存 115 件 + 新規 13 件 |
| UNIQUE-TEST-IDS | PASS | `run_tests.sh` で自動検査し、重複は fail-closed |
| AXIOM-AUDIT | PASS | Phase 03〜11 の 510 宣言（新規 80）。標準 3 公理の部分集合のみ |
| FORMALIZATION-MAP-AUDIT | PASS | 台帳を更新 |
| REPRODUCIBILITY | PASS | `bash tests/run_phase11.sh` |
| RESOURCE-ASSESSMENT | PASS | 最大 5.1 GB。重い Lean 処理は 1 つずつ。メモリ不足は 1 件（並行した Python の標本）で、繰り返していない |
| PHASE12-READINESS | PASS | §6 |
| PHASE11-COMPLETE | PARTIAL | 必須の 1〜4 は完了。E〜G は NOT-RUN |

## 3. 件数の区別（既存 1,333 類との重複は除く）

| 区分 | 件数 |
|---|---|
| 探索した類 | 317 |
| LP の候補 | 309 |
| 厳密な有理数証明書 | 309 |
| カーネル通過 | 309 |
| C1U に接続 | 309 |
| 新規認証 | 309 |
| 累積の C1U | 1,642（base 1,642 / 1,650） |
| 残存 hU | 50（base 8、split 8、base4 2、vertex 32） |
| 補償済みの第 1 族 | 0 |
| 残存 hFF | 24 |

**経路別（各類で最も難しいケース）**

| 経路 | 類数 |
|---|---|
| 乗数なし（8 ピース上界と強化領域だけ） | 13 |
| 定数乗数 | 4 |
| 1 次の乗数 | 70 |
| 2 次の乗数 | 44 |
| 3 次の乗数 | 137 |
| 制約の積 | 41 |

U-CONE-LEMMA と v2.31 証明書の再利用は使わなかった。

## 4. 後続の証明への再利用可能性

| 証明 | 評価 |
|---|---|
| S90〜S92（切断 L−3 での U 部分と、48 個の結合テール） | 同じ構造（支持関数 h_{L−3}、ピース上界、(C1)）。切断を 1 段ずらせば、検証器 `certOK_sound` と領域制約の類似物がそのまま使える見込み |
| S136〜S139（接頭辞の支持関数の値） | `Zhalf`、`Xq_one` と 8 ピースの多項式化 `pbP` を再利用できる |
| S135 | 大規模な CPU 時間を要した検証を、低次元化で短縮できる候補 |
| S149 | 一般文字への転送（Phase 10）と組み合わせて構造を再利用できる |

いずれも評価の段階で、実装はしていない。

## 5. 基準の完全性

| 項目 | 値 |
|---|---|
| Phase 10 の ZIP | b196a80e…6567（一致） |
| v2.31 のコード ZIP | f971dd7f…f202（一致） |
| main とタグ v2.31 | 3e68c6e（変更なし） |

Phase 10 までの宣言は変更していない。ルートの取り込みだけを追加した。

## 6. Phase 12 の提案

**提案：先に S88 を閉じる**（水準 3c と H1 はその後）。残る義務は小さく、場所も特定できている。

1. **base 8 類**
   - 不能な 10 ケースだけ、既存の 7 変数検証器（S88Fast の `fast_C1`）で認証する、混合方式を採る。
   - 7 変数領域の標本では負の点がない。
2. **split 8・base4 2 類**
   - 27 部分領域と base4 条件で支持関数を精密化してから、乗数検証器にかける。
   - 不能なのは 20 ケース。
3. **vertex 32 類**：VERTEX.md の鎖分解で取り組む。不能なのは 62 ケース。
4. **第 1 族 24 類**：補償の不等式に `certOK_sound` を流用する。

**資源の見込み**：既存の実測値（1 類あたりカーネル約 1〜5 秒）から、合計は数十分の規模と見込む。

## 7. 再現

```
lake exe cache get
bash tests/run_phase11.sh
cat tests/phase11_progress.log
# 探索（任意。Python の結果は前提にしない）
python3 -I converter/gen_remset.py . EnzymeLoadingLean/RemSetData.lean
python3 -I converter/ulowm_search.py . certs/ulowm_certs.json remaining-base
python3 -I converter/gen_ulowm_lean.py certs/ulowm_certs.json . "" 10
```

## 8. Phase 11 継続分（2026-12-18）

同じブランチ lean-phase11 の上で、残項目を進めた。

### 8.1 結果

1. **base の最後の 8 類**
   - 閾値形式 z ≥ b0、z ≥ bL2 は n(m+1)、n₀ を個別に含む。
   - n₀/(n₀+1) ≥ 1/2 と a/(a+1) ≥ 1/2 だけを使って、これを切断量の線形制約に直した（`b0_even`、`b0_odd`、`bL2_cut`）。
   - 制約リストを拡張した検証器（`C1U_of_uM2`）で 8 類を認証した。これで **base 1,650 類すべての C1U が揃った**。
   - 7 変数の検証器は使わずに済んだ。
2. **split 8 類**
   - b, c ∈ {1, 2, ≥3} の 9 つの整数部分領域で、それぞれ証明書を得た。
   - 結論は `C1U_split`：正の整数の大きさの全経路で C1U が成り立つ。
   - 整数への特殊化が必要なのはこの部分だけで、`S88_letterAt` の整数条件と整合する。
3. **base4 2 類**
   - 原典の T ≥ 4 条件を X − Π ≥ 21、2Z − Π ≥ 20（t ≥ 5）として証明した。
   - 結論は `C1U_base4`：m ≥ 4 で C1U が成り立つ。
   - m ≤ 3 は短い経路の義務として残す。v2.31 も base4 を T ≥ 4 でしか認証していない。
4. **hU の縮約**
   - 実数経路（`remaining_hU12`）：42 類。
   - 整数経路（`remaining_hU13`）：vertex 32 類（全 m）と、base4 2 類（m ≤ 3 のみ）。
5. **vertex と第 1 族**
   - 着手前の評価として、両者に共通の基盤（h の正確な鎖分解と、追加の最終形式 Q_{L+1}）が必要と判断した（NOT-RUN）。

### 8.2 判定の更新（変わった項目のみ）

| 項目 | 判定 | 根拠 |
|---|---|---|
| DOMAIN-CONSTRAINT-SOUNDNESS | PASS | 追加：`b0_even`、`b0_odd`、`bL2_cut`、`Xq_21`、`F_20` |
| BASE-MULTIPLIER-188 | PASS | 188 / 188 |
| BASE-REMAINING-CLOSURE | PASS | 317 / 317（base 全 1,650 類） |
| SPLIT-DOMAIN-COVERAGE | PASS | `split_fit`（9 つの整数部分領域。a についての分割は不要） |
| SPLIT-C1U-8 | PASS | `C1U_split`（整数経路） |
| BASE4-DOMAIN | PASS | `Xq_21`、`F_20`（T ≥ 4 ⇔ m ≥ 4） |
| BASE4-C1U-2 | PARTIAL | m ≥ 4 は証明済み。m ≤ 3 は短い経路の義務 |
| INTEGER-PATH-ASSEMBLY | PASS | `remaining_hU13`（整数経路）。否定例 G02 |
| HU-REMAINING | PARTIAL | 359 → 42（実数経路）。整数経路では vertex 32 と base4 2（m ≤ 3） |
| NEGATIVE-TESTS | PASS | 新規 6 件（G01〜G04、H01、H02）を含む |
| AXIOM-AUDIT | PASS | AxiomAudit11b（41 宣言）を追加 |
| PHASE11-COMPLETE | PARTIAL | A〜E は完了（base4 は m ≥ 4 まで）。F・G は NOT-RUN |

FIRST-FAMILY-* と VERTEX-* は NOT-RUN のままで、着手前の評価だけを行った（VERTEX_CHAIN_AUDIT.md、FIRST_FAMILY_COMPENSATION_AUDIT.md）。

### 8.3 件数

| 区分 | 件数 |
|---|---|
| 新規 C1U | base 8、split 8（整数経路）、base4 2（m ≥ 4） |
| 累積 C1U | base 1,650、split 8、base4 2（条件付き） |
| 残存 hU | vertex 32、base4 2（m ≤ 3） |
| 残存 hFF | 24 |

### 8.4 Phase 12 の提案（更新）

1. **共通基盤**：Lemma S64 の文字ごとの漸化式から、h の正確な鎖分解（最上位の非運搬文字、運搬鎖）を形式化する。偶数 T の追加の最終形式 Q_{L+1}（n₁ を個別に扱う slice）も入れる。
2. **適用**：この基盤を使い、vertex 32 類（2,976 不等式）と第 1 族の死経路を、乗数検証器（`certOK_sound`）で認証する。第 1 族の生存経路は、K/P の下界（Phase 09）と組み合わせる。
3. **短い経路**：base4 の m ≤ 3 は、短い経路の命題（S150）の側で扱う。

その後、水準 3c と H1 に進む。


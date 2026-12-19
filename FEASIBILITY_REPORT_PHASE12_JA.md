# Phase 12 報告（優先度8 Lean 形式化、2026-12-19）

## 1. 結論

- vertex 型 32 類と base4 2 類（計 34 類）の (C1) を、h の正確な鎖分解によって Lean で証明した。
  - 実経路（大きさ ≥ 1 の実数）、W ≥ W*、すべての m（短い経路 m = 0〜3 を含む）で成り立つ（`EL.Vx.C1U_vx34`）。
- これにより、S88 の統合定理の仮定 (hU) は、第 1 族を除くすべての U 類で閉じた（`EL.Vx.remaining_hU14`、整数経路）。
  - 整数経路という条件は split 8 類（Phase 11 継続分）から来ている。
- 残る仮定は (hFF)（第 1 族 24 類の補償）だけである。水準 3c と H1 は未着手。
- 使用した公理は標準 3 公理（propext、Classical.choice、Quot.sound）だけである。sorry、admit、独自公理、native_decide、ofReduceBool は使っていない。

## 2. 数学的な構成

### 2.1 鎖分解（`EL.Chain`、Chain.lean）

- 運搬文字は、比 −(n + 1) の文字 6、7（C0:10/00、C0:10/01）である。
- 向きの符号が逆の u（u₁u₂ ≤ 0）では、2 つの運搬文字の寄与の最大値は (n + 1) h_t(−u) + n·max(−u₁, −u₂) になる（`carrier_K`）。
- Lemma S64（`hT_succ`）から、h_t(u) ≤ B_t(u) を得た（`chain_le`）。ここで B₀ = h₀ であり、B_{t+1}(u) は「非運搬文字の寄与 NC_t(u)」と「運搬の続き」の大きい方である。
- B_t(u) は、ある停止段 τ ≤ t の値 C_τ^t(u) で上から押さえられる（`chain_stop`）。

### 2.2 閉形式と連結（Chain2.lean）

- 区間 (τ, t] の量 Λ、E_p、E_q を漸化式で定義した（`seg`）。望遠和 Λ = 1 + E_p + E_q（`seg_tel`）と、区間の長さの偶奇による不等式を示した。
- 閉形式：C_τ^t(u) = Λ·C_τ^τ(σu) + negPart(u)·E_p + posPart(u)·E_q。ここで σ = (−1)^{t−τ}（`Cst_closed`）。
- Π、X − Π、Z の区間連結（`concat`）。

### 2.3 停止段の変数と Theorem 25 の形式（VxSem1.lean）

1 ≤ τ ≤ m について、次を示した。

- 前置部の和 R0、R1（Ppre = 1 + R0 + R1）と区間の和 E1、E2（Λ = 1 + E1 + E2）。
- 切断量 Π_{1..m}、S₀、S₁ の分解（`Pim_tau`、`S0r_tau`、`S1r_tau`）。
- d_τ = R0 + [τ 奇]。β_τ と δ_τ の停止段変数による表示（`beta_tau`、`delta_tau`）。
- 偶数 T の追加の最終形式の、τ = 1 の slice での表示（`betaExtra_tau1`、`deltaExtra_tau1`）。
- 鎖の区間量と重み付き和の一致（`seg_eq`、`seg_cut`）。

### 2.4 領域の制約（VxSem2.lean）

- 切断の形式（Q_{L−1}、Q_L、β_{L−1}、β_{L−2}、β₀、β_L）は、W ≥ W* から非負になる（`cutG_nonneg`）。
- 停止段の形式 Q_τ、z ≥ β_τ と、追加形式 Q_x、z ≥ β_x も非負になる（`gD_nonneg`）。
- 領域 U と領域 D の評価点は非負である（`xU_nonneg`、`xD_nonneg`）。
  - slice τ = 1（E1 ≥ 1）と slice τ ≥ 3 奇（R0 ≥ 2、R1 ≥ 1、E1 ≥ 1）を含む。

### 2.5 停止値の上界（VxSem3.lean）

- 文字の寄与 K の上界（`K_le_letB`）：PREM-SIDED（`piece_bound`）を 1 段下で使う。
- τ = 1 では正確な h₀ を使う（`K_le_letH0`）。
- 支配関係：同じ乗数で、符号の型に関して offset が支配される文字（`K_dom`）と、H₀ の点（`ip_pt_dom`）。

### 2.6 組み立て（VxSem4.lean、VxSem5.lean、VxClass.lean、VxM0.lean、VxAll.lean）

- 被覆の検査 `coverOK`：各停止段で、すべての非運搬文字が認証済みの文字に支配され、すべての H₀ の点が認証済みの点に支配されること。
- 3 種の停止段（τ = m + 1、τ = 0、1 ≤ τ ≤ m）を `stopL2`、`stop0`、`stopTau` で示した。鍵ごとの上界は `key_bound`（m ≥ 1）である。
- m = 0 では、停止段 τ = 1、0 と、L = 3 での追加形式を使う（`key_bound0`）。
- 類ごとの定理（`C1U_of_vx`、`C1U_of_vx0`）では、16 個の鍵それぞれについて、Phase 11 の乗数証明書か鎖の証明書のどちらかがあることを確かめる。

## 3. v2.31 との違い（z を自由変数にした理由）

- v2.31 の VERTEX.md は、z = β_{L−1} + w と置いて係数を非負にしていた。この形では、1 つの不等式の多項式が約 9,000 項（10 変数、14 次）になり、カーネル検査には重すぎた。
- 本 Phase では z = W + 1 を変数のまま残し、形式は制約（Q 形式、z − β、z(z − β)）としてだけ入れた。その結果、多項式は最大 625 項（8 次）になった。
- この形では T ≥ 4 の定数（S₀ ≥ 10 など）を使わずに、すべての m で証明書が得られた。
  - m ≥ 1 では、追加の制約として S₀ ≥ 1 を領域 U に入れた（Xq_one）。base4 の奇数 T の停止段 τ = 0 でだけ必要になった。
- 停止文字の枝刈りは、v2.31 と同じく支配関係によって行う。Lean 側では支配関係そのものを検査する（`domBy`、`pdom`）。

## 4. 証明書と検査

| 項目 | 件数 |
|---|---|
| 対象の類 | 34（vertex 32、base4 2） |
| 鎖の証明書が必要な鍵 | m ≥ 1：66、m = 0：56（par = true の鍵だけ） |
| 不等式（m ≥ 1） | 1,336（領域 U 116、D1 280、D 一般 380、D slice τ=1 280、D slice τ≥3 280） |
| 不等式（m = 0） | 336（領域 U0） |
| 残りの鍵 | Phase 11 の乗数証明書 478 件（certs/ulowm_rest50.json）を再利用 |

- 探索：converter/vx_search.py、converter/vx0_search.py（LP は候補を出すだけで、厳密な有理数で再検算する）。
- 検査：Lean カーネル（`decide +kernel`）。宣言は「鍵ごと」または「項目ごと」に分けた（1 つの類をまとめて検査すると、メモリ不足で落ちた）。
- 所要時間：VxCheck の 1 ファイル（2 類）で 282〜646 秒、メモリの最大は約 5.1 GB。17 ファイルで約 2.5 時間。

## 5. 判定

| 判定項目 | 判定 |
|---|---|
| VERTEX-CHAIN-LEMMA | PROVEN（`chain_le`、`chain_stop`、`Cst_closed`） |
| VERTEX-STOP-COVERAGE | PROVEN（`coverOK`、`stopL2`、`stop0`、`stopTau`） |
| VERTEX-EXTRA-FORM | PROVEN（`betaExtra_tau1`、`gD_nonneg`、`betaExtra_m0`） |
| VERTEX-CERTIFICATION-32 | PROVEN（全 m、実経路） |
| BASE4-SHORT (m ≤ 3) | PROVEN（鎖分解で全 m） |
| HU-CLOSED | PROVEN（`remaining_hU14`、整数経路） |
| FIRST-FAMILY-24 (hFF) | NOT-RUN |
| LEVEL3C、H1 | NOT-RUN |

## 6. 試験

- negative12（decide-false）4 件：空の被覆、支配関係の逆、点の支配関係の逆、同符号の鍵。
- refute12 3 件：m = 0 で S₀ ≥ 1 は成り立たない、slice τ = 1 には τ < m が必要、negPart は同符号で負になる。
- positive12 3 件：類 172 の (C1)、base4 186 の m = 0、`remaining_hU14` と `chain_le` の型。
- 公理の監査：audit/AxiomAudit12.lean。
- 実行結果は §8 のとおり。

## 7. 次の段階

1. 第 1 族 24 類（hFF）：
   - 生存経路は s_f − h_{L−2}(−s_U) + E_K − |s_c| ≥ 0 で、8 ピースと S88-KTERM を使う。
   - 死経路は死んだ hull の支持関数 G で扱う。本 Phase の鎖分解を、停止文字 X、uT と死んだ初手点に制限して使う。
   - f = 0 の経路は Λk₁ ≥ 0、Λq₂ ≥ 0 で扱う。
2. 水準 3c（20 状態の転送から網の行列式へ）、H1。

## 8. 実行結果

| 項目 | 結果 |
|---|---|
| 全体のビルド（lake build） | エラー 0 |
| VxCheck0〜16 のカーネル検査 | すべて成功。1 ファイル 282〜646 秒、メモリの最大 5.06 GB |
| VxD0m0〜4（m = 0） | すべて成功。1 ファイル約 70 秒 |
| 公理の監査（Phase 03〜12） | 標準 3 公理 550 件、公理なし 19 件、sorryAx・ofReduceBool 0 件 |
| AxiomAudit12（本 Phase の 49 宣言） | 49 件すべて標準 3 公理のみ |
| 試験（tests/run_phase12.sh） | 145 件すべて PASS（試験 ID の一意性を含む） |
| 判定 | phase12 overall: PASS |

途中で作業環境が 2 回再起動し、ビルドが止まった。止まった時点から再開し、すべて完了した。

# vertex 32 件の鎖分解（Phase 09、優先度 F）

## 状態

NOT-RUN。

- vertex 型の 32 U 類は、統合定理の仮定 (hU) の一部として残っている（`remaining_hU`）。
- 基準とする原典は v2.31 の VERTEX.md である（旧 S81 ではない）。
- 次の項目は Phase 10 以降の課題である。
  - 運搬鎖（比 −(n+1)）
  - 停止位置の被覆
  - τ = 0, 1 の場合分け
  - 偶数 T の追加形式 Q_{L+1}

## 判定

| 判定項目 | 判定 |
|---|---|
| VERTEX-CHAIN-LEMMA | NOT-RUN |
| VERTEX-STOP-COVERAGE | NOT-RUN |
| VERTEX-CERTIFICATION-32 | NOT-RUN |

## Phase 10 の追記

vertex 32 類の鎖補題、停止位置 τ = 0、1、≥ 3 の被覆、Q_{L+1} は NOT-RUN。

低次元検査では 32 類すべてが不合格だった（Python 探索）。

## Phase 11 の追記

**乗数付き低次元検証器での試験**
- 32 類すべてで、2〜4 ケースの LP が不能だった。合計 62 ケース。
- 元の 7 変数領域の標本（類 172）でも、8 ピース上界に対する負の点が見つかった。
- これは、VERTEX.md の鎖分解（停止位置別の評価と、片側の支持関数上界）が必要だという判断と合っている。

鎖補題、停止位置の被覆、2,976 不等式は NOT-RUN。

## Phase 11 継続分（2026-12-18）：着手前の評価

VERTEX.md によると、vertex 32 類は 8 ピース上界では閉じない（7 変数領域でも負の点がある）。次の 3 つが必要になる。

1. 最上位の非運搬文字による、h の正確な鎖分解。Lemma S64 の文字ごとの漸化式と、比 −(n+1) の運搬鎖を使う。
2. 停止位置 τ ごとの評価。τ = 0（初手の点）、τ = 1（正確な h₀）、τ ≥ 3（slice）。
3. 偶数 T の追加の最終形式 Q_{L+1}。n₁ を個別に扱う slice が必要で、切断 L−3 の領域では表せない。

いずれも新しい数学的な形式化の層であり、第 1 族の死経路の評価（FIRSTFAM.md の鎖上界）と共通の基盤になる。そこで、次の段階でまとめて扱うのが効率的と判断した（NOT-RUN）。

## Phase 12 の追記（2026-12-19）

鎖分解を形式化し、vertex 32 類（と base4 2 類）の (C1) を全 m で証明した。

| 判定項目 | 判定 | 宣言 |
|---|---|---|
| VERTEX-CHAIN-LEMMA | PROVEN | `EL.Chain.carrier_K`、`chain_le`、`chain_stop`、`Cst_closed`、`concat`、`seg_tel` |
| VERTEX-STOP-COVERAGE | PROVEN | `EL.Vx.coverOK`、`stopL2`（τ = m + 1）、`stop0`（τ = 0）、`stopTau`（1 ≤ τ ≤ m、slice τ = 1 と τ ≥ 3） |
| VERTEX-EXTRA-FORM | PROVEN | `betaExtra_tau1`、`deltaExtra_tau1`、`betaExtra_m0`、`gD_nonneg`、`gU0_nonneg` |
| VERTEX-CERTIFICATION-32 | PROVEN | `C1U_of_vx`（m ≥ 1）、`C1U_of_vx0`（m = 0）、`C1U_vx34` |

### 数学上の要点

- 運搬文字は文字 6、7（比 −(n + 1)）だけである。符号が逆の向きでは、2 つの寄与の最大値が (n + 1) h(−u) + n·max(−u₁, −u₂) になる。
- 停止段の値は、PREM-SIDED（1 段下、`piece_bound`）または正確な h₀（τ = 1、m = 0）で押さえる。
- 制約は Theorem 25 の形式（Q_{L−1}、Q_L、Q_τ、z ≥ β_{L−1}、β_{L−2}、β₀、β_L、β_τ）と、偶数 T の追加形式（τ = 1 の slice、m = 0）である。
- v2.31 と違い、z = W + 1 を変数のまま残した（多項式が最大 625 項。v2.31 の w 代入では約 9,000 項）。T ≥ 4 の定数は使っていない。

### 件数

- 鎖の証明書：m ≥ 1 で 66 鍵・1,336 不等式、m = 0 で 56 鍵・336 不等式。
- 残りの鍵は、Phase 11 の乗数証明書 478 件を再利用した。
- カーネル検査は、鍵ごと（または項目ごと）の宣言に分けた。1 つの類をまとめると、メモリ不足で落ちた（2 回再現）。

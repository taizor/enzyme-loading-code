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

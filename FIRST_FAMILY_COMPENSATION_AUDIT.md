# 第 1 族 24 件の補償（Phase 09、優先度 E）

## 状態

NOT-RUN。

- K/P 寄与の一般下界は完成した（KP_LOWER_BOUND_AUDIT.md）。補償に必要な U 寄与の下界との組合せは行っていない。
  - 対象の不等式は s_f − h(−s_U) + E_K − |s_c| ≥ 0 とその鏡映である。
- 負例 Z08: K/P 寄与が非負であるだけでは補償にならない（dead の prefix では寄与は 0）。
- 第 1 族の義務は、統合定理の仮定 (hFF) として固定した（S88_ASSEMBLY_AUDIT.md）。
- 種類ラベルによる 240 テールの写像（通常 216、補償 24）は、Lean では未作成である。補償型 24 類の写像は Phase 08 で作成済みである。

## 判定

| 判定項目 | 判定 |
|---|---|
| FIRST-FAMILY-MAP-240 | NOT-RUN（補償型 24 は Phase 08 の PARTIAL を継承） |
| FIRST-FAMILY-ALIVE | NOT-RUN |
| FIRST-FAMILY-DEAD | NOT-RUN |
| FIRST-FAMILY-FREE-PART | NOT-RUN |
| FIRST-FAMILY-COMPENSATION-24 | NOT-RUN |

## Phase 10 の追記

以下はすべて NOT-RUN である。

- 240 テールの写像（通常 216、補償 24）
- 生存側の補償 s_f − h(−s_U) + E − |s_c| ≥ 0
- 死経路の支持関数
- f = 0 の経路
- hFF

時間は、必須の E（一般文字）と C（base の一括適用）に優先して充てた。

否定例 Z08（Phase 09 の補償不足）は回帰テストで維持している。

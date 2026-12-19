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

## Phase 11 の追記

以下はすべて NOT-RUN である。

- 240 テールの写像
- 生存経路と死経路の補償
- f = 0 の経路
- hFF

時間は、優先度 A〜D（残存集合の完全性と、base 309 類の閉鎖）に充てた。

乗数付き検証器（`certOK_sound`）は、制約の集合を差し替えれば補償の不等式にも使える。ただし、第 1 族の U 類は通常の C1U では閉じない（補償が必要）。第 1 族 24 類は、C1U の認証件数に加えていない。

## Phase 11 継続分（2026-12-18）：着手前の評価

FIRSTFAM.md の 24 テールは、次の 3 つからなる。

- 生存経路：s_f − h_{L−2}(−s_U) + E_K − |s_c| ≥ 0。8 ピース上界と S88-KTERM を使う。
- 死経路：vertex と同じ鎖上界を使う。停止文字は X と uT。制約は Q₀、Q_{L−2}、Q_τ と、偶数 T の追加形式。
- f = 0：Λk₁ ≥ 0、Λq₂ ≥ 0。

生存経路は、既存の乗数検証器（`certOK_sound`）と K/P の下界（Phase 09）で扱える見込みがある。死経路には、vertex と共通の鎖分解が必要である（NOT-RUN）。

## Phase 12 の追記（2026-12-19）

NOT-RUN（hFF は統合定理の唯一の残る仮定）。

本 Phase で、死経路の評価に必要な共通基盤はそろった。

- 鎖分解（`EL.Chain`）、停止段の変数と形式（`EL.Vx`）、支配関係の検査（`domBy`、`pdom`）。

第 1 族に固有で、まだない部分は次のとおり。

- 死んだ語の hull の支持関数 G_t と、その文字ごとの漸化式（停止文字 X、uT、死んだ初手点）。
- 比 −1 と比 n − 1 の運搬文字の支配（G_{t−1}(±d) ≥ n(|d₁| + |d₂|)）。
- 生存経路での S88-KTERM（E_K = k₁(W − m − 1) − |k₂|(m + 1)）と 8 ピースの組合せ。
- Q₀ と Q_{L−2} の制約（死んだ正準語の値が Q_i(W) になるため、等号で効く）。

## Phase 13 の追記（2026-12-19）

第 1 族 24 件の補償を証明した（`EL.FF.hFF_proved`。実経路、W ≥ W*、全 m、すべての単一変数の前置部）。

| 判定項目 | 判定 |
|---|---|
| FIRST-FAMILY-MAP-240 | 不要（統合定理は U 類の印で分ける。216 個は (hU)、24 個は (hFF)） |
| FIRST-FAMILY-ALIVE | PROVEN（`kp_alive`、`alive_le`。K 生存 48、P 生存 48 の証明書） |
| FIRST-FAMILY-DEAD | PROVEN（`pre_class`、`dead_le`、`deadkey_bound`、`deadkey_bound0`。不等式 552 + 96） |
| FIRST-FAMILY-FREE-PART | PROVEN（f = 0 では U 項が 0 で、K/P 項 ≥ 0） |
| FIRST-FAMILY-COMPENSATION-24 | PROVEN（`hFF_proved`） |

- 各テールの 16 鍵のうち 14 鍵は (C1) の Phase 11 証明書で閉じる。残り 2 鍵（符号が逆）で、K 生存、P 生存、死経路（m ≥ 1、m = 0）の証明書を使う。
- 否定例 Z08（K/P 寄与の非負性だけでは補償にならない）は、引き続き回帰テストに残している。本 Phase の証明は、死んだ前置部では死経路の鎖上界を使うので、Z08 と矛盾しない。

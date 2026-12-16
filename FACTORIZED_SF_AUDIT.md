# s_f の完全展開を避ける方式（Phase 09、優先度 C3・C4）

## 状態

NOT-RUN（今回は実施していない）。

- U049 の限定試験は行っていない。Phase 02 と同じ巨大展開の再試行もしていない。
- 候補となる方式（Phase 10 で試験する）:
  1. a, b, c, W の低次元表現。K/P 行で有効だった 4 変数の緩和の拡張にあたる。
  2. W の Horner 型表現。
  3. 閾値の代入を最後まで遅らせる。
  4. 因数分解した有理乗数の評価。

## 判定

| 判定項目 | 判定 |
|---|---|
| FACTORIZED-SF-CRITERION | NOT-RUN |
| U049-PILOT | NOT-RUN |

## Phase 10 の追記

- factorized s_f の判定基準は使わなかった。
- 低次元の sided 検査（X·max + Z·min）だけで、乗数なしの base 1,302 類を閉じた。
- 残る乗数なし・非 crude 129 類に因数分解を試すのは、Phase 11 の候補とする（NOT-RUN）。

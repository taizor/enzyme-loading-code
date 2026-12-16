# split 8 件と base4 2 件（Phase 09、優先度 D）

## 状態

NOT-RUN。今回は領域条件を形式化していない。

- ラベルの個数（split 8、base4 2）は、Phase 08 でカーネル検査済みである。
- 負例 Z09: base 領域は split と base4 の類を被覆しない（ラベル 1 と 2 が実際に現れる）。

## 判定

| 判定項目 | 判定 |
|---|---|
| SPLIT-DOMAIN-COVERAGE | NOT-RUN |
| BASE4-DOMAIN | NOT-RUN |
| SPLIT-BASE4-CERTIFICATION | NOT-RUN |

## Phase 10 の追記

- **低次元検査**：split 8 類と base4 2 類は、どちらも不合格（Python 探索）。
  - 27 部分領域の被覆（SPLIT-DOMAIN-COVERAGE）と base4 の領域条件は NOT-RUN。
  - 「T ≥ 4」だけでは条件にならないので、部分領域ごとの X/Z/Π の範囲を Lean の命題に書き出すところから始める必要がある。
- **整数の大きさの監査**
  - U の義務 C1U は、実数 n ≥ 1 について述べている。整数性は使わず、split・base4 でも同じである。
  - 一般文字への転送（`S88_letterAt`）は、`LetterAt.n : ℕ` のため正の整数の大きさに特殊化してある。
  - 実数の大きさへの一般化は強制しない。

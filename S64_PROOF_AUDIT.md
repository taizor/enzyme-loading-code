# Lemma S64 の形式証明の監査（Phase 05）

すべてカーネルで検査済みで、公理は propext、Classical.choice、Quot.sound の 3 つだけである（axiom_audit.log）。原典は v2.31 の notes/S64_STEP.md と verifiers/verify_premises.py（S64 節）。

## 1. 対象と定義

- **文字**：37 個の写像（名前付き 36 個と uT）。
  - それぞれ y ↦ g·y + v と作用し、g と v は段のサイズ n の一次式である。
  - データは `EL.Letters.letterData`（LetterData.lean）にある。凍結 ZIP から `converter/letters_to_lean.py` で生成した。
  - 照合結果は LETTER_ALIGNMENT.tsv に記録した。
- **到達集合**（`EL.S64.Ht`）：
  - H₀ = H0(n₀)。
  - H_{t+1} = ∪_{i<37} f_i(H_t)。新しい段 t+1 の文字は、その段のサイズ n_{t+1} を使う（段ごとに異なる転送）。
  - Phase 04 の `reach`（固定写像の反復）は一般補題として残したが、実経路の定理には使っていない。
- **記号**：
  - h_t(u) = `hT n t u`、a = h_t(u)、b = h_t(−u)。
  - M(u) = max|u_j|、m(u) = min u_j。
  - c1 = n·a + max_j(n·u_j + max(u_j, 0))、c2 = (n+1)·b − n·m(u)。

## 2. 8 方向への帰着（EIGHT-RAY-REDUCTION）

| 宣言 | 内容 |
|---|---|
| `EL.Cones.cone_decomp` | 任意の方向は、隣り合う 2 本の射線の非負結合で表せる（8 個の錐。軸と対角線で区切る） |
| `ConeLin`、`ray_reduce` | 各錐で線形な F、G について、8 本の射線上で F ≤ G なら、すべての方向で F ≤ G |
| `ConeLin.add/sub/smul/comp_neg`、`ip_coneLin` | 錐線形性は線形結合と u ↦ −u で保たれる |
| `Mx_coneLin`、`mn_coneLin`、`c1t_coneLin` | M、m、max_j(n + [u_j > 0])·u_j は錐ごとに線形 |

- 各錐の中で max、min、abs、符号の分岐が一定になることは、Lean が錐ごとに場合分けして確かめた。
- 数値の標本で代用したところはない。

## 3. 296 個の記号的不等式（LETTER-RAY-296）

- 37 文字 × 8 射線のそれぞれで、不等式は n の一次式になる。c₀ + c₁·n ≥ 0 が n ≥ 1 で成り立つことは、c₁ ≥ 0 かつ c₀ + c₁ ≥ 0 という十分条件で判定する（`nn1`、健全性は `nn1_sound`）。
- 一括の判定 `letters_ok : letterData.all letterOK = true` は、カーネルが `decide` で検査した。
  - g > 0 の文字（pos）：0 ≤ g ≤ n かつ ⟨v, r⟩ ≤ max_j(n·r_j + max(r_j, 0))。
  - g ≤ 0 の文字（neg）：−(n+1) ≤ g ≤ 0 かつ ⟨v, r⟩ ≤ (n+1+g)·M(r) − n·m(r)。
  - 基底段用：neg の文字は、carrier（g = −(n+1)）であるか、|g| ≤ n である。
- 任意の実数 n ≥ 1 と任意の方向への持ち上げは `posOK_sound`、`negOK_sound` で行った（`ray_reduce` を使う）。
- 296 個の長い個別証明は書いていない。

## 4. 達成文字（S64-ATTAINMENT）

| 項 | 文字（ID、索引） | 宣言 |
|---|---|---|
| c1（j=1） | C1:01/10（g=n, v=(n+1,0), #14）、X:01/10（g=n, v=(n,0), #32） | `c1_le` |
| c1（j=2） | FC:00/10（g=n, v=(0,n+1), #20）、X:00/10（g=n, v=(0,n), #29） | `c1_le` |
| c2 | C0:10/00（g=−(n+1), v=(0,−n), #6）、C0:10/01（g=−(n+1), v=(−n,0), #7） | `c2_le` |

これらの文字が対象集合に含まれていることは、データの等式（rfl）で確かめた。

## 5. 基底段 t = 0 → 1（S64-BASE-STEP）

- `hT0_nonneg`：(0, 0) ∈ H₀ なので a ≥ 0。
- `hT0_neg_ge`：u に負の成分があれば、H₀ の 1 点で b = h_0(−u) ≥ M(u)。点は (n₀, −n₀)、(−n₀, n₀)、(1, 0)、(0, 1) のいずれか。
- `hT0_pos_ge`：u ≥ 0 なら a ≥ b + M（p* = (n₀+1, −n₀) または (−n₀, n₀+1)）。
- `K_le_base`：u ≥ 0 のとき、すべての文字が max(c1, c2) 以下になる。
  - carrier は c2 で抑える。
  - 他の g ≤ 0 の文字は |g| ≤ n を使って c1 で抑える。
- **b ≥ M を t = 0 で仮定していない。** 反証テスト Y2 で、t = 0 では b ≥ M が偽であることを示した（u = (1, 1)）。

## 6. 帰納段と任意の長さ（S64-INDUCTION、LEMMA-S64）

- `K_le_step`：a ≥ 0 かつ b ≥ M なら、すべての文字が max(c1, c2) 以下。
- `S64_of_le`：上界と達成から等式を導く。
- `S64_and_ge`：t についての帰納法で、等式と h_{t+1} ≥ M を同時に示す。
- **`S64_eq`**：任意の t と方向 u で、h_{t+1}(u) = max(c1, c2)（n = n_{t+1}）。
- `hT_ge_M`：t ≥ 1 で h_t(u) ≥ M(u)。

| 判定項目 | 状態 |
|---|---|
| 上界のみ | 成立（K_le_step、K_le_base） |
| 達成文字による等式 | 成立（c1_le、c2_le、S64_of_le） |
| 基底段 | 成立（t = 0、別証明） |
| 帰納段 | 成立 |
| 任意長の具体的な到達集合への適用 | 成立（S64_eq） |

## 7. 残存仮定と限定

- Lean の定理に、隠れた仮定はない。仮定はサイズ ≥ 1 と、定義どおりの到達集合だけである。
- 37 文字と H₀ が、元の行列式の転送で現れる写像の全体であるか（完全性の階層 3・4）。
  - 階層 1（Lean への転記）と階層 2（凍結 DB との一致）は Phase 05 で確立した（F3、F4）。
  - **階層 3（転送行列からの導出）は Phase 06 で確立した。**
    - 凍結 DB の全 1,078 文字（20 状態）を Lean に転記した。
    - 初段の U 行は 0 か H₀ の点、中間段の U ブロックは 0 か 37 写像のどれか、と示した（`EL.Deriv.first_ok`, `mid_ok`）。
    - これらから到達集合が一致する（`Horig_eq`）。
  - 階層 4（hull vertex の被覆、S55）は、生成錐の部分だけ完了した（GENERATOR_CONE_AUDIT.md）。
- Lemma S68 の他の内容（canonical word、killer など）は形式化していない。大きい側の等式は `S68_sided` で示した。

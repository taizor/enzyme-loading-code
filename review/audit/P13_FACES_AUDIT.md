# P13_FACES_AUDIT（v2.30）

対象：義務 P13_faces（本文 Theorem 13・14、Proposition 15 の不安全側の leading face）。S151 とは別物（S151 閉包の外）。

## 1. P13_faces の内容（変更なし）

`checks.tsv` 行 P13_faces：`face_run.py` を 4 モチーフで実行し、族の方向に沿った証明書多項式の leading face が次になることを出力で照合する。

| モチーフ (n_up, n_down) | 族 | score（t の指数） | leading face | 本文の閾値 |
| --- | --- | --- | --- | --- |
| (1,1) | forward | 2.90 | 32(W − 2) | a = 2 |
| (2,1) | reversed | 3.50 | 128(W² − 3W − 6) | W_rev = (3+√33)/2 |
| (3,1) | reversed | 3.50 | 1024(W² − 6W − 10) | W_rev = 3+√19 |
| (2,2) | forward | 2.90 | 2048(W − 7) | a = 7 |

証拠は原スクリプトの再実行出力だけ（RERUN_OUTPUT_ONLY。reference_logs/release_check_1127、release_check_1201b/main）。独立検証器はない。

## 2. 監査の結論：P13_faces は証明に不要（cross-check へ再分類）

Proposition 15 の不安全側は、次の二つから従う。

* forward 列（λ* = 1/a）：Theorem 13 は「すべてのサイズ」の証明を持つ（本文 4.2 *Proof (every size)*）。この証明は Theorem 18 の不安全側の重みを使い、−det = (W − a + O(ε))e^{6τ} を与える。この部分は ledger の T18_unsafe（T18-U1：W − a と c_rr(W) が頂点値であり、証明の重みでの最大重みの唯一の非零パターンであること）で独立に検証済み（INDEPENDENT_VERIFIED）。
* 全方向列（λ* = 1/max(a, W_rev)）：W < a なら Theorem 13、W < W_rev なら Theorem 14。Theorem 14 は Theorem 18 から従う（c_rr(W) − c(W) ≤ 0 なので W_rev ≤ W_rr、不安全側は T18_unsafe）。

したがって、四つの閾値の不安全側は、独立検証済みの T18_unsafe と本文の解析的証明によって支えられる。leading face の計算は、同じ結論の別経路での確認にあたる。

v2.30 で行った変更：

1. 本文 Proposition 15 の段落を書き換えた。不安全側は Theorems 13・14（全サイズの証明、Theorem 18 の不安全側に依存）から従い、leading face は cross-check である、とした。
2. Section 8 の台帳記述を変更した。旧文「one further obligation … rests on one run」を、leading face は cross-check である旨の文に置き換えた。
3. `review/ledger.py` の CROSS_CHECKS に `'P13_faces': 'T18_unsafe'` を追加した。結果：OBLIGATIONS では needed → cross-check of T18_unsafe。閉包クラスは INDEPENDENT 90 / REPLACED 3 / UNUSED 21 となり、OUTSIDE-S151 は 1 → 0 になった。REQUIRED-OPEN は 0 のまま。
4. 依存抽出：15→13、15→14、13→18、14→18 の辺を確認した（EDGES.tsv、581 辺）。

## 3. 追加の軽量独立検査（review/audit/table1_thresholds.py）

Table 1 の a、W_rev、λ*（forward 列と全方向列）、近似値 0.2287 と 0.1359、交差の数値（n_up = 4：11 > 10.35、n_up = 5：13 < 13.348）を、Theorems 13・14 の閉形式から sympy の厳密計算で照合する。表は本文から手で転記したもので、code/ は使わない。

* 正常実行：PASS（table1_thresholds.out）
* 否定試験 `--damage`（dual→single の λ*_all を 1/4 に改変）：FAIL を検出し、exit 1（table1_thresholds_damage.out）

## 4. 既知の制約（記録）

* leading face そのもの（面と単項式の完全性、各単項式の重み、係数符号、正実現可能性、境界から内部への接続）は、独立に再計算していない。27 モチーフの族の上での正規化行列式の極限 (1 − aλ)/(1 + aλ)（Theorem 13 の主張の後半）は、本文で「27 モチーフについて計算した重みギャップ」に依存する。これは数値・再実行の証拠にとどまる。ただし、閾値の鋭さ（Proposition 15）にはこの極限式は不要である。
* 独立に再計算しなかった理由：leading face の再計算には、モチーフごとに完全な証明書多項式（数千万単項式）の重みつき Newton 多面体が要る。2 CPU・8 GB の環境では小さな検証器の範囲を超える。しかも結論は §2 のとおり T18_unsafe で独立に支えられている。

## 5. v2.31（外部監査 Priority C）：主張の分離と証拠水準

| 主張 | 根拠 | 証拠水準 |
| --- | --- | --- |
| 危険側の wrong sign の存在（Theorem 13：すべての λ > 1/a、全サイズ） | 本文の全サイズ証明。Theorem 18 の不安全側の重みを使う | 独立検証済み（T18_unsafe） |
| 閾値の鋭さ（Proposition 15 の不安全側） | Theorems 13・14 から従う | 独立検証済み（T18_unsafe 経由） |
| 4 モチーフの leading face（P13_faces） | face_run.py の出力 | 保存済みスクリプトの再実行のみ。cross-check |
| 27 モチーフでの正規化行列式の極限 (1 − aλ)/(1 + aλ) | 解析的な 4 段階のうち第 2 段階の重みギャップ（1.90 対 1.27）を研究スクリプトで計算 | 計算は checks.tsv に登録されておらず、独立に再計算もしていない |

対応：極限式を Theorem 13 の主張から外し、証明直後の「*Remark (the limit along the family)*」に移した。本文にはその証拠水準を明記した（登録された証明義務ではなく、独立検証もされていない）。定理として残るのは、全サイズで独立検証済みの部分だけである。中心となる閾値定理（a、λ*、Table 1）は変更していない。27 モチーフの重みギャップの独立再計算は、新しい研究にあたるので行わなかった。

# Theorem S88 の命題と Lean の定理の対応（Phase 14、2026-12-19）

## 1. 結論

- 補遺 Section S3.5 の Theorem S88 は、命題の文言どおりの形で Lean で証明された。仮定は残っていない。
  - 保存された文字の形：`EL.S88Paper.S88`。
  - 実位置の文字による類の形（Theorem S151 で使われる形）：`EL.S88Paper.S88_class`。
- 使った公理は標準 3 公理（propext、Classical.choice、Quot.sound）だけである。
- これまでの報告では「論文の形の S88 には水準 3c が必要」と書いた。これは不正確だった。
  - S88 の命題は、20 状態の転送の語の値についての命題である。網の行列式は命題に現れない。
  - 水準 3c（Lemma S52：網の行列式の係数 = 転送の積）は、S88 を Theorem S151 と Theorem 25 で使うときに必要な橋渡しである。S88 そのものの証明には要らない。

## 2. 命題の対応

論文の文言："Let T ≥ 4 and W ≥ W*. Each of the 4,752 tails, made of a two-variable letter on tier L − 1 and a last generator on tier L, has a nonnegative value against every word made of single-variable letters on tiers 0, …, L − 2."

| 論文の語句 | Lean | 備考 |
|---|---|---|
| T ≥ 4 | `T : ℕ`, `4 ≤ T`（内部では T = m + 4） | 段は 0..T − 1、L = T − 1（Lemma S34） |
| 経路の大きさ | `N : ℕ → ℕ`, `1 ≤ N t` | 論文の n_t は部位の数（正の整数） |
| W ≥ W* | `EL.Path.WstarT (fun t => N t) T ≤ W` | Theorem 25 の形式の最大根（Phase 03、04 で原文どおり転記。奇数 T と偶数 T の両方） |
| 4,752 個のテール | `riseL`（144 個）× `lastL`（33 個） | 定義との一致はカーネルで検査済み（`riseL_eq`、`lastL_eq`、Phase 08 の被覆） |
| 段 L − 1 の 2 変数の文字 | 立ち上がりの生成元（中間の文字 728 個のうち 144 個） | Lemma S55 の生成元集合 |
| 段 L の最終の生成元 | 最終の文字 271 個のうち、水準 1 からの生成元 33 個 | Lemma S66 |
| 段 0..L − 2 の 1 変数の文字の語 | 初手 `F ∈ firstL`（79 個）、中間 `ws ⊆ midL`（728 個）、長さ T − 3 | Lean は 728 個すべての水準 1 のブロックを許す。1 変数の文字はその一部なので、Lean の命題の方が強い |
| 語に対する値 | `EL.S82.classVal`：20 状態の積の（初期, 最終）成分。段 L − 2 までは水準 1 に留まる道に制限する | 1 変数の文字（28 個）には水準 1 から外へ出る成分がない（`single_var_level`、カーネル検査）。そのため、この類の語では制限なしの成分と一致する |
| 非負 | `0 ≤ classVal …` | — |

`S88_class` は、論文で S88 を使うときの形である。すなわち「L − 1 でちょうど 1 回立ち上がる連結な語は、W ≥ W* で非負」。

- 文字は実位置の文字（`EL.TierLink.LetterAt`、実現可能な hull の位置）とする。
- 各段の文字が生成元の錐に入ること（Lemma S55、S66）は Lean で証明済みである（`LetterOK.cone`、`EL.Cone.*`）。
- 類の値は多重線形であり、生成元の語に帰着する（`EL.GenRed.classValM_reduce`）。

## 3. 信頼の基盤（Lean の外にあるもの）

- 20 状態の文字のデータ（TierDBData.lean）は、凍結した v2.31 の TIER_LETTER_DATABASE.json（SHA-256 02911ba3…）から機械的に転記した。転記の一致は、生成器の再実行と SHA で確かめている（Phase 06）。
- 37 文字と H₀ は、保存された文字から Lean の中で導出した。到達集合の一致も証明した（水準 3a、`EL.Deriv.Horig_eq`）。局所文字の導出と DB の双方向の一致も証明済みである（`EL.LGen.forward_coverage`、`reverse_coverage`）。
- 保存された文字が、網の行列式の Cauchy–Binet の段ごとの因子に一致すること（Lemma S52 とその入力）は、Lean では未証明である（水準 3c）。S88 の命題は転送の語についての命題なので、このことは S88 の正しさには影響しない。影響するのは、S88 から網の安定性（Theorem S151、Theorem 25）を導く部分である。

## 4. 到達水準（更新）

| 区分 | 状態 |
|---|---|
| 1. 個別の係数検査の認証 | 完了 |
| 2. 実経路に対する C1U | 非第 1 族 1,692 類すべて（split 8 類は整数経路） |
| 3. 第 1 族の補償付き非負性 | 完了（`EL.FF.hFF_proved`、実経路） |
| 4. 保存文字に対する無条件の S88 | 完了（`EL.S88Paper.S88`、整数経路 = 論文の設定） |
| 5. 一般の局所文字に対する無条件の S88 | 完了（`EL.S88Paper.S88_class`） |
| 6. 論文の Theorem S88 | 完了（命題は 20 状態の転送について述べられており、4 と 5 がその形） |
| 水準 3c（転送 ↔ 網の行列式、Lemma S52） | 未着手。S151 と Theorem 25 で必要 |

## 5. 残る仕事（S151 へ）

1. 水準 3c：Lemma S52（環座標の Cauchy–Binet と、段ごとの一般化 Laplace 展開による 20 状態の転送）。その入力として、Section S1.2 の clamp したブロックと Lemma S34 が要る。
2. H1（Proposition S58〜S60）。
3. S88 以外の語の類（S137、S139、S135、S90〜S92、S98、S140、S149、S150）。

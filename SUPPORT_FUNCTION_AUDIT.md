# 支持関数・Lemma S64/S68/DIAG の監査（Phase 04）

この文書は、(C1) を実経路で示すために必要な鎖のうち、支持関数に関わる部分がどこまで Lean で証明されたかを記録する。

## 1. 目標の鎖（優先度F）

実経路 → W ≥ W* → 領域と G ≥ 0 → 8 ピース被覆 → s_f − bnd ≥ 0 → **h_{L−2}(d) ≤ bnd** → s_f − h_{L−2}(−s_U) ≥ 0

- 太字の段（支持関数の上界）を除き、Phase 04 で両偶奇について証明済み（`EL.Path.region_and_G_all`、`U001_all_parities_path`、`batch_all_parities_path`）。
- 太字の段は**証明されていない**。したがって、U001 も 44 件も、実経路の (C1)（s_f − h_{L−2}(−s_U) ≥ 0）は Lean では得られていない。

## 2. 証明済み（カーネル検査、標準 3 公理のみ）

| 宣言 | 内容 |
|---|---|
| `EL.Support.h`, `le_h`, `h_le`, `exists_h` | h_H(u) = max_{v∈H} ⟨u,v⟩（有限・非空 H） |
| `h_smul`, `h_add_le`, `h_mirror` | 正の斉次性、劣加法性、鏡映（Phase 03） |
| `Aff`, `Aff.app`, `Aff.adj`, `ip_app` | 平面のアフィン写像 v ↦ Av + b と ⟨u, Av+b⟩ = ⟨Aᵀu, v⟩ + ⟨u, b⟩ |
| `transfer`, `transfer_nonempty` | 1 段の移送 ∪_f f(H) と非空性 |
| **`bellman`** | **抽象 Bellman 補題**：h_{∪f(H)}(u) = max_f (h_H(A_fᵀu) + ⟨u, b_f⟩) |
| `reach`, `reach_nonempty` | 反復移送 H_t と、すべての t での非空性 |
| `scal`, `scal_adj`, `h_scale` | S64 型の文字 v ↦ g v + b と h_H(g u) = |g| h_H(sign(g) u) |
| `S64_step_abstract` | S64 の 1 段の式（抽象形）：⟨u, b_l⟩ + |g_l| h_t(sign(g_l) u) |
| `H0`, `H0_nonempty`, `H0_mirror` | H₀ の 9 点（test_premises.py の S64 base と同じ点）、非空性、鏡映対称性 |
| `DIAG_base` | DIAG の基底段：h_0(±(1,1)) ≤ Π_0 − 1 = n_0 |

## 3. 証明されていないもの（判定の根拠）

| 項目 | 判定 | 理由 |
|---|---|---|
| REACHABLE-SET-DEFINITION | PARTIAL | 抽象的な到達集合 H_t と H₀ は定義した。各段の文字（g_l, v_l）の具体的なデータベース（lib/core_d.py の s53 と types）は Lean に書き写していない。完全性（H_t が到達可能点のすべてであること）も未証明。 |
| AFFINE-BELLMAN-LEMMA | PASS | `bellman` |
| S64-TRANSFER-ALIGNMENT | NOT-RUN | 文字データの書き写しと、Python との照合を行っていない。 |
| LEMMA-S64 | PARTIAL | 抽象形（任意の文字集合で成り立つ再帰）は証明した。論文の具体的な再帰（実際の文字集合での h_t）は、文字データがないため述べられない。仮定として置くこともしていない。 |
| LEMMA-S68 | NOT-RUN | 混合符号の再帰 p_t, q_t は未着手。 |
| DIAG | PARTIAL | 基底段（t = 0）のみ。帰納段は S64 の具体形が必要。 |
| SUPPORT-BOUND-8-PIECES | NOT-RUN | S68 と DIAG に依存。 |
| U001-ACTUAL-C1 / BATCH44-ACTUAL-C1 | NOT-RUN | 上の段が欠けている。s_f − bnd ≥ 0 までは両偶奇で証明済み（C1 とは別物）。 |

## 4. 反証テスト

- `tests/refute4/X3_DIAG_tighter_false.lean`：h_0(1,1) ≤ n_0 − 1 は n_0 = 1 で偽（点 (1,0) が値 1 を与える）。DIAG の上界は締められない。

## 5. Phase 05 への提案

1. lib/core_d.py の文字データ（各段の g_l, v_l）を Nat 符号化で Lean に書き写し、Python と照合する（S64-TRANSFER-ALIGNMENT）。
2. `bellman` と `h_scale` から、具体的な S64 の再帰を導く。
3. S68 の p_t, q_t を RISE2 と同じ方法（region 恒等式）で扱う。
4. DIAG の帰納段、8 ピースの上界、U001 の実経路 (C1)。

# Zenodo 公開の入力内容（下書き DOI 10.5281/zenodo.25754836）

## 入力欄

| 欄 | 入力 |
|---|---|
| Files | enzyme-loading-lean-1.0.0.zip と main.export.xz の 2 つ |
| Resource type | Software |
| Title | Exact loading thresholds for enzymatic cascades: a Lean 4 formalization |
| Publication date | 公開する日 |
| Creators | Kaneko, Shigeo（ORCID 0009-0008-3403-3659、所属なし） |
| License | MIT License |
| Version | 1.0.0 |
| Visibility | Public |

**Keywords and subjects**（1 語ずつ追加）

- Lean 4
- formal proof
- enzyme loading
- phosphorylation cascade
- enzyme sharing
- chemical reaction networks
- Jacobian determinant

**Related works**（2 件）

| Relation | Identifier | Scheme | Resource type |
|---|---|---|---|
| Is supplement to | 10.5281/zenodo.24453096 | DOI | Preprint |
| Is identical to | https://github.com/taizor/enzyme-loading-code/tree/lean-v1.0.0 | URL | Software |

## Description（下の枠を丸ごと貼る）

```
Lean 4 proofs of 27 statements of the preprint "Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant sign in enzymatic cascades" (v2.31, doi:10.5281/zenodo.24453096), stated for mass-action reaction networks with arbitrary positive rate constants. Theorem 5: the safe loading of the n-site cycle is exactly 1/(n-1). Theorem 7: a forest of cycles in which every external enzyme acts on one tier is safe at loading 1/W for W > 0, W ≥ n_t - 1. Theorems 18, 21, 24: the exact safe loading of two tiers with a shared phosphatase, a shared kinase, or both. Theorems 19, 20, 22, 23: the exact safe loading of paths of any length with one phosphatase on every tier, one kinase on two tiers, or one kinase on every tier. Theorem 25: for a cascade of at least three tiers in which one kinase and one phosphatase act on every tier, the safe loading is exactly 1/W*, with W* the largest root of explicit quadratic forms. Further statements: Theorem 1 (determinant factorization, with the rank condition for feed-forward networks), Theorem 12 (composition, with exact thresholds of connected networks that are put together from modules), Theorem 13 (forward fluxes, exact for all sizes), Theorem 14, Propositions 4 (exact part), 11 and 15 to 17, Corollaries 6 (finite affinity), 26 and 27. At loadings up to the threshold the Jacobian has the sign required for local exponential stability; above it there are steady states with a positive real eigenvalue. The sign is necessary, not sufficient, for stability. The proofs use only the axioms propext, Classical.choice and Quot.sound. Statement.lean contains all definitions and statements, PROOF.md explains the proofs, and check.sh builds everything, audits the axioms and runs the tests.

Section 12 of PROOF.md lists the differences from the preprint and what is not formalized. The proofs were written by an AI system (Claude, Anthropic) under the direction of the author and are checked by the Lean kernel.
```

## 公開の順番

1. https://zenodo.org/account/settings/github/ で enzyme-loading-code の連携がオフであることを確かめる（オンだと別のレコードが自動で作られることがある）。
2. GitHub に tag lean-v1.0.0 と Release を作る（Claude、承認後）。
3. 予約した下書きに上の内容を入れ、DOI が 10.5281/zenodo.25754836 のままであることを確かめて Publish を押す。公開後は原則としてファイルを差し替えられない。
4. 論文のレコード（24453096）で Edit を開き、Related works に「Is supplemented by：10.5281/zenodo.25754836（DOI、Software）」を足して保存する。ファイルは変えないので、新版は作らない。

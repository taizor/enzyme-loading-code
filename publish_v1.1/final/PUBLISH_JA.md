# 公開の手順と記入内容（2026-12-30）

2 つのレコードを公開する。順番は GitHub → Lean → 論文。DOI は予約済みで、ファイルに書き込んである。

## 1. GitHub Release

https://github.com/taizor/enzyme-loading-code/releases/new

| 欄 | 内容 |
|---|---|
| Choose a tag | `lean-v1.1.0` と入力して「Create new tag: lean-v1.1.0 on publish」 |
| Target | ブランチ **lean-graphs** |
| Release title | Lean proofs for two papers (lean-v1.1.0) |
| 本文 | RELEASE_NOTES.md の中身 |
| 添付 | enzyme-loading-lean-1.1.0.zip、main.export.xz、graphs.export.xz |
| Set as the latest release | **外す**（v2.31 を Latest のまま残す） |

## 2. Zenodo：Lean（新版の下書き、10.5281/zenodo.25777585）

| 欄 | 入力 |
|---|---|
| Files | enzyme-loading-lean-1.1.0.zip、main.export.xz、graphs.export.xz の 3 つ |
| Resource type | Software |
| Title | Exact loading thresholds for enzymatic cascades: a Lean 4 formalization |
| Publication date | 公開する日 |
| Creators | Kaneko, Shigeo（ORCID 0009-0008-3403-3659、所属なし） |
| License | MIT License |
| Version | 1.1.0 |

Keywords：

- Lean 4
- formal proof
- enzyme loading
- phosphorylation cascade
- enzyme sharing
- chemical reaction networks
- Jacobian determinant
- multistationarity

Related works（3 件）

| Relation | Identifier | Scheme | Resource type |
|---|---|---|---|
| Is supplement to | 10.5281/zenodo.24453096 | DOI | Preprint |
| Is supplement to | 10.5281/zenodo.25777513 | DOI | Preprint |
| Is identical to | https://github.com/taizor/enzyme-loading-code/tree/lean-v1.1.0 | URL | Software |

旧版から引き継いだ「Is identical to … lean-v1.0.0」は、上の URL に書き換える。

Description（枠の中を丸ごと貼る）

```
Lean 4 proofs of the theorems of two preprints on enzyme loading.

Paper I (theorem EL.main, unchanged since version 1.0.0): 27 statements of the preprint "Half saturation, composition and phosphatase sharing: exact loading thresholds for the Jacobian determinant sign in enzymatic cascades" (v2.31, doi:10.5281/zenodo.24453096), stated for mass-action reaction networks with arbitrary positive rate constants. Theorem 5: the safe loading of the n-site cycle is exactly 1/(n-1). Theorem 7: a forest of cycles in which every external enzyme acts on one tier is safe at loading 1/W for W > 0, W ≥ n_t - 1. Theorems 18, 21, 24: the exact safe loading of two tiers with a shared phosphatase, a shared kinase, or both. Theorems 19, 20, 22, 23: the exact safe loading of paths of any length with one phosphatase on every tier, one kinase on two tiers, or one kinase on every tier. Theorem 25: for a cascade of at least three tiers in which one kinase and one phosphatase act on every tier, the safe loading is exactly 1/W*, with W* the largest root of explicit quadratic forms. Further statements: Theorem 1 (determinant factorization, with the rank condition for feed-forward networks), Theorem 12 (composition, with exact thresholds of connected networks that are put together from modules), Theorem 13 (forward fluxes, exact for all sizes), Theorem 14, Propositions 4 (exact part), 11 and 15 to 17, Corollaries 6 (finite affinity), 26 and 27. At loadings up to the threshold the Jacobian has the sign required for local exponential stability; above it there are steady states with a positive real eigenvalue. The sign is necessary, not sufficient, for stability. The proofs use only the axioms propext, Classical.choice and Quot.sound. Statement.lean contains all definitions and statements, PROOF.md explains the proofs, and check.sh builds everything, audits the axioms and runs the tests.

Paper II (theorem EL.graphs, new in version 1.1.0): 8 statements of the preprint "Which patterns of enzyme sharing allow several steady states? Exact occupancy thresholds from the circuits of the sharing graph" (doi:10.5281/zenodo.25777513). For any number of substrates, each with two enzymes that may be shared in any way, the enzymes are the vertices and the substrates the edges of a graph. Theorem 1: the exact conditions, one inequality for each circuit, direction and admissible choice of signs, besides the numbers of sites, under which separate bounds on the loadings of the enzymes guarantee the stable sign. Theorem 2: the exact common bound. Corollaries 3, 4(a) (first statement) and 8 (the statement on the sign): forests, any pattern, even circuits, substrates with the same two enzymes, and total amounts. The statements are in GraphStatement.lean, the proof is explained in section 13 of PROOF.md. The statements on the number of steady states, irreversible catalysis and the bistable example of that paper are not formalized.

Section 12 of PROOF.md lists the differences from the preprint and what is not formalized. The proofs were written by an AI system (Claude, Anthropic) under the direction of the author and are checked by the Lean kernel.
```

## 3. Zenodo：論文（新しいレコード、10.5281/zenodo.25777513）

| 欄 | 入力 |
|---|---|
| Files | Kaneko2026_enzyme_sharing_graph.pdf、enzyme-sharing-graph-source-1.0.zip の 2 つ |
| Resource type | Publication → Preprint |
| Title | Which patterns of enzyme sharing allow several steady states? Exact occupancy thresholds from the circuits of the sharing graph |
| Publication date | 公開する日 |
| Creators | Kaneko, Shigeo（ORCID 0009-0008-3403-3659、所属なし） |
| License | Creative Commons Attribution 4.0 International と MIT License の 2 つ |
| Version | 1.0 |
| Language | English |

Keywords：

- enzyme sharing
- phosphorylation
- multistationarity
- chemical reaction networks
- graph circuits
- bistability
- formal proof
- computer-assisted proof

Related works（2 件）

| Relation | Identifier | Scheme | Resource type |
|---|---|---|---|
| Is supplemented by | 10.5281/zenodo.25777585 | DOI | Software |
| Continues | 10.5281/zenodo.24453096 | DOI | Preprint |

Description（枠の中を丸ごと貼る）

```
Kinases and phosphatases usually act on many substrates. Substrates that compete for shared enzymes can have several steady states, even if each of them alone has only one. We ask which patterns of sharing allow this, and how strongly the enzymes must be bound for it. In our model any number of substrates are modified sequentially at one or more sites, each by two enzymes with mass-action kinetics. The pattern is a graph: enzymes are vertices and substrates are edges. If all substrates have one site, several positive steady states are possible for some rate constants and totals if and only if this graph has a circuit. For any numbers of sites we determine exactly which upper bounds on the bound fractions of the enzymes guarantee that the Jacobian determinant on the stoichiometric class has the sign of a stable state. The conditions are explicit inequalities. If every substrate has a kinase and a phosphatase and all have N sites, the largest safe bound fraction is 1/N without a circuit and 1/(2N) with one, however long the circuit is. For irreversible catalysis the same two values are sharp, with safety proved for bound fractions strictly below them. If each enzyme is at least 2N times as abundant as all its substrates together, the positive steady state is unique for every pattern. We prove that a circuit of two kinases and two phosphatases with explicit rate constants is bistable, with a saddle at which every enzyme is 55% bound. The threshold theorems for reversible steps and their main consequences for the sign are verified in Lean 4.

Preprint, not peer reviewed. The ZIP contains the LaTeX source and the scripts, among them the computer-assisted proof for the bistable example. The formal proofs are archived separately (doi:10.5281/zenodo.25777585). Paper: CC BY 4.0. Scripts: MIT. AI systems (Claude, Anthropic; ChatGPT, OpenAI) were used in the research, the proofs, the code and the text, as described in the paper.
```

## Publish を押す前の確認

- 画面の DOI が、上の番号と同じか。違うときは押さずに知らせる。
- ファイルの数（Lean 3 つ、論文 2 つ）。
- 公開後はファイルを差し替えられない（新版は追加できる）。

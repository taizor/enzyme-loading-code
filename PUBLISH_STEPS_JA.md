# 整理版 lean-v1.0.0 の公開手順

公開後に直さなくて済むように、**先に Zenodo の DOI を予約し、それを書き込んでからタグを付ける**。

## 1. 利用者：Zenodo で DOI を予約する（まだ公開しない）

1. https://zenodo.org/uploads/new を開く。論文のレコード（24453096）の新版ではなく、**新しいレコード**にする。
2. 「Do you already have a DOI?」で No を選び、「Get a DOI now!」を押す。
3. 下書きを保存し、表示された DOI を Claude に伝える。

あわせて https://zenodo.org/account/settings/github/ で、enzyme-loading-code の自動連携が **オフ** であることを確かめる。オンのまま GitHub Release を公開すると、別のレコードが自動で作られることがある。

## 2. Claude：DOI を書き込み、配布物を確定する

- README.md、CITATION.cff に DOI を入れる（証明は変わらないので、証明ファイルのハッシュも変わらない）。
- 全検査をもう一度通し、ブランチ lean-final に送る。
- タグ lean-v1.0.0 を付け、ZIP、main.export.xz、SHA-256 を作る。

## 3. GitHub Release

- タグ：lean-v1.0.0　題名：Lean proofs of the theorems (lean-v1.0.0)
- 本文：RELEASE_NOTES.md　添付：ZIP と main.export.xz
- **「Set as the latest release」は外す**（論文の v2.31 を Latest のまま残す）。

## 4. 利用者：Zenodo を公開する

| 欄 | 内容 |
|---|---|
| Files | GitHub Release と同じ ZIP と main.export.xz |
| Resource type | Software |
| Title | Exact loading thresholds for enzymatic cascades: a Lean 4 formalization |
| Creators | Kaneko, Shigeo（ORCID 0009-0008-3403-3659、所属なし） |
| Version | 1.0.0 |
| License | MIT License |
| Description、Keywords | ZIP の中の .zenodo.json |
| Related works | Is supplement to：10.5281/zenodo.24453096（DOI） |

公開後はファイルを差し替えられない（新版の追加はできる）。Title、Files、Related works を確かめてから Publish を押す。

論文 v2.31、main、タグ v2.31 は変更しない。

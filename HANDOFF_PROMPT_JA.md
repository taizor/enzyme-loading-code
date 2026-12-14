# 引継ぎプロンプト（Enzyme Loading 優先度8 → Phase 02）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、タグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. 報告・説明・引継ぎ資料は、すべて日本語で書く。コード・識別子・ログは英語でよい。
2. 公開済みの v2.31（main、タグ、Zenodo）は変更しない。Lean の作業はブランチ `lean-phase01` の系列で行う。
3. sorry、admit、未証明の独自公理、native_decide を使わない。Python の PASS を Lean 側の仮定にしない。
4. 次の 4 つを常に区別して報告する。
   - 検証器の健全性
   - 個別証明書の認証
   - 対象補題の形式証明
   - S151 全体の形式証明
5. 計算資源は 2 CPU、8 GB。Mathlib を読み込むだけで約 3.3 GB 使う。重い処理は 1 つずつ実行する。
6. JMB 投稿の可否を、Lean 研究の完成に依存させない。

## Phase 01 の結果

- 汎用の検証器（`EnzymeLoadingLean/PolyCert.lean`、`EL.Cert.sound`）を証明済み。
- S88 の U 部分証明書 1 件（16 ピース）を、カーネルで認証済み（`EL.S88.upart_C1`）。
- 命題の書き写しと v2.31 の `review/lib/uparts.py` との一致を、86 個の多項式で照合済み。
- 負例 9 件はすべて拒否、受理例 2 件はすべて受理。公理は標準の 3 つ（propext、Classical.choice、Quot.sound）だけ。
- 費用は U 部分 1 件で約 170 秒、約 5 GB。今の方式では、S88 だけで約 78 時間かかる。

詳しくは `FEASIBILITY_REPORT_JA.md`、`FORMALIZATION_MAP.tsv`、`CHECKPOINT.md` を読むこと。

## Phase 02 の課題（限定試験として行う）

1. **展開の使い回し。** パリティごとに、形式 G の展開を一度だけ定理にする（`(stmtG todd).map Expr.toPoly = literal` を一度だけ証明する）。各証明書は、その展開済み多項式を使う。
2. **単項式の表し方。** 単項式を自然数 1 つに詰めて表し、比較と加算を GMP で高速化する。評価が保たれることを証明する。
3. **まとめて判定する試験。** S88-UCERT の base U 部分 1,650 件のうち、まず 50 件を 1 回の判定で認証し、1 件あたりの時間とメモリを測る。
4. **族ごとの補題の候補。** 空の乗数で通る U 部分（1,434 件）を、記号的な族の補題で一度に扱えないか調べる。
5. Phase 03（Lemma S64、S68、S89、S113-WSTAR、DIAG の形式証明）に進むかどうかを、実測にもとづいて判断する。

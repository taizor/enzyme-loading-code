# 現在の状態（2026-12-30、Phase 55）
- 公開済み：v2.31（main、10.5281/zenodo.24453096）、lean-v1.0.0（10.5281/zenodo.25754836）。どちらも変更しない。
- 作業中：ブランチ lean-graphs = accf190e0fb141bdc51a86f8bdb5aa1bfb57feeb（未公開。酵素ごとの上限の必要十分条件 Loads まで証明済み、全検査合格）。ZIP の SHA-256：c7e6715ff0157ed90a375b2db2ea23483d1bed6907d6763216bb447433a3bda9
- 草稿：/mnt/user-data/outputs/enzyme_sharing_graph_paper（tex、pdf、図、example_circuit.py）。写しは lean-phase55 の paper_sharing_graph/。
- ChatGPT と Claude（別セッション）の査読に対応済み：REVIEW_RESPONSE_SHARING_JA.md。
- 新規性の調査済み：NOVELTY_REVIEW_SHARING_JA.md（森の側は既知の判定条件から出る。注意 7 に明記）。Angeli ら 2010 と Craciun–Feinberg 2006 は全文未読。
- ChatGPT の 2 回目の査読（Minor）に対応済み：REVIEW_RESPONSE_SHARING_JA.md の末尾。草稿は付録 A を追加し、読みやすさの改稿（定理・数式・番号は不変）を経て 15 ページ。Lean は変更なし。
- 公開の準備済み：publish_v1.1/（論文の配布物、記入内容、finalize.sh、lean-graphs に当てる lean-1.1.0.patch）。DOI の目印は @LEANDOI@ と @PAPERDOI@。利用者が 2 つの DOI を予約したら finalize.sh を実行し、同じ値を lean-graphs に入れて push する（main.export と graphs.export のハッシュは不変）。
- DOI 確定（2026-12-30）：Lean 1.1.0 = 10.5281/zenodo.25777585（25754836 の新版）、論文 = 10.5281/zenodo.25777513（新しいレコード）。lean-graphs = bf531ccebc874e2d73ce0339622998672a4bf68c に記入済み、全検査合格。配布物は publish_v1.1/final/ とハッシュ表。
- **公開済み（2026-12-30、照合済み）**：論文「Which patterns of enzyme sharing allow several steady states?」v1.0 = 10.5281/zenodo.25777513。Lean 1.1.0 = 10.5281/zenodo.25777585、GitHub Release lean-v1.1.0 = bf531ccebc874e2d73ce0339622998672a4bf68c。公開された 5 ファイルは確定版とバイト単位で一致。main、v2.31、lean-v1.0.0 は不変。以後どれも変更しない（直すときは新版）。
- 前作のレコード 24453096 には「Is supplemented by 25754836」が入っている（確認済み）。
- 次：JMB 投稿版（前作）に Joshi & Nguyen 2026 と今回の論文の引用を加えるかを決め、投稿の準備をする。利用者の承認を待つ。
- 試験番号は R76、P63 まで使用。報告はすべて日本語。詳細は FEASIBILITY_REPORT_PHASE55_JA.md。

---
（以下は以前の記録）

# 引継ぎプロンプト（Enzyme Loading 優先度8 完了後）

あなたは、Enzyme Loading 論文（Kaneko、v2.31。Zenodo 10.5281/zenodo.24453096、GitHub taizor/enzyme-loading-code、main とタグ v2.31 = 3e68c6e）の Lean 形式化研究を引き継ぎます。

## 必ず守ること

1. **報告はすべて日本語で書く。**
   - 対象は、研究中の進捗メッセージ、作業説明、数学的説明、障害報告、検証結果、最終報告、引継ぎプロンプトです。
   - 途中経過の短いメッセージも日本語にします。英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜてはいけません。これまで何度も指摘されています（Phase 10〜26 の指示でも再度指摘されました）。
   - コード、識別子、検証ログ、国際公開用の README は英語でかまいません。
2. **公開版を変更しない。**
   - v2.31、main、タグ、Zenodo には触れません。
   - 作業は lean-final（最新の整理版）から派生させた新しいブランチで行います。
   - タグ、Release、Zenodo は、利用者の明示の承認があるまで作りません。
3. **禁止事項**
   - sorry、admit、独自の公理、native_decide、ofReduceBool を使わない。
   - ハートビートの制限を外さない（有限の値に上げるのはよい）。
   - Python の PASS を Lean 側の仮定にしない。
   - クラッシュ、タイムアウト、メモリ不足を「拒否」として数えない。
   - `decide +kernel` はカーネル検査なので使ってよい。
4. **到達水準を区別する。**

   | 水準 | 内容 |
   |---|---|
   | 1 | 証明書の不等式 |
   | 2 | 転記した文字の到達集合に対する (C1) |
   | 3a | 元の局所転送との対応 |
   | 3b | 全文字と hull vertex の被覆 |
   | 3c | 元の行列式展開との接続 |
   | 4 | S88 |
   | 5 | S151 |
   | 6 | Theorem 25 |

5. **資源の制約**
   - 2 CPU、8 GB で、Mathlib と本研究のモジュールを読み込むだけで約 5 GB を使います。
   - 重い処理は 1 つずつ実行し、lake clean は使いません。
   - カーネル検査は、1 宣言あたりの計算量を小さく保ちます（Phase 12 では、1 類をまとめた検査がメモリ不足で 2 回落ちた。鍵ごと・項目ごとに分けて解決した）。
6. **JMB 投稿を Lean 研究に依存させない。**

## 最新の状態（Phase 52、2026-12-26）

- 最新の整理版はブランチ lean-final（09c4c09c4db4c6bb2efd58b721c39e6913bf1695）です。37 モジュール、`EL.main` は 27 主張、ビルド約 4 分。
- 論文の本文との差は PROOF.md の第12節だけです。新しい証明は要りません。
- 次は公開です。手順：利用者が Zenodo で DOI を予約 → README.md と CITATION.cff に DOI を書く → 全検査 → タグ lean-v1.0.0 → GitHub Release（Latest にしない）→ 利用者が Zenodo を公開。DOI と明示の承認があるまで、タグ、Release、Zenodo は作りません。
- 検査は `bash check.sh`、または GitHub の workflow `check` です。証明を変えると main.export のハッシュが変わるので、README.md の値を直してください。
- 使用済みのテスト番号は R75、P61 までです。

## これまでの結果

- Phase 14 まで：FEASIBILITY_REPORT_PHASE14_JA.md、S88_STATEMENT_AUDIT_JA.md、CHECKPOINT.md を参照してください。
- Phase 15：FEASIBILITY_REPORT_PHASE15_JA.md、H1_S59_AUDIT_JA.md。

### Phase 14 までに証明したこと（標準 3 公理のみ）

- 論文の Theorem S88 を文言どおりの形で証明した（`EL.S88Paper.S88`、類の形 `S88_class`）。
- 水準 3c（Lemma S52）は、S88 などの語の命題を網の行列式（Theorem S151、Theorem 25）につなぐための橋渡しで、S88 そのものには要らない。

### Phase 15 で証明したこと（標準 3 公理のみ）

- Proposition S59（部分経路の単調性、S58 の仮定 H1）を T ≥ 4 のすべてで証明した。
  - `EL.H1.S59_last`：最後の段を除いた経路の W* ≤ 経路の W*。
  - `EL.H1.S59_first`：最初の段を除いた経路の W* ≤ 経路の W*。
  - `EL.H1.S59_sub`：3 段以上の任意の連続部分経路。
- 方法：c、d による最後の形式の閉じた形（H1Forms.lean）、6 族の多項式の核（H1Poly.lean、非負実数に持ち上げて `ring_nf; positivity`）、規則形式どうしの比較（H1Comp.lean）。
- 1 段、2 段の部分経路は対象外（`WstarT` の形式が意味を持つのは 3 段以上）。

### Phase 16 で証明したこと（標準 3 公理のみ）

- Lemma S57（`EL.S57.S57_col`、証明書 727 件、中間文字 528 は終状態への成分なし）。
- Lemma S56 を保存文字の語の積の上で（`prod_level`、`lo_nonneg`、`up_nonneg`、`val_single`）。
- Proposition S58（`EL.S58.reduction`）：閾値を引数にして、(H0)、(H1)、(H2：連結な語) からすべての語の非負性。
- W* の (H0)（4 段以上）と (H1)（3 段以上の部分経路）（`H0_WstarT`、`H1_WstarT`）。
- 最初の文字 17 個は水準 1 から直接 3 に上がる。f → 終状態の成分の非負性で扱った（`fin1_ok`）。

### Phase 17 で行ったこと（簡素化）

- 利用者の方針：証明書をそのまま移すのではなく、証明そのものを簡素化し、再現性の検証の手間を下げる。
- S57：中間文字の終状態への成分は、文字どおり最後の文字のどれかと同じ（または空）。検査 1 件（`coinc_ok`）に置き換え、証明書 727 件を削除した。
- S58：外側の経路の形（`EL.S58.reduction`）。仮定は W ≥ 2N_u − 1 と、片の連結な語の非負性だけ。閾値つきの形は系 `reduction_threshold`。

### Phase 18 で行ったこと（S88 の (hU) の簡素化）

- (C1) は U 部分について線形。第 1 族以外の 1,692 類の U 部分は、24 本の端の方向が張る錐に入る。
- 1,664 類を三角形 30 個の非負結合で表した（Cramer の係数の符号を領域 W ≥ 8b + 5bc − 1 で確認。実経路で成り立つ：`EL.UCone.dom_A`）。残り 4 類は基底へ。
- 基底 28 類の (C1) は既存の証明から（乗数 9、低次元 6、44 件 9、鎖 4）。`EL.UConeBase.hU_cone`、`hU_cone_nat`。
- FFAll と S88Paper は (hU) を新しい証明から得る。S88Paper の依存：189 → 146 ファイル、5.61 → 5.08 MB。
- 生成スクリプト：converter/s88_ucone（mode、ucone、hull2c、bary2、mkbase、cover、gencross、genlean）。再生成すると Lean データがバイト単位で一致する。
- 注意：第 1 族は TailPart.uMode の mode 4（0 始まりの添字）。途中で 1 ずれた集合を使う誤りがあった。

### Phase 19 で行ったこと（S88 の証明からバッチ 44 件を外す）

- audit/LogicalDeps19.lean で論理的な依存を調べると、バッチは基底 9 類を通してだけ使われていた。
- 基底 9 類：5 類は新しい乗数の証明書（404、509、1473 は `uclsM`、458、632 は `uclsM2`）。4 類（870、1439、1580、1631）はバッチの 4 件 U041〜U044 だけ（UBase4Data、UBase4）。
- 一般化した接続定理 `EL.U44.C1U_of_aligned`（UAlign）：各片で (C1) を満たし、tail に一致する U 部分から、その類の (C1)。
- バッチ関係の定理を Level3a・TailsBatch・S88Asm44 に移した（名前は同じ）。S88Asm は S82・ActualC1・Tails・TailPart を import する。
- S88Paper の依存：146 → 128 ファイル、5.08 → 3.22 MB。
- 注意：上流のファイル（GLink、Tails、S88Asm など）を変えると、下流の重いファイル（UConeChecks 約 70 分、FFCheck 6 個で約 66 分、VxCheck など）がすべてビルドし直しになる。

### Phase 20 で行ったこと（U 条件の鏡映対称性）

- 到達集合の鏡映（`EL.S64.Ht_mirror`）から `EL.UMirror.C1U_mirror`：類 v の U 部分が u の s₁、s₂ を入れ替えたものなら、u の (C1) から v の (C1)。
- 1,716 類は対 779 組と固定 158 類に分かれる（第 1 族の中も 12 組）。判定 `mirOK` は詰めた多項式の等しさ。
- 錐の項目 911（各対の小さい番号の側）、三角形 18、基底は 14 類を直接（UBase は 2 件）、14 類を鏡映で。
- 被覆の検査は 100 類ずつに分けた（1 つの定理にすると 13 GB を超えて止まった）。
- 生成：converter/s88_ucone の mirror.py、cover_rep.py、gencross_rep.py、genlean_rep.py。

### Phase 21 で行ったこと（類の値の鏡映対称性）

- σ：水準 1 の状態 2 ↔ 3、4 ↔ 7、5 ↔ 9、6 ↔ 8。中間の文字 728 個、最初の文字 79 個は σ で閉じる（FFMirror、カーネル 82 秒）。
- `EL.FF.pre_mirror`：接頭辞の行の閉性。`EL.FF.ff_value_mirror`：q の証明書から鏡映の tail q' の (hFF)。
- 第 1 族の tail 24 個は 12 組の対。証明書は 12 個分（FFData0、1、4）だけ残し、FFData2、3、5、FFCheck2、3、5 は削除した。

### Phase 22・23 で行ったこと

- Phase 22：S151 までの計画 ROADMAP_S151_JA.md（M1-a〜f、M2、M3）。
- Phase 23（M1-a の前半、FEASIBILITY_REPORT_PHASE23_JA.md）：
  - ShortBase：`EL.S58.S60_thr`（S60）、`H0_T3`（3 段の H0）、`open_len1`（1 段の開いた問題、`last0_ok`）。
  - ShortPoly：多項式への代入 `psub` と `psub_eval`。
  - Short2C：2 段の共通部分 `piece2`（切れ目の水準への射影 `Pr`、生成元の錐、係数検査）、閉じた 2 段 `closed2`（下界 3n₀(n₁ + 1) + 2n₁ − 1、`B2C_le` で 3 段の W* から）。
  - Short2O：開いた 2 段 `open2`（下界 (n₀ + 1)(n₁ + 2) + n₀(n₁ + 1) − 1、`B2O_le` で S60 の延長経路の W* から。19 分割、約 270 秒、ピーク 9.8 GB）。

### Phase 24 で行ったこと（S150 の完了、FEASIBILITY_REPORT_PHASE24_JA.md）

- KronCN：`EL.Kron.kron_cn`。指数 < 10、係数の絶対値の和 < 2^63 の 4 変数多項式は、X_v = 2^(64·10^v) での値 N について (N + OFF) &&& OFF = OFF なら係数がすべて 0 以上（`kronOK`）。
- KronTree：式 `KE`（成分 fac t p、和、積）。`toP` は証明の中だけで使う形式的な多項式（展開しない）。`dg`、`nA` で指数と係数の上界、`evZ` で整数点の値。`tree_cn`。
- ShortK：代入の像 `imgB B t`（n = 1 + a_t、W = B + w）、`tree3`、`tree3_nonneg`。
- Short3：`piece3`（2 つの切れ目の水準への射影、生成元の錐）、生成元の三つ組の値 `gen3_val`、上界 `tree3_bounds`（`entOK`）。Short3F：3 段の形式、`kron_at`、`gen3_zero`（ずれの合わない三つ組は 0）。
- Short3C / Short3CK：閉じた 3 段 `closed3`（チャンク 15 個、約 7 分、ピーク約 12.7 GB）。
- ShortRowData（converter/short/gen_rowcerts.py が生成）/ ShortRow：開始行の証明書 196 件、`row_comb_nonneg`、`rowCover_ok`。
- Short3O / Short3OK：開いた 3 段 `open3`、`B3O_le`（チャンク 31 個、約 13 分）。
- 注意：重いチャンクのファイルには `set_option Elab.async false` を置く（並行に精緻化するとメモリ不足になる）。

### Phase 25 で行ったこと

- Short2K：2 段の検査をクロネッカー判定に置き換えた（`tree2`、`pair_nonneg`、`gen2_zero`。開いた 2 段は端の開始行だけ）。約 5 分 → 約 46 秒。
- ShortPoly を削除した。Short2C、Short2O には `piece2`（生成元の組の仮定を受け取る形）と下界 `B2C_le`、`B2O_le` が残る。
- テスト N19、N20 を反証テスト R16、R17 に移した（大きな整数の偽の判定は、カーネルの型の不一致として報告されるため）。

### Phase 26 で行ったこと

- UConeK：S88 の U 部分の錐の三角形と項目をクロネッカー判定で検査する（式 `numK`、`sgnK`、点 `ptU`、箱 SU = 8、wU = 36）。`C1U_of_entryK`。UConeSound はこれを使う。外積のデータ（crossAll）と UCone.lean の展開用の補題は削除した。
- KronCN に正の判定 `kron_pos`（`kronPos`）、KronTree に変数ごとの指数の上界（`dgV`、`tree_cnV`、`tree_posV`）。KronCN は PolyCert と Mathlib だけを取り込む。
- `EnzymeLoadingLean.Core`：S151 への道の結果だけ。再現はこれをビルドすればよい。
- 実測：FFCheck0 780 秒（1、4 も同程度）、VxCheck2 516 秒（4 も同程度）、UBaseData 437 秒。いずれも変数 7〜10 個の鎖の証明書で、クロネッカー判定は使えない。

### Phase 27 で行ったこと（FEASIBILITY_REPORT_PHASE27_JA.md）

- M1-b の K・P 部分：`EL.S91.S91_KP`（Proposition S91 の (C2)、(C3)、T ≥ 4、W ≥ W*）。類の値 `classVal2` と分解 `classVal2_split`（U 項 + K 項 + P 項）。
- 縮約：K 行 = Σ_p B_p u_p（level 2 の 3 部分）。判定は u_p について線形で、u_p は生成部分 14、14、12 個の三角形のクラメル結合。カーネルは生成部分の判定 9,888 件、所属 2,772 件、三角形 119 個、代表ブロック 144 件を確かめる（S91KPCheck 313 秒）。v2.31 の 46,420 行の判定は不要になった。
- 判定は prefix_K の箱そのもの（Lemma S78 の D′、E は使わない）。変数 A、B、C、w（w = W + 1 − 2Ka − bc）。
- 生成：converter/s91_kp/gen_s91kp.py（データベースは gauge なしの規約で読む。Lean と同じ）。
- 素朴な方法（全テールをクロネッカー判定）は、カーネルのメモリが不足して失敗した。

### Phase 28 で行ったこと（FEASIBILITY_REPORT_PHASE28_JA.md）

- M1-b の U 部分：`EL.S91.S91_class_all`（結合した 48 テールを除く L − 2 上昇の類の値 ≥ 0）。Core には `S91_class`（例外テールを `excAllR` で仮定）まで。
- (C1) の cut L − 3 の枠組み `S91C1`（`stmt3`、`actual_C1_3`、`C1p`）。基底 21 個の証明書は v2.31 の u_parts_cert.json.gz から写す（gen_base.py）。
- 片の経路（gen_s91u.py、gen_zero.py）、例外テール 12,838（Phase 29 で 1,512 に縮約）。

### Phase 29 で行ったこと（FEASIBILITY_REPORT_PHASE29_JA.md）

- U 部分の経路に、悪い生成部分（部分 0 の g1、g4、部分 1 の g2、g4）を避ける部分三角形 151 個（`ptris`、`pmemH`）を使う。Phase 27 の三角形分割（`triT`、`S91Data.memH`）は K・P の判定にだけ使う。
- 悪い頂点が要る部分は 934 個中 104 個。例外テールは 1,512 個（ほかに結合した 48 個）、S91UExc0、S91UExc1 で約 6 分（以前は約 68 分）。S91Chunk は削除した。
- gen_s91u.py が zH も出力する（gen_zero.py は Phase 28 の記録として残す）。

### 残り（Theorem S151 へ）

- M1-b は Phase 31 で完了（`EL.S92.S91_class_complete`）。
- M1-c〜f：S137、S139、S98、S99〜S135、S140〜S149。M2：S52、S55 の接続。M3：ネットワークの水準。

### Phase 30 で行ったこと（FEASIBILITY_REPORT_PHASE30_JA.md）

- 結合した 48 テールの生きた語：`EL.S91.S92_alive`、`EL.S91.S91_class_alive`（死んだ語を除く類の値 ≥ 0）。
- 生きた K（P）三つ組の K 項 ≥ E − |s_c|（`kp_alive`）。Ka (E − |s_c|) ≥ k₁ Dz − s₁ s_c Ka − s₂ k₂ Q（`alive_weak`）。alive ベクトルは基底 42 本の U 三角形 14 個（`atris`）に入る（gen_alive.py、S91AliveCheck 約 42 秒）。v2.31 の ALIVE 証明書は使わない。
- KPStep、PrefixKP は変更していない（新しい補題は S91Alive にある。再ビルドを避けるため）。

### Phase 31 で行ったこと（FEASIBILITY_REPORT_PHASE31_JA.md）

- 死んだ語：`EL.S92.S92_dead`。L − 2 上昇の類の完成：`EL.S92.S91_class_complete`（M1-b 完了）。
- S92Chain：鎖の係数 `sc`、`Am`、`Ap`、`Bp`（WSI と偶奇の重み `sameW`、`othW`）。Theorem 25 との恒等式 `beta_link`、`delta_link`、`Q_link`。
- S92Dead：`dead_inv`（死んだ接頭辞の帰納法。X と比 n − 1 の運搬は停止、比 −(n+1)、−1 は鎖の継続）、`dead_bound`。文字の作用は `hint_ok`（xMaps、cMaps）。
- S92Def、S92Check、S92：極端な U 部分 32 個（`extOK1`、`ext_alg`）、残り 16 個は U 三角形 12 個（基底、極端、e_f のプール）。gen_dead.py。v2.31 の DEAD 証明書と τ ごとの領域は使わない。

### Phase 32 で行ったこと（FEASIBILITY_REPORT_PHASE32_JA.md）

- S136.lean：規則形の下界 `beta_ge3`、`beta_le_W`、`W_ge_3n`、`W_ge_entry`。U-DIAG `diag_l1`。Lemma S136 (c) `boxe_inv`（述語 `Bx`、`bx_carrier`、`bx_entry`、文字のデータ `hint2_ok`、`first_kp_ok`）。K 項 `kterm_boxe`。
- S137.lean：最後の生成元 `genL1`（42 個、TierDB.lastL の番号）、`colT`、`classVal1`、`classVal1_split`、`kp1_all`、`S137_KP`。
- 調査：cut L − 3 への再切断は尾 10,640 個（不採用）。(C1) at L − 1 の素朴な上界は領域 G なしでは不成立。

### Phase 33 で行ったこと（FEASIBILITY_REPORT_PHASE33_JA.md）

- S137 の完成：`EL.S92.S137_class`（S137Class.lean）。
- S137C1.lean：cut L − 1 の (C1)（`L3` = lvl2 を 2 回、`cut_lvl3`、`stmt1`、`actual_C1_1`、`C1p_of_stmt1`、`certsOK1`、`C1p_of_certs1`）。S139-STEP1 でもそのまま使える。
- 縮約：(C1) が必要な 54 本（U 部分 22、alive 32）が 9 本の錐に入る。証明書は 9 本（S137C1CertA/B/C、1 本約 100 秒、並行ビルド不可）。三角形 14 個（e_f は不要）。alive 証明書の absp は不要（同じ乗数列が ∓ t_c の両方に効く）。
- 死んだ語：`A2_bound`（S137Dead）で A₂·x ≤ z²。U 部分ごとに 3 件のクロネッカー判定（`deadOK1`）。
- `U_cases`：S82_U の変形（W ≥ n_t だけを仮定）。
- データ：converter/s91_u/gen_s137c1.py（約 3 分、信用しない）。

### Phase 34 で行ったこと（FEASIBILITY_REPORT_PHASE34_JA.md）

- S139Lev2：Lemma S93（`spec2`、`mid2_all`。Lean のデータの符号は κ⊥ = (pt, −kt)、FC は KP に −κ_KU、C1 は +κ_PU）、`pre2`、`lev2_inv`（零か、(G, w) と不変式 `SInv`）。比は作らない。
- S139U：`InF`、`ratio_body`、`kp_ratio`、`C1F`（線形、鏡映対称）、`pieceNd`（U-DIAG なし）、`stmtN`（U データは a = n₀、b = 1 の 4 変数）、`C1F_of_certsN`。
- S139Step1：`S139_step1`（KP 以外の項 ≥ 0）。開始の比 `start_ratio`、分割の開始は行ごとの和、Step 1 のベクトル 120 本を 12 本の錐（証明書 6 本）。`dom_S139`。データは converter/s139/gen_s139c1.py。
- 証明書ファイル S139Step1CertA/B は 1 本ずつビルドする。

### Phase 35 で行ったこと（FEASIBILITY_REPORT_PHASE35_JA.md）

- S139KP：`kp_inv`（KP 行の不変式 |kt|、|pt| ≤ kp。入口と運搬は Phase 32 の fcOK、c1OK、carOK）、`InF_l1`、`kp_term`、開始の判定 `startKPOK`、`kpPartOK`。
- S139Class：`classVal0`（level 2 の閉じた語の値）、`S139_value`（23 × 29 の組で値 ≥ 0）。

### Phase 36 で行ったこと（FEASIBILITY_REPORT_PHASE36_JA.md）

- S139DeadAlg：`dead_alg_pos`、`dead_alg_neg`（停止値 A を消す恒等式）、核 `core_*`（3 変数の多項式 9 個、positivity）。
- S139DeadChain：`Q_link1`、`Q_link2`（停止段 m + 1、m + 2 の二次式）、`Bp_ge`、`c2_ge`、`dead_tau_pos`、`dead_tau_neg`、開始の 6 族の `dead_17`〜`dead_27`（τ ≤ m + 2 ごとに (c + 1)S ≤ V）。

### Phase 37 で行ったこと（FEASIBILITY_REPORT_PHASE37_JA.md）

- S139DeadInv：`uchain_inv`（level 2 の U 行の鎖の不変式。すべての接頭辞で、KP が開始から運搬だけで生きているか、最後の停止段 τ の鎖の上界 −y_i ≤ Am + e_iΠ、y_i ≤ Ap + e_iΠ が成り立つ。e₁（e₂）は C1（FC）の停止だけで、そのとき KP の先頭は ±PU（±KU）の先頭）。
- S139DeadVal：`dead_tau_negS`（逆符号でずれのある τ の消去）、`dead_val_Ppos`・`Pneg`・`Kpos`・`Kneg`（死んだ語の値 V ± (c + 1)kp ≥ 0。前提は組ごとの多項式判定）。

### Phase 38 で行ったこと（FEASIBILITY_REPORT_PHASE38_JA.md）

- S139DeadData：表 `deadPairs`（92 組、`DPair`）と判定 `deadOK`、`dead_all`（カーネル判定）、`dead_cover`。
- S139Dead：`hex_body`（F₀ の 6 角形）、`start_Y`、`dead_setup`、`S139_dead`、`S139_dead_ik`（特別な最後の生成元の死んだ語で val01 ≥ 0）。

### Phase 39 で行ったこと（FEASIBILITY_REPORT_PHASE39_JA.md）

- S139Alive・S139Special：`W_ge_Pi`、`pick_P`／`pick_K`、`alive_val_*`、`combine`、`kp_W`、`special_P`／`special_K`、`aliveOK`／`alive_all`、`S139_special`、`S139_class`（Proposition S139 の完了）。
- S139DeadInv の変更：`carrier_grow`、`KPc` の第 3 条件、`uchain_inv` の左の選択肢に鎖の上界。

### Phase 40 で行ったこと（FEASIBILITY_REPORT_PHASE40_JA.md、計画は PLAN_COMPLETION_JA.md）

- S98Def・S98Cone・S98Check・S98Step・S98：左右の多面錐、引き戻しの判定 `midOK`、`left_inv`、`right_inv`、`S98_bounce`（Theorem S98、T ≥ 4）。
- S98Check はカーネル判定に約 280 秒、最大 10 GB を使う。ほかの重いビルドと同時に走らせない。

### Phase 41 で行ったこと（FEASIBILITY_REPORT_PHASE41_JA.md）

- S140Def・S140Check・S140：別の大きさの領域（`iWm`、`iWe`）での判定 `chkG`、一般の付値での健全性、`S140_raw`、`S140_open`。
- S149Def・S149Check・S149CheckRise・S149：六角形の錐 `CLH`、level 2 の錐 `CLO`、`left_inv2`、`S149_raw`（T ≥ 2、跳ね返りなし）、`open_all`（開始が開いた経路のすべての連結な語、T ≥ 4）。
- S149CheckRise はメモリ最大 12.9 GB。ほかの重いビルドと同時に走らせない。
- 計画表の訂正：M1-a（S60、S150）は Phase 23〜24 で完了済み。

### Phase 42 で行ったこと（FEASIBILITY_REPORT_PHASE42_JA.md）

- S135Sums・S135Ineq：重みつき和の分解、余裕の不等式 `slack_glob`、`slack_chain`、`slack_stop`。
- S135Lev2・S135Last：level 2 の不変式 `Inv2`、`Inv2_step`、最後の文字 `last2_sound`。
- S135Prefix・S135RiseDef・S135Chain・S135Rise・S135RiseCheckT・S135RiseCheckF・S135RiseInv：上がる前の行、頂点での判定、鎖の文字、`rise_inv`。
- S135：`S135_class`、`S135_word`（1 ≤ j ≤ L − 3 で上がる、跳ね返りのない閉じた語）。`lv_pre`、`lv_post`、`profile`、`val_dead` は、語の値を行に直すための補題で、統合にも使える。

### Phase 43 で行ったこと（FEASIBILITY_REPORT_PHASE43_JA.md）

- ClosedAll：`letter_red`（1 文字を錐の生成元に置き換える）、`cover_*`（生成元の被覆）、`closed_all`（T ≥ 4 の閉じた連結な語）。
- SafeTransfer：`safe_transfer`（T ≥ 3、すべての語）、`safe_transfer2`（T = 2）。M1 の最終形。
- SafePositions：`safe_positions`（実際の位置の局所文字）。

### Phase 44 で行ったこと（FEASIBILITY_REPORT_PHASE44_JA.md）

- **Theorem S151 を証明した**：`EL.Cascade.S151 : S151Statement cascade`（標準 3 公理、T ≥ 3、反応ネットワークの水準）。
- SignReduction（`stable_of_kernel`）、Minors・TierElim（`transfer_schur`）、LetterTensor・TierExpand・TierCone（`tier_cone`）、ChainInj（`chain_inj`）、ChainPos（`vec_pos0`、`vec_pos19`）、CascadeKernel（`cascade_kernel`）、CascadeNet（カスケードの定義）、CascadeMain（`S151_net`、`S151`）、CascadeExists（`exists_state`）。
- Theorem 1、Lemma 2、Lemma 3、Lemma S52 は使わない経路にした。
- `EnzymeLoadingLean.Core` は S151 に必要なファイルだけを取り込む。

### Phase 45 で行ったこと（FEASIBILITY_REPORT_PHASE45_JA.md）

- **定理25の全体を証明した**：`EL.Cascade.S54`、`EL.Cascade.Theorem25`（標準 3 公理、T ≥ 3）。
- SignFlip（`exists_negative`、`separate`）、CascadeFlip（`unsafe_of_data`）、SharpChain（`chain_unsafe`）、Sharp（`elim`、`wrong_mid`、`wrong_odd`、`wrong_main`、`wrong_extra`、`S54_net`）。
- 整理版のブランチ lean-theorem25：必要な 238 ファイル、README.md、PROOF.md、MODULES.md、check.sh。

### Phase 46 で行ったこと（FEASIBILITY_REPORT_PHASE46_JA.md）

- 定理5（`EL.NSite.Theorem5`、`Theorem5_clamped`）と、定理25の不安定性（`EL.Cascade.S54_unstable`）を証明した。
- 整理版に加え、公開用の資料（Release の本文、手順書、CITATION.cff、.zenodo.json）を作った。

## 残っていること（利用者の判断が要る）

1. 整理版の公開（main への統合、Release、Zenodo）。承認なしに行わない。
2. 原稿の改訂で S54 の短い証明を使うかどうか。

### 資源についての注意

- 鎖の証明書の検査は、1 項目あたり約 2 秒（カーネル）でした。UConeChecks（錐の検査）は約 73 分、メモリ最大約 9.7 GB です。lake は複数のファイルを並行してビルドするので、重いファイルは 1 つずつ `lake build <名前>` で順にビルドしてください。VxCheck の 1 ファイル（2 類）で約 8 分、FFCheck の 1 ファイル（4 テール）で約 10 分です。
- 大きな Python の標本処理を Lean のビルドと並行させないでください（メモリ不足になります）。

## 再現

```
lake exe cache get
bash tests/run_phase45.sh
cat tests/phase45_progress.log
```

### Phase 53 で行ったこと

- METHOD_PROBLEM_REDUCTION_JA.md（方法の記録、逆順の構想、数値の試行 A・B）。予想の式は未証明。公開（別 DOI の推奨、lean-v1.0.0）は利用者の回答待ち。

- 2026-12-29：Zenodo の予約 DOI 10.5281/zenodo.25754836（別レコード）を lean-final（1790eab33aa5320e773ec7887bb577de4a979d60）に記入。配布 ZIP の展開から check.sh ALL PASS。tag lean-v1.0.0、GitHub Release、Zenodo の公開は承認待ち。入力内容は ZENODO_FORM_JA.md。

- 2026-12-30：**公開済み**。タグ lean-v1.0.0（1790eab33aa5320e773ec7887bb577de4a979d60）、GitHub Release（Latest は v2.31 のまま）、Zenodo 10.5281/zenodo.25754836（version 1.0.0、2 ファイルの md5 は手元と一致）。タグは利用者が作成（この環境からタグは送信できない）。以後、lean-v1.0.0 と lean-final は変更しない。次の候補：同じ酵素対の多段と輪の予想の Lean 証明（METHOD_PROBLEM_REDUCTION_JA.md 6.2）。

- 2026-12-30 **Phase 54**：ブランチ lean-graphs（252626f940e3aa1ff320b92293978a29ecd861d4）で、酵素共有の一般定理 EL.graphs（任意の共有グラフ、同じ酵素対の多段、輪、共有によらない安全な負荷 1/(2N−1)）を証明。check.sh ALL PASS、テスト 23 件（次は R77、P63）。公開版 lean-v1.0.0 は不変。次の候補：文献調査、カスケードの輪への拡張、論文化の判断。

- 2026-12-30：文献調査 LITERATURE_REVIEW_SHARING_JA.md。同じ定理は見つからず。最も近いのは Joshi–Nguyen 2026（arXiv:2611.02523、基質の輪）、Feliu–Wiuf 2011、Barabanschikov–Gunawardena 2019。手法は Brualdi 1982 の型。Kang 2026（本編の定理5を引用、1 基質のみ、重複なし）は確認済み。GitHub の lean-graphs 自動検査は成功。

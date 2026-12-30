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

# CHECKPOINT — 優先度8 Lean 形式化 Phase 52（2026-12-26）

## 報告言語（必ず引き継ぐこと）

途中経過、作業説明、障害報告、数学的説明、検証結果、最終報告、引継ぎプロンプトは、**すべて日本語**で書く。短い進捗メッセージも例外ではなく、英単語や他言語の語句（「Ich…」「Next, ...」など）を混ぜない（Phase 08、Phase 09、Phase 10、Phase 11 の指示でも再度指摘された）。Phase 12〜26 でもこの規則を引き継ぐ。コード、識別子、検証ログ、国際公開用 README だけは英語でよい。コード、識別子、検証ログ、国際公開用の README は英語のままでよい。

## 状態

- **Phase 52**：公開前の残項目を片付けた。定理5のキナーゼ固定、定理18の交差条件、定理1の階数の条件、モジュールの森（`T12F`）。`EL.main` は 27 主張。GitHub の自動検査 `check` を追加。最終形はブランチ lean-final（09c4c09c4db4c6bb2efd58b721c39e6913bf1695）、37 モジュール。報告は FEASIBILITY_REPORT_PHASE52_JA.md。使用済みのテスト番号は R75、P61。公開は、Zenodo の DOI の予約と利用者の承認を待つ（手順は PUBLISH_STEPS_JA.md）。

- **Phase 51**：定理1、12〜14、系6、26、27、命題4（正確な部分）、11、15〜17を証明した（標準 3 公理、証明書なし）。`EL.main` は 21 主張。接合（`glue`）、反例の拡張（`extend`）、流束の向き（`step_two`、`safe_class`）。定理7は接合で短縮。最終形はブランチ lean-all（19acb9baf7c7d74c5553d6aebc87f5a8595e281f）、35 モジュール、ビルド約 4 分。報告は FEASIBILITY_REPORT_PHASE51_JA.md。使用済みのテスト番号は R74、P60。公開（タグ、Release、Zenodo）は未承認。

- **Phase 50**：検証コストの削減。定義と主張を Statement.lean（389 行）に集め、`EL.main` で全主張を証明。Mathlib は使う部分だけ（170 MB）。回路を `shared` に統一し、共通の証明を Shared.lean に集約。nanoda による第二の検査（second_kernel.sh）。最終形はブランチ lean-light（bbb0fe967141c7338ba64ad9738fc1c302d622ff）、28 モジュール、ビルド約 3 分。報告は FEASIBILITY_REPORT_PHASE50_JA.md。使用済みのテスト番号は R71、P58。公開（タグ、Release、Zenodo）は未承認。

- **Phase 49**：定理19、20、22、23を両側とも証明し、定理5、7、18〜25がそろった（標準 3 公理、証明書なし）。最終形はブランチ lean-long-paths（17c97440ba73248d49850533c2930a6c10bf23d7）。28 モジュール、ビルド約 6 分。定理18・21は定理20・22の系にした。報告は FEASIBILITY_REPORT_PHASE49_JA.md。使用済みのテスト番号は R71、P58。公開（タグ、Release、Zenodo）は未承認。

- **Phase 48**：**一般の判定定理**（`EL.Gen.safe_of`、`unsafe_of`）を証明し、定理5、7、18、21、24、25を一つのネットワーク定義から証明書なしで導いた（標準 3 公理）。最終形はブランチ lean-general（6fb247bc5c4ad1d72f74ef947b25bb36f07e4073）。21 モジュール、ビルド 4 分 10 秒。残りは定理19、20、22、23（長い経路）で、z の不等式の比較が残る。報告は FEASIBILITY_REPORT_PHASE48_JA.md。使用済みのテスト番号は R69、P56。公開（タグ、Release、Zenodo）は未承認。

- **Phase 47**：**定理25の安全側（S151）の短い証明を得た**（証明書なし、標準 3 公理）。伝播（`propagate`）→ 包絡（`env`）→ 鎖（`chain`）→ 4 種類の形式による矛盾（`core`）。定理5と定理25の全体が 20 モジュール、ビルド 3 分 28 秒。最終形はブランチ lean-theorem25-short（3cc2311e9ba80ae49586d1fa086ddc7034412e54）。このブランチ（lean-phase47）には途中の 3 ファイル（Envelope、Propagate、ShortCore）だけがある。報告は FEASIBILITY_REPORT_PHASE47_JA.md。公開（タグ、Release、Zenodo）は未承認。

- **Phase 46**：定理5と、閾値の上での不安定性を証明した。報告は FEASIBILITY_REPORT_PHASE46_JA.md。テスト P50、P51。

- **Phase 45**：**定理25の全体を証明した**（`EL.Cascade.S54`、`EL.Cascade.Theorem25`、標準 3 公理）。経路：`exists_negative`（e_r は各 1/x_s の 1 次式）→ `unsafe_of_data`（分離定理）→ `chain_unsafe`（段ごとの増幅）→ p の消去で全形式。S53、S22 は使わない。整理版はブランチ lean-theorem25。報告は FEASIBILITY_REPORT_PHASE45_JA.md。テスト R64、P48、P49。

- **Phase 44**：**Theorem S151 を反応ネットワークの水準で証明した**（`EL.Cascade.S151 : S151Statement cascade`、標準 3 公理、仮定なし）。経路：符号を核の条件に直す（`stable_of_kernel`）→ 転送 = 変数 1 つの消去（`transfer_schur`、`chain_inj`）→ 段の行列は局所文字の錐（`tier_cone`）→ 1 つの単項式から厳密な正（`vec_pos0`、`vec_pos19`）→ `cascade_kernel` → ネットワーク（CascadeNet、CascadeMain）。Theorem 1、Lemma 2、Lemma 3、S52 は使わない。仮定の充足可能性 `exists_state`。残り：S54（鋭さ）は未証明なので、Theorem 25 は安全側だけ。報告は FEASIBILITY_REPORT_PHASE44_JA.md。テスト R61〜R63、P45〜P47。

- **Phase 43**：転送行列の水準での安全側（M1）を完成した。`EL.ClosedAll.closed_all`（T ≥ 4 の閉じた連結な語）、`EL.Safe.safe_transfer`（T ≥ 3、W ≥ W\*、すべての語）、`safe_transfer2`（T = 2）、`safe_positions`（実際の位置の局所文字。主張に保存データベースは現れない）。標準 3 公理。S151 は未証明で、残りは S52（行列式と転送の一致）、ネットワークの構成、Theorem 1、Lemma 2、Certificates、Lemma 3。報告は FEASIBILITY_REPORT_PHASE43_JA.md。テスト R59、R60、P43、P44。

- **Phase 42**：閉じた経路で 1 ≤ j ≤ L − 3 で上がる語（S99〜S135）を閉じた（`EL.S135.S135_word`、`S135_class`、標準 3 公理、すべての保存された文字、値は S58 の `val`）。上がった後の誤差の閉じた式 θ_j = X_j(Z_j + 2)/(W − X_j) と、行ごとの不変式 `Inv2`。上がる文字は 8 + 4 + 4 の頂点で判定し、例外の 9 文字（ブロックごと）は鎖の不等式 `CL_step` で扱う。M1-e 完了。(H2) の類はすべて個別に証明済み。残りは、生成元の類（S88、S91〜S92、S137、S139）をすべての文字の `val` の形に統合すること、M2、M3。報告は FEASIBILITY_REPORT_PHASE42_JA.md。テスト R55〜R58、P41、P42。

- **Phase 41**：開始が開いた経路（S140〜S149、T ≥ 4）を閉じた（`EL.S149.open_all`、標準 3 公理）。跳ね返りのない語は T ≥ 2 と W + 1 ≥ n₀M(3n_L + 4) + M だけで ≥ 0（`S149_raw`）。左の行に level ごとに 1 つの錐（level 1 は六角形、level 2 の比の上界は B + 4Π/(3n_L + 4)）。M1-f 完了。M1-a（S60、S150）は Phase 23〜24 で完了済みで、計画表の更新漏れを訂正した。M1 の残りは M1-e（S99〜S135）だけ。報告は FEASIBILITY_REPORT_PHASE41_JA.md。テスト R50〜R54、P39、P40。

- **Phase 40**：Theorem S98（跳ね返りのある語、閉じた開始と開いた開始、T ≥ 4）を閉じた（`EL.S98.S98_bounce`、標準 3 公理）。値は S58 の `val`、語はすべての保存された文字。左右それぞれ level ごとに 1 つの多面錐を置き、すべての文字が錐を保つ。M1-d 完了。報告は FEASIBILITY_REPORT_PHASE40_JA.md。テスト R48、R49、P38。

- **Phase 39**：Proposition S139 を閉じた（`EL.S139.S139_class`、23 開始 × 33 最後の生成元、標準 3 公理）。特別な最後の生成元は、生きた語と死んだ語を 1 つの議論で扱う（`S139_special`）。U 部分は ≥ −(c + 1)ΠX（X ≤ π₁₈）、KP 部分は ≥ Wπ₁₈、(c + 1)Π ≤ W。M1-c 完了。次は M1-d（S98）。報告は FEASIBILITY_REPORT_PHASE39_JA.md。テスト R46、R47、P37。

- **Phase 38**：Proposition S139 の特別な最後の生成元（175、181、247、255）の死んだ語を閉じた（`EL.S139.S139_dead_ik`、23 開始 × 4、標準 3 公理）。組ごとの判定は 92 行の表 `deadPairs` を 1 回のカーネル判定 `dead_all` で確かめる。KP 行のない開始の比は F₀ の 6 角形にある明示的な比（`hex_body`）を使う。S139 で残るのは、特別な組の生きた語と `S139_class`。報告は FEASIBILITY_REPORT_PHASE38_JA.md。テスト R44、R45、P36。

- **Phase 37**：level 2 の U 行の鎖の不変式（`EL.S139.uchain_inv`）と、特別な組の死んだ語の値（`dead_val_Ppos`、`dead_val_Pneg`、`dead_val_Kpos`、`dead_val_Kneg`）を証明した（標準 3 公理）。運搬以外の文字はすべて停止になる（FC、C1 は X の写像のずれ）。そのため不変式はすべての語で成り立ち、死んでいるかは KP の先頭によるずれの制限としてだけ入る。組ごとに残るのは多項式判定で、60 組すべてで係数が非負になることを確かめた（Python、探索用）。残りは、その判定の Lean 化と開始の比の上界、生きた語、`S139_class`。報告は FEASIBILITY_REPORT_PHASE37_JA.md。テスト R42、R43、P35。

- **Phase 36**：Proposition S139 の特別な最後の生成元（175、181、247、255）のうち、死んだ語（KP 行が cut で 0）の停止段の消去を証明した（`EL.S139.dead_17` ほか開始の 6 族、標準 3 公理）。鎖は座標ごとに分かれる。停止段 τ ≤ m + 2 は Q_link（τ ≤ m）と新しい Q_link1、Q_link2 で消える。残る核は 3 変数の多項式 9 個で、係数はすべて非負（positivity）。残りは level 2 の死んだ語の不変式（鎖の上界を出す部分）、生きた語、`S139_class`。報告は FEASIBILITY_REPORT_PHASE36_JA.md。テスト R40、R41、P34。

- **Phase 35**：Lemma S138 (d)（`EL.S139.kp_inv`、KP 行の不変式 |kt|、|pt| ≤ kp）、KPPART と Proposition S139 の特別でない最後の生成元 29 個（`EL.S139.S139_value`、値 ≥ 0）を証明した（標準 3 公理）。入口の下界は Phase 32 の文字の判定（fcOK、c1OK、carOK）だけで出る。残りは特別な 4 個の最後の生成元（56 組）。報告は FEASIBILITY_REPORT_PHASE35_JA.md。テスト R38、R39、P33。

- **Phase 34**：level 2 の接頭辞（Lemma S93、Lemma S138 (b)、`EL.S139.lev2_inv`）と Proposition S139 の Step 1（`EL.S139.S139_step1`、KP 以外の項 ≥ 0）を証明した（標準 3 公理）。比を作らず (G, w) の不変式で伝播し、分割の開始は行ごとの和に分け、Step 1 のベクトル 120 本を 12 本の錐（証明書 6 本）に縮約した。残りは KP 項と特別な 4 個の最後の生成元。報告は FEASIBILITY_REPORT_PHASE34_JA.md。テスト R35、R36、R37、P32。

- **Phase 33**：Proposition S137 を完成した（`EL.S92.S137_class`、level 1 に留まる閉じた語の値はすべて ≥ 0、標準 3 公理）。cut L − 1 の (C1) が必要な 54 本のベクトルを 9 本の錐に縮約し、証明書は 9 本だけ kernel で検査する（約 100 秒 × 9）。alive 証明書の absp は不要、死んだ語では停止段 τ が消える（`A2_bound`）。報告は FEASIBILITY_REPORT_PHASE33_JA.md。テスト R32、R33、R34、P31。

- **Phase 32**：Lemma S136 (c)（`EL.S92.boxe_inv`）と、規則形の下界（`W_ge_3n`、`W_ge_entry`）、U-DIAG（`diag_l1`）を証明した。Proposition S137 の K・P 項（`EL.S92.S137_KP`、level-1 の最後の生成元 42 個）も証明した（標準 3 公理）。S137 の U 項と結合した生成元は Phase 33。報告は FEASIBILITY_REPORT_PHASE32_JA.md。テスト R30、R31、P30（229 件）。

- **Phase 31**：死んだ語（Proposition S92）を証明し、L − 2 で上昇する類の値がすべて ≥ 0 になった（`EL.S92.S92_dead`、`EL.S92.S91_class_complete`、標準 3 公理、M1-b 完了）。論文の経路（Proposition 109）で、鎖の上界の帰納法（`dead_inv`）と Theorem 25 の規則形との恒等式（`Q_link`）を使う。τ ごとの領域と DEAD 証明書は不要（S92Check 約 45 秒）。報告は FEASIBILITY_REPORT_PHASE31_JA.md。テスト R28、R29、P29（226 件）。

- **Phase 30**：結合した 48 テールの生きた語（接頭辞の f = 0、または K・P 部分が生きている）を証明した（`EL.S91.S92_alive`、`EL.S91.S91_class_alive`、標準 3 公理）。K 項の下界を加えた alive ベクトルが基底 42 本の U 三角形（14 個）に入るので、新しい証明書は不要（S91AliveCheck 約 42 秒）。残りは死んだ語（Proposition S92 本体）。報告は FEASIBILITY_REPORT_PHASE30_JA.md。テスト R26、R27、P28（223 件）。

- **Phase 29**：Proposition S91 の (C1) の証明を簡素化した。U 部分の経路で悪い生成部分を避ける部分三角形（151 個）を使い、例外テールを 12,838 個から 1,512 個（ほかに結合した 48 個）に減らした。例外の検査は約 68 分から約 6 分（S91UExc0、S91UExc1）。主定理 `EL.S91.S91_class_all` は同じ（標準 3 公理）。報告は FEASIBILITY_REPORT_PHASE29_JA.md。テスト R24、R25、P27（220 件）。

- **Phase 28**：M1-b の U 部分（Proposition S91 の (C1)）を証明した。結合した 48 テールを除く L − 2 で上昇する類の値は ≥ 0（`EL.S91.S91_class_all`、標準 3 公理）。基底 42 本（証明書 21 個）、片 2,188、零分子 5,021、例外テール 12,838。S91UCert 約 17 分、S91UPieces 約 13 分、S91UExc0〜11 約 68 分。報告は FEASIBILITY_REPORT_PHASE28_JA.md。テスト R22、R23、P26（217 件）。

- **Phase 27**：M1-b の K・P 部分（Proposition S91 の (C2)、(C3)）を証明した（`EL.S91.S91_KP`、標準 3 公理）。level 2 の部分への分解と錐の縮約（生成部分 14、14、12 個、三角形 119 個）によって、46,420 行の判定を生成部分の判定 9,888 件と所属 2,772 件に置き換えた。S91KPCheck は 313 秒。報告は FEASIBILITY_REPORT_PHASE27_JA.md。テスト R20、R21、P25（214 件）。

- **公開版:** v2.31 は凍結済み。main とタグ v2.31 は 3e68c6e、Zenodo は 10.5281/zenodo.24453096。どれも変更していない。
- **Lean の作業:**
  - lean-phase01 は d7d1245。
  - lean-phase02 は 63a3d0a。
  - lean-phase03 は b3bdb3d。
  - lean-phase04 は f2a1da3。
  - lean-phase05 は 30deda3ac74ecff0e7c0ee706281f159ee6f06c5。
  - lean-phase06 は 783d32af924d06b082482b9d9bd8e43ffaa2b781。
  - lean-phase07 は ea04d76f4cebaafc741a9a8c96c12ad4b4ad8d0f。
  - lean-phase08 は 5dec31aee2e6aa11273d83b369c0c37e48fa08df。
  - lean-phase09 は fce492eed7765c3e57fcb5897b90bae656888337。
  - lean-phase10 は 293a0671465b2020a2f3f1e9844a48e0b7a5bf79。
  - lean-phase11 は b7eb8e3（Phase 11 継続分まで）。
  - lean-phase12 は f5244ad（Phase 12）。
  - lean-phase13 は 5f737b9（Phase 13）。
  - lean-phase14 は cbdd690（Phase 14）。
  - lean-phase15 は be9ffd2（Phase 15）。
  - lean-phase16 は be94b2e（Phase 16）。
  - lean-phase17 は 54a7194（Phase 17）。
  - lean-phase18 は f4a29af（Phase 18）。
  - lean-phase19 は de0e45f（Phase 19）。
  - lean-phase20 は 8e9bf19（Phase 20）。
  - lean-phase21 は 829e937（Phase 21）。
  - lean-phase22 は 42e5bff（Phase 22、ROADMAP_S151_JA.md）。
  - lean-phase23 は f23f7b4（Phase 23）。
  - lean-phase24 は a63bcb8（Phase 24）。
  - lean-phase25 は 85c346f（Phase 25）。
  - lean-phase26 は 85c346f から派生したブランチ（commit は報告に記載）。
- **Phase 02:** 限定試験は完了した（判定は PARTIAL。詳しくは FEASIBILITY_REPORT_PHASE02_JA.md の §8）。
- **Phase 03:** ブランチ lean-phase03。判定は PARTIAL（FEASIBILITY_REPORT_PHASE03_JA.md の §6）。
  - 奇数 T では、任意の長さの経路と W ≥ W* から、領域の非負性と 11 制約 G ≥ 0 を証明し、U001 と 44 件につないだ（`EL.Path.region_and_G`、`U001_odd_path`、`batch_odd_path`）。
- **Phase 04:** ブランチ lean-phase04。判定は PARTIAL（FEASIBILITY_REPORT_PHASE04_JA.md の §3）。
  - 偶数 T の主形式・追加形式、統一 W*（`EL.Path.WstarT`）、両偶奇の領域と G（`region_and_G_all`）、U001 と 44 件への接続（`batch_all_parities_path`）、Lemma S89（`S89_all`、`S89_even_identity`）、X_t・Z_t・Π_t を証明した。
  - 抽象 Bellman 補題、H₀、DIAG の基底段を証明した。具体的な S64、S68、8 ピースの上界、実経路の (C1) は未着手（SUPPORT_FUNCTION_AUDIT.md）。
  - CascadeModel の loading を全酵素に修正し、命題を両偶奇で定義し直した（証明はない）。
- **Phase 05:** ブランチ lean-phase05。中核条件を達成した（FEASIBILITY_REPORT_PHASE05_JA.md）。
  - 37 文字を転記し、凍結 DB と照合した。段ごとの到達集合（`EL.S64.Ht`）を定義した。8 方向への帰着補題（`EL.Cones.ray_reduce`）と 296 個の不等式（`EL.Letters.letters_ok`）をカーネルで検査した。
  - 具体的 Lemma S64（`S64_eq`、基底段を含む）、PREM-SIDED、DIAG、S68 の大きい側の等式、8 ピースの上界を証明した。
  - **U001 と 44 件の実経路 (C1)**（`U001_actual_C1`、`batch44_actual_C1`）を、両偶奇・任意長で到達水準 2 で証明した。
  - 文字集合と H₀ の元の転送に対する完全性（水準 3）、S88、S151、Theorem 25 は未証明。
- **Phase 06:** ブランチ lean-phase06（FEASIBILITY_REPORT_PHASE06_JA.md）。
  - 20 状態の転送、局所外積の符号、符号ゲージを定義した（`EL.Transfer`）。
  - 凍結 DB の全 1,078 文字から H₀ と 37 文字を導き、`Horig = Ht` を示した。U001 と 44 件の (C1) は水準 3a に到達した（`U001_level3a`, `batch44_level3a`）。
  - 生成錐の健全性を示し、686 件の証明書を全数カーネル検査した。1,078 文字が 392 生成元の錐に入る（`letter_inCone`）。
  - 語への移送、U-CONE-LEMMA、適用領域（W ≥ W* ⇒ 全段で W ≥ 2n_t − 1）、sided 族補題、WBOUND（t ≤ L−2）を証明した。
  - 位置領域の hull、クラス分解、DB の導出（水準 3b・3c）、S55 全体、S88、S151、Theorem 25 は未証明。
- **Phase 07:** ブランチ lean-phase07（FEASIBILITY_REPORT_PHASE07_JA.md）。
  - 位置の hull の一般部分（H = Δ₁ − Δ₁、任意長の平行移動、A → B ⊆ C、多重アフィン頂点還元）を証明した（`EL.Hull`、POSITION_HULL_AUDIT.md）。
  - 列テンプレートから局所文字を生成し、全 398 単項式で保存文字 1,078 個と双方向に一致することをカーネルで確認した。ブロックアフィン性と最終段の平行移動不変性も全数検査した（`EL.LGen`、LOCAL_LETTER_DERIVATION_AUDIT.md）。
  - Lemma S56 と語の分類（任意長）を証明した（`EL.Words`）。U001 と 44 件の U 部分を生成元テールにつないだ（`EL.Tails`、WORD_CLASSIFICATION_AUDIT.md）。
  - 未了: S55 の接着補題（記号文字の評価写像）、外積代数との同型、水準 3c、個数 3,792 等の Lean 化、E〜G の本体。
- **Phase 08:** ブランチ lean-phase08（FEASIBILITY_REPORT_PHASE08_JA.md）。
  - S55 の接着: 詰め込み多項式の評価写像と繰り上がりなし（`EL.LGen.KPolySem`）、記号文字 = 実文字（`symLetter_sem`）、ブロックアフィン性、頂点代入、usedGroups の被覆、全段の平行移動を証明し、`S55_local`、`S55_translate`、`S55_translate_last`、`S55_word` を得た（S55_GLUE_AUDIT.md）。
  - 局所単項式の網羅性（`monomials_complete`）と、反復・5 列で外積が 0 になること。
  - S88 テール: 全 4,752 対の写像、3,792 非零、2,907 テール、1,716 U、1,178 K = P 鏡像をカーネルで検査し、テールと U の意味論の同値を証明した。族分割の個数 1,650/8/2/32/24 をラベル付きで検査した（TAIL_COVERAGE_AUDIT.md）。
  - 未了: TierPos からの合成とネットワーク行列（水準 3c）、小行列式との同型、族ラベルの意味、S82 の命題、E〜H の本体（S88_REMAINING_OBLIGATIONS.tsv）。
- **Phase 09:** ブランチ lean-phase09（FEASIBILITY_REPORT_PHASE09_JA.md）。
  - TierPos から S55 への接続と、語の版（`EL.TierLink`）。
  - K 行の ↔ と P 行の鏡映（`EL.TailCov.K_eq_iff`, `P_mirror`）。
  - 保存文字の水準 1 での分類と、prefix の不変条件（`EL.PrefixKP.mid_all`, `first_all`, `prefix_inv`）。
  - K/P の一般下界（`EL.KPStep`, `prefix_K`, `prefix_P`）。
  - 1,178 個の K 類の係数検査（`EL.KPCov.kcls_0..58`）。
  - S82 の分解と、全経路での K/P 寄与 ≥ 0（`EL.S82`）。
  - 44 件の U 類での (C1)（`EL.U44.C1U_44`）。
  - S88 の条件付き統合（`EL.S88Asm.S88_assembly`）。仮定 (hU) U 類 1,648 個と (hFF) 第 1 族 24 個は未証明。
  - C〜F は NOT-RUN（S88_REMAINING_OBLIGATIONS.tsv）。
- **Phase 10:** ブランチ lean-phase10（FEASIBILITY_REPORT_PHASE10_JA.md）。
  - U 部分の 5 変数緩和（`EL.ULow.W_link`、`h_sided`、`uLow_sound`、`C1U_of_uLow`）。
  - base 1,302 類をカーネルで全数検査し（`ucls_0..65`、`C1U_passList`）、新規 1,289 類の C1U を得た。
  - `remaining_hU10` により、hU は 359 類に減った（base 317、split 8、base4 2、vertex 32）。
  - 一般文字への多重線形帰着（`EL.GenRed.classValM_reduce`、`classValM_eq`、`S88_general`、`S88_letterAt`）。
  - D・F・G（split・base4、第 1 族の補償、vertex）は NOT-RUN。
- **Phase 11:** ブランチ lean-phase11（FEASIBILITY_REPORT_PHASE11_JA.md）。
  - 残存集合の完全性（`EL.RemSet.rem_iff`、`cover`。件数 359 / 317 / 1,333 をカーネルで認証）。
  - 領域制約（`EL.ULowDom.Zhalf`、`Xq_one`、`bL_even`、`bL_odd`、`W_link_odd`）。
  - 乗数付き低次元検証器（`EL.ULowM.certOK_sound`、`C1U_of_uM`）。
  - base 309 類の C1U（`C1U_idsM`）と、hU の 50 類への縮約（`remaining_hU11`）。
  - E〜G は NOT-RUN。
- **Phase 11 継続分（2026-12-18）:**
  - `EL.ULowDom.b0_even`、`b0_odd`、`bL2_cut`、`Xq_21`、`F_20`。
  - `EL.ULowM.C1U_of_uM2`、`remaining_hU12`：base 全 1,650 類。
  - `EL.ULowG.C1U_of_uG`、`C1U_split`：split 8 類、整数経路。
  - `C1U_base4`：base4 2 類、m ≥ 4。
  - `remaining_hU13`：整数経路では、残りは vertex 32 と base4（m ≤ 3）。
- **Phase 12:** ブランチ lean-phase12（FEASIBILITY_REPORT_PHASE12_JA.md）。
  - h の正確な鎖分解（`EL.Chain.chain_le`、`chain_stop`、`Cst_closed`、`concat`）。
  - 停止段の変数と Theorem 25 の形式（`EL.Vx.beta_tau`、`delta_tau`、`betaExtra_tau1`、`seg_eq`）。
  - 領域 U、D、U0 の制約の非負性（`cutG_nonneg`、`gD_nonneg`、`gU0_nonneg`）。
  - 停止値の上界と支配関係（`K_le_letB`、`K_le_letH0`、`K_dom`、`ip_pt_dom`）。
  - vertex 32 類と base4 2 類の C1U（実経路、全 m。`C1U_vx34`）。
  - `remaining_hU14`：第 1 族以外のすべての U 類で C1U（整数経路）。残る仮定は hFF だけ。
- **Phase 13:** ブランチ lean-phase13（FEASIBILITY_REPORT_PHASE13_JA.md）。
  - 前置部の分類と死んだ語の到達集合（`EL.FF.pre_class`、`Hd`、`Hd_sub`）。
  - 死経路の鎖上界（比 −1、n − 1 の C0 文字の支配を含む。`dead_le`、`dead_stop`、`CstD_closed`）。
  - Q₀、Q_{L−2} の非負性（`qxF_nonneg`）と死経路の鍵ごとの上界（`deadkey_bound`、`deadkey_bound0`）。
  - 生存経路（`kp_alive`、`alive_le`）と 1 テールの定理（`ff_value`）。
  - `hFF_proved`：統合定理の仮定 (hFF)（実経路、全 m）。`S88_full`：整数経路で S88（20 状態の転送）が仮定なしで成り立つ。
- **Phase 14:** ブランチ lean-phase14（FEASIBILITY_REPORT_PHASE14_JA.md、S88_STATEMENT_AUDIT_JA.md）。
- **Phase 15:** ブランチ lean-phase15（FEASIBILITY_REPORT_PHASE15_JA.md、H1_S59_AUDIT_JA.md）。
  - Proposition S59（部分経路の単調性、H1）を T ≥ 4 のすべてで証明した（`EL.H1.S59_last`、`S59_first`、`S59_sub`）。
- **Phase 16:** ブランチ lean-phase16（FEASIBILITY_REPORT_PHASE16_JA.md、S58_AUDIT_JA.md）。
  - Lemma S57（727 件の証明書）、Lemma S56（語の積の上）、Proposition S58（閾値を引数にした形）を証明した。
- **Phase 17:** ブランチ lean-phase17（FEASIBILITY_REPORT_PHASE17_JA.md）。証明の簡素化。
  - S57 を列の一致の検査 1 件に置き換え、証明書 727 件を削除した。S58 を外側の経路の形にし、閾値と (H1) を不要にした。
  - 論文の Theorem S88 を文言どおりの形で証明した（`EL.S88Paper.S88`、`S88_class`、`single_var_level`、仮定なし）。
  - 「論文の形の S88 には水準 3c が必要」という以前の記述を訂正した（水準 3c は S151 と Theorem 25 の課題）。
- **Phase 18:** ブランチ lean-phase18（FEASIBILITY_REPORT_PHASE18_JA.md）。S88 の (hU) の簡素化。
  - 第 1 族以外の U 類 1,692 個の U 部分は、24 本の端の方向が張る錐に入る。三角形 30 個と項目 1,664 件をカーネルで検査し、基底 28 類の (C1) から全体の (C1) を導いた（`EL.UConeBase.hU_cone`）。
  - S88Paper の依存から Phase 10〜14 の鎖を外した（189 → 146 ファイル、5.61 → 5.08 MB）。
- **Phase 19:** ブランチ lean-phase19（FEASIBILITY_REPORT_PHASE19_JA.md）。S88 の証明から Phase 02 のバッチ 44 件を外した。
  - 基底 9 類のうち 5 類を新しい乗数の証明書で、4 類をバッチの 4 件（UBase4Data）で示した。一般化した接続定理 `EL.U44.C1U_of_aligned`（UAlign）。
  - バッチ関係の定理を GLink・BothG・ActualC1・Tails・S88Asm から Level3a・TailsBatch・S88Asm44 に移した（名前は同じ）。
  - S88Paper の依存：146 → 128 ファイル、5.08 → 3.22 MB。論理的な依存の一覧：audit/LogicalDeps19.lean、audit/logical_deps_S88.log。
- **Phase 20:** ブランチ lean-phase20（FEASIBILITY_REPORT_PHASE20_JA.md）。U 条件の鏡映対称性（`EL.UMirror.C1U_mirror`、到達集合の鏡映 `EL.S64.Ht_mirror` から）。
  - 1,716 類の U 部分は s₁ ↔ s₂ で閉じる（対 779 組、固定 158 類）。錐の項目 1,664 → 911、三角形 30 → 18、基底の直接の証明 28 → 14 類（残りは鏡映）。
  - UConeChecks 3,888 → 2,027 秒。S88Paper の依存：128 → 123 ファイル、3.22 → 3.00 MB。
- **Phase 21:** ブランチ lean-phase21（FEASIBILITY_REPORT_PHASE21_JA.md）。類の値の鏡映対称性（σ：e₁ ↔ e₂、K ↔ P）。
  - 文字の閉性（中間 728、最初 79）と接頭辞の行の閉性 `EL.FF.pre_mirror`、第 1 族の tail の 12 組の対、`EL.FF.ff_value_mirror`。
  - (hFF) の証明書は 12 類分だけ（FFData0、1、4）。FFData2、3、5、FFCheck2、3、5 を削除。S88Paper の依存：123 → 118 ファイル、3.00 → 2.83 MB。
- **Phase 22:** ブランチ lean-phase22。S151 までの計画（ROADMAP_S151_JA.md：M1 約 20 段階、M2 4〜6、M3 4〜6）。
- **Phase 23:** ブランチ lean-phase23（FEASIBILITY_REPORT_PHASE23_JA.md）。M1-a の前半：短い経路。
  - S60（`EL.S58.S60_thr`）、3 段の (H0)（`H0_T3`）、1 段の開いた問題（`open_len1`、最後の文字 26 個）。
  - S150 の 2 段：閉じた 778 値（`EL.Short.closed2`、外側の 3 段の閾値で下界 1 つ）、開いた 5,470 値（`open2`、S60 の延長経路の閾値）。共通部分 `piece2`（水準への射影、生成元の錐、係数検査）。
  - 3 段は Phase 24 で完了（下記）。Phase 23 の「開始行の端 12 + 36 本」は誤りで、正しくは 18 + 42 本。
- **Phase 24:** ブランチ lean-phase24（FEASIBILITY_REPORT_PHASE24_JA.md）。S150 を完了し、M1-a を終えた。
  - クロネッカー点での係数の符号判定（`EL.Kron.kron_cn`、`tree_cn`）：多項式を展開せず、成分を整数点で評価して land 1 回で判定する。
  - 閉じた 3 段 `EL.Short.closed3`（下界 β₀ − 1、β₁ − 1、β_L − 1、残り 10 組は値 − Q_i）、開いた 3 段 `open3`（開始行を端の 18 + 42 本に縮める `row_comb_nonneg`、証明書 196 件）。
- **Phase 25:** ブランチ lean-phase25（FEASIBILITY_REPORT_PHASE25_JA.md）。2 段の検査をクロネッカー判定に置き換えた（Short2K、約 5 分 → 約 46 秒）。ShortPoly を削除し、`piece2` を生成元の組についての仮定を受け取る形にした。
- **Phase 26:** ブランチ lean-phase26（FEASIBILITY_REPORT_PHASE26_JA.md）。S88 の U 部分の錐の検査をクロネッカー判定にした（UConeK、約 34 分 → 約 1 分、外積のデータを削除）。正の判定 `kron_pos`、変数ごとの指数の上界 `tree_cnV`。再現の範囲 `EnzymeLoadingLean.Core`（143 ファイル）。重いファイルの実測（FFCheck 約 13 分 × 3、VxCheck 約 8.6 分 × 2、UBaseData 約 7 分）。
- **Phase 27:** ブランチ lean-phase27（786a524、FEASIBILITY_REPORT_PHASE27_JA.md）。Proposition S91 の (C2)、(C3)。
- **Phase 28:** ブランチ lean-phase28（a63d9e7、FEASIBILITY_REPORT_PHASE28_JA.md）。Proposition S91 の (C1)。
- **Phase 29:** ブランチ lean-phase29（b4109f1、FEASIBILITY_REPORT_PHASE29_JA.md）。(C1) の例外テールを部分三角形の組み替えで 12,838 → 1,512 に縮約（約 68 分 → 約 6 分）。
- **Phase 30:** ブランチ lean-phase30（3608633、FEASIBILITY_REPORT_PHASE30_JA.md）。結合した 48 テールの生きた語を錐への帰着で証明（証明書なし）。
- **Phase 31:** ブランチ lean-phase31（d4fb29f、FEASIBILITY_REPORT_PHASE31_JA.md）。死んだ語と L − 2 上昇の類の完成（M1-b 完了）。
- **Phase 32:** ブランチ lean-phase32（ecfb30e、FEASIBILITY_REPORT_PHASE32_JA.md）。Lemma S136 (c)、Proposition S137 の K・P 項。
- **Phase 33:** ブランチ lean-phase33（edb617a、FEASIBILITY_REPORT_PHASE33_JA.md）。Proposition S137 の完成（9 本の錐への縮約、cut L − 1 の (C1)、死んだ語）。
- **Phase 34:** ブランチ lean-phase34（dd09152、FEASIBILITY_REPORT_PHASE34_JA.md）。level 2 の接頭辞と Proposition S139 の Step 1。
- **Phase 35:** ブランチ lean-phase35（32acae5、FEASIBILITY_REPORT_PHASE35_JA.md）。Lemma S138 (d)、KPPART、S139（特別でない最後の生成元）。
- **Phase 36:** ブランチ lean-phase36（0f2f1ae、FEASIBILITY_REPORT_PHASE36_JA.md）。S139 の特別な組、死んだ語の停止段の消去。
- **Phase 37:** ブランチ lean-phase37（9fdfc4e、FEASIBILITY_REPORT_PHASE37_JA.md）。U 行の鎖の不変式、特別な組の死んだ語の値。
- **Phase 38:** ブランチ lean-phase38（185a9b7、FEASIBILITY_REPORT_PHASE38_JA.md）。特別な組の死んだ語の完了（S139_dead_ik）。
- **Phase 39:** ブランチ lean-phase39（b75f7ab、FEASIBILITY_REPORT_PHASE39_JA.md）。Proposition S139 の完了（S139_class）。
- **Phase 40:** ブランチ lean-phase40（644d058、FEASIBILITY_REPORT_PHASE40_JA.md）。Theorem S98 の完了（S98_bounce）。
- **Phase 41:** ブランチ lean-phase41（2a1aade、FEASIBILITY_REPORT_PHASE41_JA.md）。開始が開いた経路 S140〜S149 の完了（open_all）。
- **Phase 42:** ブランチ lean-phase42（32a20b6、FEASIBILITY_REPORT_PHASE42_JA.md）。中央で上がる閉じた語 S99〜S135 の完了（S135_word）。
- **Phase 43:** ブランチ lean-phase43（FEASIBILITY_REPORT_PHASE43_JA.md）。M1 の完成（safe_transfer、safe_positions）。 最終コミット bfe0da1349213dd23ff41924aabfbaa9e527de6d。
- **Phase 44:** ブランチ lean-phase44（FEASIBILITY_REPORT_PHASE44_JA.md）。Theorem S151 の完成（EL.Cascade.S151）。 最終コミット 0dad8fc720899ce05eefe8bcbc96243aa55efbe1。
- **Phase 45:** ブランチ lean-phase45（FEASIBILITY_REPORT_PHASE45_JA.md）。定理25の完成（EL.Cascade.Theorem25）。整理版 lean-theorem25。
- **Phase 46:** ブランチ lean-phase46（FEASIBILITY_REPORT_PHASE46_JA.md）。定理5（EL.NSite.Theorem5、Theorem5_clamped）、S54_unstable。公開の準備（タグ、Release、Zenodo は未実施）。
- S151、Theorem 25 の形式証明は、まだない（水準 3c とネットワークの水準が残る）。

## 固定したバージョン

Lean 4.36.0、Mathlib v4.36.0（commit fc4f59e577fe）。

## 再現の手順（Phase 02 時点）

```
lake exe cache get                                  # Mathlib のビルド済みキャッシュ（lake clean は使わない）
lake build EnzymeLoadingLean.S88Cache               # 共通展開の照合（約 1 分）
python3 converter/batch_to_lean.py <review> selection/SELECTION.tsv 1,4,5,20,20
for b in 1 2 3 4 5; do lake build EnzymeLoadingLean.Batch.Data$b && lake env lean gen/GenSf$b.lean; done
bash tests/run_batch.sh 1 2 3 4 5                   # 約 1.6 時間。重い処理は 1 つずつ実行する
lake build EnzymeLoadingLean.Batch.Coverage EnzymeLoadingLean.Batch.Family EnzymeLoadingLean.S88Cover
python3 converter/check_udata.py                    # U 部分データとキーの照合（Python）
bash tests/run_tests.sh                             # 負例 21 件、受理例 2 件
lake env lean audit/AxiomAudit2.lean
```

Phase 03 の再現（重い処理は 1 つずつ実行する）:

```
python3 converter/batch_to_lean.py <review> selection/SELECTION.tsv 1,4,5,20,20   # selection/HEAVY.txt の 6 件を除外。既存ファイルと完全に一致する
python3 converter/check_frozen.py <path>/enzyme-loading-code-v2.31.zip           # 凍結データとの照合（50/50）
bash tests/run_phase03.sh                                                         # Phase 03 時点の手順（28 件）
```

Phase 04 の再現（約 15 分。重い処理は 1 つずつ実行する）:

```
lake exe cache get
bash tests/run_phase04.sh     # ビルド、公理監査（AxiomAudit3 + AxiomAudit4）、テスト 36 件（fail-closed）
cat tests/phase04_progress.log
```

Phase 05 の再現（約 25 分。重い処理は 1 つずつ実行する）:

```
lake exe cache get
python3 -I converter/letters_to_lean.py <path>/enzyme-loading-code-v2.31.zip check EnzymeLoadingLean/LetterData.lean
bash tests/run_phase05.sh     # ビルド、公理監査（AxiomAudit3〜5）、テスト 49 件（fail-closed）
cat tests/phase05_progress.log
```

Phase 06 の再現（約 35 分。重い処理は 1 つずつ実行する。686 件の錐証明書は import の鎖で順に検査される）:

```
lake exe cache get
python3 -I converter/tierdb_to_lean.py <path>/enzyme-loading-code-v2.31.zip check EnzymeLoadingLean
bash tests/run_phase06.sh     # ビルド、公理監査（AxiomAudit3〜6）、テスト 65 件（fail-closed）
cat tests/phase06_progress.log
```

### Phase 08 の再現

```
lake exe cache get
bash tests/run_phase08.sh     # ビルド、公理監査（AxiomAudit3〜8）、テスト（fail-closed）
cat tests/phase08_progress.log
# ヒントの再生成（任意）: converter/tail_hints.py → converter/gen_taildata.py → converter/upart_modes.py、表は converter/phase08_tables.py
```

### Phase 09 の再現

```
lake exe cache get
bash tests/run_phase09.sh     # ビルド、公理監査（AxiomAudit3〜9）、テスト（fail-closed）
cat tests/phase09_progress.log
# K/P の緩和の探索（任意）: python3 -I converter/kp_relax_search.py
# ヒント生成（任意）: lake env lean converter/lean_hints/Phase09_LetterHints.lean（Phase09_Hint44.lean も同様）
```

### Phase 10 の再現

```
lake exe cache get
bash tests/run_phase10.sh     # ビルド、公理監査（AxiomAudit3〜10）、テスト（fail-closed）
cat tests/phase10_progress.log
# 低次元検査の探索（任意、Python の結果は前提にしない）: converter/ulow_crude_search.py、ulow_sided_search.py → converter/gen_ulowdata.py
```

### Phase 11 の再現

```
lake exe cache get
bash tests/run_phase11.sh     # ビルド、公理監査（AxiomAudit3〜11）、テスト（fail-closed、テスト ID の一意性検査を含む）
cat tests/phase11_progress.log
# 探索（任意、Python の結果は前提にしない、入力は Lean データのみ）:
#   converter/gen_remset.py、converter/ulowm_search.py → converter/gen_ulowm_lean.py
```

### テスト件数の区別

- Phase 11 継続分: 134 件 + テスト ID 一意性の検査（G01〜G04、H01、H02 を追加）。
- Phase 11: 128 件 + テスト ID 一意性の検査（Phase 10 までの 115 件 + negative11 の 5 件 + refute11 の 5 件 + positive11 の 3 件）。

- Phase 10: 115 件（Phase 09 までの 106 件 + refute10 の 6 件 + positive10 の 3 件）。

- Phase 09: 106 件（Phase 08 までの 93 件 + refute9 の 10 件 + positive9 の 3 件）。

- Phase 08: 93 件（Phase 07 までの 81 件 + refute8 の 9 件 + positive8 の 3 件）。

- 現在（Phase 06）: 65 件。内訳は decide-false 20、type-error 1、refuted 28（Phase 04 の 5、Phase 05 の 10、Phase 06 の 13）、Lean の accepted 10、Python 照合 6（凍結証明書 2、37 文字 2、DB と錐証明書 2）。
- Phase 05: 49 件。内訳は decide-false 20、type-error 1、refuted 15（偽の主張の否定をカーネルで証明。Phase 04 の 5 件と Phase 05 の 10 件）、accepted 9、Python 照合 4（凍結証明書 2、文字データ 2）。
- Phase 04: 36 件（上の 49 件から refuted 10、accepted 1、Python 照合 2 を除いたもの）。
- Phase 03: 28 件（上の 36 件から refuted 5 と accepted 3 を除いたもの）。
- Phase 02: 23 件（負例 21、受理 2）。最初の再現手順（Phase 02 時点）の「負例 21 件、受理例 2 件」は、この時点の件数。

## 主な宣言

- `EL.Cert.sound_strict`: 新しい検査器の健全性。
- `EL.S88.stmt_fast`、`EL.S88.fast_C1S`: 展開の使い回しと、元の命題との接続。
- `EL.S88.crude_family`: 族補題。
- `EL.S88.piece_cover`、`EL.S88.C1_covered`: 8 ピースによる完全被覆。
- `EL.S88.Batch.batch_C1`: 44 件の (C1)。
- Phase 03:
  - `EL.Path.*`: 経路の積と和、Theorem 25 の形式、W*、S113-WSTAR、region_and_G、S89_odd。
  - `EL.Support.*`: 支持関数。
  - `EL.Network.*`: 定義と、Prop として記録した命題。
- `coverage_*`、`selection_split`、`U001_is_phase01`、`family_C1`: 網羅性、選定の分割、Phase 01 との一致、族補題による閉鎖。
- Phase 04:
  - `EL.Path.betaMain`、`deltaMain`、`betaExtra`、`deltaExtra`、`WstarEven`、`WstarT`: 偶数 T の形式と統一 W*。
  - `EL.Path.region_and_G_all`、`U001_all_parities_path`、`batch_all_parities_path`、`S89_all`、`S89_even_identity`、`WBOUND_L3`。
  - `EL.Path.PiT`、`XT`、`ZT` とその性質、`cut_m`、`cut_lvl2`。
  - `EL.Support.bellman`、`S64_step_abstract`、`H0`、`DIAG_base`。
  - `EL.Network.CascadeModel`（全酵素）、`LoadingLE`、`S151Statement`、`S54Statement`、`Theorem25Statement`。
- Phase 05:
  - `EL.Cones.cone_decomp`、`ray_reduce`、`ConeLin`：8 方向への帰着。
  - `EL.Letters.letterData`、`letters_ok`、`posOK_sound`、`negOK_sound`：37 文字と 296 不等式。
  - `EL.S64.Ht`、`hT`、`S64_eq`、`hT_ge_M`、`Ht_mirror`：段ごとの到達集合と具体的 S64。
  - `EL.S64.prem_sided`、`axis_bound`、`diag`、`mixed_rec`、`mixed_init`、`S68_sided`、`piece_bound`。
  - `EL.S64.actual_C1`、`U001_actual_C1`、`batch44_actual_C1`：実経路の (C1)。
  - `EL.Path.Wstar_mono`：H1 用の最大根の単調性。
- Phase 06:
  - `EL.Transfer.*`：20 状態、局所外積の符号（`wedge_assoc` など）、符号ゲージ（`conj_word`, `full_word`, `prefix_word`）。
  - `EL.TierDB.firstL/midL/lastL`：凍結 DB の全 1,078 文字（converter/tierdb_to_lean.py）。
  - `EL.Deriv.first_ok`, `mid_ok`, `Horig_eq`, `word_ratio`：H₀ と 37 文字の導出、到達集合の一致。
  - `EL.Cone.cert_inCone`, `certs_ok`, `coverage`, `letter_inCone`, `stored_word_entry_nonneg`, `ucone`, `generator_domain`：生成錐。
  - `EL.S64.U001_level3a`, `batch44_level3a`, `sided_family`, `WBOUND_L2`。

- Phase 08:
  - `EL.LGen.kEval_kmerge`, `kEval_kmul`, `PG_kmul`, `wpow_sound`, `kEval_unpack`, `kEval_substPoly`：詰め込み多項式。
  - `EL.LGen.symLetter_sem`, `rMat_blockAffine`, `vertex_inCone`, `S55_local`, `S55_translate`, `S55_translate_last`, `S55_word`：S55。
  - `EL.LGen.monomials_complete`, `law_repeat_zero`, `law_five_zero`：単項式の網羅。
  - `EL.TailCov.rows_*`, `classes_*`, `nonzero_count`, `uses_u/k/p`, `tail_sem`, `tail_zero_iff`, `tail_eq_iff`, `U_eq_iff`：テール被覆。
  - `EL.TailPart.partition`, `firstfam_tails`, `vertex_tails`：族分割（ラベルは信用しない）。

- Phase 09:
  - `EL.TierLink.S55_tier`, `S55_tier_last`, `S55_translated_word`
  - `EL.TailCov.K_eq_iff`, `P_mirror`
  - `EL.PrefixKP.prefix_inv`, `prefix_K`, `prefix_P`
  - `EL.KPStep.kp_value`
  - `EL.KPCov.kp_row_sound`, `kcls_0..58`
  - `EL.S82.S82_split`, `S82_U`, `KP_nonneg_wstar`
  - `EL.U44.C1U_44`
  - `EL.S88Asm.S88_assembly`, `remaining_hU`

- Phase 10:
  - `EL.ULow.W_link`, `h_sided`, `uLow_sound`, `C1U_of_uLow`, `pilot_u`
  - `EL.ULow.ucls_0..65`, `passList_ok`, `C1U_passList`, `remaining_hU10`
  - `EL.GenRed.lin_cone`, `classValM_reduce`, `row_eq`, `classValM_eq`, `rise_zero`, `last_zero`, `gen_word`
  - `EL.GenRed.S88_general`, `S88_letterAt`

## 守っていること

- sorry、admit、独自の公理、native_decide を使わない。
- Python の PASS を Lean 側の仮定にしない。
- クラッシュやメモリ不足を、拒否として数えない。
- Mathlib を巻き込む lake clean はしない。
- 2 CPU、8 GB の環境で、重い Lean の処理は 1 つずつ実行する。

## 既知の課題

- U036〜U040、U049 は、メモリ不足で認証できていない。
- 偶数 T の解析的前提は、Phase 04 で形式化した（解決済み）。
- Lemma S64 の具体形、DIAG、8 ピースの上界、U001 と 44 件の実経路 (C1) は、Phase 05 で形式化した（解決済み）。
- 37 文字と H₀ の導出（水準 3a）は Phase 06 で証明した。残るのは、位置領域の hull（3b）、DB のネットワークからの導出とクラス分解（3c）、S55 全体。
- Lemma S68 の canonical word などの他の内容は、形式化していない。
- WBOUND は Phase 06 で t ≤ L−2 まで証明した（`WBOUND_L2`）。拡張経路での t ≤ L−1（EXT-BOUND）は未証明。
- トークン数は測定できていない。
- Phase 08 の残り（S88_REMAINING_OBLIGATIONS.tsv）: K/P 行の ↔ 定理、族ラベルの意味（各族の領域）、base 1,606 件・split 8・base4 2・vertex 32・第 1 族 24 の非負性、K/P 一般下界、S82 の命題、水準 3c。
- 大きいデータは 100 要素のチャンクに分け、`gd` で参照する（連結リストへの添字アクセスや全体の `contains` はメモリ不足になった）。
- K 行の係数検査は、1 宣言 20 行にする（100 行ではメモリ不足になった）。
- Phase 09 の残り: (hU) U 類 1,648 個（base 1,606、split 8、base4 2、vertex 32）、(hFF) 第 1 族 24 個、240 テールの種類写像、一般の文字への多重線形帰着、水準 3c、H1。
- Phase 11 継続分の残り: (hU) 整数経路で vertex 32 類（全 m）と base4 2 類（m ≤ 3）、(hFF) 24、水準 3c、H1。共通基盤として h の鎖分解と Q_{L+1} が必要。
- Phase 11 の残り: (hU) 50 類（base 8 = 7 変数領域が必要、split 8、base4 2、vertex 32）、(hFF) 24、240 テール、水準 3c、H1。
- Phase 10 の残り: (hU) 359 類（base 317 = 乗数あり 188 + 非 crude 129、split 8、base4 2、vertex 32）、(hFF) 24、240 テール、水準 3c、H1。カーネルでの残数の計数（`remU.length`）は 5.7 GB でメモリ不足になったので、繰り返さない。

Phase 07 の再現（約 50 分。重い処理は 1 つずつ実行する。文字の照合は単項式ごとに 1 定理で、import の鎖で順に検査される）:

```
lake exe cache get
python3 -I converter/lettergen_hints.py <review> EnzymeLoadingLean/LetterGenData.lean
python3 -I converter/gen_lg_chunks.py .
bash tests/run_phase07.sh     # ビルド、公理監査（AxiomAudit3〜7）、テスト（fail-closed）
cat tests/phase07_progress.log
```

### Phase 21 の再現

```
lake exe cache get
bash tests/run_phase21.sh     # ビルド、公理監査（AxiomAudit3〜21）、テスト（fail-closed）
cat tests/phase21_progress.log
```

### Phase 20 の再現

```
lake exe cache get
bash tests/run_phase20.sh     # ビルド、公理監査（AxiomAudit3〜20）、テスト（fail-closed）
cat tests/phase20_progress.log
```

錐のデータの再生成（任意、Phase 18 の手順の後）：

```
cd converter/s88_ucone
python3 mirror.py; python3 cover_rep.py; python3 gencross_rep.py; python3 genlean_rep.py
python3 ../s88_base/gen_base.py ../..     # UBaseData.lean、UBase.lean（2 件）
```

### Phase 19 の再現

```
lake exe cache get
bash tests/run_phase19.sh     # ビルド、公理監査（AxiomAudit3〜19）、テスト（fail-closed）
cat tests/phase19_progress.log
lake env lean audit/LogicalDeps19.lean > audit/logical_deps_S88.log 2>&1   # 任意：論理的な依存
python3 converter/closure_stats.py S88Paper audit/logical_deps_S88.log
```

基底のデータの再生成（任意）：

```
python3 -I converter/ulowm_search.py . converter/s88_base/mult_ulowm.json 404 458 509 632 870 1439 1473 1580 1631
python3 -I converter/ulowm_search.py . converter/s88_base/mult_ulowm2.json --ext 404 458 509 632 870 1439 1580 1631
python3 converter/s88_base/gen_base.py .     # Phase 20 以降：UBaseData.lean、UBase.lean（2 件）
```

### Phase 18 の再現

```
lake exe cache get
bash tests/run_phase18.sh     # ビルド、公理監査（AxiomAudit3〜18）、テスト（fail-closed）
cat tests/phase18_progress.log
```

錐のデータの再生成（任意、Python と sympy、2 CPU で約 2 分）：

```
cd converter/s88_ucone
python3 mode.py ../..; python3 ucone.py <TIER_LETTER_DATABASE.json>; python3 hull2c.py
python3 bary2.py 0 2000 b2_all.json   # 三角形の探索（失敗 4 類を基底へ）
python3 mkbase.py; python3 cover.py; python3 gencross.py; python3 genlean.py   # 三角形 30 個への貪欲な被覆、外積、Lean データ
```

### Phase 17 の再現

```
lake exe cache get
bash tests/run_phase17.sh     # ビルド、公理監査（AxiomAudit3〜17）、テスト（fail-closed）
cat tests/phase17_progress.log
```

### Phase 16 の再現

```
lake exe cache get
bash tests/run_phase16.sh     # ビルド、公理監査（AxiomAudit3〜16）、テスト（fail-closed）
cat tests/phase16_progress.log
```

### Phase 15 の再現

```
lake exe cache get
bash tests/run_phase15.sh     # ビルド、公理監査（AxiomAudit3〜15）、テスト（fail-closed）
cat tests/phase15_progress.log
```

### Phase 14 の再現

```
lake exe cache get
bash tests/run_phase14.sh     # ビルド、公理監査（AxiomAudit3〜14）、テスト（fail-closed）
cat tests/phase14_progress.log
```

### Phase 13 の再現

```
lake exe cache get
bash tests/run_phase13.sh     # ビルド、公理監査（AxiomAudit3〜13）、テスト（fail-closed）
cat tests/phase13_progress.log
# 証明書の再生成（任意）: python3 -I converter/ff_search.py . certs/ff_certs.json → python3 -I converter/gen_ff_lean.py . certs/ff_certs.json 4
# FFCheck0..5 は 1 ファイル約 10 分（4 テール）。重い処理は 1 つずつ実行する
```

### Phase 12 の再現

```
lake exe cache get
bash tests/run_phase12.sh     # ビルド、公理監査（AxiomAudit3〜12）、テスト（fail-closed）
cat tests/phase12_progress.log
# 証明書の再生成（任意）: converter/vx_search.py、converter/vx0_search.py → converter/gen_vx_lean.py、converter/gen_vx0_lean.py、converter/gen_vxall_lean.py
# VxCheck0..16 は 1 ファイル約 8 分（2 類）。重い処理は 1 つずつ実行する
```

- **Phase 53**：問題縮約の方法と逆順の研究構想を METHOD_PROBLEM_REDUCTION_JA.md に記録。converter/reverse/ に数値の試行（Lean の変更なし、予想は未証明）。

- 2026-12-29：Zenodo の予約 DOI 10.5281/zenodo.25754836（別レコード）を lean-final（1790eab33aa5320e773ec7887bb577de4a979d60）に記入。配布 ZIP の展開から check.sh ALL PASS。tag lean-v1.0.0、GitHub Release、Zenodo の公開は承認待ち。入力内容は ZENODO_FORM_JA.md。

- 2026-12-30：**公開済み**。タグ lean-v1.0.0（1790eab33aa5320e773ec7887bb577de4a979d60）、GitHub Release（Latest は v2.31 のまま）、Zenodo 10.5281/zenodo.25754836（version 1.0.0、2 ファイルの md5 は手元と一致）。タグは利用者が作成（この環境からタグは送信できない）。以後、lean-v1.0.0 と lean-final は変更しない。次の候補：同じ酵素対の多段と輪の予想の Lean 証明（METHOD_PROBLEM_REDUCTION_JA.md 6.2）。

- 2026-12-30 **Phase 54**：ブランチ lean-graphs（252626f940e3aa1ff320b92293978a29ecd861d4）で、酵素共有の一般定理 EL.graphs（任意の共有グラフ、同じ酵素対の多段、輪、共有によらない安全な負荷 1/(2N−1)）を証明。check.sh ALL PASS、テスト 23 件（次は R77、P63）。公開版 lean-v1.0.0 は不変。次の候補：文献調査、カスケードの輪への拡張、論文化の判断。

- 2026-12-30：文献調査 LITERATURE_REVIEW_SHARING_JA.md。同じ定理は見つからず。最も近いのは Joshi–Nguyen 2026（arXiv:2611.02523、基質の輪）、Feliu–Wiuf 2011、Barabanschikov–Gunawardena 2019。手法は Brualdi 1982 の型。Kang 2026（本編の定理5を引用、1 基質のみ、重複なし）は確認済み。GitHub の lean-graphs 自動検査は成功。

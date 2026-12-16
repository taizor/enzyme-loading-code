# 残存集合の完全性の監査（Phase 11、優先度 A）

## 方式（低負荷、線形走査）

- **ラベル表**
  - `lab` は 1,716 個の非零 U 類に付けたラベルで、添字 u は U 類番号 − 1。
  - 値の意味：0 第 1 族、1 は 44 件のみ、2 は passList のみ、3 は両方、4 は残存。
  - 生成：`converter/gen_remset.py` がリポジトリの Lean データだけから作る。
  - 扱い：信頼しない入力とする。
- **カーネルが検査すること（`EL.RemSet`）**
  - `lab` と `uModeC` が一致すること（`lab_modes`、zip の線形走査）。
  - `hint44` との一致（`i44_eq`、44 × 44）。
  - `passList` との等式（`pass_eq`）。
- **一般補題**
  - `mem_idxP`：位置リスト `idxP` の所属は「添字 < 長さ ∧ 述語」と同値。
  - `nodup_idxP`：位置リストに重複はない。
  - `gd_flatten`：100 個ずつのチャンク表と平坦なリストの対応。

Phase 10 で 5.7 GB のメモリ不足を起こした `remU.length` の直接計数は、実行していない。

## 証明したこと

| 定理 | 内容 |
|---|---|
| `rem_iff` | u ∈ remList ⇔ u < 1716 ∧ 第 1 族でない ∧ 44 件にない ∧ passList にない |
| `rem_len`、`rem_kinds` | 359 類（base 317、split 8、base4 2、vertex 32） |
| `cert_len`、`cert_nodup`、`cert_iff` | 認証済みの和集合は 1,333 類で重複なし。第 1 族 24 類、44 件 |
| `cover` | 0..1715 の各添字は、第 1 族・認証済み・残存のちょうど一つに属する |
| `idsM_facts`、`rem11_facts` | Phase 11 の新規 309 類は重複なしで、すべて base かつ残存集合に属する。残りは 50 類（base 8） |

- 添字 0..1715 と U 類番号 1..1716 は、定義の段階で区別している。
- U001 は添字 214、U049 は添字 942 である。

## 探索コードの再現性（A3）

- `converter/leandata.py` は、U 部分を Lean データ（TailData、TailPart、U44、ULowData、RemSetData）から直接読む。
  - 復号は Lean と同じ（decK、decZ、dig、ct）。
  - 1,716 類すべてについて、Phase 08 の一時ファイルの内容と一致することを確認した。
- 次のスクリプトは、一時ファイルに依存しない形に改めた。
  - `ulow_crude_search.py`、`ulow_sided_search.py`、`gen_ulowdata.py`
  - 新規の `ulowm_search.py`、`gen_ulowm_lean.py`、`gen_remset.py`
- 探索の再実行（Python）と、保存した証明書のカーネル再認証（Lean）は、別の手順として扱う。
- 既存のカーネル認証資産は再計算していない。

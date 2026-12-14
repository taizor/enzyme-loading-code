/-
  Phase 02: coverage and integration of the batch (selection/SELECTION.tsv): 44 of the 50 selected entries are
  certified; the 6 heaviest (U036-U040, U049) exceed the memory of the machine and are listed in `heavyIds`.
  * the certified entries are exactly the selection minus `heavyIds`, without repetition;
  * every entry has its two s_f expansions proved and its 16 strict certificates checked;
  * hence (C1) for every entry, both parities and all 8 pieces (`batch_C1`);
  * U001 is the Phase 01 U part: its data equals `uKey` of Phase 01 (`U001_is_phase01`).
  The correspondence of each entry with its key in certificates/s88_cert.json.gz is checked on the Python side
  (converter/check_udata.py); the keys themselves are listed in selection/SELECTION.tsv.
-/
import EnzymeLoadingLean.Batch.Check1
import EnzymeLoadingLean.Batch.Check2
import EnzymeLoadingLean.Batch.Check3
import EnzymeLoadingLean.Batch.Check4
import EnzymeLoadingLean.Batch.Check5
import EnzymeLoadingLean.S88UPartData

namespace EL.S88.Batch
open EL EL.S88

set_option maxRecDepth 200000

def allEntries : List UEntry := block1 ++ block2 ++ block3 ++ block4 ++ block5c

def expectedIds : List String := ["U001", "U002", "U003", "U004", "U005", "U006", "U007", "U008", "U009", "U010", "U011", "U012", "U013", "U014", "U015", "U016", "U017", "U018", "U019", "U020", "U021", "U022", "U023", "U024", "U025", "U026", "U027", "U028", "U029", "U030", "U031", "U032", "U033", "U034", "U035", "U041", "U042", "U043", "U044", "U045", "U046", "U047", "U048", "U050"]

/-- the full selection = the certified entries and the 6 heavy ones -/
def selectionIds : List String := ["U001", "U002", "U003", "U004", "U005", "U006", "U007", "U008", "U009", "U010", "U011", "U012", "U013", "U014", "U015", "U016", "U017", "U018", "U019", "U020", "U021", "U022", "U023", "U024", "U025", "U026", "U027", "U028", "U029", "U030", "U031", "U032", "U033", "U034", "U035", "U036", "U037", "U038", "U039", "U040", "U041", "U042", "U043", "U044", "U045", "U046", "U047", "U048", "U049", "U050"]

theorem selection_split : selectionIds.length = 50 ∧ (expectedIds ++ heavyIds).length = 50 ∧ (expectedIds ++ heavyIds).Nodup ∧
    ∀ s ∈ selectionIds, s ∈ expectedIds ++ heavyIds := by decide +kernel

theorem coverage_ids : allEntries.map (·.id) = expectedIds := by decide +kernel

theorem coverage_nodup : (allEntries.map (·.id)).Nodup := by rw [coverage_ids]; decide +kernel

theorem coverage_length : allEntries.length = 44 := by decide +kernel

theorem batch_sf : ∀ e ∈ allEntries, sfExp cacheF e.d = e.sfF ∧ sfExp cacheT e.d = e.sfT := by
  intro e he
  simp only [allEntries, block1, block2, block3, block4, block5c, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨sfF_U001, sfT_U001⟩, ⟨sfF_U002, sfT_U002⟩, ⟨sfF_U003, sfT_U003⟩, ⟨sfF_U004, sfT_U004⟩, ⟨sfF_U005, sfT_U005⟩, ⟨sfF_U006, sfT_U006⟩, ⟨sfF_U007, sfT_U007⟩, ⟨sfF_U008, sfT_U008⟩, ⟨sfF_U009, sfT_U009⟩, ⟨sfF_U010, sfT_U010⟩, ⟨sfF_U011, sfT_U011⟩, ⟨sfF_U012, sfT_U012⟩, ⟨sfF_U013, sfT_U013⟩, ⟨sfF_U014, sfT_U014⟩, ⟨sfF_U015, sfT_U015⟩, ⟨sfF_U016, sfT_U016⟩, ⟨sfF_U017, sfT_U017⟩, ⟨sfF_U018, sfT_U018⟩, ⟨sfF_U019, sfT_U019⟩, ⟨sfF_U020, sfT_U020⟩, ⟨sfF_U021, sfT_U021⟩, ⟨sfF_U022, sfT_U022⟩, ⟨sfF_U023, sfT_U023⟩, ⟨sfF_U024, sfT_U024⟩, ⟨sfF_U025, sfT_U025⟩, ⟨sfF_U026, sfT_U026⟩, ⟨sfF_U027, sfT_U027⟩, ⟨sfF_U028, sfT_U028⟩, ⟨sfF_U029, sfT_U029⟩, ⟨sfF_U030, sfT_U030⟩, ⟨sfF_U031, sfT_U031⟩, ⟨sfF_U032, sfT_U032⟩, ⟨sfF_U033, sfT_U033⟩, ⟨sfF_U034, sfT_U034⟩, ⟨sfF_U035, sfT_U035⟩, ⟨sfF_U041, sfT_U041⟩, ⟨sfF_U042, sfT_U042⟩, ⟨sfF_U043, sfT_U043⟩, ⟨sfF_U044, sfT_U044⟩, ⟨sfF_U045, sfT_U045⟩, ⟨sfF_U046, sfT_U046⟩, ⟨sfF_U047, sfT_U047⟩, ⟨sfF_U048, sfT_U048⟩, ⟨sfF_U050, sfT_U050⟩]

theorem batch_ok : ∀ e ∈ allEntries, entryOK e = true := by
  intro e he
  simp only [allEntries, List.mem_append] at he
  rcases he with (((h | h) | h) | h) | h
  exacts [block1_ok e h, block2_ok e h, block3_ok e h, block4_ok e h, block5c_ok e h]

/-- **(C1) for the whole batch**: every entry, both parities, all 8 pieces. -/
theorem batch_C1 : ∀ e ∈ allEntries, ∀ (todd : Bool) (k : Nat), k < 8 → ∀ x : Nat → ℝ, (∀ i, 0 ≤ x i) →
    (∀ g ∈ (stmt (uOf e.d) todd k).2, 0 ≤ g.eval x) → 0 ≤ (stmt (uOf e.d) todd k).1.eval x :=
  fun e he todd k hk x hx hB => entry_sound e (batch_sf e he).1 (batch_sf e he).2 (batch_ok e he) todd k hk x hx hB

/-- the first entry is the Phase 01 U part -/
theorem U001_is_phase01 : sameExpr (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).1 (uOf U001.d (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).1 = true ∧
    sameExpr (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.1 (uOf U001.d (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.1 = true ∧
    sameExpr (uKey (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.2 (uOf U001.d (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3)).2.2 = true := by decide +kernel

end EL.S88.Batch

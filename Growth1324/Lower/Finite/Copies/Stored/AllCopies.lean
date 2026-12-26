module

public import Growth1324.Lower.Data.Copies.Pages.Table

/-! # The sheet of all copies

59,649 rows with their stored budgets, read over the shared list `ps` of 2,400 sources. Then the premises of
`finite80_of_parts` named `empty`, `pos`, `live` and `found`, and three facts about masks and skipped labels. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full
open Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy
open Rule (codeKey PickTable)
open Assembly (sourceCodes home markOf sourceOf budgetOf numbered)
open Ticks.Real (frame ps law skips seed)

local notation "tens" => (10^16 : ℕ)
local notation "low" => (11125177934813463 : ℕ)
local notation "high" => (11267831542479283 : ℕ)

/-- **The sheet of all copies.** -/
noncomputable def sheet : Copy.Sheet tens low high (sourceCodes ps) := sheetOf law table_law

theorem rows_length : sheet.rows.length = 59649 := sheet_length law table_law

theorem labels_distinct : (sheet.rows.map Line.label).Nodup := sheet.labels

/-- Row `i` is the stored row `i`. -/
theorem row (i : Fin sheet.rows.length) : sheet.rows[i] = line frame (table.cell (0+i.val)) :=
  sheet_row law table_law i

/-- Every word ends with its last row, the last word after 257 rows. -/
theorem table_exact : table.exact 59649 = true := by decide +kernel

/-! ## Premises of `finite80_of_parts` -/

/-- The premises `empty` and `pos`, and the budget that the seed keeps. -/
theorem seed_facts : (ps.get (home seed)).1 = [] ∧ 0 < (markOf seed).budget ∧
    budgetOf sheet seed none = 2891032494135920 := by
  obtain ⟨a,b,c⟩ := seed_row law Real.seed_ok sheet (seed := seed) Real.seed_source.symm
  exact ⟨a,b,c.trans (congrArg Nat.cast Real.seed_budget)⟩

/-- The premise `live`. -/
theorem live : ∀ i, sheet.rows[i].label = [1] → 0 < budgetOf sheet seed (some i) :=
  live_row law table_law seed

/-- Row numbers by bisection in the stored keys. -/
noncomputable def picks : PickTable ℕ := tableOf table.cell 0 59649 16

/-- The premise `found`. -/
theorem found : picks.pickOk (numbered sheet) = true := found_row law table_law (by decide +kernel)

/-- What the bills read as budget of a copy is the stored number. -/
theorem budget (i : Fin sheet.rows.length) :
    budgetOf sheet seed (some i) = ((table.cell (0+i.val)).budget : ℤ) := budget_row law table_law seed i

/-- A copy reads its source under the stored index. -/
theorem source (i : Fin sheet.rows.length) :
    (home (sourceOf sheet seed (some i))).val = (table.cell (0+i.val)).source := source_row law table_law seed i

/-! ## Masks and skipped labels -/

/-- The mask of a copy: every gap of its label that is not deleted. -/
theorem kept_iff : ∀ e ∈ sheet.rows, ∀ j, j ∈ e.kept ↔ j ≤ e.label.length ∧ j ∉ e.order :=
  fun e he j ↦ (sheet.good e he).mask j

/-- **Every copy keeps gap 0.** -/
theorem gap_zero : ∀ e ∈ sheet.rows, 0 ∈ e.kept := fun e he ↦
  (kept_iff e he 0).mpr ⟨Nat.zero_le _,fun h ↦ absurd ((sheet.good e he).2.1.2 0 h).1 (lt_irrefl 0)⟩

/-- Neither skipped label is on the sheet. -/
theorem skipped_absent : ∀ e ∈ sheet.rows, ∀ x ∈ skips, codeKey e.label ≠ some x := by
  intro e he x hx same
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
  have ok := sheet_ok law table_law ⟨i,hi⟩
  have k := core_key (cellOk_core ok)
  have r := row ⟨i,hi⟩
  change sheet.rows[i] = _ at r
  rw [r] at same
  have hit : Nat.beq x (table.cell (0+i)).key = true := Nat.beq_eq.mpr (Option.some.inj (same.symm.trans k))
  have out := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x hx
  rw [hit] at out
  exact absurd out Bool.false_ne_true

end Domino.Motif.Bind.Ticks.Full

module

public import Growth1324.Lower.Data.Copies.FirstPage

/-! # The real page passes

512 paid rows in two ranges, joined by one comparison of their bounds, and the seed, both skipped rows and
three rows without a source. The page supplies `empty`, `pos`, `live` and `found` for `finite80_of_parts`. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Real
open Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Copy
open Assembly (sourceCodes home markOf budgetOf numbered)

local notation "tens" => (10^16 : ℕ)
local notation "low" => (11125177934813463 : ℕ)
local notation "high" => (11267831542479283 : ℕ)

theorem bank_ok : bank.ok = true := by decide +kernel

theorem law : frame.Law ps := frame_law bank_ok

/-- The key of a row of the page. -/
noncomputable def keyOf (i : ℕ) : ℕ := (cellAt pageWord i).key

theorem first_ok : pageOk tens low high frame pageWord (keyOf 255+1) 256 0 (keyOf 0) = true := by
  decide +kernel

theorem second_ok : pageOk tens low high frame pageWord (keyOf 511+1) 256 256 (keyOf 256) = true := by
  decide +kernel

theorem gap_ok : keyOf 255+1 ≤ keyOf 256 := by decide +kernel

/-- **All 512 paid rows**, from the two halves. -/
theorem page_law : RangeLaw tens low high frame (cellAt pageWord) 0 512 (keyOf 0) (keyOf 511+1) :=
  (RangeLaw.of_page first_ok).join (m := 256) (k := 256) (RangeLaw.of_page second_ok) gap_ok

/-- The seed with its raised budget. -/
theorem seed_ok : seedOk tens frame (cellAt restWord 0) = true := by decide +kernel

theorem seed_budget : (cellAt restWord 0).budget = 2891032494135920 := by decide +kernel

/-- Both skipped rows have a source, cuts, a factor and a budget, and are not paid. -/
theorem skipped_ok : skipOk tens low high frame (cellAt restWord 1) = true ∧
    skipOk tens low high frame (cellAt restWord 2) = true := by decide +kernel

theorem sourceless_ok : noneOk (cellAt restWord 3) = true ∧ noneOk (cellAt restWord 4) = true ∧
    noneOk (cellAt restWord 5) = true := by decide +kernel

/-! ## The sheet -/

/-- The real sheet of this page. -/
noncomputable def sheet : Copy.Sheet tens low high (sourceCodes ps) := sheetOf law page_law

theorem size : (sourceCodes ps).length = 2400 := by
  rw [sourceCodes,ps,marksOf,List.length_map,List.length_map,List.length_range]

noncomputable def seed : Fin (sourceCodes ps).length := ⟨0,by rw [size]; decide⟩

theorem seed_source : (cellAt restWord 0).source = 0 := by decide +kernel

/-- The premises `empty` and `pos`, and the budget that the seed keeps. -/
theorem seed_facts : (ps.get (home seed)).1 = [] ∧ 0 < (markOf seed).budget ∧
    budgetOf sheet seed none = 2891032494135920 := by
  obtain ⟨a,b,c⟩ := seed_row law seed_ok sheet (seed := seed) seed_source.symm
  exact ⟨a,b,c.trans (congrArg Nat.cast seed_budget)⟩

/-- The premise `live`. -/
theorem live : ∀ i, sheet.rows[i].label = [1] → 0 < budgetOf sheet seed (some i) :=
  live_row law page_law seed

/-- The premise `found`, by bisection in the stored keys. -/
theorem found : (tableOf (cellAt pageWord) 0 512 9).pickOk (numbered sheet) = true :=
  found_row law page_law (by decide)

/-- What the bills read as budget of a copy is the stored number. -/
theorem budget (i : Fin sheet.rows.length) :
    budgetOf sheet seed (some i) = ((cellAt pageWord (0+i.val)).budget : ℤ) := budget_row law page_law seed i

/-- The floors at the root. -/
theorem floors : Copy.Floors root8 tens low high := real_floors root_ok

end Domino.Motif.Bind.Ticks.Real

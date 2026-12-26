module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.PlanTests
public import Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart

/-! # The plan of the tree-order chart and its closed tests

The plan is computed from the addresses, so no new table is stored. Its test is closed once for all rows,
in 19 ranges of 125 columns and a last one of 123. `part_next` asks that each range starts where the
one before ends, so the ranges cover the columns 0 to 2497 without a gap. The test of row zero has five
ranges.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Chart.Whole
open Checker.Direct.Chart.Whole.Rowwise
open Growth1324.Lower

/-- The length of a column, read from its record. -/
noncomputable def size (j : ℕ) : ℕ := field (Data.Chart.Cols.get j) 0 5

noncomputable def plan : Plan := planned table size

/-! ## The plan -/

theorem plan0 : part (columnOk table plan) 0 125 = true := by decide +kernel
theorem plan1 : part (columnOk table plan) 125 125 = true := by decide +kernel
theorem plan2 : part (columnOk table plan) 250 125 = true := by decide +kernel
theorem plan3 : part (columnOk table plan) 375 125 = true := by decide +kernel
theorem plan4 : part (columnOk table plan) 500 125 = true := by decide +kernel
theorem plan5 : part (columnOk table plan) 625 125 = true := by decide +kernel
theorem plan6 : part (columnOk table plan) 750 125 = true := by decide +kernel
theorem plan7 : part (columnOk table plan) 875 125 = true := by decide +kernel
theorem plan8 : part (columnOk table plan) 1000 125 = true := by decide +kernel
theorem plan9 : part (columnOk table plan) 1125 125 = true := by decide +kernel
theorem plan10 : part (columnOk table plan) 1250 125 = true := by decide +kernel
theorem plan11 : part (columnOk table plan) 1375 125 = true := by decide +kernel
theorem plan12 : part (columnOk table plan) 1500 125 = true := by decide +kernel
theorem plan13 : part (columnOk table plan) 1625 125 = true := by decide +kernel
theorem plan14 : part (columnOk table plan) 1750 125 = true := by decide +kernel
theorem plan15 : part (columnOk table plan) 1875 125 = true := by decide +kernel
theorem plan16 : part (columnOk table plan) 2000 125 = true := by decide +kernel
theorem plan17 : part (columnOk table plan) 2125 125 = true := by decide +kernel
theorem plan18 : part (columnOk table plan) 2250 125 = true := by decide +kernel
theorem plan19 : part (columnOk table plan) 2375 123 = true := by decide +kernel

/-- `part_join` for a range from zero, with the total length specified by `m+n = c`. -/
theorem part_next {f : ℕ → Bool} {m n c : ℕ} (left : part f 0 m = true) (right : part f m n = true)
    (sum : m+n = c) : part f 0 c = true :=
  sum ▸ part_join left ((Nat.zero_add m).symm ▸ right)

theorem plan250 : part (columnOk table plan) 0 250 = true := part_next plan0 plan1 rfl
theorem plan375 : part (columnOk table plan) 0 375 = true := part_next plan250 plan2 rfl
theorem plan500 : part (columnOk table plan) 0 500 = true := part_next plan375 plan3 rfl
theorem plan625 : part (columnOk table plan) 0 625 = true := part_next plan500 plan4 rfl
theorem plan750 : part (columnOk table plan) 0 750 = true := part_next plan625 plan5 rfl
theorem plan875 : part (columnOk table plan) 0 875 = true := part_next plan750 plan6 rfl
theorem plan1000 : part (columnOk table plan) 0 1000 = true := part_next plan875 plan7 rfl
theorem plan1125 : part (columnOk table plan) 0 1125 = true := part_next plan1000 plan8 rfl
theorem plan1250 : part (columnOk table plan) 0 1250 = true := part_next plan1125 plan9 rfl
theorem plan1375 : part (columnOk table plan) 0 1375 = true := part_next plan1250 plan10 rfl
theorem plan1500 : part (columnOk table plan) 0 1500 = true := part_next plan1375 plan11 rfl
theorem plan1625 : part (columnOk table plan) 0 1625 = true := part_next plan1500 plan12 rfl
theorem plan1750 : part (columnOk table plan) 0 1750 = true := part_next plan1625 plan13 rfl
theorem plan1875 : part (columnOk table plan) 0 1875 = true := part_next plan1750 plan14 rfl
theorem plan2000 : part (columnOk table plan) 0 2000 = true := part_next plan1875 plan15 rfl
theorem plan2125 : part (columnOk table plan) 0 2125 = true := part_next plan2000 plan16 rfl
theorem plan2250 : part (columnOk table plan) 0 2250 = true := part_next plan2125 plan17 rfl
theorem plan2375 : part (columnOk table plan) 0 2375 = true := part_next plan2250 plan18 rfl

/-- The twenty ranges cover the columns 0 to 2497 exactly. -/
theorem plan_cover : part (columnOk table plan) 0 2498 = true := part_next plan2375 plan19 rfl

theorem plan_ok : planOk table plan = true := part_all plan_cover

/-! ## Row zero -/

theorem zero0 : part (zeroAt table own) 0 500 = true := by decide +kernel
theorem zero1 : part (zeroAt table own) 500 500 = true := by decide +kernel
theorem zero2 : part (zeroAt table own) 1000 500 = true := by decide +kernel
theorem zero3 : part (zeroAt table own) 1500 500 = true := by decide +kernel
theorem zero4 : part (zeroAt table own) 2000 498 = true := by decide +kernel

theorem zero1000 : part (zeroAt table own) 0 1000 = true := part_next zero0 zero1 rfl
theorem zero1500 : part (zeroAt table own) 0 1500 = true := part_next zero1000 zero2 rfl
theorem zero2000 : part (zeroAt table own) 0 2000 = true := part_next zero1500 zero3 rfl
theorem zero_cover : part (zeroAt table own) 0 2498 = true := part_next zero2000 zero4 rfl

theorem zero_ok : zeroOk table own = true := zeroOk_eq ▸ part_all zero_cover

/-! ## The corner -/

theorem axis_ok : table.axis 0 = 0 := by decide +kernel
theorem corner_test : shared.corner MenuPage.config = true := by decide +kernel

end Domino.Motif.TreeChart

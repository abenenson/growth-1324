module

import Lean.Util.CollectAxioms
import all Growth1324.Lower.Finite.Prices.Chart.Lanes.RowProgram
import all Growth1324.Lower.Finite.Prices.Chart.Lanes.RowNumbers
import all Growth1324.Lower.Finite.Prices.Chart.Lanes.ChartEntries
import all Growth1324.Lower.Finite.Prices.Chart.Lanes.ColumnTurns
import all Growth1324.Lower.Finite.Prices.Chart.Rows.PlanTests
import all Growth1324.Lower.Finite.Prices.Chart.Rows.OneRow
import all Growth1324.Lower.Finite.Prices.Chart.Rows.RegionOfRows
import all Growth1324.Lower.Finite.Prices.Chart.Rows.TreePlan
import all Growth1324.Lower.Finite.Prices.Chart.Rows.LastRows
import all Tests.Lower.Prices.RefusedChartRows

/-! # Options, statements and axioms of the test of whole rows

This file sets no option of its own, so the first test sees the option of the command line.
-/

open Lean

/-- error: Unknown identifier `α` -/
#guard_msgs (substring := true) in
example (x : α) : x = x := rfl

section
open Domino.Checker.Direct.Chart
open Domino.Checker.Direct.Chart.Whole
open Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Motif.TreeChart

/-! ## The contracts, by the definitions of `Growth1324.Lower.Finite.Prices.Chart.Rows.Statements` -/

example : CornerOf := corner_of
example : CellOf := cell_of
example (size : ℕ → ℕ) : PlanOf (tests size) := plan_tests size
example (size : ℕ → ℕ) : ZeroOf (tests size) := zero_tests size
example (size : ℕ → ℕ) : RowsOf (tests size) := rows_tests size
example (size : ℕ → ℕ) : RegionOfRows (tests size) := region_of_rows size
example : LateGoal := late_goal

/-! ## The region, by the ordinary checker -/

example : shared.Region Domino.Motif.MenuPage.config 3313 3321 0 2498 := late_goal
example : ∀ i, 3313 ≤ i → i < 3321 → ∀ j, 0 ≤ j → j < 2498 →
    shared.cell Domino.Motif.MenuPage.config i j = true := late_goal

#print axioms region_of_rows
#print axioms late_goal

end

/-! ## Axioms of every declaration in the 27 listed modules -/

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  if (← collectAxioms ``sorryAx).all allowed.contains then throwError "the guard is blind"
  logInfo "GUARD REFUSES SORRYAX"
  let mut names := 0
  for m in [`Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements, `Growth1324.Lower.Finite.Prices.Chart.Tails.Statements, `Growth1324.Lower.Finite.Prices.Chart.Rows.Statements, `Growth1324.Lower.Finite.Prices.Chart.Lanes.PackedArithmetic, `Growth1324.Lower.Finite.Prices.Layout.Strip, `Growth1324.Lower.Finite.Prices.Layout.StripSound, `Growth1324.Lower.Finite.Prices.Chart.Tails.TailContractions,
      `Growth1324.Lower.Finite.Prices.Chart.Tails.TailWalk, `Growth1324.Lower.Finite.Prices.Chart.Tails.RowTelescope, `Growth1324.Lower.Finite.Prices.Chart.Tails.FullSum, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredDifferences, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks, `Growth1324.Lower.Finite.Prices.Chart.Store.SplitHeader, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredCharts, `Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence,
      `Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart, `Growth1324.Lower.Data.Prices.Pins, `Growth1324.Lower.Finite.Prices.Chart.Lanes.RowProgram, `Growth1324.Lower.Finite.Prices.Chart.Lanes.RowNumbers, `Growth1324.Lower.Finite.Prices.Chart.Lanes.ChartEntries, `Growth1324.Lower.Finite.Prices.Chart.Lanes.ColumnTurns, `Growth1324.Lower.Finite.Prices.Chart.Rows.PlanTests, `Growth1324.Lower.Finite.Prices.Chart.Rows.OneRow, `Growth1324.Lower.Finite.Prices.Chart.Rows.RegionOfRows,
      `Growth1324.Lower.Finite.Prices.Chart.Rows.TreePlan, `Growth1324.Lower.Finite.Prices.Chart.Rows.LastRows, `Tests.Lower.Prices.RefusedChartRows] do
    let some idx := env.getModuleIdx? m | throwError "missing {m}"
    let ns := env.header.moduleData[idx]!.constNames
    if ns.isEmpty then throwError "empty {m}"
    for n in ns do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "unexpected {ax} in {n}"
    logInfo m!"{m} {ns.size}"
    names := names + ns.size
  logInfo m!"MODULES 27 NAMES {names}"

module

public import Growth1324.Lower.Check.FiniteRecord
public import Growth1324.Lower.Check.RunSupply
public import Growth1324.Lower.Markers.Join.TargetMargin
public import Growth1324.Lower.Finite.Prices.AllRowsPaid
public import Growth1324.Lower.Finite.Sites.Walks.AllSites
public import Growth1324.Lower.AnalyticHalf

/-! # The lower bound from the end statements of four parts

`LowerTop.bound_of_inputs` with the kept sums filled in. Four premises are left: the price rows, the columns of the
eighty sites, their tests and the slope. The second part of this file supplies them. -/

@[expose] public section

set_option autoImplicit false

namespace Domino.Motif.Bind
open Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Checker.Direct.Chart (RowsPaid)
open Ticks.Real (ps)

/-- **The lower bound, conditional on four parts.** -/
theorem _root_.lower_end_of (paid : LowerTop.PaidRows) (columns : Fin 80 → LowerTop.Columns)
    (tests : ∀ a, LowerTop.SiteTests (LowerTop.runs KeepStore.supply.keep) (LowerTop.recordOf a (columns a)))
    (slope : Join.Rising LowerTop.packet.law) : (11000001/1000000 : ℝ) ≤ Domino.stanleyWilf1324 :=
  LowerTop.bound_of_inputs paid KeepStore.supply columns tests slope

/-- The premises in the words of the end theorems of their parts: `paid_rows` after its chart, `tests_of_supply` and
`slope_rising`. They fit without a further step. -/
example
    (paid_rows : RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 2400)
    (columns : Fin 80 → LowerTop.Columns)
    (tests_of_supply : ∀ (R : LowerTop.RunSupply), R.keep = keepZ KeepStore.kept.rack.read → ∀ a : Fin 80,
      LowerTop.SiteTests (LowerTop.runs R.keep) (LowerTop.recordOf a (columns a)))
    (slope_rising : ∀ {P : LawPacket Rule.Real.menu}, P.rates = Rule.Real.commonRates → Join.Rising P.law) :
    (11000001/1000000 : ℝ) ≤ Domino.stanleyWilf1324 :=
  lower_end_of paid_rows columns (tests_of_supply KeepStore.supply rfl) (slope_rising (P := LowerTop.packet) rfl)

end Domino.Motif.Bind

/-! # The lower bound

`lower_end_of` at the price rows, the columns of the eighty sites, their tests and the slope. No premise is left. -/

namespace Domino.Motif.Bind
open Checker.Direct.Chart (RowsPaid)
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Ticks.Real (ps)
open Rule.Lanes.Data (columns tests_of_supply)

/-- The type of `paid_rows_closed` is `LowerTop.PaidRows`, by definition. -/
example : LowerTop.PaidRows =
    RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 2400 := rfl

/-- **The growth rate of the 1324-avoiders is at least 11.000001.** -/
theorem _root_.lower_end : (11000001/1000000 : ℝ) ≤ Domino.stanleyWilf1324 :=
  lower_end_of TreeChart.paid_rows_closed columns (tests_of_supply KeepStore.supply rfl)
    (slope_rising (P := LowerTop.packet) rfl)

end Domino.Motif.Bind

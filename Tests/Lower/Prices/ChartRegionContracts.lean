module

import Lean.Util.CollectAxioms
import all Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements
import all Growth1324.Lower.Finite.Prices.Chart.Tails.Statements
import all Growth1324.Lower.Finite.Prices.Chart.Rows.Statements
import all Growth1324.Lower.Finite.Prices.Chart.Lanes.PackedArithmetic
import all Growth1324.Lower.Finite.Prices.Layout.Strip
import all Growth1324.Lower.Finite.Prices.Layout.StripSound
import all Growth1324.Lower.Finite.Prices.Chart.Tails.TailContractions
import all Growth1324.Lower.Finite.Prices.Chart.Tails.TailWalk
import all Growth1324.Lower.Finite.Prices.Chart.Tails.RowTelescope
import all Growth1324.Lower.Finite.Prices.Chart.Tails.FullSum
import all Growth1324.Lower.Finite.Prices.Chart.Store.StoredDifferences
import all Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks
import all Growth1324.Lower.Finite.Prices.Chart.Store.SplitHeader
import all Growth1324.Lower.Finite.Prices.Chart.Store.StoredCharts
import all Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence
import all Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart
import all Growth1324.Lower.Data.Prices.Pins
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
import all Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange
import all Tests.Lower.Prices.ChartRowsNotFull
import all Tests.Lower.Prices.ChartRowsShort
import all Tests.Lower.Prices.ChartRowsMiddle
import all Growth1324.Lower.Data.Facts.Chart.Part000
import all Growth1324.Lower.Data.Facts.Chart.Part001
import all Growth1324.Lower.Data.Facts.Chart.Part002
import all Growth1324.Lower.Data.Facts.Chart.Part003
import all Growth1324.Lower.Data.Facts.Chart.Part004
import all Growth1324.Lower.Data.Facts.Chart.Part005
import all Growth1324.Lower.Data.Facts.Chart.Part006
import all Growth1324.Lower.Data.Facts.Chart.Part007
import all Growth1324.Lower.Data.Facts.Chart.Part008
import all Growth1324.Lower.Data.Facts.Chart.Part009
import all Growth1324.Lower.Data.Facts.Chart.Part010
import all Growth1324.Lower.Data.Facts.Chart.Part011
import all Growth1324.Lower.Data.Facts.Chart.Part012
import all Growth1324.Lower.Data.Facts.Chart.Part013
import all Growth1324.Lower.Data.Facts.Chart.Part014
import all Growth1324.Lower.Data.Facts.Chart.Part015
import all Growth1324.Lower.Data.Facts.Chart.Part016
import all Growth1324.Lower.Data.Facts.Chart.Part017
import all Growth1324.Lower.Data.Facts.Chart.Part018
import all Growth1324.Lower.Data.Facts.Chart.Part019
import all Growth1324.Lower.Data.Facts.Chart.Part020
import all Growth1324.Lower.Data.Facts.Chart.Part021
import all Growth1324.Lower.Data.Facts.Chart.Part022
import all Growth1324.Lower.Data.Facts.Chart.Part023
import all Growth1324.Lower.Data.Facts.Chart.Part024
import all Growth1324.Lower.Data.Facts.Chart.Part025
import all Growth1324.Lower.Data.Facts.Chart.Part026
import all Growth1324.Lower.Data.Facts.Chart.Part027
import all Growth1324.Lower.Data.Facts.Chart.Part028
import all Growth1324.Lower.Data.Facts.Chart.Part029
import all Growth1324.Lower.Data.Facts.Chart.Part030
import all Growth1324.Lower.Data.Facts.Chart.Part031
import all Growth1324.Lower.Data.Facts.Chart.Part032
import all Growth1324.Lower.Data.Facts.Chart.Part033
import all Growth1324.Lower.Data.Facts.Chart.Part034
import all Growth1324.Lower.Data.Facts.Chart.Part035
import all Growth1324.Lower.Data.Facts.Chart.Part036
import all Growth1324.Lower.Data.Facts.Chart.Part037
import all Growth1324.Lower.Data.Facts.Chart.Part038
import all Growth1324.Lower.Data.Facts.Chart.Part039
import all Growth1324.Lower.Data.Facts.Chart.Part040
import all Growth1324.Lower.Data.Facts.Chart.Part041
import all Growth1324.Lower.Data.Facts.Chart.Part042
import all Growth1324.Lower.Data.Facts.Chart.Part043
import all Growth1324.Lower.Data.Facts.Chart.Part044
import all Growth1324.Lower.Data.Facts.Chart.Part045
import all Growth1324.Lower.Data.Facts.Chart.Part046
import all Growth1324.Lower.Data.Facts.Chart.Part047
import all Growth1324.Lower.Data.Facts.Chart.Part048
import all Growth1324.Lower.Data.Facts.Chart.Part049
import all Growth1324.Lower.Data.Facts.Chart.Part050
import all Growth1324.Lower.Data.Facts.Chart.Part051
import all Growth1324.Lower.Data.Facts.Chart.Part052
import all Growth1324.Lower.Data.Facts.Chart.Part053
import all Growth1324.Lower.Data.Facts.Chart.Part054
import all Growth1324.Lower.Data.Facts.Chart.Part055
import all Growth1324.Lower.Data.Facts.Chart.Part056
import all Growth1324.Lower.Data.Facts.Chart.Part057
import all Growth1324.Lower.Data.Facts.Chart.Part058
import all Growth1324.Lower.Data.Facts.Chart.Part059
import all Growth1324.Lower.Data.Facts.Chart.Part060
import all Growth1324.Lower.Data.Facts.Chart.Part061
import all Growth1324.Lower.Data.Facts.Chart.Part062
import all Growth1324.Lower.Data.Facts.Chart.Part063
import all Growth1324.Lower.Data.Facts.Chart.Part064
import all Growth1324.Lower.Data.Facts.Chart.Part065
import all Growth1324.Lower.Data.Facts.Chart.Part066
import all Growth1324.Lower.Data.Facts.Chart.Part067
import all Growth1324.Lower.Data.Facts.Chart.Part068
import all Growth1324.Lower.Data.Facts.Chart.Part069
import all Growth1324.Lower.Data.Facts.Chart.Part070
import all Growth1324.Lower.Data.Facts.Chart.Part071
import all Growth1324.Lower.Data.Facts.Chart.Part072
import all Growth1324.Lower.Data.Facts.Chart.Part073
import all Growth1324.Lower.Data.Facts.Chart.Part074
import all Growth1324.Lower.Data.Facts.Chart.Part075
import all Growth1324.Lower.Data.Facts.Chart.Part076
import all Growth1324.Lower.Data.Facts.Chart.Part077
import all Growth1324.Lower.Data.Facts.Chart.Part078
import all Growth1324.Lower.Data.Facts.Chart.Part079
import all Growth1324.Lower.Data.Facts.Chart.Part080
import all Growth1324.Lower.Data.Facts.Chart.Part081
import all Growth1324.Lower.Data.Facts.Chart.Part082
import all Growth1324.Lower.Data.Facts.Chart.Part083
import all Growth1324.Lower.Data.Facts.Chart.Part084
import all Growth1324.Lower.Data.Facts.Chart.Part085
import all Growth1324.Lower.Data.Facts.Chart.Part086
import all Growth1324.Lower.Data.Facts.Chart.Part087
import all Growth1324.Lower.Data.Facts.Chart.Part088
import all Growth1324.Lower.Data.Facts.Chart.Part089
import all Growth1324.Lower.Data.Facts.Chart.Part090
import all Growth1324.Lower.Data.Facts.Chart.Part091
import all Growth1324.Lower.Data.Facts.Chart.Part092
import all Growth1324.Lower.Data.Facts.Chart.Part093
import all Growth1324.Lower.Data.Facts.Chart.Part094
import all Growth1324.Lower.Data.Facts.Chart.Part095
import all Growth1324.Lower.Data.Facts.Chart.Part096
import all Growth1324.Lower.Data.Facts.Chart.Part097
import all Growth1324.Lower.Data.Facts.Chart.Part098
import all Growth1324.Lower.Data.Facts.Chart.Part099
import all Growth1324.Lower.Data.Facts.Chart.Part100
import all Growth1324.Lower.Data.Facts.Chart.Part101
import all Growth1324.Lower.Data.Facts.Chart.Part102
import all Growth1324.Lower.Data.Facts.Chart.Part103
import all Growth1324.Lower.Data.Facts.Chart.Part104
import all Growth1324.Lower.Data.Facts.Chart.Part105
import all Growth1324.Lower.Data.Facts.Chart.Part106
import all Growth1324.Lower.Data.Facts.Chart.Part107
import all Growth1324.Lower.Data.Facts.Chart.Part108
import all Growth1324.Lower.Data.Facts.Chart.Part109
import all Growth1324.Lower.Data.Facts.Chart.Part110
import all Growth1324.Lower.Data.Facts.Chart.Part111
import all Growth1324.Lower.Data.Facts.Chart.Part112
import all Growth1324.Lower.Data.Facts.Chart.Part113
import all Growth1324.Lower.Data.Facts.Chart.Part114
import all Growth1324.Lower.Data.Facts.Chart.Part115
import all Growth1324.Lower.Data.Facts.Chart.Part116
import all Growth1324.Lower.Data.Facts.Chart.Part117
import all Growth1324.Lower.Data.Facts.Chart.Part118
import all Growth1324.Lower.Data.Facts.Chart.Part119
import all Growth1324.Lower.Data.Facts.Chart.Part120
import all Growth1324.Lower.Data.Facts.Chart.Part121
import all Growth1324.Lower.Data.Facts.Chart.Part122
import all Growth1324.Lower.Data.Facts.Chart.Part123
import all Growth1324.Lower.Data.Facts.Chart.Part124
import all Growth1324.Lower.Data.Facts.Chart.Part125
import all Growth1324.Lower.Data.Facts.Chart.Part126
import all Growth1324.Lower.Data.Facts.Chart.Part127
import all Growth1324.Lower.Data.Facts.Chart.Part128
import all Growth1324.Lower.Data.Facts.Chart.Part129
import all Growth1324.Lower.Data.Facts.Chart.Part130
import all Growth1324.Lower.Data.Facts.Chart.Part131
import all Growth1324.Lower.Data.Facts.Chart.Part132
import all Growth1324.Lower.Data.Facts.Chart.Part133
import all Growth1324.Lower.Data.Facts.Chart.Part134
import all Growth1324.Lower.Data.Facts.Chart.Part135
import all Growth1324.Lower.Data.Facts.Chart.Part136
import all Growth1324.Lower.Data.Facts.Chart.Part137
import all Growth1324.Lower.Data.Facts.Chart.Part138
import all Growth1324.Lower.Data.Facts.Chart.Part139
import all Growth1324.Lower.Data.Facts.Chart.Part140
import all Growth1324.Lower.Data.Facts.Chart.Part141
import all Growth1324.Lower.Data.Facts.Chart.Part142
import all Growth1324.Lower.Data.Facts.Chart.Part143
import all Growth1324.Lower.Data.Facts.Chart.Part144
import all Growth1324.Lower.Data.Facts.Chart.Part145
import all Growth1324.Lower.Data.Facts.Chart.Part146
import all Growth1324.Lower.Data.Facts.Chart.Part147
import all Growth1324.Lower.Data.Facts.Chart.Part148
import all Growth1324.Lower.Data.Facts.Chart.Part149
import all Growth1324.Lower.Data.Facts.Chart.Part150
import all Growth1324.Lower.Data.Facts.Chart.Part151
import all Growth1324.Lower.Data.Facts.Chart.Part152
import all Growth1324.Lower.Data.Facts.Chart.Part153
import all Growth1324.Lower.Data.Facts.Chart.Part154
import all Growth1324.Lower.Data.Facts.Chart.Part155
import all Growth1324.Lower.Data.Facts.Chart.Part156
import all Growth1324.Lower.Data.Facts.Chart.Part157
import all Growth1324.Lower.Data.Facts.Chart.Part158
import all Growth1324.Lower.Data.Facts.Chart.Part159
import all Growth1324.Lower.Data.Facts.Chart.Part160
import all Growth1324.Lower.Data.Facts.Chart.Part161
import all Growth1324.Lower.Data.Facts.Chart.Part162
import all Growth1324.Lower.Data.Facts.Chart.Part163
import all Growth1324.Lower.Data.Facts.Chart.Part164
import all Growth1324.Lower.Data.Facts.Chart.Part165
import all Growth1324.Lower.Data.Facts.Chart.Part166
import all Growth1324.Lower.Data.Facts.Chart.Part167
import all Growth1324.Lower.Data.Facts.Chart.Part168
import all Growth1324.Lower.Data.Facts.Chart.Part169
import all Growth1324.Lower.Data.Facts.Chart.Part170
import all Growth1324.Lower.Data.Facts.Chart.Part171
import all Growth1324.Lower.Data.Facts.Chart.Part172
import all Growth1324.Lower.Data.Facts.Chart.Part173
import all Growth1324.Lower.Data.Facts.Chart.Part174
import all Growth1324.Lower.Data.Facts.Chart.Part175
import all Growth1324.Lower.Data.Facts.Chart.Part176
import all Growth1324.Lower.Data.Facts.Chart.Part177
import all Growth1324.Lower.Data.Facts.Chart.Part178
import all Growth1324.Lower.Data.Facts.Chart.Part179
import all Growth1324.Lower.Data.Facts.Chart.Part180
import all Growth1324.Lower.Data.Facts.Chart.Part181
import all Growth1324.Lower.Data.Facts.Chart.Part182
import all Growth1324.Lower.Data.Facts.Chart.Part183
import all Growth1324.Lower.Data.Facts.Chart.Part184
import all Growth1324.Lower.Data.Facts.Chart.Part185
import all Growth1324.Lower.Data.Facts.Chart.Part186
import all Growth1324.Lower.Data.Facts.Chart.Part187
import all Growth1324.Lower.Data.Facts.Chart.Part188
import all Growth1324.Lower.Data.Facts.Chart.Part189
import all Growth1324.Lower.Data.Facts.Chart.Part190
import all Growth1324.Lower.Data.Facts.Chart.Part191
import all Growth1324.Lower.Data.Facts.Chart.Part192
import all Growth1324.Lower.Finite.Prices.Chart.Rows.AllRows

/-! # Options, statements and axioms of the whole chart

This file sets no option of its own, so the first test sees the option of the command line.
-/

open Lean

/-- error: Unknown identifier `α` -/
#guard_msgs (substring := true) in
example (x : α) : x = x := rfl

section
open Domino.Checker.Direct.Chart
open Domino.Motif.TreeChart
open Domino.Motif.MenuPage (config)

example : shared.Region config 1 3321 0 2498 := chart_region
example : ∀ i, 1 ≤ i → i < 3321 → ∀ j, 0 ≤ j → j < 2498 → shared.cell config i j = true := chart_region

/-- The join with the address tests, which are premises here. -/
example (rows : shared.Rows 0 3321) (cols : shared.Cols 0 2498) : shared.verify config = true :=
  Grid.verify_of corner_test rows cols chart_region

#print axioms chart_region
#print axioms open_low
#print axioms open_high

end

/-! ## Axioms of every declaration -/

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  if (← collectAxioms ``sorryAx).all allowed.contains then throwError "the guard is blind"
  logInfo "GUARD REFUSES SORRYAX"
  let rows := env.header.moduleNames.filter fun m ↦ m.toString.startsWith "Growth1324.Lower.Data.Facts.Chart.Part"
  unless rows.size = 193 do throwError "{rows.size} row modules"
  let mut names := 0
  for m in [`Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements, `Growth1324.Lower.Finite.Prices.Chart.Tails.Statements, `Growth1324.Lower.Finite.Prices.Chart.Rows.Statements, `Growth1324.Lower.Finite.Prices.Chart.Lanes.PackedArithmetic, `Growth1324.Lower.Finite.Prices.Layout.Strip, `Growth1324.Lower.Finite.Prices.Layout.StripSound, `Growth1324.Lower.Finite.Prices.Chart.Tails.TailContractions, `Growth1324.Lower.Finite.Prices.Chart.Tails.TailWalk, `Growth1324.Lower.Finite.Prices.Chart.Tails.RowTelescope, `Growth1324.Lower.Finite.Prices.Chart.Tails.FullSum, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredDifferences, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks, `Growth1324.Lower.Finite.Prices.Chart.Store.SplitHeader, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredCharts, `Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence, `Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart, `Growth1324.Lower.Data.Prices.Pins, `Growth1324.Lower.Finite.Prices.Chart.Lanes.RowProgram, `Growth1324.Lower.Finite.Prices.Chart.Lanes.RowNumbers, `Growth1324.Lower.Finite.Prices.Chart.Lanes.ChartEntries, `Growth1324.Lower.Finite.Prices.Chart.Lanes.ColumnTurns, `Growth1324.Lower.Finite.Prices.Chart.Rows.PlanTests, `Growth1324.Lower.Finite.Prices.Chart.Rows.OneRow, `Growth1324.Lower.Finite.Prices.Chart.Rows.RegionOfRows, `Growth1324.Lower.Finite.Prices.Chart.Rows.TreePlan, `Growth1324.Lower.Finite.Prices.Chart.Rows.LastRows, `Tests.Lower.Prices.RefusedChartRows, `Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange, `Tests.Lower.Prices.ChartRowsNotFull, `Tests.Lower.Prices.ChartRowsShort, `Tests.Lower.Prices.ChartRowsMiddle, `Growth1324.Lower.Finite.Prices.Chart.Rows.AllRows] ++ rows.toList do
    let some idx := env.getModuleIdx? m | throwError "missing {m}"
    let ns := env.header.moduleData[idx]!.constNames
    if ns.isEmpty then throwError "empty {m}"
    for n in ns do
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "unexpected {ax} in {n}"
    names := names + ns.size
  logInfo m!"ROW MODULES {rows.size} `Growth1324.Lower.Finite.Prices.Chart.Lanes.Statements, `Growth1324.Lower.Finite.Prices.Chart.Tails.Statements, `Growth1324.Lower.Finite.Prices.Chart.Rows.Statements, `Growth1324.Lower.Finite.Prices.Chart.Lanes.PackedArithmetic, `Growth1324.Lower.Finite.Prices.Layout.Strip, `Growth1324.Lower.Finite.Prices.Layout.StripSound, `Growth1324.Lower.Finite.Prices.Chart.Tails.TailContractions, `Growth1324.Lower.Finite.Prices.Chart.Tails.TailWalk, `Growth1324.Lower.Finite.Prices.Chart.Tails.RowTelescope, `Growth1324.Lower.Finite.Prices.Chart.Tails.FullSum, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredDifferences, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredBanks, `Growth1324.Lower.Finite.Prices.Chart.Store.SplitHeader, `Growth1324.Lower.Finite.Prices.Chart.Store.StoredCharts, `Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence, `Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart, `Growth1324.Lower.Data.Prices.Pins, `Growth1324.Lower.Finite.Prices.Chart.Lanes.RowProgram, `Growth1324.Lower.Finite.Prices.Chart.Lanes.RowNumbers, `Growth1324.Lower.Finite.Prices.Chart.Lanes.ChartEntries, `Growth1324.Lower.Finite.Prices.Chart.Lanes.ColumnTurns, `Growth1324.Lower.Finite.Prices.Chart.Rows.PlanTests, `Growth1324.Lower.Finite.Prices.Chart.Rows.OneRow, `Growth1324.Lower.Finite.Prices.Chart.Rows.RegionOfRows, `Growth1324.Lower.Finite.Prices.Chart.Rows.TreePlan, `Growth1324.Lower.Finite.Prices.Chart.Rows.LastRows, `Tests.Lower.Prices.RefusedChartRows, `Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange, `Tests.Lower.Prices.ChartRowsNotFull, `Tests.Lower.Prices.ChartRowsShort, `Tests.Lower.Prices.ChartRowsMiddle, `Growth1324.Lower.Finite.Prices.Chart.Rows.AllRows {names}"

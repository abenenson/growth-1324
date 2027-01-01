module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# The tables of the forests and the short tests

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem split : Holds store.splitTest 1 626 :=
  .last 625 (by decide +kernel) rfl

theorem cons : Holds store.consTest 0 197 :=
  .last 197 (by decide +kernel) rfl

theorem shape : Holds store.shapeTest 0 626 :=
  .last 626 (by decide +kernel) rfl

theorem past : Nat.beq (Nat.shiftRight store.bounds (10 * 626)) 0 = true := by decide +kernel

theorem dead : store.deadTest = true := by decide +kernel

theorem starts : Holds store.startTest 0 626 :=
  .last 626 (by decide +kernel) rfl

theorem coordinates : Holds store.coordinateTest 0 411 :=
  .last 411 (by decide +kernel) rfl

theorem formsTidy : forms.all formTidy = true := by decide +kernel

theorem rowsTidy : rows.all (rowTidy store.exps) = true := by decide +kernel

end Growth1324.Lower.ForestTable.Checks

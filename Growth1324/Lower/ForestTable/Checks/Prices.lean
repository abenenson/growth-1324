module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# The grid and the constants

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem grid : Holds (costs.pairsTest store) 0 197 :=
  .join 1 (by decide +kernel) <|
  .join 1 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .join 5 (by decide +kernel) <|
  .join 14 (by decide +kernel) <|
  .join 42 (by decide +kernel) <|
  .join 66 (by decide +kernel) <|
  .last 66 (by decide +kernel) rfl

theorem base : Nat.beq (costs.v 0 0 0) (costs.z 0 0) = true := by decide +kernel

theorem quotes : Holds (costs.letterTest store certificate.table.values 411 937) 0 197 :=
  .join 100 (by decide +kernel) <|
  .last 97 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

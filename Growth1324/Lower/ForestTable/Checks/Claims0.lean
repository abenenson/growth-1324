module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Claims for the pairs (0, h) with h below 65

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem empty0 : Holds (store.pairTest 0) 0 65 :=
  .join 15 (by decide +kernel) <|
  .join 8 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .last 6 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

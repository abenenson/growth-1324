module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Claims for the pairs (0, h) with h from 65 to 196

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem empty1 : Holds (store.pairTest 0) 65 131 :=
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .last 6 (by decide +kernel) rfl

theorem empty2 : Holds (store.pairTest 0) 131 197 :=
  .join 11 (by decide +kernel) <|
  .join 11 (by decide +kernel) <|
  .join 11 (by decide +kernel) <|
  .join 11 (by decide +kernel) <|
  .join 11 (by decide +kernel) <|
  .last 11 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

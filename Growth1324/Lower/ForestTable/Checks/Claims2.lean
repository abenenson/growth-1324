module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Claims for the pairs (0, h) with h from 197 on

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem empty3 : Holds (store.pairTest 0) 197 341 :=
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .join 12 (by decide +kernel) <|
  .last 12 (by decide +kernel) rfl

theorem empty4 : Holds (store.pairTest 0) 341 626 :=
  .join 47 (by decide +kernel) <|
  .join 47 (by decide +kernel) <|
  .join 47 (by decide +kernel) <|
  .join 47 (by decide +kernel) <|
  .join 47 (by decide +kernel) <|
  .join 47 (by decide +kernel) <|
  .last 3 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

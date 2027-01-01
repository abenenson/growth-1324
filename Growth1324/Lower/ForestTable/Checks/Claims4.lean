module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Claims for the pairs (a, h) with a from 4 on

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem more : Holds store.pairsTest 4 23 :=
  .join 1 (by decide +kernel) <|
  .join 1 (by decide +kernel) <|
  .join 1 (by decide +kernel) <|
  .join 1 (by decide +kernel) <|
  .join 1 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .join 2 (by decide +kernel) <|
  .last 2 (by decide +kernel) rfl

theorem most : Holds store.pairsTest 23 626 :=
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 6 (by decide +kernel) <|
  .join 22 (by decide +kernel) <|
  .join 22 (by decide +kernel) <|
  .join 22 (by decide +kernel) <|
  .join 22 (by decide +kernel) <|
  .join 22 (by decide +kernel) <|
  .join 22 (by decide +kernel) <|
  .join 143 (by decide +kernel) <|
  .join 143 (by decide +kernel) <|
  .last 143 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

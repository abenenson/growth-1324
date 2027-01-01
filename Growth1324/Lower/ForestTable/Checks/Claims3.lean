module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Claims for the pairs (a, h) with a from 1 to 3

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem one : Holds (store.pairTest 1) 0 197 :=
  .join 9 (by decide +kernel) <|
  .join 7 (by decide +kernel) <|
  .join 7 (by decide +kernel) <|
  .join 7 (by decide +kernel) <|
  .join 7 (by decide +kernel) <|
  .join 14 (by decide +kernel) <|
  .join 14 (by decide +kernel) <|
  .join 33 (by decide +kernel) <|
  .join 33 (by decide +kernel) <|
  .join 33 (by decide +kernel) <|
  .last 33 (by decide +kernel) rfl

theorem two : Holds (store.pairTest 2) 0 65 :=
  .join 9 (by decide +kernel) <|
  .join 8 (by decide +kernel) <|
  .join 8 (by decide +kernel) <|
  .join 20 (by decide +kernel) <|
  .last 20 (by decide +kernel) rfl

theorem three : Holds (store.pairTest 3) 0 65 :=
  .join 9 (by decide +kernel) <|
  .join 8 (by decide +kernel) <|
  .join 8 (by decide +kernel) <|
  .join 20 (by decide +kernel) <|
  .last 20 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

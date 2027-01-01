module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# The aligned shapes

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem matches0 : Holds store.matchPage 0 100 :=
  .join 25 (by decide +kernel) <|
  .join 25 (by decide +kernel) <|
  .join 25 (by decide +kernel) <|
  .last 25 (by decide +kernel) rfl

theorem matches1 : Holds store.matchPage 100 250 :=
  .join 25 (by decide +kernel) <|
  .join 25 (by decide +kernel) <|
  .join 25 (by decide +kernel) <|
  .join 25 (by decide +kernel) <|
  .join 25 (by decide +kernel) <|
  .last 25 (by decide +kernel) rfl

theorem matches2 : Holds store.matchPage 250 626 :=
  .join 50 (by decide +kernel) <|
  .join 50 (by decide +kernel) <|
  .join 50 (by decide +kernel) <|
  .join 50 (by decide +kernel) <|
  .join 50 (by decide +kernel) <|
  .join 50 (by decide +kernel) <|
  .join 50 (by decide +kernel) <|
  .last 26 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

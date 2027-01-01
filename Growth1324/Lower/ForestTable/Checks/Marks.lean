module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# The marked vertices

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem marks : Holds (fun f => below 8 (store.markTest counts f)) 0 626 :=
  .join 40 (by decide +kernel) <|
  .join 40 (by decide +kernel) <|
  .join 40 (by decide +kernel) <|
  .join 77 (by decide +kernel) <|
  .join 100 (by decide +kernel) <|
  .join 100 (by decide +kernel) <|
  .join 100 (by decide +kernel) <|
  .last 129 (by decide +kernel) rfl

end Growth1324.Lower.ForestTable.Checks

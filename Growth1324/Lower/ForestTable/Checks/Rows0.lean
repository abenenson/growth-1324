module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# The rows without a load, and the balance of the loads

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem fixed : certificate.fixedPart = true := by decide +kernel

theorem final : certificate.finalTest = true := by decide +kernel

theorem part0 : certificate.table.partTest 4661 ForestTable.part0 = true := by decide +kernel

end Growth1324.Lower.ForestTable.Checks

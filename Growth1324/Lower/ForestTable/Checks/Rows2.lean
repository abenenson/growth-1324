module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Rows with a load, parts 3 to 5

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem part3 : certificate.table.partTest 6557 ForestTable.part3 = true := by decide +kernel

theorem part4 : certificate.table.partTest 7189 ForestTable.part4 = true := by decide +kernel

theorem part5 : certificate.table.partTest 7821 ForestTable.part5 = true := by decide +kernel

end Growth1324.Lower.ForestTable.Checks

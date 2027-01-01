module

public import Growth1324.Lower.ForestTable.Data
public import Growth1324.Lower.ForestTable.Ranges

@[expose] public section

/-!
# Rows with a load, parts 1 and 2

The kernel evaluates the tests on the numbers of `Data`, piece by piece. The proof does not rely on how the numbers of
`Data` are computed.
-/

namespace Growth1324.Lower.ForestTable.Checks
open ProductRows

theorem part1 : certificate.table.partTest 5293 ForestTable.part1 = true := by decide +kernel

theorem part2 : certificate.table.partTest 5925 ForestTable.part2 = true := by decide +kernel

end Growth1324.Lower.ForestTable.Checks

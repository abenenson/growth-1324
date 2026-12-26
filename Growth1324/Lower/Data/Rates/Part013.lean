module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 53248 through 57343. SHA-256 3a81fca4f13542436d7efd6d8275c7f17aeb463faaa4234e9dca2eb360f528cd -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part13 : Nat → Nat := rateBlocks% "data/rates-13.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

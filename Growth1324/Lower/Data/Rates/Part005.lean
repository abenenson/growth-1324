module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 20480 through 24575. SHA-256 3b39dbb463f3c42c4e69f6450392f3d7c1b7617bcbc149bc0164a0d2a1aaa703 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part5 : Nat → Nat := rateBlocks% "data/rates-5.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

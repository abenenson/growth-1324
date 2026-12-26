module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 32768 through 36863. SHA-256 e4bb5dbe41597028e55264101f6a5ed2c9ab7b3116b4e5a1a61208e2d4a9ee87 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part8 : Nat → Nat := rateBlocks% "data/rates-8.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

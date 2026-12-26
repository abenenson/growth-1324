module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 4096 through 8191. SHA-256 5a6a6a40d12bc5f8b8bdee5cecd7a7b2b78c6dd98babf9e1c66a89751bd48877 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part1 : Nat → Nat := rateBlocks% "data/rates-1.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

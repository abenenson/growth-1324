module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 36864 through 40959. SHA-256 8eda51194b1525bfacf533b6483d38de35cba9c816e4a2e5cb360e6153665057 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part9 : Nat → Nat := rateBlocks% "data/rates-9.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

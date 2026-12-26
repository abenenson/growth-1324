module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 40960 through 45055. SHA-256 e35eb354a418d3a50fd39b80e247138ffe7c97526337b962326da02b80f4ac30 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part10 : Nat → Nat := rateBlocks% "data/rates-10.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

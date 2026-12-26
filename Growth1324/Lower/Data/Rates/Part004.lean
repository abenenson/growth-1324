module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 16384 through 20479. SHA-256 9319d2fc0466a05fa772b04caa0a8207dafc173086d17a68f94a4620bc55cc12 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part4 : Nat → Nat := rateBlocks% "data/rates-4.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 28672 through 32767. SHA-256 052681fafb3ce3824c056ad9f040050665afae213b177a5738ca9c33655534aa -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part7 : Nat → Nat := rateBlocks% "data/rates-7.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

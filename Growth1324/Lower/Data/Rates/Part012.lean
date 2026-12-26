module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 49152 through 53247. SHA-256 61452b1543ab25886d77caba9cdc290edb0d9253da7905526b07133104fe639c -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part12 : Nat → Nat := rateBlocks% "data/rates-12.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

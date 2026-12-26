module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 12288 through 16383. SHA-256 aae07a90473099b9181febbc1f6fb63a28cff460303689fc42e35cc6b68109bf -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part3 : Nat → Nat := rateBlocks% "data/rates-3.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

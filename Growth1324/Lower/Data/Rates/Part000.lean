module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 0 through 4095. SHA-256 cb3d7d41cff93bb8159291a4145d8939e8d1c1289e3045ee4c153e36bc78d63b -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part0 : Nat → Nat := rateBlocks% "data/rates-0.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

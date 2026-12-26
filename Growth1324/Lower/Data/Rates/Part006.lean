module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 24576 through 28671. SHA-256 628d53ef5e77971b312ac13086cad01f757fe29febcf79012ef72d0c47d51659 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part6 : Nat → Nat := rateBlocks% "data/rates-6.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

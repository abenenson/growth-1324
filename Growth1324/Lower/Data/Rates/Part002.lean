module

public import Growth1324.Lower.Finite.Rates.StoredBlocks

/- Records 8192 through 12287. SHA-256 14d99af64624f8d5f2834235f0565423c315cbcb75d8a8b491c30729d8e86099 -/
set_option maxHeartbeats 3000000
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def part2 : Nat → Nat := rateBlocks% "data/rates-2.bin" 256

end Domino.Motif.Bind.Rule.Real.Stored

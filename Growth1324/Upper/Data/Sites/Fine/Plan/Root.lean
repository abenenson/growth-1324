module

meta import Growth1324.Shared.RawNat

/-! The first token word, 2,792 digits of 192 bits: `root = sum_(j<2792) (v j + 2^161) *
2^(192*j)`. Here `v j` is the signed entry at position `j`, before adding the bias. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Fine.Plan.Root

noncomputable def fineRoot : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Fine/Plan/Root.bin" 8376)

end Growth1324.Upper.Data.Sites.Fine.Plan.Root

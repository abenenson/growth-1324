module

meta import Growth1324.Shared.RawNat

/-! The first token word, 1,480 digits of 192 bits: `root = sum_(j<1480) (v j + 2^161) *
2^(192*j)`. Here `v j` is the signed entry at position `j`, before adding the bias. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Coarse.Plan.Root

noncomputable def coarseRoot : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Coarse/Plan/Root.bin" 4440)

end Growth1324.Upper.Data.Sites.Coarse.Plan.Root

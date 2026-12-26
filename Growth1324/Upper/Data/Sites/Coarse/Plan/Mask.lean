module

meta import Growth1324.Shared.RawNat

/-! The low 30 bits of 1,480 fields: `mask = sum_(j<1480) (2^30-1) * 2^(192*j)`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Coarse.Plan.Mask

noncomputable def coarseMask : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Coarse/Plan/Mask.bin" 4438)

end Growth1324.Upper.Data.Sites.Coarse.Plan.Mask

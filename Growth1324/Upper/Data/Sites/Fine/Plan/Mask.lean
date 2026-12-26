module

meta import Growth1324.Shared.RawNat

/-! The low 30 bits of 2,792 fields: `mask = sum_(j<2792) (2^30-1) * 2^(192*j)`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Fine.Plan.Mask

noncomputable def fineMask : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Fine/Plan/Mask.bin" 8374)

end Growth1324.Upper.Data.Sites.Fine.Plan.Mask

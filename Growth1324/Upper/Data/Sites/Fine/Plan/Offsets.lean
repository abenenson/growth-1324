module

meta import Growth1324.Shared.RawNat

/-! Rounding offsets of 2,792 fields, `d j = 2^30-1` if `j % 349 = 348` and `2^29` if not:
`offsets = sum_(j<2792) d j * 2^(192*j)`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Fine.Plan.Offsets

noncomputable def fineOffsets : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Fine/Plan/Offsets.bin" 8374)

end Growth1324.Upper.Data.Sites.Fine.Plan.Offsets

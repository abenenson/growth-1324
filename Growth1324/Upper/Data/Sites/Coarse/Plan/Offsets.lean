module

meta import Growth1324.Shared.RawNat

/-! Rounding offsets of 1,480 fields, `d j = 2^30-1` if `j % 185 = 184` and `2^29` if not:
`offsets = sum_(j<1480) d j * 2^(192*j)`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Coarse.Plan.Offsets

noncomputable def coarseOffsets : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Coarse/Plan/Offsets.bin" 4438)

end Growth1324.Upper.Data.Sites.Coarse.Plan.Offsets

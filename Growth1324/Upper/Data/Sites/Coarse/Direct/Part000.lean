module

meta import Growth1324.Shared.RawNat

/-! The 92 by 80 direct coefficients at 128 bits: `x i = (part >>> (128*i)) % 2^128 - 2^127`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Coarse.Direct

noncomputable def coarseDirectPart0 : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Coarse/Direct/Part000.bin" 14720)

end Growth1324.Upper.Data.Sites.Coarse.Direct

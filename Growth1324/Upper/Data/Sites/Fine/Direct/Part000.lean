module

meta import Growth1324.Shared.RawNat

/-! The 174 by 160 direct coefficients at 128 bits: `x i = (part >>> (128*i)) % 2^128 - 2^127`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Sites.Fine.Direct

noncomputable def fineDirectPart0 : Nat := (rawNat% "raw/Growth1324/Upper/Data/Sites/Fine/Direct/Part000.bin" 55680)

end Growth1324.Upper.Data.Sites.Fine.Direct

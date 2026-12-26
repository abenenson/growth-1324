module

meta import Growth1324.Shared.RawNat

/-! Output vectors of the used slots, 26 signed numbers of 64 bits. Records 1043328 to 1043641 of 1043642, 64
to a chunk: record `64*k+i` is `(chunk k >>> (1664*i)) % 2^1664`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Outputs

/-- Records 1043328 through 1043391 of the Outputs file, in little-endian order. -/
noncomputable def chunk16302 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Outputs/Part209.bin" 8164 0 1664)
/-- Records 1043392 through 1043455 of the Outputs file, in little-endian order. -/
noncomputable def chunk16303 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Outputs/Part209.bin" 8164 1664 1664)
/-- Records 1043456 through 1043519 of the Outputs file, in little-endian order. -/
noncomputable def chunk16304 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Outputs/Part209.bin" 8164 3328 1664)
/-- Records 1043520 through 1043583 of the Outputs file, in little-endian order. -/
noncomputable def chunk16305 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Outputs/Part209.bin" 8164 4992 1664)
/-- Records 1043584 through 1043641 of the Outputs file, in little-endian order. -/
noncomputable def chunk16306 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Outputs/Part209.bin" 8164 6656 1508)

end Growth1324.Upper.Data.Decode.Outputs

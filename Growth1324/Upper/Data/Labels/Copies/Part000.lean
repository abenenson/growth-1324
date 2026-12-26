module

meta import Growth1324.Shared.RawNat

/-! Whether a label has a copy, 32 bits each. No label has one, so every chunk is zero. Records 0 to 6918 of
6919, 2048 to a chunk: record `2048*k+i` is `(chunk k >>> (32*i)) % 2^32`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.LabelFlags

/-- Records 0 through 2047 of the LabelFlags file, in little-endian order. -/
noncomputable def chunk00000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/LabelFlags/Part000.bin" 3460 0 1024)
/-- Records 2048 through 4095 of the LabelFlags file, in little-endian order. -/
noncomputable def chunk00001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/LabelFlags/Part000.bin" 3460 1024 1024)
/-- Records 4096 through 6143 of the LabelFlags file, in little-endian order. -/
noncomputable def chunk00002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/LabelFlags/Part000.bin" 3460 2048 1024)
/-- Records 6144 through 6918 of the LabelFlags file, in little-endian order. -/
noncomputable def chunk00003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/LabelFlags/Part000.bin" 3460 3072 388)

end Growth1324.Upper.Data.Decode.LabelFlags

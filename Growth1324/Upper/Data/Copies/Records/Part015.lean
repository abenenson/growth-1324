module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 72000 to 74684 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 72000 through 72063 of the Copies file, in little-endian order. -/
noncomputable def chunk01125 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 0 1728)
/-- Records 72064 through 72127 of the Copies file, in little-endian order. -/
noncomputable def chunk01126 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 1728 1728)
/-- Records 72128 through 72191 of the Copies file, in little-endian order. -/
noncomputable def chunk01127 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 3456 1728)
/-- Records 72192 through 72255 of the Copies file, in little-endian order. -/
noncomputable def chunk01128 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 5184 1728)
/-- Records 72256 through 72319 of the Copies file, in little-endian order. -/
noncomputable def chunk01129 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 6912 1728)
/-- Records 72320 through 72383 of the Copies file, in little-endian order. -/
noncomputable def chunk01130 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 8640 1728)
/-- Records 72384 through 72447 of the Copies file, in little-endian order. -/
noncomputable def chunk01131 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 10368 1728)
/-- Records 72448 through 72511 of the Copies file, in little-endian order. -/
noncomputable def chunk01132 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 12096 1728)
/-- Records 72512 through 72575 of the Copies file, in little-endian order. -/
noncomputable def chunk01133 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 13824 1728)
/-- Records 72576 through 72639 of the Copies file, in little-endian order. -/
noncomputable def chunk01134 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 15552 1728)
/-- Records 72640 through 72703 of the Copies file, in little-endian order. -/
noncomputable def chunk01135 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 17280 1728)
/-- Records 72704 through 72767 of the Copies file, in little-endian order. -/
noncomputable def chunk01136 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 19008 1728)
/-- Records 72768 through 72831 of the Copies file, in little-endian order. -/
noncomputable def chunk01137 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 20736 1728)
/-- Records 72832 through 72895 of the Copies file, in little-endian order. -/
noncomputable def chunk01138 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 22464 1728)
/-- Records 72896 through 72959 of the Copies file, in little-endian order. -/
noncomputable def chunk01139 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 24192 1728)
/-- Records 72960 through 73023 of the Copies file, in little-endian order. -/
noncomputable def chunk01140 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 25920 1728)
/-- Records 73024 through 73087 of the Copies file, in little-endian order. -/
noncomputable def chunk01141 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 27648 1728)
/-- Records 73088 through 73151 of the Copies file, in little-endian order. -/
noncomputable def chunk01142 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 29376 1728)
/-- Records 73152 through 73215 of the Copies file, in little-endian order. -/
noncomputable def chunk01143 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 31104 1728)
/-- Records 73216 through 73279 of the Copies file, in little-endian order. -/
noncomputable def chunk01144 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 32832 1728)
/-- Records 73280 through 73343 of the Copies file, in little-endian order. -/
noncomputable def chunk01145 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 34560 1728)
/-- Records 73344 through 73407 of the Copies file, in little-endian order. -/
noncomputable def chunk01146 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 36288 1728)
/-- Records 73408 through 73471 of the Copies file, in little-endian order. -/
noncomputable def chunk01147 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 38016 1728)
/-- Records 73472 through 73535 of the Copies file, in little-endian order. -/
noncomputable def chunk01148 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 39744 1728)
/-- Records 73536 through 73599 of the Copies file, in little-endian order. -/
noncomputable def chunk01149 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 41472 1728)
/-- Records 73600 through 73663 of the Copies file, in little-endian order. -/
noncomputable def chunk01150 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 43200 1728)
/-- Records 73664 through 73727 of the Copies file, in little-endian order. -/
noncomputable def chunk01151 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 44928 1728)
/-- Records 73728 through 73791 of the Copies file, in little-endian order. -/
noncomputable def chunk01152 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 46656 1728)
/-- Records 73792 through 73855 of the Copies file, in little-endian order. -/
noncomputable def chunk01153 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 48384 1728)
/-- Records 73856 through 73919 of the Copies file, in little-endian order. -/
noncomputable def chunk01154 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 50112 1728)
/-- Records 73920 through 73983 of the Copies file, in little-endian order. -/
noncomputable def chunk01155 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 51840 1728)
/-- Records 73984 through 74047 of the Copies file, in little-endian order. -/
noncomputable def chunk01156 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 53568 1728)
/-- Records 74048 through 74111 of the Copies file, in little-endian order. -/
noncomputable def chunk01157 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 55296 1728)
/-- Records 74112 through 74175 of the Copies file, in little-endian order. -/
noncomputable def chunk01158 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 57024 1728)
/-- Records 74176 through 74239 of the Copies file, in little-endian order. -/
noncomputable def chunk01159 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 58752 1728)
/-- Records 74240 through 74303 of the Copies file, in little-endian order. -/
noncomputable def chunk01160 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 60480 1728)
/-- Records 74304 through 74367 of the Copies file, in little-endian order. -/
noncomputable def chunk01161 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 62208 1728)
/-- Records 74368 through 74431 of the Copies file, in little-endian order. -/
noncomputable def chunk01162 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 63936 1728)
/-- Records 74432 through 74495 of the Copies file, in little-endian order. -/
noncomputable def chunk01163 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 65664 1728)
/-- Records 74496 through 74559 of the Copies file, in little-endian order. -/
noncomputable def chunk01164 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 67392 1728)
/-- Records 74560 through 74623 of the Copies file, in little-endian order. -/
noncomputable def chunk01165 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 69120 1728)
/-- Records 74624 through 74684 of the Copies file, in little-endian order. -/
noncomputable def chunk01166 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part015.bin" 72495 70848 1647)

end Growth1324.Upper.Data.Decode.Copies

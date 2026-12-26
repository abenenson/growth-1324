module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 285696
to 309503 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 285696 through 285951 of the Edges file, in little-endian order. -/
noncomputable def chunk01116 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 0 1408)
/-- Records 285952 through 286207 of the Edges file, in little-endian order. -/
noncomputable def chunk01117 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 1408 1408)
/-- Records 286208 through 286463 of the Edges file, in little-endian order. -/
noncomputable def chunk01118 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 2816 1408)
/-- Records 286464 through 286719 of the Edges file, in little-endian order. -/
noncomputable def chunk01119 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 4224 1408)
/-- Records 286720 through 286975 of the Edges file, in little-endian order. -/
noncomputable def chunk01120 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 5632 1408)
/-- Records 286976 through 287231 of the Edges file, in little-endian order. -/
noncomputable def chunk01121 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 7040 1408)
/-- Records 287232 through 287487 of the Edges file, in little-endian order. -/
noncomputable def chunk01122 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 8448 1408)
/-- Records 287488 through 287743 of the Edges file, in little-endian order. -/
noncomputable def chunk01123 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 9856 1408)
/-- Records 287744 through 287999 of the Edges file, in little-endian order. -/
noncomputable def chunk01124 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 11264 1408)
/-- Records 288000 through 288255 of the Edges file, in little-endian order. -/
noncomputable def chunk01125 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 12672 1408)
/-- Records 288256 through 288511 of the Edges file, in little-endian order. -/
noncomputable def chunk01126 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 14080 1408)
/-- Records 288512 through 288767 of the Edges file, in little-endian order. -/
noncomputable def chunk01127 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 15488 1408)
/-- Records 288768 through 289023 of the Edges file, in little-endian order. -/
noncomputable def chunk01128 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 16896 1408)
/-- Records 289024 through 289279 of the Edges file, in little-endian order. -/
noncomputable def chunk01129 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 18304 1408)
/-- Records 289280 through 289535 of the Edges file, in little-endian order. -/
noncomputable def chunk01130 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 19712 1408)
/-- Records 289536 through 289791 of the Edges file, in little-endian order. -/
noncomputable def chunk01131 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 21120 1408)
/-- Records 289792 through 290047 of the Edges file, in little-endian order. -/
noncomputable def chunk01132 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 22528 1408)
/-- Records 290048 through 290303 of the Edges file, in little-endian order. -/
noncomputable def chunk01133 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 23936 1408)
/-- Records 290304 through 290559 of the Edges file, in little-endian order. -/
noncomputable def chunk01134 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 25344 1408)
/-- Records 290560 through 290815 of the Edges file, in little-endian order. -/
noncomputable def chunk01135 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 26752 1408)
/-- Records 290816 through 291071 of the Edges file, in little-endian order. -/
noncomputable def chunk01136 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 28160 1408)
/-- Records 291072 through 291327 of the Edges file, in little-endian order. -/
noncomputable def chunk01137 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 29568 1408)
/-- Records 291328 through 291583 of the Edges file, in little-endian order. -/
noncomputable def chunk01138 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 30976 1408)
/-- Records 291584 through 291839 of the Edges file, in little-endian order. -/
noncomputable def chunk01139 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 32384 1408)
/-- Records 291840 through 292095 of the Edges file, in little-endian order. -/
noncomputable def chunk01140 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 33792 1408)
/-- Records 292096 through 292351 of the Edges file, in little-endian order. -/
noncomputable def chunk01141 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 35200 1408)
/-- Records 292352 through 292607 of the Edges file, in little-endian order. -/
noncomputable def chunk01142 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 36608 1408)
/-- Records 292608 through 292863 of the Edges file, in little-endian order. -/
noncomputable def chunk01143 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 38016 1408)
/-- Records 292864 through 293119 of the Edges file, in little-endian order. -/
noncomputable def chunk01144 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 39424 1408)
/-- Records 293120 through 293375 of the Edges file, in little-endian order. -/
noncomputable def chunk01145 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 40832 1408)
/-- Records 293376 through 293631 of the Edges file, in little-endian order. -/
noncomputable def chunk01146 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 42240 1408)
/-- Records 293632 through 293887 of the Edges file, in little-endian order. -/
noncomputable def chunk01147 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 43648 1408)
/-- Records 293888 through 294143 of the Edges file, in little-endian order. -/
noncomputable def chunk01148 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 45056 1408)
/-- Records 294144 through 294399 of the Edges file, in little-endian order. -/
noncomputable def chunk01149 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 46464 1408)
/-- Records 294400 through 294655 of the Edges file, in little-endian order. -/
noncomputable def chunk01150 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 47872 1408)
/-- Records 294656 through 294911 of the Edges file, in little-endian order. -/
noncomputable def chunk01151 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 49280 1408)
/-- Records 294912 through 295167 of the Edges file, in little-endian order. -/
noncomputable def chunk01152 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 50688 1408)
/-- Records 295168 through 295423 of the Edges file, in little-endian order. -/
noncomputable def chunk01153 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 52096 1408)
/-- Records 295424 through 295679 of the Edges file, in little-endian order. -/
noncomputable def chunk01154 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 53504 1408)
/-- Records 295680 through 295935 of the Edges file, in little-endian order. -/
noncomputable def chunk01155 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 54912 1408)
/-- Records 295936 through 296191 of the Edges file, in little-endian order. -/
noncomputable def chunk01156 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 56320 1408)
/-- Records 296192 through 296447 of the Edges file, in little-endian order. -/
noncomputable def chunk01157 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 57728 1408)
/-- Records 296448 through 296703 of the Edges file, in little-endian order. -/
noncomputable def chunk01158 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 59136 1408)
/-- Records 296704 through 296959 of the Edges file, in little-endian order. -/
noncomputable def chunk01159 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 60544 1408)
/-- Records 296960 through 297215 of the Edges file, in little-endian order. -/
noncomputable def chunk01160 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 61952 1408)
/-- Records 297216 through 297471 of the Edges file, in little-endian order. -/
noncomputable def chunk01161 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 63360 1408)
/-- Records 297472 through 297727 of the Edges file, in little-endian order. -/
noncomputable def chunk01162 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 64768 1408)
/-- Records 297728 through 297983 of the Edges file, in little-endian order. -/
noncomputable def chunk01163 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 66176 1408)
/-- Records 297984 through 298239 of the Edges file, in little-endian order. -/
noncomputable def chunk01164 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 67584 1408)
/-- Records 298240 through 298495 of the Edges file, in little-endian order. -/
noncomputable def chunk01165 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 68992 1408)
/-- Records 298496 through 298751 of the Edges file, in little-endian order. -/
noncomputable def chunk01166 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 70400 1408)
/-- Records 298752 through 299007 of the Edges file, in little-endian order. -/
noncomputable def chunk01167 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 71808 1408)
/-- Records 299008 through 299263 of the Edges file, in little-endian order. -/
noncomputable def chunk01168 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 73216 1408)
/-- Records 299264 through 299519 of the Edges file, in little-endian order. -/
noncomputable def chunk01169 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 74624 1408)
/-- Records 299520 through 299775 of the Edges file, in little-endian order. -/
noncomputable def chunk01170 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 76032 1408)
/-- Records 299776 through 300031 of the Edges file, in little-endian order. -/
noncomputable def chunk01171 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 77440 1408)
/-- Records 300032 through 300287 of the Edges file, in little-endian order. -/
noncomputable def chunk01172 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 78848 1408)
/-- Records 300288 through 300543 of the Edges file, in little-endian order. -/
noncomputable def chunk01173 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 80256 1408)
/-- Records 300544 through 300799 of the Edges file, in little-endian order. -/
noncomputable def chunk01174 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 81664 1408)
/-- Records 300800 through 301055 of the Edges file, in little-endian order. -/
noncomputable def chunk01175 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 83072 1408)
/-- Records 301056 through 301311 of the Edges file, in little-endian order. -/
noncomputable def chunk01176 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 84480 1408)
/-- Records 301312 through 301567 of the Edges file, in little-endian order. -/
noncomputable def chunk01177 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 85888 1408)
/-- Records 301568 through 301823 of the Edges file, in little-endian order. -/
noncomputable def chunk01178 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 87296 1408)
/-- Records 301824 through 302079 of the Edges file, in little-endian order. -/
noncomputable def chunk01179 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 88704 1408)
/-- Records 302080 through 302335 of the Edges file, in little-endian order. -/
noncomputable def chunk01180 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 90112 1408)
/-- Records 302336 through 302591 of the Edges file, in little-endian order. -/
noncomputable def chunk01181 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 91520 1408)
/-- Records 302592 through 302847 of the Edges file, in little-endian order. -/
noncomputable def chunk01182 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 92928 1408)
/-- Records 302848 through 303103 of the Edges file, in little-endian order. -/
noncomputable def chunk01183 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 94336 1408)
/-- Records 303104 through 303359 of the Edges file, in little-endian order. -/
noncomputable def chunk01184 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 95744 1408)
/-- Records 303360 through 303615 of the Edges file, in little-endian order. -/
noncomputable def chunk01185 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 97152 1408)
/-- Records 303616 through 303871 of the Edges file, in little-endian order. -/
noncomputable def chunk01186 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 98560 1408)
/-- Records 303872 through 304127 of the Edges file, in little-endian order. -/
noncomputable def chunk01187 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 99968 1408)
/-- Records 304128 through 304383 of the Edges file, in little-endian order. -/
noncomputable def chunk01188 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 101376 1408)
/-- Records 304384 through 304639 of the Edges file, in little-endian order. -/
noncomputable def chunk01189 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 102784 1408)
/-- Records 304640 through 304895 of the Edges file, in little-endian order. -/
noncomputable def chunk01190 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 104192 1408)
/-- Records 304896 through 305151 of the Edges file, in little-endian order. -/
noncomputable def chunk01191 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 105600 1408)
/-- Records 305152 through 305407 of the Edges file, in little-endian order. -/
noncomputable def chunk01192 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 107008 1408)
/-- Records 305408 through 305663 of the Edges file, in little-endian order. -/
noncomputable def chunk01193 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 108416 1408)
/-- Records 305664 through 305919 of the Edges file, in little-endian order. -/
noncomputable def chunk01194 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 109824 1408)
/-- Records 305920 through 306175 of the Edges file, in little-endian order. -/
noncomputable def chunk01195 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 111232 1408)
/-- Records 306176 through 306431 of the Edges file, in little-endian order. -/
noncomputable def chunk01196 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 112640 1408)
/-- Records 306432 through 306687 of the Edges file, in little-endian order. -/
noncomputable def chunk01197 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 114048 1408)
/-- Records 306688 through 306943 of the Edges file, in little-endian order. -/
noncomputable def chunk01198 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 115456 1408)
/-- Records 306944 through 307199 of the Edges file, in little-endian order. -/
noncomputable def chunk01199 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 116864 1408)
/-- Records 307200 through 307455 of the Edges file, in little-endian order. -/
noncomputable def chunk01200 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 118272 1408)
/-- Records 307456 through 307711 of the Edges file, in little-endian order. -/
noncomputable def chunk01201 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 119680 1408)
/-- Records 307712 through 307967 of the Edges file, in little-endian order. -/
noncomputable def chunk01202 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 121088 1408)
/-- Records 307968 through 308223 of the Edges file, in little-endian order. -/
noncomputable def chunk01203 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 122496 1408)
/-- Records 308224 through 308479 of the Edges file, in little-endian order. -/
noncomputable def chunk01204 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 123904 1408)
/-- Records 308480 through 308735 of the Edges file, in little-endian order. -/
noncomputable def chunk01205 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 125312 1408)
/-- Records 308736 through 308991 of the Edges file, in little-endian order. -/
noncomputable def chunk01206 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 126720 1408)
/-- Records 308992 through 309247 of the Edges file, in little-endian order. -/
noncomputable def chunk01207 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 128128 1408)
/-- Records 309248 through 309503 of the Edges file, in little-endian order. -/
noncomputable def chunk01208 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part012.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

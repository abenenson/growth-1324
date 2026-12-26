module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 47616
to 71423 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 47616 through 47871 of the Edges file, in little-endian order. -/
noncomputable def chunk00186 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 0 1408)
/-- Records 47872 through 48127 of the Edges file, in little-endian order. -/
noncomputable def chunk00187 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 1408 1408)
/-- Records 48128 through 48383 of the Edges file, in little-endian order. -/
noncomputable def chunk00188 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 2816 1408)
/-- Records 48384 through 48639 of the Edges file, in little-endian order. -/
noncomputable def chunk00189 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 4224 1408)
/-- Records 48640 through 48895 of the Edges file, in little-endian order. -/
noncomputable def chunk00190 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 5632 1408)
/-- Records 48896 through 49151 of the Edges file, in little-endian order. -/
noncomputable def chunk00191 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 7040 1408)
/-- Records 49152 through 49407 of the Edges file, in little-endian order. -/
noncomputable def chunk00192 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 8448 1408)
/-- Records 49408 through 49663 of the Edges file, in little-endian order. -/
noncomputable def chunk00193 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 9856 1408)
/-- Records 49664 through 49919 of the Edges file, in little-endian order. -/
noncomputable def chunk00194 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 11264 1408)
/-- Records 49920 through 50175 of the Edges file, in little-endian order. -/
noncomputable def chunk00195 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 12672 1408)
/-- Records 50176 through 50431 of the Edges file, in little-endian order. -/
noncomputable def chunk00196 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 14080 1408)
/-- Records 50432 through 50687 of the Edges file, in little-endian order. -/
noncomputable def chunk00197 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 15488 1408)
/-- Records 50688 through 50943 of the Edges file, in little-endian order. -/
noncomputable def chunk00198 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 16896 1408)
/-- Records 50944 through 51199 of the Edges file, in little-endian order. -/
noncomputable def chunk00199 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 18304 1408)
/-- Records 51200 through 51455 of the Edges file, in little-endian order. -/
noncomputable def chunk00200 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 19712 1408)
/-- Records 51456 through 51711 of the Edges file, in little-endian order. -/
noncomputable def chunk00201 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 21120 1408)
/-- Records 51712 through 51967 of the Edges file, in little-endian order. -/
noncomputable def chunk00202 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 22528 1408)
/-- Records 51968 through 52223 of the Edges file, in little-endian order. -/
noncomputable def chunk00203 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 23936 1408)
/-- Records 52224 through 52479 of the Edges file, in little-endian order. -/
noncomputable def chunk00204 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 25344 1408)
/-- Records 52480 through 52735 of the Edges file, in little-endian order. -/
noncomputable def chunk00205 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 26752 1408)
/-- Records 52736 through 52991 of the Edges file, in little-endian order. -/
noncomputable def chunk00206 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 28160 1408)
/-- Records 52992 through 53247 of the Edges file, in little-endian order. -/
noncomputable def chunk00207 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 29568 1408)
/-- Records 53248 through 53503 of the Edges file, in little-endian order. -/
noncomputable def chunk00208 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 30976 1408)
/-- Records 53504 through 53759 of the Edges file, in little-endian order. -/
noncomputable def chunk00209 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 32384 1408)
/-- Records 53760 through 54015 of the Edges file, in little-endian order. -/
noncomputable def chunk00210 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 33792 1408)
/-- Records 54016 through 54271 of the Edges file, in little-endian order. -/
noncomputable def chunk00211 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 35200 1408)
/-- Records 54272 through 54527 of the Edges file, in little-endian order. -/
noncomputable def chunk00212 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 36608 1408)
/-- Records 54528 through 54783 of the Edges file, in little-endian order. -/
noncomputable def chunk00213 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 38016 1408)
/-- Records 54784 through 55039 of the Edges file, in little-endian order. -/
noncomputable def chunk00214 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 39424 1408)
/-- Records 55040 through 55295 of the Edges file, in little-endian order. -/
noncomputable def chunk00215 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 40832 1408)
/-- Records 55296 through 55551 of the Edges file, in little-endian order. -/
noncomputable def chunk00216 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 42240 1408)
/-- Records 55552 through 55807 of the Edges file, in little-endian order. -/
noncomputable def chunk00217 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 43648 1408)
/-- Records 55808 through 56063 of the Edges file, in little-endian order. -/
noncomputable def chunk00218 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 45056 1408)
/-- Records 56064 through 56319 of the Edges file, in little-endian order. -/
noncomputable def chunk00219 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 46464 1408)
/-- Records 56320 through 56575 of the Edges file, in little-endian order. -/
noncomputable def chunk00220 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 47872 1408)
/-- Records 56576 through 56831 of the Edges file, in little-endian order. -/
noncomputable def chunk00221 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 49280 1408)
/-- Records 56832 through 57087 of the Edges file, in little-endian order. -/
noncomputable def chunk00222 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 50688 1408)
/-- Records 57088 through 57343 of the Edges file, in little-endian order. -/
noncomputable def chunk00223 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 52096 1408)
/-- Records 57344 through 57599 of the Edges file, in little-endian order. -/
noncomputable def chunk00224 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 53504 1408)
/-- Records 57600 through 57855 of the Edges file, in little-endian order. -/
noncomputable def chunk00225 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 54912 1408)
/-- Records 57856 through 58111 of the Edges file, in little-endian order. -/
noncomputable def chunk00226 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 56320 1408)
/-- Records 58112 through 58367 of the Edges file, in little-endian order. -/
noncomputable def chunk00227 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 57728 1408)
/-- Records 58368 through 58623 of the Edges file, in little-endian order. -/
noncomputable def chunk00228 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 59136 1408)
/-- Records 58624 through 58879 of the Edges file, in little-endian order. -/
noncomputable def chunk00229 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 60544 1408)
/-- Records 58880 through 59135 of the Edges file, in little-endian order. -/
noncomputable def chunk00230 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 61952 1408)
/-- Records 59136 through 59391 of the Edges file, in little-endian order. -/
noncomputable def chunk00231 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 63360 1408)
/-- Records 59392 through 59647 of the Edges file, in little-endian order. -/
noncomputable def chunk00232 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 64768 1408)
/-- Records 59648 through 59903 of the Edges file, in little-endian order. -/
noncomputable def chunk00233 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 66176 1408)
/-- Records 59904 through 60159 of the Edges file, in little-endian order. -/
noncomputable def chunk00234 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 67584 1408)
/-- Records 60160 through 60415 of the Edges file, in little-endian order. -/
noncomputable def chunk00235 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 68992 1408)
/-- Records 60416 through 60671 of the Edges file, in little-endian order. -/
noncomputable def chunk00236 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 70400 1408)
/-- Records 60672 through 60927 of the Edges file, in little-endian order. -/
noncomputable def chunk00237 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 71808 1408)
/-- Records 60928 through 61183 of the Edges file, in little-endian order. -/
noncomputable def chunk00238 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 73216 1408)
/-- Records 61184 through 61439 of the Edges file, in little-endian order. -/
noncomputable def chunk00239 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 74624 1408)
/-- Records 61440 through 61695 of the Edges file, in little-endian order. -/
noncomputable def chunk00240 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 76032 1408)
/-- Records 61696 through 61951 of the Edges file, in little-endian order. -/
noncomputable def chunk00241 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 77440 1408)
/-- Records 61952 through 62207 of the Edges file, in little-endian order. -/
noncomputable def chunk00242 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 78848 1408)
/-- Records 62208 through 62463 of the Edges file, in little-endian order. -/
noncomputable def chunk00243 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 80256 1408)
/-- Records 62464 through 62719 of the Edges file, in little-endian order. -/
noncomputable def chunk00244 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 81664 1408)
/-- Records 62720 through 62975 of the Edges file, in little-endian order. -/
noncomputable def chunk00245 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 83072 1408)
/-- Records 62976 through 63231 of the Edges file, in little-endian order. -/
noncomputable def chunk00246 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 84480 1408)
/-- Records 63232 through 63487 of the Edges file, in little-endian order. -/
noncomputable def chunk00247 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 85888 1408)
/-- Records 63488 through 63743 of the Edges file, in little-endian order. -/
noncomputable def chunk00248 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 87296 1408)
/-- Records 63744 through 63999 of the Edges file, in little-endian order. -/
noncomputable def chunk00249 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 88704 1408)
/-- Records 64000 through 64255 of the Edges file, in little-endian order. -/
noncomputable def chunk00250 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 90112 1408)
/-- Records 64256 through 64511 of the Edges file, in little-endian order. -/
noncomputable def chunk00251 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 91520 1408)
/-- Records 64512 through 64767 of the Edges file, in little-endian order. -/
noncomputable def chunk00252 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 92928 1408)
/-- Records 64768 through 65023 of the Edges file, in little-endian order. -/
noncomputable def chunk00253 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 94336 1408)
/-- Records 65024 through 65279 of the Edges file, in little-endian order. -/
noncomputable def chunk00254 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 95744 1408)
/-- Records 65280 through 65535 of the Edges file, in little-endian order. -/
noncomputable def chunk00255 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 97152 1408)
/-- Records 65536 through 65791 of the Edges file, in little-endian order. -/
noncomputable def chunk00256 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 98560 1408)
/-- Records 65792 through 66047 of the Edges file, in little-endian order. -/
noncomputable def chunk00257 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 99968 1408)
/-- Records 66048 through 66303 of the Edges file, in little-endian order. -/
noncomputable def chunk00258 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 101376 1408)
/-- Records 66304 through 66559 of the Edges file, in little-endian order. -/
noncomputable def chunk00259 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 102784 1408)
/-- Records 66560 through 66815 of the Edges file, in little-endian order. -/
noncomputable def chunk00260 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 104192 1408)
/-- Records 66816 through 67071 of the Edges file, in little-endian order. -/
noncomputable def chunk00261 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 105600 1408)
/-- Records 67072 through 67327 of the Edges file, in little-endian order. -/
noncomputable def chunk00262 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 107008 1408)
/-- Records 67328 through 67583 of the Edges file, in little-endian order. -/
noncomputable def chunk00263 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 108416 1408)
/-- Records 67584 through 67839 of the Edges file, in little-endian order. -/
noncomputable def chunk00264 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 109824 1408)
/-- Records 67840 through 68095 of the Edges file, in little-endian order. -/
noncomputable def chunk00265 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 111232 1408)
/-- Records 68096 through 68351 of the Edges file, in little-endian order. -/
noncomputable def chunk00266 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 112640 1408)
/-- Records 68352 through 68607 of the Edges file, in little-endian order. -/
noncomputable def chunk00267 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 114048 1408)
/-- Records 68608 through 68863 of the Edges file, in little-endian order. -/
noncomputable def chunk00268 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 115456 1408)
/-- Records 68864 through 69119 of the Edges file, in little-endian order. -/
noncomputable def chunk00269 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 116864 1408)
/-- Records 69120 through 69375 of the Edges file, in little-endian order. -/
noncomputable def chunk00270 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 118272 1408)
/-- Records 69376 through 69631 of the Edges file, in little-endian order. -/
noncomputable def chunk00271 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 119680 1408)
/-- Records 69632 through 69887 of the Edges file, in little-endian order. -/
noncomputable def chunk00272 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 121088 1408)
/-- Records 69888 through 70143 of the Edges file, in little-endian order. -/
noncomputable def chunk00273 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 122496 1408)
/-- Records 70144 through 70399 of the Edges file, in little-endian order. -/
noncomputable def chunk00274 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 123904 1408)
/-- Records 70400 through 70655 of the Edges file, in little-endian order. -/
noncomputable def chunk00275 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 125312 1408)
/-- Records 70656 through 70911 of the Edges file, in little-endian order. -/
noncomputable def chunk00276 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 126720 1408)
/-- Records 70912 through 71167 of the Edges file, in little-endian order. -/
noncomputable def chunk00277 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 128128 1408)
/-- Records 71168 through 71423 of the Edges file, in little-endian order. -/
noncomputable def chunk00278 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part002.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

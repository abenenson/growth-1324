module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 14400 to 19199 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 14400 through 14463 of the Copies file, in little-endian order. -/
noncomputable def chunk00225 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 0 1728)
/-- Records 14464 through 14527 of the Copies file, in little-endian order. -/
noncomputable def chunk00226 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 1728 1728)
/-- Records 14528 through 14591 of the Copies file, in little-endian order. -/
noncomputable def chunk00227 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 3456 1728)
/-- Records 14592 through 14655 of the Copies file, in little-endian order. -/
noncomputable def chunk00228 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 5184 1728)
/-- Records 14656 through 14719 of the Copies file, in little-endian order. -/
noncomputable def chunk00229 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 6912 1728)
/-- Records 14720 through 14783 of the Copies file, in little-endian order. -/
noncomputable def chunk00230 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 8640 1728)
/-- Records 14784 through 14847 of the Copies file, in little-endian order. -/
noncomputable def chunk00231 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 10368 1728)
/-- Records 14848 through 14911 of the Copies file, in little-endian order. -/
noncomputable def chunk00232 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 12096 1728)
/-- Records 14912 through 14975 of the Copies file, in little-endian order. -/
noncomputable def chunk00233 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 13824 1728)
/-- Records 14976 through 15039 of the Copies file, in little-endian order. -/
noncomputable def chunk00234 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 15552 1728)
/-- Records 15040 through 15103 of the Copies file, in little-endian order. -/
noncomputable def chunk00235 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 17280 1728)
/-- Records 15104 through 15167 of the Copies file, in little-endian order. -/
noncomputable def chunk00236 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 19008 1728)
/-- Records 15168 through 15231 of the Copies file, in little-endian order. -/
noncomputable def chunk00237 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 20736 1728)
/-- Records 15232 through 15295 of the Copies file, in little-endian order. -/
noncomputable def chunk00238 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 22464 1728)
/-- Records 15296 through 15359 of the Copies file, in little-endian order. -/
noncomputable def chunk00239 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 24192 1728)
/-- Records 15360 through 15423 of the Copies file, in little-endian order. -/
noncomputable def chunk00240 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 25920 1728)
/-- Records 15424 through 15487 of the Copies file, in little-endian order. -/
noncomputable def chunk00241 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 27648 1728)
/-- Records 15488 through 15551 of the Copies file, in little-endian order. -/
noncomputable def chunk00242 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 29376 1728)
/-- Records 15552 through 15615 of the Copies file, in little-endian order. -/
noncomputable def chunk00243 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 31104 1728)
/-- Records 15616 through 15679 of the Copies file, in little-endian order. -/
noncomputable def chunk00244 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 32832 1728)
/-- Records 15680 through 15743 of the Copies file, in little-endian order. -/
noncomputable def chunk00245 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 34560 1728)
/-- Records 15744 through 15807 of the Copies file, in little-endian order. -/
noncomputable def chunk00246 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 36288 1728)
/-- Records 15808 through 15871 of the Copies file, in little-endian order. -/
noncomputable def chunk00247 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 38016 1728)
/-- Records 15872 through 15935 of the Copies file, in little-endian order. -/
noncomputable def chunk00248 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 39744 1728)
/-- Records 15936 through 15999 of the Copies file, in little-endian order. -/
noncomputable def chunk00249 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 41472 1728)
/-- Records 16000 through 16063 of the Copies file, in little-endian order. -/
noncomputable def chunk00250 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 43200 1728)
/-- Records 16064 through 16127 of the Copies file, in little-endian order. -/
noncomputable def chunk00251 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 44928 1728)
/-- Records 16128 through 16191 of the Copies file, in little-endian order. -/
noncomputable def chunk00252 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 46656 1728)
/-- Records 16192 through 16255 of the Copies file, in little-endian order. -/
noncomputable def chunk00253 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 48384 1728)
/-- Records 16256 through 16319 of the Copies file, in little-endian order. -/
noncomputable def chunk00254 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 50112 1728)
/-- Records 16320 through 16383 of the Copies file, in little-endian order. -/
noncomputable def chunk00255 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 51840 1728)
/-- Records 16384 through 16447 of the Copies file, in little-endian order. -/
noncomputable def chunk00256 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 53568 1728)
/-- Records 16448 through 16511 of the Copies file, in little-endian order. -/
noncomputable def chunk00257 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 55296 1728)
/-- Records 16512 through 16575 of the Copies file, in little-endian order. -/
noncomputable def chunk00258 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 57024 1728)
/-- Records 16576 through 16639 of the Copies file, in little-endian order. -/
noncomputable def chunk00259 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 58752 1728)
/-- Records 16640 through 16703 of the Copies file, in little-endian order. -/
noncomputable def chunk00260 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 60480 1728)
/-- Records 16704 through 16767 of the Copies file, in little-endian order. -/
noncomputable def chunk00261 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 62208 1728)
/-- Records 16768 through 16831 of the Copies file, in little-endian order. -/
noncomputable def chunk00262 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 63936 1728)
/-- Records 16832 through 16895 of the Copies file, in little-endian order. -/
noncomputable def chunk00263 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 65664 1728)
/-- Records 16896 through 16959 of the Copies file, in little-endian order. -/
noncomputable def chunk00264 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 67392 1728)
/-- Records 16960 through 17023 of the Copies file, in little-endian order. -/
noncomputable def chunk00265 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 69120 1728)
/-- Records 17024 through 17087 of the Copies file, in little-endian order. -/
noncomputable def chunk00266 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 70848 1728)
/-- Records 17088 through 17151 of the Copies file, in little-endian order. -/
noncomputable def chunk00267 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 72576 1728)
/-- Records 17152 through 17215 of the Copies file, in little-endian order. -/
noncomputable def chunk00268 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 74304 1728)
/-- Records 17216 through 17279 of the Copies file, in little-endian order. -/
noncomputable def chunk00269 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 76032 1728)
/-- Records 17280 through 17343 of the Copies file, in little-endian order. -/
noncomputable def chunk00270 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 77760 1728)
/-- Records 17344 through 17407 of the Copies file, in little-endian order. -/
noncomputable def chunk00271 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 79488 1728)
/-- Records 17408 through 17471 of the Copies file, in little-endian order. -/
noncomputable def chunk00272 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 81216 1728)
/-- Records 17472 through 17535 of the Copies file, in little-endian order. -/
noncomputable def chunk00273 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 82944 1728)
/-- Records 17536 through 17599 of the Copies file, in little-endian order. -/
noncomputable def chunk00274 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 84672 1728)
/-- Records 17600 through 17663 of the Copies file, in little-endian order. -/
noncomputable def chunk00275 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 86400 1728)
/-- Records 17664 through 17727 of the Copies file, in little-endian order. -/
noncomputable def chunk00276 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 88128 1728)
/-- Records 17728 through 17791 of the Copies file, in little-endian order. -/
noncomputable def chunk00277 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 89856 1728)
/-- Records 17792 through 17855 of the Copies file, in little-endian order. -/
noncomputable def chunk00278 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 91584 1728)
/-- Records 17856 through 17919 of the Copies file, in little-endian order. -/
noncomputable def chunk00279 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 93312 1728)
/-- Records 17920 through 17983 of the Copies file, in little-endian order. -/
noncomputable def chunk00280 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 95040 1728)
/-- Records 17984 through 18047 of the Copies file, in little-endian order. -/
noncomputable def chunk00281 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 96768 1728)
/-- Records 18048 through 18111 of the Copies file, in little-endian order. -/
noncomputable def chunk00282 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 98496 1728)
/-- Records 18112 through 18175 of the Copies file, in little-endian order. -/
noncomputable def chunk00283 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 100224 1728)
/-- Records 18176 through 18239 of the Copies file, in little-endian order. -/
noncomputable def chunk00284 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 101952 1728)
/-- Records 18240 through 18303 of the Copies file, in little-endian order. -/
noncomputable def chunk00285 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 103680 1728)
/-- Records 18304 through 18367 of the Copies file, in little-endian order. -/
noncomputable def chunk00286 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 105408 1728)
/-- Records 18368 through 18431 of the Copies file, in little-endian order. -/
noncomputable def chunk00287 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 107136 1728)
/-- Records 18432 through 18495 of the Copies file, in little-endian order. -/
noncomputable def chunk00288 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 108864 1728)
/-- Records 18496 through 18559 of the Copies file, in little-endian order. -/
noncomputable def chunk00289 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 110592 1728)
/-- Records 18560 through 18623 of the Copies file, in little-endian order. -/
noncomputable def chunk00290 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 112320 1728)
/-- Records 18624 through 18687 of the Copies file, in little-endian order. -/
noncomputable def chunk00291 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 114048 1728)
/-- Records 18688 through 18751 of the Copies file, in little-endian order. -/
noncomputable def chunk00292 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 115776 1728)
/-- Records 18752 through 18815 of the Copies file, in little-endian order. -/
noncomputable def chunk00293 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 117504 1728)
/-- Records 18816 through 18879 of the Copies file, in little-endian order. -/
noncomputable def chunk00294 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 119232 1728)
/-- Records 18880 through 18943 of the Copies file, in little-endian order. -/
noncomputable def chunk00295 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 120960 1728)
/-- Records 18944 through 19007 of the Copies file, in little-endian order. -/
noncomputable def chunk00296 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 122688 1728)
/-- Records 19008 through 19071 of the Copies file, in little-endian order. -/
noncomputable def chunk00297 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 124416 1728)
/-- Records 19072 through 19135 of the Copies file, in little-endian order. -/
noncomputable def chunk00298 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 126144 1728)
/-- Records 19136 through 19199 of the Copies file, in little-endian order. -/
noncomputable def chunk00299 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part003.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

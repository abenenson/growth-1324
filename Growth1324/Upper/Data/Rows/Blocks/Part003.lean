module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 71424
to 95231 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 71424 through 71679 of the Edges file, in little-endian order. -/
noncomputable def chunk00279 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 0 1408)
/-- Records 71680 through 71935 of the Edges file, in little-endian order. -/
noncomputable def chunk00280 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 1408 1408)
/-- Records 71936 through 72191 of the Edges file, in little-endian order. -/
noncomputable def chunk00281 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 2816 1408)
/-- Records 72192 through 72447 of the Edges file, in little-endian order. -/
noncomputable def chunk00282 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 4224 1408)
/-- Records 72448 through 72703 of the Edges file, in little-endian order. -/
noncomputable def chunk00283 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 5632 1408)
/-- Records 72704 through 72959 of the Edges file, in little-endian order. -/
noncomputable def chunk00284 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 7040 1408)
/-- Records 72960 through 73215 of the Edges file, in little-endian order. -/
noncomputable def chunk00285 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 8448 1408)
/-- Records 73216 through 73471 of the Edges file, in little-endian order. -/
noncomputable def chunk00286 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 9856 1408)
/-- Records 73472 through 73727 of the Edges file, in little-endian order. -/
noncomputable def chunk00287 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 11264 1408)
/-- Records 73728 through 73983 of the Edges file, in little-endian order. -/
noncomputable def chunk00288 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 12672 1408)
/-- Records 73984 through 74239 of the Edges file, in little-endian order. -/
noncomputable def chunk00289 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 14080 1408)
/-- Records 74240 through 74495 of the Edges file, in little-endian order. -/
noncomputable def chunk00290 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 15488 1408)
/-- Records 74496 through 74751 of the Edges file, in little-endian order. -/
noncomputable def chunk00291 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 16896 1408)
/-- Records 74752 through 75007 of the Edges file, in little-endian order. -/
noncomputable def chunk00292 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 18304 1408)
/-- Records 75008 through 75263 of the Edges file, in little-endian order. -/
noncomputable def chunk00293 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 19712 1408)
/-- Records 75264 through 75519 of the Edges file, in little-endian order. -/
noncomputable def chunk00294 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 21120 1408)
/-- Records 75520 through 75775 of the Edges file, in little-endian order. -/
noncomputable def chunk00295 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 22528 1408)
/-- Records 75776 through 76031 of the Edges file, in little-endian order. -/
noncomputable def chunk00296 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 23936 1408)
/-- Records 76032 through 76287 of the Edges file, in little-endian order. -/
noncomputable def chunk00297 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 25344 1408)
/-- Records 76288 through 76543 of the Edges file, in little-endian order. -/
noncomputable def chunk00298 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 26752 1408)
/-- Records 76544 through 76799 of the Edges file, in little-endian order. -/
noncomputable def chunk00299 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 28160 1408)
/-- Records 76800 through 77055 of the Edges file, in little-endian order. -/
noncomputable def chunk00300 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 29568 1408)
/-- Records 77056 through 77311 of the Edges file, in little-endian order. -/
noncomputable def chunk00301 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 30976 1408)
/-- Records 77312 through 77567 of the Edges file, in little-endian order. -/
noncomputable def chunk00302 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 32384 1408)
/-- Records 77568 through 77823 of the Edges file, in little-endian order. -/
noncomputable def chunk00303 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 33792 1408)
/-- Records 77824 through 78079 of the Edges file, in little-endian order. -/
noncomputable def chunk00304 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 35200 1408)
/-- Records 78080 through 78335 of the Edges file, in little-endian order. -/
noncomputable def chunk00305 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 36608 1408)
/-- Records 78336 through 78591 of the Edges file, in little-endian order. -/
noncomputable def chunk00306 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 38016 1408)
/-- Records 78592 through 78847 of the Edges file, in little-endian order. -/
noncomputable def chunk00307 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 39424 1408)
/-- Records 78848 through 79103 of the Edges file, in little-endian order. -/
noncomputable def chunk00308 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 40832 1408)
/-- Records 79104 through 79359 of the Edges file, in little-endian order. -/
noncomputable def chunk00309 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 42240 1408)
/-- Records 79360 through 79615 of the Edges file, in little-endian order. -/
noncomputable def chunk00310 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 43648 1408)
/-- Records 79616 through 79871 of the Edges file, in little-endian order. -/
noncomputable def chunk00311 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 45056 1408)
/-- Records 79872 through 80127 of the Edges file, in little-endian order. -/
noncomputable def chunk00312 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 46464 1408)
/-- Records 80128 through 80383 of the Edges file, in little-endian order. -/
noncomputable def chunk00313 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 47872 1408)
/-- Records 80384 through 80639 of the Edges file, in little-endian order. -/
noncomputable def chunk00314 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 49280 1408)
/-- Records 80640 through 80895 of the Edges file, in little-endian order. -/
noncomputable def chunk00315 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 50688 1408)
/-- Records 80896 through 81151 of the Edges file, in little-endian order. -/
noncomputable def chunk00316 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 52096 1408)
/-- Records 81152 through 81407 of the Edges file, in little-endian order. -/
noncomputable def chunk00317 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 53504 1408)
/-- Records 81408 through 81663 of the Edges file, in little-endian order. -/
noncomputable def chunk00318 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 54912 1408)
/-- Records 81664 through 81919 of the Edges file, in little-endian order. -/
noncomputable def chunk00319 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 56320 1408)
/-- Records 81920 through 82175 of the Edges file, in little-endian order. -/
noncomputable def chunk00320 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 57728 1408)
/-- Records 82176 through 82431 of the Edges file, in little-endian order. -/
noncomputable def chunk00321 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 59136 1408)
/-- Records 82432 through 82687 of the Edges file, in little-endian order. -/
noncomputable def chunk00322 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 60544 1408)
/-- Records 82688 through 82943 of the Edges file, in little-endian order. -/
noncomputable def chunk00323 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 61952 1408)
/-- Records 82944 through 83199 of the Edges file, in little-endian order. -/
noncomputable def chunk00324 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 63360 1408)
/-- Records 83200 through 83455 of the Edges file, in little-endian order. -/
noncomputable def chunk00325 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 64768 1408)
/-- Records 83456 through 83711 of the Edges file, in little-endian order. -/
noncomputable def chunk00326 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 66176 1408)
/-- Records 83712 through 83967 of the Edges file, in little-endian order. -/
noncomputable def chunk00327 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 67584 1408)
/-- Records 83968 through 84223 of the Edges file, in little-endian order. -/
noncomputable def chunk00328 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 68992 1408)
/-- Records 84224 through 84479 of the Edges file, in little-endian order. -/
noncomputable def chunk00329 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 70400 1408)
/-- Records 84480 through 84735 of the Edges file, in little-endian order. -/
noncomputable def chunk00330 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 71808 1408)
/-- Records 84736 through 84991 of the Edges file, in little-endian order. -/
noncomputable def chunk00331 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 73216 1408)
/-- Records 84992 through 85247 of the Edges file, in little-endian order. -/
noncomputable def chunk00332 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 74624 1408)
/-- Records 85248 through 85503 of the Edges file, in little-endian order. -/
noncomputable def chunk00333 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 76032 1408)
/-- Records 85504 through 85759 of the Edges file, in little-endian order. -/
noncomputable def chunk00334 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 77440 1408)
/-- Records 85760 through 86015 of the Edges file, in little-endian order. -/
noncomputable def chunk00335 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 78848 1408)
/-- Records 86016 through 86271 of the Edges file, in little-endian order. -/
noncomputable def chunk00336 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 80256 1408)
/-- Records 86272 through 86527 of the Edges file, in little-endian order. -/
noncomputable def chunk00337 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 81664 1408)
/-- Records 86528 through 86783 of the Edges file, in little-endian order. -/
noncomputable def chunk00338 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 83072 1408)
/-- Records 86784 through 87039 of the Edges file, in little-endian order. -/
noncomputable def chunk00339 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 84480 1408)
/-- Records 87040 through 87295 of the Edges file, in little-endian order. -/
noncomputable def chunk00340 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 85888 1408)
/-- Records 87296 through 87551 of the Edges file, in little-endian order. -/
noncomputable def chunk00341 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 87296 1408)
/-- Records 87552 through 87807 of the Edges file, in little-endian order. -/
noncomputable def chunk00342 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 88704 1408)
/-- Records 87808 through 88063 of the Edges file, in little-endian order. -/
noncomputable def chunk00343 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 90112 1408)
/-- Records 88064 through 88319 of the Edges file, in little-endian order. -/
noncomputable def chunk00344 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 91520 1408)
/-- Records 88320 through 88575 of the Edges file, in little-endian order. -/
noncomputable def chunk00345 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 92928 1408)
/-- Records 88576 through 88831 of the Edges file, in little-endian order. -/
noncomputable def chunk00346 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 94336 1408)
/-- Records 88832 through 89087 of the Edges file, in little-endian order. -/
noncomputable def chunk00347 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 95744 1408)
/-- Records 89088 through 89343 of the Edges file, in little-endian order. -/
noncomputable def chunk00348 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 97152 1408)
/-- Records 89344 through 89599 of the Edges file, in little-endian order. -/
noncomputable def chunk00349 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 98560 1408)
/-- Records 89600 through 89855 of the Edges file, in little-endian order. -/
noncomputable def chunk00350 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 99968 1408)
/-- Records 89856 through 90111 of the Edges file, in little-endian order. -/
noncomputable def chunk00351 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 101376 1408)
/-- Records 90112 through 90367 of the Edges file, in little-endian order. -/
noncomputable def chunk00352 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 102784 1408)
/-- Records 90368 through 90623 of the Edges file, in little-endian order. -/
noncomputable def chunk00353 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 104192 1408)
/-- Records 90624 through 90879 of the Edges file, in little-endian order. -/
noncomputable def chunk00354 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 105600 1408)
/-- Records 90880 through 91135 of the Edges file, in little-endian order. -/
noncomputable def chunk00355 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 107008 1408)
/-- Records 91136 through 91391 of the Edges file, in little-endian order. -/
noncomputable def chunk00356 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 108416 1408)
/-- Records 91392 through 91647 of the Edges file, in little-endian order. -/
noncomputable def chunk00357 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 109824 1408)
/-- Records 91648 through 91903 of the Edges file, in little-endian order. -/
noncomputable def chunk00358 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 111232 1408)
/-- Records 91904 through 92159 of the Edges file, in little-endian order. -/
noncomputable def chunk00359 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 112640 1408)
/-- Records 92160 through 92415 of the Edges file, in little-endian order. -/
noncomputable def chunk00360 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 114048 1408)
/-- Records 92416 through 92671 of the Edges file, in little-endian order. -/
noncomputable def chunk00361 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 115456 1408)
/-- Records 92672 through 92927 of the Edges file, in little-endian order. -/
noncomputable def chunk00362 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 116864 1408)
/-- Records 92928 through 93183 of the Edges file, in little-endian order. -/
noncomputable def chunk00363 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 118272 1408)
/-- Records 93184 through 93439 of the Edges file, in little-endian order. -/
noncomputable def chunk00364 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 119680 1408)
/-- Records 93440 through 93695 of the Edges file, in little-endian order. -/
noncomputable def chunk00365 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 121088 1408)
/-- Records 93696 through 93951 of the Edges file, in little-endian order. -/
noncomputable def chunk00366 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 122496 1408)
/-- Records 93952 through 94207 of the Edges file, in little-endian order. -/
noncomputable def chunk00367 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 123904 1408)
/-- Records 94208 through 94463 of the Edges file, in little-endian order. -/
noncomputable def chunk00368 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 125312 1408)
/-- Records 94464 through 94719 of the Edges file, in little-endian order. -/
noncomputable def chunk00369 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 126720 1408)
/-- Records 94720 through 94975 of the Edges file, in little-endian order. -/
noncomputable def chunk00370 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 128128 1408)
/-- Records 94976 through 95231 of the Edges file, in little-endian order. -/
noncomputable def chunk00371 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part003.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 19200 to 23999 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 19200 through 19263 of the Copies file, in little-endian order. -/
noncomputable def chunk00300 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 0 1728)
/-- Records 19264 through 19327 of the Copies file, in little-endian order. -/
noncomputable def chunk00301 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 1728 1728)
/-- Records 19328 through 19391 of the Copies file, in little-endian order. -/
noncomputable def chunk00302 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 3456 1728)
/-- Records 19392 through 19455 of the Copies file, in little-endian order. -/
noncomputable def chunk00303 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 5184 1728)
/-- Records 19456 through 19519 of the Copies file, in little-endian order. -/
noncomputable def chunk00304 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 6912 1728)
/-- Records 19520 through 19583 of the Copies file, in little-endian order. -/
noncomputable def chunk00305 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 8640 1728)
/-- Records 19584 through 19647 of the Copies file, in little-endian order. -/
noncomputable def chunk00306 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 10368 1728)
/-- Records 19648 through 19711 of the Copies file, in little-endian order. -/
noncomputable def chunk00307 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 12096 1728)
/-- Records 19712 through 19775 of the Copies file, in little-endian order. -/
noncomputable def chunk00308 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 13824 1728)
/-- Records 19776 through 19839 of the Copies file, in little-endian order. -/
noncomputable def chunk00309 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 15552 1728)
/-- Records 19840 through 19903 of the Copies file, in little-endian order. -/
noncomputable def chunk00310 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 17280 1728)
/-- Records 19904 through 19967 of the Copies file, in little-endian order. -/
noncomputable def chunk00311 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 19008 1728)
/-- Records 19968 through 20031 of the Copies file, in little-endian order. -/
noncomputable def chunk00312 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 20736 1728)
/-- Records 20032 through 20095 of the Copies file, in little-endian order. -/
noncomputable def chunk00313 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 22464 1728)
/-- Records 20096 through 20159 of the Copies file, in little-endian order. -/
noncomputable def chunk00314 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 24192 1728)
/-- Records 20160 through 20223 of the Copies file, in little-endian order. -/
noncomputable def chunk00315 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 25920 1728)
/-- Records 20224 through 20287 of the Copies file, in little-endian order. -/
noncomputable def chunk00316 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 27648 1728)
/-- Records 20288 through 20351 of the Copies file, in little-endian order. -/
noncomputable def chunk00317 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 29376 1728)
/-- Records 20352 through 20415 of the Copies file, in little-endian order. -/
noncomputable def chunk00318 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 31104 1728)
/-- Records 20416 through 20479 of the Copies file, in little-endian order. -/
noncomputable def chunk00319 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 32832 1728)
/-- Records 20480 through 20543 of the Copies file, in little-endian order. -/
noncomputable def chunk00320 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 34560 1728)
/-- Records 20544 through 20607 of the Copies file, in little-endian order. -/
noncomputable def chunk00321 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 36288 1728)
/-- Records 20608 through 20671 of the Copies file, in little-endian order. -/
noncomputable def chunk00322 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 38016 1728)
/-- Records 20672 through 20735 of the Copies file, in little-endian order. -/
noncomputable def chunk00323 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 39744 1728)
/-- Records 20736 through 20799 of the Copies file, in little-endian order. -/
noncomputable def chunk00324 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 41472 1728)
/-- Records 20800 through 20863 of the Copies file, in little-endian order. -/
noncomputable def chunk00325 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 43200 1728)
/-- Records 20864 through 20927 of the Copies file, in little-endian order. -/
noncomputable def chunk00326 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 44928 1728)
/-- Records 20928 through 20991 of the Copies file, in little-endian order. -/
noncomputable def chunk00327 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 46656 1728)
/-- Records 20992 through 21055 of the Copies file, in little-endian order. -/
noncomputable def chunk00328 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 48384 1728)
/-- Records 21056 through 21119 of the Copies file, in little-endian order. -/
noncomputable def chunk00329 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 50112 1728)
/-- Records 21120 through 21183 of the Copies file, in little-endian order. -/
noncomputable def chunk00330 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 51840 1728)
/-- Records 21184 through 21247 of the Copies file, in little-endian order. -/
noncomputable def chunk00331 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 53568 1728)
/-- Records 21248 through 21311 of the Copies file, in little-endian order. -/
noncomputable def chunk00332 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 55296 1728)
/-- Records 21312 through 21375 of the Copies file, in little-endian order. -/
noncomputable def chunk00333 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 57024 1728)
/-- Records 21376 through 21439 of the Copies file, in little-endian order. -/
noncomputable def chunk00334 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 58752 1728)
/-- Records 21440 through 21503 of the Copies file, in little-endian order. -/
noncomputable def chunk00335 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 60480 1728)
/-- Records 21504 through 21567 of the Copies file, in little-endian order. -/
noncomputable def chunk00336 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 62208 1728)
/-- Records 21568 through 21631 of the Copies file, in little-endian order. -/
noncomputable def chunk00337 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 63936 1728)
/-- Records 21632 through 21695 of the Copies file, in little-endian order. -/
noncomputable def chunk00338 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 65664 1728)
/-- Records 21696 through 21759 of the Copies file, in little-endian order. -/
noncomputable def chunk00339 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 67392 1728)
/-- Records 21760 through 21823 of the Copies file, in little-endian order. -/
noncomputable def chunk00340 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 69120 1728)
/-- Records 21824 through 21887 of the Copies file, in little-endian order. -/
noncomputable def chunk00341 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 70848 1728)
/-- Records 21888 through 21951 of the Copies file, in little-endian order. -/
noncomputable def chunk00342 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 72576 1728)
/-- Records 21952 through 22015 of the Copies file, in little-endian order. -/
noncomputable def chunk00343 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 74304 1728)
/-- Records 22016 through 22079 of the Copies file, in little-endian order. -/
noncomputable def chunk00344 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 76032 1728)
/-- Records 22080 through 22143 of the Copies file, in little-endian order. -/
noncomputable def chunk00345 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 77760 1728)
/-- Records 22144 through 22207 of the Copies file, in little-endian order. -/
noncomputable def chunk00346 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 79488 1728)
/-- Records 22208 through 22271 of the Copies file, in little-endian order. -/
noncomputable def chunk00347 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 81216 1728)
/-- Records 22272 through 22335 of the Copies file, in little-endian order. -/
noncomputable def chunk00348 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 82944 1728)
/-- Records 22336 through 22399 of the Copies file, in little-endian order. -/
noncomputable def chunk00349 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 84672 1728)
/-- Records 22400 through 22463 of the Copies file, in little-endian order. -/
noncomputable def chunk00350 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 86400 1728)
/-- Records 22464 through 22527 of the Copies file, in little-endian order. -/
noncomputable def chunk00351 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 88128 1728)
/-- Records 22528 through 22591 of the Copies file, in little-endian order. -/
noncomputable def chunk00352 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 89856 1728)
/-- Records 22592 through 22655 of the Copies file, in little-endian order. -/
noncomputable def chunk00353 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 91584 1728)
/-- Records 22656 through 22719 of the Copies file, in little-endian order. -/
noncomputable def chunk00354 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 93312 1728)
/-- Records 22720 through 22783 of the Copies file, in little-endian order. -/
noncomputable def chunk00355 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 95040 1728)
/-- Records 22784 through 22847 of the Copies file, in little-endian order. -/
noncomputable def chunk00356 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 96768 1728)
/-- Records 22848 through 22911 of the Copies file, in little-endian order. -/
noncomputable def chunk00357 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 98496 1728)
/-- Records 22912 through 22975 of the Copies file, in little-endian order. -/
noncomputable def chunk00358 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 100224 1728)
/-- Records 22976 through 23039 of the Copies file, in little-endian order. -/
noncomputable def chunk00359 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 101952 1728)
/-- Records 23040 through 23103 of the Copies file, in little-endian order. -/
noncomputable def chunk00360 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 103680 1728)
/-- Records 23104 through 23167 of the Copies file, in little-endian order. -/
noncomputable def chunk00361 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 105408 1728)
/-- Records 23168 through 23231 of the Copies file, in little-endian order. -/
noncomputable def chunk00362 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 107136 1728)
/-- Records 23232 through 23295 of the Copies file, in little-endian order. -/
noncomputable def chunk00363 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 108864 1728)
/-- Records 23296 through 23359 of the Copies file, in little-endian order. -/
noncomputable def chunk00364 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 110592 1728)
/-- Records 23360 through 23423 of the Copies file, in little-endian order. -/
noncomputable def chunk00365 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 112320 1728)
/-- Records 23424 through 23487 of the Copies file, in little-endian order. -/
noncomputable def chunk00366 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 114048 1728)
/-- Records 23488 through 23551 of the Copies file, in little-endian order. -/
noncomputable def chunk00367 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 115776 1728)
/-- Records 23552 through 23615 of the Copies file, in little-endian order. -/
noncomputable def chunk00368 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 117504 1728)
/-- Records 23616 through 23679 of the Copies file, in little-endian order. -/
noncomputable def chunk00369 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 119232 1728)
/-- Records 23680 through 23743 of the Copies file, in little-endian order. -/
noncomputable def chunk00370 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 120960 1728)
/-- Records 23744 through 23807 of the Copies file, in little-endian order. -/
noncomputable def chunk00371 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 122688 1728)
/-- Records 23808 through 23871 of the Copies file, in little-endian order. -/
noncomputable def chunk00372 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 124416 1728)
/-- Records 23872 through 23935 of the Copies file, in little-endian order. -/
noncomputable def chunk00373 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 126144 1728)
/-- Records 23936 through 23999 of the Copies file, in little-endian order. -/
noncomputable def chunk00374 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part004.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

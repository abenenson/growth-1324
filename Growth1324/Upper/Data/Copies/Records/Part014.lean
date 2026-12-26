module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 67200 to 71999 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 67200 through 67263 of the Copies file, in little-endian order. -/
noncomputable def chunk01050 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 0 1728)
/-- Records 67264 through 67327 of the Copies file, in little-endian order. -/
noncomputable def chunk01051 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 1728 1728)
/-- Records 67328 through 67391 of the Copies file, in little-endian order. -/
noncomputable def chunk01052 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 3456 1728)
/-- Records 67392 through 67455 of the Copies file, in little-endian order. -/
noncomputable def chunk01053 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 5184 1728)
/-- Records 67456 through 67519 of the Copies file, in little-endian order. -/
noncomputable def chunk01054 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 6912 1728)
/-- Records 67520 through 67583 of the Copies file, in little-endian order. -/
noncomputable def chunk01055 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 8640 1728)
/-- Records 67584 through 67647 of the Copies file, in little-endian order. -/
noncomputable def chunk01056 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 10368 1728)
/-- Records 67648 through 67711 of the Copies file, in little-endian order. -/
noncomputable def chunk01057 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 12096 1728)
/-- Records 67712 through 67775 of the Copies file, in little-endian order. -/
noncomputable def chunk01058 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 13824 1728)
/-- Records 67776 through 67839 of the Copies file, in little-endian order. -/
noncomputable def chunk01059 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 15552 1728)
/-- Records 67840 through 67903 of the Copies file, in little-endian order. -/
noncomputable def chunk01060 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 17280 1728)
/-- Records 67904 through 67967 of the Copies file, in little-endian order. -/
noncomputable def chunk01061 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 19008 1728)
/-- Records 67968 through 68031 of the Copies file, in little-endian order. -/
noncomputable def chunk01062 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 20736 1728)
/-- Records 68032 through 68095 of the Copies file, in little-endian order. -/
noncomputable def chunk01063 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 22464 1728)
/-- Records 68096 through 68159 of the Copies file, in little-endian order. -/
noncomputable def chunk01064 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 24192 1728)
/-- Records 68160 through 68223 of the Copies file, in little-endian order. -/
noncomputable def chunk01065 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 25920 1728)
/-- Records 68224 through 68287 of the Copies file, in little-endian order. -/
noncomputable def chunk01066 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 27648 1728)
/-- Records 68288 through 68351 of the Copies file, in little-endian order. -/
noncomputable def chunk01067 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 29376 1728)
/-- Records 68352 through 68415 of the Copies file, in little-endian order. -/
noncomputable def chunk01068 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 31104 1728)
/-- Records 68416 through 68479 of the Copies file, in little-endian order. -/
noncomputable def chunk01069 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 32832 1728)
/-- Records 68480 through 68543 of the Copies file, in little-endian order. -/
noncomputable def chunk01070 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 34560 1728)
/-- Records 68544 through 68607 of the Copies file, in little-endian order. -/
noncomputable def chunk01071 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 36288 1728)
/-- Records 68608 through 68671 of the Copies file, in little-endian order. -/
noncomputable def chunk01072 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 38016 1728)
/-- Records 68672 through 68735 of the Copies file, in little-endian order. -/
noncomputable def chunk01073 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 39744 1728)
/-- Records 68736 through 68799 of the Copies file, in little-endian order. -/
noncomputable def chunk01074 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 41472 1728)
/-- Records 68800 through 68863 of the Copies file, in little-endian order. -/
noncomputable def chunk01075 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 43200 1728)
/-- Records 68864 through 68927 of the Copies file, in little-endian order. -/
noncomputable def chunk01076 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 44928 1728)
/-- Records 68928 through 68991 of the Copies file, in little-endian order. -/
noncomputable def chunk01077 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 46656 1728)
/-- Records 68992 through 69055 of the Copies file, in little-endian order. -/
noncomputable def chunk01078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 48384 1728)
/-- Records 69056 through 69119 of the Copies file, in little-endian order. -/
noncomputable def chunk01079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 50112 1728)
/-- Records 69120 through 69183 of the Copies file, in little-endian order. -/
noncomputable def chunk01080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 51840 1728)
/-- Records 69184 through 69247 of the Copies file, in little-endian order. -/
noncomputable def chunk01081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 53568 1728)
/-- Records 69248 through 69311 of the Copies file, in little-endian order. -/
noncomputable def chunk01082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 55296 1728)
/-- Records 69312 through 69375 of the Copies file, in little-endian order. -/
noncomputable def chunk01083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 57024 1728)
/-- Records 69376 through 69439 of the Copies file, in little-endian order. -/
noncomputable def chunk01084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 58752 1728)
/-- Records 69440 through 69503 of the Copies file, in little-endian order. -/
noncomputable def chunk01085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 60480 1728)
/-- Records 69504 through 69567 of the Copies file, in little-endian order. -/
noncomputable def chunk01086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 62208 1728)
/-- Records 69568 through 69631 of the Copies file, in little-endian order. -/
noncomputable def chunk01087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 63936 1728)
/-- Records 69632 through 69695 of the Copies file, in little-endian order. -/
noncomputable def chunk01088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 65664 1728)
/-- Records 69696 through 69759 of the Copies file, in little-endian order. -/
noncomputable def chunk01089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 67392 1728)
/-- Records 69760 through 69823 of the Copies file, in little-endian order. -/
noncomputable def chunk01090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 69120 1728)
/-- Records 69824 through 69887 of the Copies file, in little-endian order. -/
noncomputable def chunk01091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 70848 1728)
/-- Records 69888 through 69951 of the Copies file, in little-endian order. -/
noncomputable def chunk01092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 72576 1728)
/-- Records 69952 through 70015 of the Copies file, in little-endian order. -/
noncomputable def chunk01093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 74304 1728)
/-- Records 70016 through 70079 of the Copies file, in little-endian order. -/
noncomputable def chunk01094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 76032 1728)
/-- Records 70080 through 70143 of the Copies file, in little-endian order. -/
noncomputable def chunk01095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 77760 1728)
/-- Records 70144 through 70207 of the Copies file, in little-endian order. -/
noncomputable def chunk01096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 79488 1728)
/-- Records 70208 through 70271 of the Copies file, in little-endian order. -/
noncomputable def chunk01097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 81216 1728)
/-- Records 70272 through 70335 of the Copies file, in little-endian order. -/
noncomputable def chunk01098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 82944 1728)
/-- Records 70336 through 70399 of the Copies file, in little-endian order. -/
noncomputable def chunk01099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 84672 1728)
/-- Records 70400 through 70463 of the Copies file, in little-endian order. -/
noncomputable def chunk01100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 86400 1728)
/-- Records 70464 through 70527 of the Copies file, in little-endian order. -/
noncomputable def chunk01101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 88128 1728)
/-- Records 70528 through 70591 of the Copies file, in little-endian order. -/
noncomputable def chunk01102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 89856 1728)
/-- Records 70592 through 70655 of the Copies file, in little-endian order. -/
noncomputable def chunk01103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 91584 1728)
/-- Records 70656 through 70719 of the Copies file, in little-endian order. -/
noncomputable def chunk01104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 93312 1728)
/-- Records 70720 through 70783 of the Copies file, in little-endian order. -/
noncomputable def chunk01105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 95040 1728)
/-- Records 70784 through 70847 of the Copies file, in little-endian order. -/
noncomputable def chunk01106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 96768 1728)
/-- Records 70848 through 70911 of the Copies file, in little-endian order. -/
noncomputable def chunk01107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 98496 1728)
/-- Records 70912 through 70975 of the Copies file, in little-endian order. -/
noncomputable def chunk01108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 100224 1728)
/-- Records 70976 through 71039 of the Copies file, in little-endian order. -/
noncomputable def chunk01109 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 101952 1728)
/-- Records 71040 through 71103 of the Copies file, in little-endian order. -/
noncomputable def chunk01110 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 103680 1728)
/-- Records 71104 through 71167 of the Copies file, in little-endian order. -/
noncomputable def chunk01111 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 105408 1728)
/-- Records 71168 through 71231 of the Copies file, in little-endian order. -/
noncomputable def chunk01112 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 107136 1728)
/-- Records 71232 through 71295 of the Copies file, in little-endian order. -/
noncomputable def chunk01113 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 108864 1728)
/-- Records 71296 through 71359 of the Copies file, in little-endian order. -/
noncomputable def chunk01114 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 110592 1728)
/-- Records 71360 through 71423 of the Copies file, in little-endian order. -/
noncomputable def chunk01115 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 112320 1728)
/-- Records 71424 through 71487 of the Copies file, in little-endian order. -/
noncomputable def chunk01116 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 114048 1728)
/-- Records 71488 through 71551 of the Copies file, in little-endian order. -/
noncomputable def chunk01117 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 115776 1728)
/-- Records 71552 through 71615 of the Copies file, in little-endian order. -/
noncomputable def chunk01118 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 117504 1728)
/-- Records 71616 through 71679 of the Copies file, in little-endian order. -/
noncomputable def chunk01119 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 119232 1728)
/-- Records 71680 through 71743 of the Copies file, in little-endian order. -/
noncomputable def chunk01120 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 120960 1728)
/-- Records 71744 through 71807 of the Copies file, in little-endian order. -/
noncomputable def chunk01121 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 122688 1728)
/-- Records 71808 through 71871 of the Copies file, in little-endian order. -/
noncomputable def chunk01122 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 124416 1728)
/-- Records 71872 through 71935 of the Copies file, in little-endian order. -/
noncomputable def chunk01123 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 126144 1728)
/-- Records 71936 through 71999 of the Copies file, in little-endian order. -/
noncomputable def chunk01124 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part014.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

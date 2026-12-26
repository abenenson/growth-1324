module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 0 to 4799 of 74685, 64 to a chunk: record
`64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 0 through 63 of the Copies file, in little-endian order. -/
noncomputable def chunk00000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 0 1728)
/-- Records 64 through 127 of the Copies file, in little-endian order. -/
noncomputable def chunk00001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 1728 1728)
/-- Records 128 through 191 of the Copies file, in little-endian order. -/
noncomputable def chunk00002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 3456 1728)
/-- Records 192 through 255 of the Copies file, in little-endian order. -/
noncomputable def chunk00003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 5184 1728)
/-- Records 256 through 319 of the Copies file, in little-endian order. -/
noncomputable def chunk00004 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 6912 1728)
/-- Records 320 through 383 of the Copies file, in little-endian order. -/
noncomputable def chunk00005 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 8640 1728)
/-- Records 384 through 447 of the Copies file, in little-endian order. -/
noncomputable def chunk00006 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 10368 1728)
/-- Records 448 through 511 of the Copies file, in little-endian order. -/
noncomputable def chunk00007 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 12096 1728)
/-- Records 512 through 575 of the Copies file, in little-endian order. -/
noncomputable def chunk00008 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 13824 1728)
/-- Records 576 through 639 of the Copies file, in little-endian order. -/
noncomputable def chunk00009 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 15552 1728)
/-- Records 640 through 703 of the Copies file, in little-endian order. -/
noncomputable def chunk00010 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 17280 1728)
/-- Records 704 through 767 of the Copies file, in little-endian order. -/
noncomputable def chunk00011 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 19008 1728)
/-- Records 768 through 831 of the Copies file, in little-endian order. -/
noncomputable def chunk00012 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 20736 1728)
/-- Records 832 through 895 of the Copies file, in little-endian order. -/
noncomputable def chunk00013 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 22464 1728)
/-- Records 896 through 959 of the Copies file, in little-endian order. -/
noncomputable def chunk00014 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 24192 1728)
/-- Records 960 through 1023 of the Copies file, in little-endian order. -/
noncomputable def chunk00015 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 25920 1728)
/-- Records 1024 through 1087 of the Copies file, in little-endian order. -/
noncomputable def chunk00016 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 27648 1728)
/-- Records 1088 through 1151 of the Copies file, in little-endian order. -/
noncomputable def chunk00017 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 29376 1728)
/-- Records 1152 through 1215 of the Copies file, in little-endian order. -/
noncomputable def chunk00018 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 31104 1728)
/-- Records 1216 through 1279 of the Copies file, in little-endian order. -/
noncomputable def chunk00019 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 32832 1728)
/-- Records 1280 through 1343 of the Copies file, in little-endian order. -/
noncomputable def chunk00020 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 34560 1728)
/-- Records 1344 through 1407 of the Copies file, in little-endian order. -/
noncomputable def chunk00021 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 36288 1728)
/-- Records 1408 through 1471 of the Copies file, in little-endian order. -/
noncomputable def chunk00022 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 38016 1728)
/-- Records 1472 through 1535 of the Copies file, in little-endian order. -/
noncomputable def chunk00023 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 39744 1728)
/-- Records 1536 through 1599 of the Copies file, in little-endian order. -/
noncomputable def chunk00024 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 41472 1728)
/-- Records 1600 through 1663 of the Copies file, in little-endian order. -/
noncomputable def chunk00025 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 43200 1728)
/-- Records 1664 through 1727 of the Copies file, in little-endian order. -/
noncomputable def chunk00026 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 44928 1728)
/-- Records 1728 through 1791 of the Copies file, in little-endian order. -/
noncomputable def chunk00027 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 46656 1728)
/-- Records 1792 through 1855 of the Copies file, in little-endian order. -/
noncomputable def chunk00028 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 48384 1728)
/-- Records 1856 through 1919 of the Copies file, in little-endian order. -/
noncomputable def chunk00029 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 50112 1728)
/-- Records 1920 through 1983 of the Copies file, in little-endian order. -/
noncomputable def chunk00030 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 51840 1728)
/-- Records 1984 through 2047 of the Copies file, in little-endian order. -/
noncomputable def chunk00031 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 53568 1728)
/-- Records 2048 through 2111 of the Copies file, in little-endian order. -/
noncomputable def chunk00032 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 55296 1728)
/-- Records 2112 through 2175 of the Copies file, in little-endian order. -/
noncomputable def chunk00033 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 57024 1728)
/-- Records 2176 through 2239 of the Copies file, in little-endian order. -/
noncomputable def chunk00034 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 58752 1728)
/-- Records 2240 through 2303 of the Copies file, in little-endian order. -/
noncomputable def chunk00035 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 60480 1728)
/-- Records 2304 through 2367 of the Copies file, in little-endian order. -/
noncomputable def chunk00036 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 62208 1728)
/-- Records 2368 through 2431 of the Copies file, in little-endian order. -/
noncomputable def chunk00037 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 63936 1728)
/-- Records 2432 through 2495 of the Copies file, in little-endian order. -/
noncomputable def chunk00038 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 65664 1728)
/-- Records 2496 through 2559 of the Copies file, in little-endian order. -/
noncomputable def chunk00039 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 67392 1728)
/-- Records 2560 through 2623 of the Copies file, in little-endian order. -/
noncomputable def chunk00040 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 69120 1728)
/-- Records 2624 through 2687 of the Copies file, in little-endian order. -/
noncomputable def chunk00041 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 70848 1728)
/-- Records 2688 through 2751 of the Copies file, in little-endian order. -/
noncomputable def chunk00042 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 72576 1728)
/-- Records 2752 through 2815 of the Copies file, in little-endian order. -/
noncomputable def chunk00043 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 74304 1728)
/-- Records 2816 through 2879 of the Copies file, in little-endian order. -/
noncomputable def chunk00044 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 76032 1728)
/-- Records 2880 through 2943 of the Copies file, in little-endian order. -/
noncomputable def chunk00045 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 77760 1728)
/-- Records 2944 through 3007 of the Copies file, in little-endian order. -/
noncomputable def chunk00046 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 79488 1728)
/-- Records 3008 through 3071 of the Copies file, in little-endian order. -/
noncomputable def chunk00047 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 81216 1728)
/-- Records 3072 through 3135 of the Copies file, in little-endian order. -/
noncomputable def chunk00048 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 82944 1728)
/-- Records 3136 through 3199 of the Copies file, in little-endian order. -/
noncomputable def chunk00049 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 84672 1728)
/-- Records 3200 through 3263 of the Copies file, in little-endian order. -/
noncomputable def chunk00050 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 86400 1728)
/-- Records 3264 through 3327 of the Copies file, in little-endian order. -/
noncomputable def chunk00051 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 88128 1728)
/-- Records 3328 through 3391 of the Copies file, in little-endian order. -/
noncomputable def chunk00052 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 89856 1728)
/-- Records 3392 through 3455 of the Copies file, in little-endian order. -/
noncomputable def chunk00053 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 91584 1728)
/-- Records 3456 through 3519 of the Copies file, in little-endian order. -/
noncomputable def chunk00054 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 93312 1728)
/-- Records 3520 through 3583 of the Copies file, in little-endian order. -/
noncomputable def chunk00055 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 95040 1728)
/-- Records 3584 through 3647 of the Copies file, in little-endian order. -/
noncomputable def chunk00056 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 96768 1728)
/-- Records 3648 through 3711 of the Copies file, in little-endian order. -/
noncomputable def chunk00057 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 98496 1728)
/-- Records 3712 through 3775 of the Copies file, in little-endian order. -/
noncomputable def chunk00058 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 100224 1728)
/-- Records 3776 through 3839 of the Copies file, in little-endian order. -/
noncomputable def chunk00059 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 101952 1728)
/-- Records 3840 through 3903 of the Copies file, in little-endian order. -/
noncomputable def chunk00060 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 103680 1728)
/-- Records 3904 through 3967 of the Copies file, in little-endian order. -/
noncomputable def chunk00061 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 105408 1728)
/-- Records 3968 through 4031 of the Copies file, in little-endian order. -/
noncomputable def chunk00062 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 107136 1728)
/-- Records 4032 through 4095 of the Copies file, in little-endian order. -/
noncomputable def chunk00063 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 108864 1728)
/-- Records 4096 through 4159 of the Copies file, in little-endian order. -/
noncomputable def chunk00064 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 110592 1728)
/-- Records 4160 through 4223 of the Copies file, in little-endian order. -/
noncomputable def chunk00065 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 112320 1728)
/-- Records 4224 through 4287 of the Copies file, in little-endian order. -/
noncomputable def chunk00066 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 114048 1728)
/-- Records 4288 through 4351 of the Copies file, in little-endian order. -/
noncomputable def chunk00067 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 115776 1728)
/-- Records 4352 through 4415 of the Copies file, in little-endian order. -/
noncomputable def chunk00068 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 117504 1728)
/-- Records 4416 through 4479 of the Copies file, in little-endian order. -/
noncomputable def chunk00069 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 119232 1728)
/-- Records 4480 through 4543 of the Copies file, in little-endian order. -/
noncomputable def chunk00070 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 120960 1728)
/-- Records 4544 through 4607 of the Copies file, in little-endian order. -/
noncomputable def chunk00071 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 122688 1728)
/-- Records 4608 through 4671 of the Copies file, in little-endian order. -/
noncomputable def chunk00072 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 124416 1728)
/-- Records 4672 through 4735 of the Copies file, in little-endian order. -/
noncomputable def chunk00073 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 126144 1728)
/-- Records 4736 through 4799 of the Copies file, in little-endian order. -/
noncomputable def chunk00074 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part000.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

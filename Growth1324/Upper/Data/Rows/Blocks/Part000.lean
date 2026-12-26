module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 0 to
23807 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 0 through 255 of the Edges file, in little-endian order. -/
noncomputable def chunk00000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 0 1408)
/-- Records 256 through 511 of the Edges file, in little-endian order. -/
noncomputable def chunk00001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 1408 1408)
/-- Records 512 through 767 of the Edges file, in little-endian order. -/
noncomputable def chunk00002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 2816 1408)
/-- Records 768 through 1023 of the Edges file, in little-endian order. -/
noncomputable def chunk00003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 4224 1408)
/-- Records 1024 through 1279 of the Edges file, in little-endian order. -/
noncomputable def chunk00004 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 5632 1408)
/-- Records 1280 through 1535 of the Edges file, in little-endian order. -/
noncomputable def chunk00005 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 7040 1408)
/-- Records 1536 through 1791 of the Edges file, in little-endian order. -/
noncomputable def chunk00006 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 8448 1408)
/-- Records 1792 through 2047 of the Edges file, in little-endian order. -/
noncomputable def chunk00007 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 9856 1408)
/-- Records 2048 through 2303 of the Edges file, in little-endian order. -/
noncomputable def chunk00008 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 11264 1408)
/-- Records 2304 through 2559 of the Edges file, in little-endian order. -/
noncomputable def chunk00009 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 12672 1408)
/-- Records 2560 through 2815 of the Edges file, in little-endian order. -/
noncomputable def chunk00010 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 14080 1408)
/-- Records 2816 through 3071 of the Edges file, in little-endian order. -/
noncomputable def chunk00011 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 15488 1408)
/-- Records 3072 through 3327 of the Edges file, in little-endian order. -/
noncomputable def chunk00012 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 16896 1408)
/-- Records 3328 through 3583 of the Edges file, in little-endian order. -/
noncomputable def chunk00013 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 18304 1408)
/-- Records 3584 through 3839 of the Edges file, in little-endian order. -/
noncomputable def chunk00014 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 19712 1408)
/-- Records 3840 through 4095 of the Edges file, in little-endian order. -/
noncomputable def chunk00015 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 21120 1408)
/-- Records 4096 through 4351 of the Edges file, in little-endian order. -/
noncomputable def chunk00016 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 22528 1408)
/-- Records 4352 through 4607 of the Edges file, in little-endian order. -/
noncomputable def chunk00017 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 23936 1408)
/-- Records 4608 through 4863 of the Edges file, in little-endian order. -/
noncomputable def chunk00018 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 25344 1408)
/-- Records 4864 through 5119 of the Edges file, in little-endian order. -/
noncomputable def chunk00019 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 26752 1408)
/-- Records 5120 through 5375 of the Edges file, in little-endian order. -/
noncomputable def chunk00020 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 28160 1408)
/-- Records 5376 through 5631 of the Edges file, in little-endian order. -/
noncomputable def chunk00021 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 29568 1408)
/-- Records 5632 through 5887 of the Edges file, in little-endian order. -/
noncomputable def chunk00022 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 30976 1408)
/-- Records 5888 through 6143 of the Edges file, in little-endian order. -/
noncomputable def chunk00023 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 32384 1408)
/-- Records 6144 through 6399 of the Edges file, in little-endian order. -/
noncomputable def chunk00024 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 33792 1408)
/-- Records 6400 through 6655 of the Edges file, in little-endian order. -/
noncomputable def chunk00025 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 35200 1408)
/-- Records 6656 through 6911 of the Edges file, in little-endian order. -/
noncomputable def chunk00026 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 36608 1408)
/-- Records 6912 through 7167 of the Edges file, in little-endian order. -/
noncomputable def chunk00027 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 38016 1408)
/-- Records 7168 through 7423 of the Edges file, in little-endian order. -/
noncomputable def chunk00028 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 39424 1408)
/-- Records 7424 through 7679 of the Edges file, in little-endian order. -/
noncomputable def chunk00029 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 40832 1408)
/-- Records 7680 through 7935 of the Edges file, in little-endian order. -/
noncomputable def chunk00030 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 42240 1408)
/-- Records 7936 through 8191 of the Edges file, in little-endian order. -/
noncomputable def chunk00031 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 43648 1408)
/-- Records 8192 through 8447 of the Edges file, in little-endian order. -/
noncomputable def chunk00032 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 45056 1408)
/-- Records 8448 through 8703 of the Edges file, in little-endian order. -/
noncomputable def chunk00033 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 46464 1408)
/-- Records 8704 through 8959 of the Edges file, in little-endian order. -/
noncomputable def chunk00034 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 47872 1408)
/-- Records 8960 through 9215 of the Edges file, in little-endian order. -/
noncomputable def chunk00035 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 49280 1408)
/-- Records 9216 through 9471 of the Edges file, in little-endian order. -/
noncomputable def chunk00036 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 50688 1408)
/-- Records 9472 through 9727 of the Edges file, in little-endian order. -/
noncomputable def chunk00037 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 52096 1408)
/-- Records 9728 through 9983 of the Edges file, in little-endian order. -/
noncomputable def chunk00038 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 53504 1408)
/-- Records 9984 through 10239 of the Edges file, in little-endian order. -/
noncomputable def chunk00039 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 54912 1408)
/-- Records 10240 through 10495 of the Edges file, in little-endian order. -/
noncomputable def chunk00040 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 56320 1408)
/-- Records 10496 through 10751 of the Edges file, in little-endian order. -/
noncomputable def chunk00041 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 57728 1408)
/-- Records 10752 through 11007 of the Edges file, in little-endian order. -/
noncomputable def chunk00042 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 59136 1408)
/-- Records 11008 through 11263 of the Edges file, in little-endian order. -/
noncomputable def chunk00043 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 60544 1408)
/-- Records 11264 through 11519 of the Edges file, in little-endian order. -/
noncomputable def chunk00044 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 61952 1408)
/-- Records 11520 through 11775 of the Edges file, in little-endian order. -/
noncomputable def chunk00045 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 63360 1408)
/-- Records 11776 through 12031 of the Edges file, in little-endian order. -/
noncomputable def chunk00046 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 64768 1408)
/-- Records 12032 through 12287 of the Edges file, in little-endian order. -/
noncomputable def chunk00047 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 66176 1408)
/-- Records 12288 through 12543 of the Edges file, in little-endian order. -/
noncomputable def chunk00048 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 67584 1408)
/-- Records 12544 through 12799 of the Edges file, in little-endian order. -/
noncomputable def chunk00049 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 68992 1408)
/-- Records 12800 through 13055 of the Edges file, in little-endian order. -/
noncomputable def chunk00050 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 70400 1408)
/-- Records 13056 through 13311 of the Edges file, in little-endian order. -/
noncomputable def chunk00051 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 71808 1408)
/-- Records 13312 through 13567 of the Edges file, in little-endian order. -/
noncomputable def chunk00052 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 73216 1408)
/-- Records 13568 through 13823 of the Edges file, in little-endian order. -/
noncomputable def chunk00053 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 74624 1408)
/-- Records 13824 through 14079 of the Edges file, in little-endian order. -/
noncomputable def chunk00054 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 76032 1408)
/-- Records 14080 through 14335 of the Edges file, in little-endian order. -/
noncomputable def chunk00055 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 77440 1408)
/-- Records 14336 through 14591 of the Edges file, in little-endian order. -/
noncomputable def chunk00056 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 78848 1408)
/-- Records 14592 through 14847 of the Edges file, in little-endian order. -/
noncomputable def chunk00057 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 80256 1408)
/-- Records 14848 through 15103 of the Edges file, in little-endian order. -/
noncomputable def chunk00058 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 81664 1408)
/-- Records 15104 through 15359 of the Edges file, in little-endian order. -/
noncomputable def chunk00059 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 83072 1408)
/-- Records 15360 through 15615 of the Edges file, in little-endian order. -/
noncomputable def chunk00060 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 84480 1408)
/-- Records 15616 through 15871 of the Edges file, in little-endian order. -/
noncomputable def chunk00061 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 85888 1408)
/-- Records 15872 through 16127 of the Edges file, in little-endian order. -/
noncomputable def chunk00062 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 87296 1408)
/-- Records 16128 through 16383 of the Edges file, in little-endian order. -/
noncomputable def chunk00063 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 88704 1408)
/-- Records 16384 through 16639 of the Edges file, in little-endian order. -/
noncomputable def chunk00064 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 90112 1408)
/-- Records 16640 through 16895 of the Edges file, in little-endian order. -/
noncomputable def chunk00065 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 91520 1408)
/-- Records 16896 through 17151 of the Edges file, in little-endian order. -/
noncomputable def chunk00066 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 92928 1408)
/-- Records 17152 through 17407 of the Edges file, in little-endian order. -/
noncomputable def chunk00067 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 94336 1408)
/-- Records 17408 through 17663 of the Edges file, in little-endian order. -/
noncomputable def chunk00068 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 95744 1408)
/-- Records 17664 through 17919 of the Edges file, in little-endian order. -/
noncomputable def chunk00069 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 97152 1408)
/-- Records 17920 through 18175 of the Edges file, in little-endian order. -/
noncomputable def chunk00070 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 98560 1408)
/-- Records 18176 through 18431 of the Edges file, in little-endian order. -/
noncomputable def chunk00071 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 99968 1408)
/-- Records 18432 through 18687 of the Edges file, in little-endian order. -/
noncomputable def chunk00072 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 101376 1408)
/-- Records 18688 through 18943 of the Edges file, in little-endian order. -/
noncomputable def chunk00073 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 102784 1408)
/-- Records 18944 through 19199 of the Edges file, in little-endian order. -/
noncomputable def chunk00074 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 104192 1408)
/-- Records 19200 through 19455 of the Edges file, in little-endian order. -/
noncomputable def chunk00075 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 105600 1408)
/-- Records 19456 through 19711 of the Edges file, in little-endian order. -/
noncomputable def chunk00076 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 107008 1408)
/-- Records 19712 through 19967 of the Edges file, in little-endian order. -/
noncomputable def chunk00077 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 108416 1408)
/-- Records 19968 through 20223 of the Edges file, in little-endian order. -/
noncomputable def chunk00078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 109824 1408)
/-- Records 20224 through 20479 of the Edges file, in little-endian order. -/
noncomputable def chunk00079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 111232 1408)
/-- Records 20480 through 20735 of the Edges file, in little-endian order. -/
noncomputable def chunk00080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 112640 1408)
/-- Records 20736 through 20991 of the Edges file, in little-endian order. -/
noncomputable def chunk00081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 114048 1408)
/-- Records 20992 through 21247 of the Edges file, in little-endian order. -/
noncomputable def chunk00082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 115456 1408)
/-- Records 21248 through 21503 of the Edges file, in little-endian order. -/
noncomputable def chunk00083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 116864 1408)
/-- Records 21504 through 21759 of the Edges file, in little-endian order. -/
noncomputable def chunk00084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 118272 1408)
/-- Records 21760 through 22015 of the Edges file, in little-endian order. -/
noncomputable def chunk00085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 119680 1408)
/-- Records 22016 through 22271 of the Edges file, in little-endian order. -/
noncomputable def chunk00086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 121088 1408)
/-- Records 22272 through 22527 of the Edges file, in little-endian order. -/
noncomputable def chunk00087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 122496 1408)
/-- Records 22528 through 22783 of the Edges file, in little-endian order. -/
noncomputable def chunk00088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 123904 1408)
/-- Records 22784 through 23039 of the Edges file, in little-endian order. -/
noncomputable def chunk00089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 125312 1408)
/-- Records 23040 through 23295 of the Edges file, in little-endian order. -/
noncomputable def chunk00090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 126720 1408)
/-- Records 23296 through 23551 of the Edges file, in little-endian order. -/
noncomputable def chunk00091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 128128 1408)
/-- Records 23552 through 23807 of the Edges file, in little-endian order. -/
noncomputable def chunk00092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part000.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

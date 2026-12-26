module

meta import Growth1324.Shared.RawNat

/-! The number of output records before each block, and the total: 32 bits each. Records 0 to 262143 of
392349, 2048 to a chunk: record `2048*k+i` is `(chunk k >>> (32*i)) % 2^32`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.OutputStarts

/-- Records 0 through 2047 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 0 1024)
/-- Records 2048 through 4095 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 1024 1024)
/-- Records 4096 through 6143 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 2048 1024)
/-- Records 6144 through 8191 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 3072 1024)
/-- Records 8192 through 10239 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00004 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 4096 1024)
/-- Records 10240 through 12287 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00005 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 5120 1024)
/-- Records 12288 through 14335 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00006 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 6144 1024)
/-- Records 14336 through 16383 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00007 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 7168 1024)
/-- Records 16384 through 18431 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00008 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 8192 1024)
/-- Records 18432 through 20479 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00009 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 9216 1024)
/-- Records 20480 through 22527 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00010 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 10240 1024)
/-- Records 22528 through 24575 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00011 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 11264 1024)
/-- Records 24576 through 26623 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00012 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 12288 1024)
/-- Records 26624 through 28671 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00013 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 13312 1024)
/-- Records 28672 through 30719 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00014 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 14336 1024)
/-- Records 30720 through 32767 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00015 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 15360 1024)
/-- Records 32768 through 34815 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00016 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 16384 1024)
/-- Records 34816 through 36863 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00017 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 17408 1024)
/-- Records 36864 through 38911 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00018 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 18432 1024)
/-- Records 38912 through 40959 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00019 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 19456 1024)
/-- Records 40960 through 43007 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00020 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 20480 1024)
/-- Records 43008 through 45055 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00021 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 21504 1024)
/-- Records 45056 through 47103 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00022 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 22528 1024)
/-- Records 47104 through 49151 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00023 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 23552 1024)
/-- Records 49152 through 51199 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00024 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 24576 1024)
/-- Records 51200 through 53247 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00025 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 25600 1024)
/-- Records 53248 through 55295 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00026 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 26624 1024)
/-- Records 55296 through 57343 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00027 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 27648 1024)
/-- Records 57344 through 59391 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00028 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 28672 1024)
/-- Records 59392 through 61439 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00029 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 29696 1024)
/-- Records 61440 through 63487 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00030 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 30720 1024)
/-- Records 63488 through 65535 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00031 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 31744 1024)
/-- Records 65536 through 67583 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00032 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 32768 1024)
/-- Records 67584 through 69631 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00033 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 33792 1024)
/-- Records 69632 through 71679 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00034 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 34816 1024)
/-- Records 71680 through 73727 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00035 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 35840 1024)
/-- Records 73728 through 75775 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00036 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 36864 1024)
/-- Records 75776 through 77823 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00037 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 37888 1024)
/-- Records 77824 through 79871 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00038 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 38912 1024)
/-- Records 79872 through 81919 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00039 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 39936 1024)
/-- Records 81920 through 83967 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00040 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 40960 1024)
/-- Records 83968 through 86015 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00041 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 41984 1024)
/-- Records 86016 through 88063 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00042 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 43008 1024)
/-- Records 88064 through 90111 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00043 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 44032 1024)
/-- Records 90112 through 92159 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00044 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 45056 1024)
/-- Records 92160 through 94207 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00045 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 46080 1024)
/-- Records 94208 through 96255 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00046 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 47104 1024)
/-- Records 96256 through 98303 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00047 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 48128 1024)
/-- Records 98304 through 100351 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00048 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 49152 1024)
/-- Records 100352 through 102399 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00049 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 50176 1024)
/-- Records 102400 through 104447 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00050 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 51200 1024)
/-- Records 104448 through 106495 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00051 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 52224 1024)
/-- Records 106496 through 108543 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00052 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 53248 1024)
/-- Records 108544 through 110591 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00053 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 54272 1024)
/-- Records 110592 through 112639 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00054 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 55296 1024)
/-- Records 112640 through 114687 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00055 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 56320 1024)
/-- Records 114688 through 116735 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00056 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 57344 1024)
/-- Records 116736 through 118783 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00057 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 58368 1024)
/-- Records 118784 through 120831 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00058 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 59392 1024)
/-- Records 120832 through 122879 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00059 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 60416 1024)
/-- Records 122880 through 124927 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00060 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 61440 1024)
/-- Records 124928 through 126975 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00061 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 62464 1024)
/-- Records 126976 through 129023 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00062 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 63488 1024)
/-- Records 129024 through 131071 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00063 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 64512 1024)
/-- Records 131072 through 133119 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00064 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 65536 1024)
/-- Records 133120 through 135167 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00065 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 66560 1024)
/-- Records 135168 through 137215 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00066 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 67584 1024)
/-- Records 137216 through 139263 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00067 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 68608 1024)
/-- Records 139264 through 141311 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00068 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 69632 1024)
/-- Records 141312 through 143359 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00069 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 70656 1024)
/-- Records 143360 through 145407 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00070 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 71680 1024)
/-- Records 145408 through 147455 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00071 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 72704 1024)
/-- Records 147456 through 149503 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00072 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 73728 1024)
/-- Records 149504 through 151551 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00073 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 74752 1024)
/-- Records 151552 through 153599 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00074 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 75776 1024)
/-- Records 153600 through 155647 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00075 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 76800 1024)
/-- Records 155648 through 157695 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00076 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 77824 1024)
/-- Records 157696 through 159743 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00077 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 78848 1024)
/-- Records 159744 through 161791 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 79872 1024)
/-- Records 161792 through 163839 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 80896 1024)
/-- Records 163840 through 165887 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 81920 1024)
/-- Records 165888 through 167935 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 82944 1024)
/-- Records 167936 through 169983 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 83968 1024)
/-- Records 169984 through 172031 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 84992 1024)
/-- Records 172032 through 174079 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 86016 1024)
/-- Records 174080 through 176127 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 87040 1024)
/-- Records 176128 through 178175 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 88064 1024)
/-- Records 178176 through 180223 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 89088 1024)
/-- Records 180224 through 182271 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 90112 1024)
/-- Records 182272 through 184319 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 91136 1024)
/-- Records 184320 through 186367 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 92160 1024)
/-- Records 186368 through 188415 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 93184 1024)
/-- Records 188416 through 190463 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 94208 1024)
/-- Records 190464 through 192511 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 95232 1024)
/-- Records 192512 through 194559 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 96256 1024)
/-- Records 194560 through 196607 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 97280 1024)
/-- Records 196608 through 198655 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 98304 1024)
/-- Records 198656 through 200703 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 99328 1024)
/-- Records 200704 through 202751 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 100352 1024)
/-- Records 202752 through 204799 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 101376 1024)
/-- Records 204800 through 206847 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 102400 1024)
/-- Records 206848 through 208895 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 103424 1024)
/-- Records 208896 through 210943 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 104448 1024)
/-- Records 210944 through 212991 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 105472 1024)
/-- Records 212992 through 215039 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 106496 1024)
/-- Records 215040 through 217087 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 107520 1024)
/-- Records 217088 through 219135 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 108544 1024)
/-- Records 219136 through 221183 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 109568 1024)
/-- Records 221184 through 223231 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 110592 1024)
/-- Records 223232 through 225279 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00109 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 111616 1024)
/-- Records 225280 through 227327 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00110 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 112640 1024)
/-- Records 227328 through 229375 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00111 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 113664 1024)
/-- Records 229376 through 231423 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00112 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 114688 1024)
/-- Records 231424 through 233471 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00113 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 115712 1024)
/-- Records 233472 through 235519 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00114 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 116736 1024)
/-- Records 235520 through 237567 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00115 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 117760 1024)
/-- Records 237568 through 239615 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00116 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 118784 1024)
/-- Records 239616 through 241663 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00117 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 119808 1024)
/-- Records 241664 through 243711 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00118 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 120832 1024)
/-- Records 243712 through 245759 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00119 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 121856 1024)
/-- Records 245760 through 247807 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00120 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 122880 1024)
/-- Records 247808 through 249855 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00121 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 123904 1024)
/-- Records 249856 through 251903 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00122 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 124928 1024)
/-- Records 251904 through 253951 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00123 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 125952 1024)
/-- Records 253952 through 255999 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00124 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 126976 1024)
/-- Records 256000 through 258047 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00125 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 128000 1024)
/-- Records 258048 through 260095 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00126 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 129024 1024)
/-- Records 260096 through 262143 of the OutputStarts file, in little-endian order. -/
noncomputable def chunk00127 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/OutputStarts/Part000.bin" 131072 130048 1024)

end Growth1324.Upper.Data.Decode.OutputStarts

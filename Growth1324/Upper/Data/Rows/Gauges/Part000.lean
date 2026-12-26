module

meta import Growth1324.Shared.RawNat

/-! The gauge of each block, one signed number of 64 bits. Records 0 to 131071 of 392348, 1024 to a chunk:
record `1024*k+i` is `(chunk k >>> (64*i)) % 2^64`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Gauges

/-- Records 0 through 1023 of the Gauges file, in little-endian order. -/
noncomputable def chunk00000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 0 1024)
/-- Records 1024 through 2047 of the Gauges file, in little-endian order. -/
noncomputable def chunk00001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 1024 1024)
/-- Records 2048 through 3071 of the Gauges file, in little-endian order. -/
noncomputable def chunk00002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 2048 1024)
/-- Records 3072 through 4095 of the Gauges file, in little-endian order. -/
noncomputable def chunk00003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 3072 1024)
/-- Records 4096 through 5119 of the Gauges file, in little-endian order. -/
noncomputable def chunk00004 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 4096 1024)
/-- Records 5120 through 6143 of the Gauges file, in little-endian order. -/
noncomputable def chunk00005 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 5120 1024)
/-- Records 6144 through 7167 of the Gauges file, in little-endian order. -/
noncomputable def chunk00006 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 6144 1024)
/-- Records 7168 through 8191 of the Gauges file, in little-endian order. -/
noncomputable def chunk00007 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 7168 1024)
/-- Records 8192 through 9215 of the Gauges file, in little-endian order. -/
noncomputable def chunk00008 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 8192 1024)
/-- Records 9216 through 10239 of the Gauges file, in little-endian order. -/
noncomputable def chunk00009 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 9216 1024)
/-- Records 10240 through 11263 of the Gauges file, in little-endian order. -/
noncomputable def chunk00010 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 10240 1024)
/-- Records 11264 through 12287 of the Gauges file, in little-endian order. -/
noncomputable def chunk00011 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 11264 1024)
/-- Records 12288 through 13311 of the Gauges file, in little-endian order. -/
noncomputable def chunk00012 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 12288 1024)
/-- Records 13312 through 14335 of the Gauges file, in little-endian order. -/
noncomputable def chunk00013 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 13312 1024)
/-- Records 14336 through 15359 of the Gauges file, in little-endian order. -/
noncomputable def chunk00014 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 14336 1024)
/-- Records 15360 through 16383 of the Gauges file, in little-endian order. -/
noncomputable def chunk00015 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 15360 1024)
/-- Records 16384 through 17407 of the Gauges file, in little-endian order. -/
noncomputable def chunk00016 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 16384 1024)
/-- Records 17408 through 18431 of the Gauges file, in little-endian order. -/
noncomputable def chunk00017 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 17408 1024)
/-- Records 18432 through 19455 of the Gauges file, in little-endian order. -/
noncomputable def chunk00018 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 18432 1024)
/-- Records 19456 through 20479 of the Gauges file, in little-endian order. -/
noncomputable def chunk00019 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 19456 1024)
/-- Records 20480 through 21503 of the Gauges file, in little-endian order. -/
noncomputable def chunk00020 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 20480 1024)
/-- Records 21504 through 22527 of the Gauges file, in little-endian order. -/
noncomputable def chunk00021 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 21504 1024)
/-- Records 22528 through 23551 of the Gauges file, in little-endian order. -/
noncomputable def chunk00022 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 22528 1024)
/-- Records 23552 through 24575 of the Gauges file, in little-endian order. -/
noncomputable def chunk00023 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 23552 1024)
/-- Records 24576 through 25599 of the Gauges file, in little-endian order. -/
noncomputable def chunk00024 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 24576 1024)
/-- Records 25600 through 26623 of the Gauges file, in little-endian order. -/
noncomputable def chunk00025 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 25600 1024)
/-- Records 26624 through 27647 of the Gauges file, in little-endian order. -/
noncomputable def chunk00026 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 26624 1024)
/-- Records 27648 through 28671 of the Gauges file, in little-endian order. -/
noncomputable def chunk00027 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 27648 1024)
/-- Records 28672 through 29695 of the Gauges file, in little-endian order. -/
noncomputable def chunk00028 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 28672 1024)
/-- Records 29696 through 30719 of the Gauges file, in little-endian order. -/
noncomputable def chunk00029 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 29696 1024)
/-- Records 30720 through 31743 of the Gauges file, in little-endian order. -/
noncomputable def chunk00030 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 30720 1024)
/-- Records 31744 through 32767 of the Gauges file, in little-endian order. -/
noncomputable def chunk00031 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 31744 1024)
/-- Records 32768 through 33791 of the Gauges file, in little-endian order. -/
noncomputable def chunk00032 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 32768 1024)
/-- Records 33792 through 34815 of the Gauges file, in little-endian order. -/
noncomputable def chunk00033 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 33792 1024)
/-- Records 34816 through 35839 of the Gauges file, in little-endian order. -/
noncomputable def chunk00034 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 34816 1024)
/-- Records 35840 through 36863 of the Gauges file, in little-endian order. -/
noncomputable def chunk00035 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 35840 1024)
/-- Records 36864 through 37887 of the Gauges file, in little-endian order. -/
noncomputable def chunk00036 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 36864 1024)
/-- Records 37888 through 38911 of the Gauges file, in little-endian order. -/
noncomputable def chunk00037 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 37888 1024)
/-- Records 38912 through 39935 of the Gauges file, in little-endian order. -/
noncomputable def chunk00038 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 38912 1024)
/-- Records 39936 through 40959 of the Gauges file, in little-endian order. -/
noncomputable def chunk00039 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 39936 1024)
/-- Records 40960 through 41983 of the Gauges file, in little-endian order. -/
noncomputable def chunk00040 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 40960 1024)
/-- Records 41984 through 43007 of the Gauges file, in little-endian order. -/
noncomputable def chunk00041 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 41984 1024)
/-- Records 43008 through 44031 of the Gauges file, in little-endian order. -/
noncomputable def chunk00042 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 43008 1024)
/-- Records 44032 through 45055 of the Gauges file, in little-endian order. -/
noncomputable def chunk00043 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 44032 1024)
/-- Records 45056 through 46079 of the Gauges file, in little-endian order. -/
noncomputable def chunk00044 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 45056 1024)
/-- Records 46080 through 47103 of the Gauges file, in little-endian order. -/
noncomputable def chunk00045 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 46080 1024)
/-- Records 47104 through 48127 of the Gauges file, in little-endian order. -/
noncomputable def chunk00046 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 47104 1024)
/-- Records 48128 through 49151 of the Gauges file, in little-endian order. -/
noncomputable def chunk00047 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 48128 1024)
/-- Records 49152 through 50175 of the Gauges file, in little-endian order. -/
noncomputable def chunk00048 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 49152 1024)
/-- Records 50176 through 51199 of the Gauges file, in little-endian order. -/
noncomputable def chunk00049 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 50176 1024)
/-- Records 51200 through 52223 of the Gauges file, in little-endian order. -/
noncomputable def chunk00050 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 51200 1024)
/-- Records 52224 through 53247 of the Gauges file, in little-endian order. -/
noncomputable def chunk00051 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 52224 1024)
/-- Records 53248 through 54271 of the Gauges file, in little-endian order. -/
noncomputable def chunk00052 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 53248 1024)
/-- Records 54272 through 55295 of the Gauges file, in little-endian order. -/
noncomputable def chunk00053 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 54272 1024)
/-- Records 55296 through 56319 of the Gauges file, in little-endian order. -/
noncomputable def chunk00054 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 55296 1024)
/-- Records 56320 through 57343 of the Gauges file, in little-endian order. -/
noncomputable def chunk00055 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 56320 1024)
/-- Records 57344 through 58367 of the Gauges file, in little-endian order. -/
noncomputable def chunk00056 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 57344 1024)
/-- Records 58368 through 59391 of the Gauges file, in little-endian order. -/
noncomputable def chunk00057 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 58368 1024)
/-- Records 59392 through 60415 of the Gauges file, in little-endian order. -/
noncomputable def chunk00058 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 59392 1024)
/-- Records 60416 through 61439 of the Gauges file, in little-endian order. -/
noncomputable def chunk00059 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 60416 1024)
/-- Records 61440 through 62463 of the Gauges file, in little-endian order. -/
noncomputable def chunk00060 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 61440 1024)
/-- Records 62464 through 63487 of the Gauges file, in little-endian order. -/
noncomputable def chunk00061 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 62464 1024)
/-- Records 63488 through 64511 of the Gauges file, in little-endian order. -/
noncomputable def chunk00062 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 63488 1024)
/-- Records 64512 through 65535 of the Gauges file, in little-endian order. -/
noncomputable def chunk00063 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 64512 1024)
/-- Records 65536 through 66559 of the Gauges file, in little-endian order. -/
noncomputable def chunk00064 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 65536 1024)
/-- Records 66560 through 67583 of the Gauges file, in little-endian order. -/
noncomputable def chunk00065 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 66560 1024)
/-- Records 67584 through 68607 of the Gauges file, in little-endian order. -/
noncomputable def chunk00066 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 67584 1024)
/-- Records 68608 through 69631 of the Gauges file, in little-endian order. -/
noncomputable def chunk00067 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 68608 1024)
/-- Records 69632 through 70655 of the Gauges file, in little-endian order. -/
noncomputable def chunk00068 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 69632 1024)
/-- Records 70656 through 71679 of the Gauges file, in little-endian order. -/
noncomputable def chunk00069 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 70656 1024)
/-- Records 71680 through 72703 of the Gauges file, in little-endian order. -/
noncomputable def chunk00070 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 71680 1024)
/-- Records 72704 through 73727 of the Gauges file, in little-endian order. -/
noncomputable def chunk00071 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 72704 1024)
/-- Records 73728 through 74751 of the Gauges file, in little-endian order. -/
noncomputable def chunk00072 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 73728 1024)
/-- Records 74752 through 75775 of the Gauges file, in little-endian order. -/
noncomputable def chunk00073 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 74752 1024)
/-- Records 75776 through 76799 of the Gauges file, in little-endian order. -/
noncomputable def chunk00074 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 75776 1024)
/-- Records 76800 through 77823 of the Gauges file, in little-endian order. -/
noncomputable def chunk00075 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 76800 1024)
/-- Records 77824 through 78847 of the Gauges file, in little-endian order. -/
noncomputable def chunk00076 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 77824 1024)
/-- Records 78848 through 79871 of the Gauges file, in little-endian order. -/
noncomputable def chunk00077 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 78848 1024)
/-- Records 79872 through 80895 of the Gauges file, in little-endian order. -/
noncomputable def chunk00078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 79872 1024)
/-- Records 80896 through 81919 of the Gauges file, in little-endian order. -/
noncomputable def chunk00079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 80896 1024)
/-- Records 81920 through 82943 of the Gauges file, in little-endian order. -/
noncomputable def chunk00080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 81920 1024)
/-- Records 82944 through 83967 of the Gauges file, in little-endian order. -/
noncomputable def chunk00081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 82944 1024)
/-- Records 83968 through 84991 of the Gauges file, in little-endian order. -/
noncomputable def chunk00082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 83968 1024)
/-- Records 84992 through 86015 of the Gauges file, in little-endian order. -/
noncomputable def chunk00083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 84992 1024)
/-- Records 86016 through 87039 of the Gauges file, in little-endian order. -/
noncomputable def chunk00084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 86016 1024)
/-- Records 87040 through 88063 of the Gauges file, in little-endian order. -/
noncomputable def chunk00085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 87040 1024)
/-- Records 88064 through 89087 of the Gauges file, in little-endian order. -/
noncomputable def chunk00086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 88064 1024)
/-- Records 89088 through 90111 of the Gauges file, in little-endian order. -/
noncomputable def chunk00087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 89088 1024)
/-- Records 90112 through 91135 of the Gauges file, in little-endian order. -/
noncomputable def chunk00088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 90112 1024)
/-- Records 91136 through 92159 of the Gauges file, in little-endian order. -/
noncomputable def chunk00089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 91136 1024)
/-- Records 92160 through 93183 of the Gauges file, in little-endian order. -/
noncomputable def chunk00090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 92160 1024)
/-- Records 93184 through 94207 of the Gauges file, in little-endian order. -/
noncomputable def chunk00091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 93184 1024)
/-- Records 94208 through 95231 of the Gauges file, in little-endian order. -/
noncomputable def chunk00092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 94208 1024)
/-- Records 95232 through 96255 of the Gauges file, in little-endian order. -/
noncomputable def chunk00093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 95232 1024)
/-- Records 96256 through 97279 of the Gauges file, in little-endian order. -/
noncomputable def chunk00094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 96256 1024)
/-- Records 97280 through 98303 of the Gauges file, in little-endian order. -/
noncomputable def chunk00095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 97280 1024)
/-- Records 98304 through 99327 of the Gauges file, in little-endian order. -/
noncomputable def chunk00096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 98304 1024)
/-- Records 99328 through 100351 of the Gauges file, in little-endian order. -/
noncomputable def chunk00097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 99328 1024)
/-- Records 100352 through 101375 of the Gauges file, in little-endian order. -/
noncomputable def chunk00098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 100352 1024)
/-- Records 101376 through 102399 of the Gauges file, in little-endian order. -/
noncomputable def chunk00099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 101376 1024)
/-- Records 102400 through 103423 of the Gauges file, in little-endian order. -/
noncomputable def chunk00100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 102400 1024)
/-- Records 103424 through 104447 of the Gauges file, in little-endian order. -/
noncomputable def chunk00101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 103424 1024)
/-- Records 104448 through 105471 of the Gauges file, in little-endian order. -/
noncomputable def chunk00102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 104448 1024)
/-- Records 105472 through 106495 of the Gauges file, in little-endian order. -/
noncomputable def chunk00103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 105472 1024)
/-- Records 106496 through 107519 of the Gauges file, in little-endian order. -/
noncomputable def chunk00104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 106496 1024)
/-- Records 107520 through 108543 of the Gauges file, in little-endian order. -/
noncomputable def chunk00105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 107520 1024)
/-- Records 108544 through 109567 of the Gauges file, in little-endian order. -/
noncomputable def chunk00106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 108544 1024)
/-- Records 109568 through 110591 of the Gauges file, in little-endian order. -/
noncomputable def chunk00107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 109568 1024)
/-- Records 110592 through 111615 of the Gauges file, in little-endian order. -/
noncomputable def chunk00108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 110592 1024)
/-- Records 111616 through 112639 of the Gauges file, in little-endian order. -/
noncomputable def chunk00109 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 111616 1024)
/-- Records 112640 through 113663 of the Gauges file, in little-endian order. -/
noncomputable def chunk00110 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 112640 1024)
/-- Records 113664 through 114687 of the Gauges file, in little-endian order. -/
noncomputable def chunk00111 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 113664 1024)
/-- Records 114688 through 115711 of the Gauges file, in little-endian order. -/
noncomputable def chunk00112 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 114688 1024)
/-- Records 115712 through 116735 of the Gauges file, in little-endian order. -/
noncomputable def chunk00113 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 115712 1024)
/-- Records 116736 through 117759 of the Gauges file, in little-endian order. -/
noncomputable def chunk00114 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 116736 1024)
/-- Records 117760 through 118783 of the Gauges file, in little-endian order. -/
noncomputable def chunk00115 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 117760 1024)
/-- Records 118784 through 119807 of the Gauges file, in little-endian order. -/
noncomputable def chunk00116 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 118784 1024)
/-- Records 119808 through 120831 of the Gauges file, in little-endian order. -/
noncomputable def chunk00117 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 119808 1024)
/-- Records 120832 through 121855 of the Gauges file, in little-endian order. -/
noncomputable def chunk00118 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 120832 1024)
/-- Records 121856 through 122879 of the Gauges file, in little-endian order. -/
noncomputable def chunk00119 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 121856 1024)
/-- Records 122880 through 123903 of the Gauges file, in little-endian order. -/
noncomputable def chunk00120 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 122880 1024)
/-- Records 123904 through 124927 of the Gauges file, in little-endian order. -/
noncomputable def chunk00121 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 123904 1024)
/-- Records 124928 through 125951 of the Gauges file, in little-endian order. -/
noncomputable def chunk00122 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 124928 1024)
/-- Records 125952 through 126975 of the Gauges file, in little-endian order. -/
noncomputable def chunk00123 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 125952 1024)
/-- Records 126976 through 127999 of the Gauges file, in little-endian order. -/
noncomputable def chunk00124 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 126976 1024)
/-- Records 128000 through 129023 of the Gauges file, in little-endian order. -/
noncomputable def chunk00125 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 128000 1024)
/-- Records 129024 through 130047 of the Gauges file, in little-endian order. -/
noncomputable def chunk00126 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 129024 1024)
/-- Records 130048 through 131071 of the Gauges file, in little-endian order. -/
noncomputable def chunk00127 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part000.bin" 131072 130048 1024)

end Growth1324.Upper.Data.Decode.Gauges

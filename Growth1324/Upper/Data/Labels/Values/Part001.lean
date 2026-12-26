module

meta import Growth1324.Shared.RawNat

/-! Label vectors from label 1 on, 26 signed numbers of 64 bits. Records 4992 to 6917 of 6918, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1664*i)) % 2^1664`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Labels

/-- Records 4992 through 5055 of the Labels file, in little-endian order. -/
noncomputable def chunk00078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 0 1664)
/-- Records 5056 through 5119 of the Labels file, in little-endian order. -/
noncomputable def chunk00079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 1664 1664)
/-- Records 5120 through 5183 of the Labels file, in little-endian order. -/
noncomputable def chunk00080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 3328 1664)
/-- Records 5184 through 5247 of the Labels file, in little-endian order. -/
noncomputable def chunk00081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 4992 1664)
/-- Records 5248 through 5311 of the Labels file, in little-endian order. -/
noncomputable def chunk00082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 6656 1664)
/-- Records 5312 through 5375 of the Labels file, in little-endian order. -/
noncomputable def chunk00083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 8320 1664)
/-- Records 5376 through 5439 of the Labels file, in little-endian order. -/
noncomputable def chunk00084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 9984 1664)
/-- Records 5440 through 5503 of the Labels file, in little-endian order. -/
noncomputable def chunk00085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 11648 1664)
/-- Records 5504 through 5567 of the Labels file, in little-endian order. -/
noncomputable def chunk00086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 13312 1664)
/-- Records 5568 through 5631 of the Labels file, in little-endian order. -/
noncomputable def chunk00087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 14976 1664)
/-- Records 5632 through 5695 of the Labels file, in little-endian order. -/
noncomputable def chunk00088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 16640 1664)
/-- Records 5696 through 5759 of the Labels file, in little-endian order. -/
noncomputable def chunk00089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 18304 1664)
/-- Records 5760 through 5823 of the Labels file, in little-endian order. -/
noncomputable def chunk00090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 19968 1664)
/-- Records 5824 through 5887 of the Labels file, in little-endian order. -/
noncomputable def chunk00091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 21632 1664)
/-- Records 5888 through 5951 of the Labels file, in little-endian order. -/
noncomputable def chunk00092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 23296 1664)
/-- Records 5952 through 6015 of the Labels file, in little-endian order. -/
noncomputable def chunk00093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 24960 1664)
/-- Records 6016 through 6079 of the Labels file, in little-endian order. -/
noncomputable def chunk00094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 26624 1664)
/-- Records 6080 through 6143 of the Labels file, in little-endian order. -/
noncomputable def chunk00095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 28288 1664)
/-- Records 6144 through 6207 of the Labels file, in little-endian order. -/
noncomputable def chunk00096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 29952 1664)
/-- Records 6208 through 6271 of the Labels file, in little-endian order. -/
noncomputable def chunk00097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 31616 1664)
/-- Records 6272 through 6335 of the Labels file, in little-endian order. -/
noncomputable def chunk00098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 33280 1664)
/-- Records 6336 through 6399 of the Labels file, in little-endian order. -/
noncomputable def chunk00099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 34944 1664)
/-- Records 6400 through 6463 of the Labels file, in little-endian order. -/
noncomputable def chunk00100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 36608 1664)
/-- Records 6464 through 6527 of the Labels file, in little-endian order. -/
noncomputable def chunk00101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 38272 1664)
/-- Records 6528 through 6591 of the Labels file, in little-endian order. -/
noncomputable def chunk00102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 39936 1664)
/-- Records 6592 through 6655 of the Labels file, in little-endian order. -/
noncomputable def chunk00103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 41600 1664)
/-- Records 6656 through 6719 of the Labels file, in little-endian order. -/
noncomputable def chunk00104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 43264 1664)
/-- Records 6720 through 6783 of the Labels file, in little-endian order. -/
noncomputable def chunk00105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 44928 1664)
/-- Records 6784 through 6847 of the Labels file, in little-endian order. -/
noncomputable def chunk00106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 46592 1664)
/-- Records 6848 through 6911 of the Labels file, in little-endian order. -/
noncomputable def chunk00107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 48256 1664)
/-- Records 6912 through 6917 of the Labels file, in little-endian order. -/
noncomputable def chunk00108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Labels/Part001.bin" 50076 49920 156)

end Growth1324.Upper.Data.Decode.Labels

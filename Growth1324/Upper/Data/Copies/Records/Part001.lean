module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 4800 to 9599 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 4800 through 4863 of the Copies file, in little-endian order. -/
noncomputable def chunk00075 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 0 1728)
/-- Records 4864 through 4927 of the Copies file, in little-endian order. -/
noncomputable def chunk00076 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 1728 1728)
/-- Records 4928 through 4991 of the Copies file, in little-endian order. -/
noncomputable def chunk00077 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 3456 1728)
/-- Records 4992 through 5055 of the Copies file, in little-endian order. -/
noncomputable def chunk00078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 5184 1728)
/-- Records 5056 through 5119 of the Copies file, in little-endian order. -/
noncomputable def chunk00079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 6912 1728)
/-- Records 5120 through 5183 of the Copies file, in little-endian order. -/
noncomputable def chunk00080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 8640 1728)
/-- Records 5184 through 5247 of the Copies file, in little-endian order. -/
noncomputable def chunk00081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 10368 1728)
/-- Records 5248 through 5311 of the Copies file, in little-endian order. -/
noncomputable def chunk00082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 12096 1728)
/-- Records 5312 through 5375 of the Copies file, in little-endian order. -/
noncomputable def chunk00083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 13824 1728)
/-- Records 5376 through 5439 of the Copies file, in little-endian order. -/
noncomputable def chunk00084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 15552 1728)
/-- Records 5440 through 5503 of the Copies file, in little-endian order. -/
noncomputable def chunk00085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 17280 1728)
/-- Records 5504 through 5567 of the Copies file, in little-endian order. -/
noncomputable def chunk00086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 19008 1728)
/-- Records 5568 through 5631 of the Copies file, in little-endian order. -/
noncomputable def chunk00087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 20736 1728)
/-- Records 5632 through 5695 of the Copies file, in little-endian order. -/
noncomputable def chunk00088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 22464 1728)
/-- Records 5696 through 5759 of the Copies file, in little-endian order. -/
noncomputable def chunk00089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 24192 1728)
/-- Records 5760 through 5823 of the Copies file, in little-endian order. -/
noncomputable def chunk00090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 25920 1728)
/-- Records 5824 through 5887 of the Copies file, in little-endian order. -/
noncomputable def chunk00091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 27648 1728)
/-- Records 5888 through 5951 of the Copies file, in little-endian order. -/
noncomputable def chunk00092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 29376 1728)
/-- Records 5952 through 6015 of the Copies file, in little-endian order. -/
noncomputable def chunk00093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 31104 1728)
/-- Records 6016 through 6079 of the Copies file, in little-endian order. -/
noncomputable def chunk00094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 32832 1728)
/-- Records 6080 through 6143 of the Copies file, in little-endian order. -/
noncomputable def chunk00095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 34560 1728)
/-- Records 6144 through 6207 of the Copies file, in little-endian order. -/
noncomputable def chunk00096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 36288 1728)
/-- Records 6208 through 6271 of the Copies file, in little-endian order. -/
noncomputable def chunk00097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 38016 1728)
/-- Records 6272 through 6335 of the Copies file, in little-endian order. -/
noncomputable def chunk00098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 39744 1728)
/-- Records 6336 through 6399 of the Copies file, in little-endian order. -/
noncomputable def chunk00099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 41472 1728)
/-- Records 6400 through 6463 of the Copies file, in little-endian order. -/
noncomputable def chunk00100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 43200 1728)
/-- Records 6464 through 6527 of the Copies file, in little-endian order. -/
noncomputable def chunk00101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 44928 1728)
/-- Records 6528 through 6591 of the Copies file, in little-endian order. -/
noncomputable def chunk00102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 46656 1728)
/-- Records 6592 through 6655 of the Copies file, in little-endian order. -/
noncomputable def chunk00103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 48384 1728)
/-- Records 6656 through 6719 of the Copies file, in little-endian order. -/
noncomputable def chunk00104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 50112 1728)
/-- Records 6720 through 6783 of the Copies file, in little-endian order. -/
noncomputable def chunk00105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 51840 1728)
/-- Records 6784 through 6847 of the Copies file, in little-endian order. -/
noncomputable def chunk00106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 53568 1728)
/-- Records 6848 through 6911 of the Copies file, in little-endian order. -/
noncomputable def chunk00107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 55296 1728)
/-- Records 6912 through 6975 of the Copies file, in little-endian order. -/
noncomputable def chunk00108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 57024 1728)
/-- Records 6976 through 7039 of the Copies file, in little-endian order. -/
noncomputable def chunk00109 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 58752 1728)
/-- Records 7040 through 7103 of the Copies file, in little-endian order. -/
noncomputable def chunk00110 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 60480 1728)
/-- Records 7104 through 7167 of the Copies file, in little-endian order. -/
noncomputable def chunk00111 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 62208 1728)
/-- Records 7168 through 7231 of the Copies file, in little-endian order. -/
noncomputable def chunk00112 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 63936 1728)
/-- Records 7232 through 7295 of the Copies file, in little-endian order. -/
noncomputable def chunk00113 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 65664 1728)
/-- Records 7296 through 7359 of the Copies file, in little-endian order. -/
noncomputable def chunk00114 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 67392 1728)
/-- Records 7360 through 7423 of the Copies file, in little-endian order. -/
noncomputable def chunk00115 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 69120 1728)
/-- Records 7424 through 7487 of the Copies file, in little-endian order. -/
noncomputable def chunk00116 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 70848 1728)
/-- Records 7488 through 7551 of the Copies file, in little-endian order. -/
noncomputable def chunk00117 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 72576 1728)
/-- Records 7552 through 7615 of the Copies file, in little-endian order. -/
noncomputable def chunk00118 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 74304 1728)
/-- Records 7616 through 7679 of the Copies file, in little-endian order. -/
noncomputable def chunk00119 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 76032 1728)
/-- Records 7680 through 7743 of the Copies file, in little-endian order. -/
noncomputable def chunk00120 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 77760 1728)
/-- Records 7744 through 7807 of the Copies file, in little-endian order. -/
noncomputable def chunk00121 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 79488 1728)
/-- Records 7808 through 7871 of the Copies file, in little-endian order. -/
noncomputable def chunk00122 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 81216 1728)
/-- Records 7872 through 7935 of the Copies file, in little-endian order. -/
noncomputable def chunk00123 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 82944 1728)
/-- Records 7936 through 7999 of the Copies file, in little-endian order. -/
noncomputable def chunk00124 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 84672 1728)
/-- Records 8000 through 8063 of the Copies file, in little-endian order. -/
noncomputable def chunk00125 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 86400 1728)
/-- Records 8064 through 8127 of the Copies file, in little-endian order. -/
noncomputable def chunk00126 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 88128 1728)
/-- Records 8128 through 8191 of the Copies file, in little-endian order. -/
noncomputable def chunk00127 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 89856 1728)
/-- Records 8192 through 8255 of the Copies file, in little-endian order. -/
noncomputable def chunk00128 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 91584 1728)
/-- Records 8256 through 8319 of the Copies file, in little-endian order. -/
noncomputable def chunk00129 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 93312 1728)
/-- Records 8320 through 8383 of the Copies file, in little-endian order. -/
noncomputable def chunk00130 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 95040 1728)
/-- Records 8384 through 8447 of the Copies file, in little-endian order. -/
noncomputable def chunk00131 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 96768 1728)
/-- Records 8448 through 8511 of the Copies file, in little-endian order. -/
noncomputable def chunk00132 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 98496 1728)
/-- Records 8512 through 8575 of the Copies file, in little-endian order. -/
noncomputable def chunk00133 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 100224 1728)
/-- Records 8576 through 8639 of the Copies file, in little-endian order. -/
noncomputable def chunk00134 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 101952 1728)
/-- Records 8640 through 8703 of the Copies file, in little-endian order. -/
noncomputable def chunk00135 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 103680 1728)
/-- Records 8704 through 8767 of the Copies file, in little-endian order. -/
noncomputable def chunk00136 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 105408 1728)
/-- Records 8768 through 8831 of the Copies file, in little-endian order. -/
noncomputable def chunk00137 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 107136 1728)
/-- Records 8832 through 8895 of the Copies file, in little-endian order. -/
noncomputable def chunk00138 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 108864 1728)
/-- Records 8896 through 8959 of the Copies file, in little-endian order. -/
noncomputable def chunk00139 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 110592 1728)
/-- Records 8960 through 9023 of the Copies file, in little-endian order. -/
noncomputable def chunk00140 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 112320 1728)
/-- Records 9024 through 9087 of the Copies file, in little-endian order. -/
noncomputable def chunk00141 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 114048 1728)
/-- Records 9088 through 9151 of the Copies file, in little-endian order. -/
noncomputable def chunk00142 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 115776 1728)
/-- Records 9152 through 9215 of the Copies file, in little-endian order. -/
noncomputable def chunk00143 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 117504 1728)
/-- Records 9216 through 9279 of the Copies file, in little-endian order. -/
noncomputable def chunk00144 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 119232 1728)
/-- Records 9280 through 9343 of the Copies file, in little-endian order. -/
noncomputable def chunk00145 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 120960 1728)
/-- Records 9344 through 9407 of the Copies file, in little-endian order. -/
noncomputable def chunk00146 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 122688 1728)
/-- Records 9408 through 9471 of the Copies file, in little-endian order. -/
noncomputable def chunk00147 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 124416 1728)
/-- Records 9472 through 9535 of the Copies file, in little-endian order. -/
noncomputable def chunk00148 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 126144 1728)
/-- Records 9536 through 9599 of the Copies file, in little-endian order. -/
noncomputable def chunk00149 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part001.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

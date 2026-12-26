module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 9600 to 14399 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 9600 through 9663 of the Copies file, in little-endian order. -/
noncomputable def chunk00150 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 0 1728)
/-- Records 9664 through 9727 of the Copies file, in little-endian order. -/
noncomputable def chunk00151 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 1728 1728)
/-- Records 9728 through 9791 of the Copies file, in little-endian order. -/
noncomputable def chunk00152 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 3456 1728)
/-- Records 9792 through 9855 of the Copies file, in little-endian order. -/
noncomputable def chunk00153 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 5184 1728)
/-- Records 9856 through 9919 of the Copies file, in little-endian order. -/
noncomputable def chunk00154 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 6912 1728)
/-- Records 9920 through 9983 of the Copies file, in little-endian order. -/
noncomputable def chunk00155 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 8640 1728)
/-- Records 9984 through 10047 of the Copies file, in little-endian order. -/
noncomputable def chunk00156 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 10368 1728)
/-- Records 10048 through 10111 of the Copies file, in little-endian order. -/
noncomputable def chunk00157 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 12096 1728)
/-- Records 10112 through 10175 of the Copies file, in little-endian order. -/
noncomputable def chunk00158 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 13824 1728)
/-- Records 10176 through 10239 of the Copies file, in little-endian order. -/
noncomputable def chunk00159 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 15552 1728)
/-- Records 10240 through 10303 of the Copies file, in little-endian order. -/
noncomputable def chunk00160 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 17280 1728)
/-- Records 10304 through 10367 of the Copies file, in little-endian order. -/
noncomputable def chunk00161 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 19008 1728)
/-- Records 10368 through 10431 of the Copies file, in little-endian order. -/
noncomputable def chunk00162 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 20736 1728)
/-- Records 10432 through 10495 of the Copies file, in little-endian order. -/
noncomputable def chunk00163 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 22464 1728)
/-- Records 10496 through 10559 of the Copies file, in little-endian order. -/
noncomputable def chunk00164 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 24192 1728)
/-- Records 10560 through 10623 of the Copies file, in little-endian order. -/
noncomputable def chunk00165 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 25920 1728)
/-- Records 10624 through 10687 of the Copies file, in little-endian order. -/
noncomputable def chunk00166 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 27648 1728)
/-- Records 10688 through 10751 of the Copies file, in little-endian order. -/
noncomputable def chunk00167 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 29376 1728)
/-- Records 10752 through 10815 of the Copies file, in little-endian order. -/
noncomputable def chunk00168 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 31104 1728)
/-- Records 10816 through 10879 of the Copies file, in little-endian order. -/
noncomputable def chunk00169 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 32832 1728)
/-- Records 10880 through 10943 of the Copies file, in little-endian order. -/
noncomputable def chunk00170 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 34560 1728)
/-- Records 10944 through 11007 of the Copies file, in little-endian order. -/
noncomputable def chunk00171 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 36288 1728)
/-- Records 11008 through 11071 of the Copies file, in little-endian order. -/
noncomputable def chunk00172 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 38016 1728)
/-- Records 11072 through 11135 of the Copies file, in little-endian order. -/
noncomputable def chunk00173 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 39744 1728)
/-- Records 11136 through 11199 of the Copies file, in little-endian order. -/
noncomputable def chunk00174 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 41472 1728)
/-- Records 11200 through 11263 of the Copies file, in little-endian order. -/
noncomputable def chunk00175 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 43200 1728)
/-- Records 11264 through 11327 of the Copies file, in little-endian order. -/
noncomputable def chunk00176 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 44928 1728)
/-- Records 11328 through 11391 of the Copies file, in little-endian order. -/
noncomputable def chunk00177 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 46656 1728)
/-- Records 11392 through 11455 of the Copies file, in little-endian order. -/
noncomputable def chunk00178 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 48384 1728)
/-- Records 11456 through 11519 of the Copies file, in little-endian order. -/
noncomputable def chunk00179 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 50112 1728)
/-- Records 11520 through 11583 of the Copies file, in little-endian order. -/
noncomputable def chunk00180 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 51840 1728)
/-- Records 11584 through 11647 of the Copies file, in little-endian order. -/
noncomputable def chunk00181 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 53568 1728)
/-- Records 11648 through 11711 of the Copies file, in little-endian order. -/
noncomputable def chunk00182 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 55296 1728)
/-- Records 11712 through 11775 of the Copies file, in little-endian order. -/
noncomputable def chunk00183 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 57024 1728)
/-- Records 11776 through 11839 of the Copies file, in little-endian order. -/
noncomputable def chunk00184 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 58752 1728)
/-- Records 11840 through 11903 of the Copies file, in little-endian order. -/
noncomputable def chunk00185 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 60480 1728)
/-- Records 11904 through 11967 of the Copies file, in little-endian order. -/
noncomputable def chunk00186 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 62208 1728)
/-- Records 11968 through 12031 of the Copies file, in little-endian order. -/
noncomputable def chunk00187 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 63936 1728)
/-- Records 12032 through 12095 of the Copies file, in little-endian order. -/
noncomputable def chunk00188 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 65664 1728)
/-- Records 12096 through 12159 of the Copies file, in little-endian order. -/
noncomputable def chunk00189 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 67392 1728)
/-- Records 12160 through 12223 of the Copies file, in little-endian order. -/
noncomputable def chunk00190 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 69120 1728)
/-- Records 12224 through 12287 of the Copies file, in little-endian order. -/
noncomputable def chunk00191 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 70848 1728)
/-- Records 12288 through 12351 of the Copies file, in little-endian order. -/
noncomputable def chunk00192 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 72576 1728)
/-- Records 12352 through 12415 of the Copies file, in little-endian order. -/
noncomputable def chunk00193 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 74304 1728)
/-- Records 12416 through 12479 of the Copies file, in little-endian order. -/
noncomputable def chunk00194 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 76032 1728)
/-- Records 12480 through 12543 of the Copies file, in little-endian order. -/
noncomputable def chunk00195 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 77760 1728)
/-- Records 12544 through 12607 of the Copies file, in little-endian order. -/
noncomputable def chunk00196 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 79488 1728)
/-- Records 12608 through 12671 of the Copies file, in little-endian order. -/
noncomputable def chunk00197 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 81216 1728)
/-- Records 12672 through 12735 of the Copies file, in little-endian order. -/
noncomputable def chunk00198 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 82944 1728)
/-- Records 12736 through 12799 of the Copies file, in little-endian order. -/
noncomputable def chunk00199 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 84672 1728)
/-- Records 12800 through 12863 of the Copies file, in little-endian order. -/
noncomputable def chunk00200 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 86400 1728)
/-- Records 12864 through 12927 of the Copies file, in little-endian order. -/
noncomputable def chunk00201 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 88128 1728)
/-- Records 12928 through 12991 of the Copies file, in little-endian order. -/
noncomputable def chunk00202 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 89856 1728)
/-- Records 12992 through 13055 of the Copies file, in little-endian order. -/
noncomputable def chunk00203 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 91584 1728)
/-- Records 13056 through 13119 of the Copies file, in little-endian order. -/
noncomputable def chunk00204 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 93312 1728)
/-- Records 13120 through 13183 of the Copies file, in little-endian order. -/
noncomputable def chunk00205 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 95040 1728)
/-- Records 13184 through 13247 of the Copies file, in little-endian order. -/
noncomputable def chunk00206 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 96768 1728)
/-- Records 13248 through 13311 of the Copies file, in little-endian order. -/
noncomputable def chunk00207 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 98496 1728)
/-- Records 13312 through 13375 of the Copies file, in little-endian order. -/
noncomputable def chunk00208 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 100224 1728)
/-- Records 13376 through 13439 of the Copies file, in little-endian order. -/
noncomputable def chunk00209 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 101952 1728)
/-- Records 13440 through 13503 of the Copies file, in little-endian order. -/
noncomputable def chunk00210 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 103680 1728)
/-- Records 13504 through 13567 of the Copies file, in little-endian order. -/
noncomputable def chunk00211 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 105408 1728)
/-- Records 13568 through 13631 of the Copies file, in little-endian order. -/
noncomputable def chunk00212 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 107136 1728)
/-- Records 13632 through 13695 of the Copies file, in little-endian order. -/
noncomputable def chunk00213 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 108864 1728)
/-- Records 13696 through 13759 of the Copies file, in little-endian order. -/
noncomputable def chunk00214 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 110592 1728)
/-- Records 13760 through 13823 of the Copies file, in little-endian order. -/
noncomputable def chunk00215 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 112320 1728)
/-- Records 13824 through 13887 of the Copies file, in little-endian order. -/
noncomputable def chunk00216 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 114048 1728)
/-- Records 13888 through 13951 of the Copies file, in little-endian order. -/
noncomputable def chunk00217 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 115776 1728)
/-- Records 13952 through 14015 of the Copies file, in little-endian order. -/
noncomputable def chunk00218 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 117504 1728)
/-- Records 14016 through 14079 of the Copies file, in little-endian order. -/
noncomputable def chunk00219 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 119232 1728)
/-- Records 14080 through 14143 of the Copies file, in little-endian order. -/
noncomputable def chunk00220 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 120960 1728)
/-- Records 14144 through 14207 of the Copies file, in little-endian order. -/
noncomputable def chunk00221 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 122688 1728)
/-- Records 14208 through 14271 of the Copies file, in little-endian order. -/
noncomputable def chunk00222 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 124416 1728)
/-- Records 14272 through 14335 of the Copies file, in little-endian order. -/
noncomputable def chunk00223 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 126144 1728)
/-- Records 14336 through 14399 of the Copies file, in little-endian order. -/
noncomputable def chunk00224 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part002.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

module

meta import Growth1324.Shared.RawNat

/-! The gauge of each block, one signed number of 64 bits. Records 131072 to 262143 of 392348, 1024 to a
chunk: record `1024*k+i` is `(chunk k >>> (64*i)) % 2^64`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Gauges

/-- Records 131072 through 132095 of the Gauges file, in little-endian order. -/
noncomputable def chunk00128 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 0 1024)
/-- Records 132096 through 133119 of the Gauges file, in little-endian order. -/
noncomputable def chunk00129 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 1024 1024)
/-- Records 133120 through 134143 of the Gauges file, in little-endian order. -/
noncomputable def chunk00130 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 2048 1024)
/-- Records 134144 through 135167 of the Gauges file, in little-endian order. -/
noncomputable def chunk00131 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 3072 1024)
/-- Records 135168 through 136191 of the Gauges file, in little-endian order. -/
noncomputable def chunk00132 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 4096 1024)
/-- Records 136192 through 137215 of the Gauges file, in little-endian order. -/
noncomputable def chunk00133 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 5120 1024)
/-- Records 137216 through 138239 of the Gauges file, in little-endian order. -/
noncomputable def chunk00134 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 6144 1024)
/-- Records 138240 through 139263 of the Gauges file, in little-endian order. -/
noncomputable def chunk00135 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 7168 1024)
/-- Records 139264 through 140287 of the Gauges file, in little-endian order. -/
noncomputable def chunk00136 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 8192 1024)
/-- Records 140288 through 141311 of the Gauges file, in little-endian order. -/
noncomputable def chunk00137 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 9216 1024)
/-- Records 141312 through 142335 of the Gauges file, in little-endian order. -/
noncomputable def chunk00138 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 10240 1024)
/-- Records 142336 through 143359 of the Gauges file, in little-endian order. -/
noncomputable def chunk00139 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 11264 1024)
/-- Records 143360 through 144383 of the Gauges file, in little-endian order. -/
noncomputable def chunk00140 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 12288 1024)
/-- Records 144384 through 145407 of the Gauges file, in little-endian order. -/
noncomputable def chunk00141 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 13312 1024)
/-- Records 145408 through 146431 of the Gauges file, in little-endian order. -/
noncomputable def chunk00142 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 14336 1024)
/-- Records 146432 through 147455 of the Gauges file, in little-endian order. -/
noncomputable def chunk00143 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 15360 1024)
/-- Records 147456 through 148479 of the Gauges file, in little-endian order. -/
noncomputable def chunk00144 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 16384 1024)
/-- Records 148480 through 149503 of the Gauges file, in little-endian order. -/
noncomputable def chunk00145 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 17408 1024)
/-- Records 149504 through 150527 of the Gauges file, in little-endian order. -/
noncomputable def chunk00146 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 18432 1024)
/-- Records 150528 through 151551 of the Gauges file, in little-endian order. -/
noncomputable def chunk00147 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 19456 1024)
/-- Records 151552 through 152575 of the Gauges file, in little-endian order. -/
noncomputable def chunk00148 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 20480 1024)
/-- Records 152576 through 153599 of the Gauges file, in little-endian order. -/
noncomputable def chunk00149 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 21504 1024)
/-- Records 153600 through 154623 of the Gauges file, in little-endian order. -/
noncomputable def chunk00150 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 22528 1024)
/-- Records 154624 through 155647 of the Gauges file, in little-endian order. -/
noncomputable def chunk00151 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 23552 1024)
/-- Records 155648 through 156671 of the Gauges file, in little-endian order. -/
noncomputable def chunk00152 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 24576 1024)
/-- Records 156672 through 157695 of the Gauges file, in little-endian order. -/
noncomputable def chunk00153 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 25600 1024)
/-- Records 157696 through 158719 of the Gauges file, in little-endian order. -/
noncomputable def chunk00154 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 26624 1024)
/-- Records 158720 through 159743 of the Gauges file, in little-endian order. -/
noncomputable def chunk00155 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 27648 1024)
/-- Records 159744 through 160767 of the Gauges file, in little-endian order. -/
noncomputable def chunk00156 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 28672 1024)
/-- Records 160768 through 161791 of the Gauges file, in little-endian order. -/
noncomputable def chunk00157 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 29696 1024)
/-- Records 161792 through 162815 of the Gauges file, in little-endian order. -/
noncomputable def chunk00158 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 30720 1024)
/-- Records 162816 through 163839 of the Gauges file, in little-endian order. -/
noncomputable def chunk00159 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 31744 1024)
/-- Records 163840 through 164863 of the Gauges file, in little-endian order. -/
noncomputable def chunk00160 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 32768 1024)
/-- Records 164864 through 165887 of the Gauges file, in little-endian order. -/
noncomputable def chunk00161 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 33792 1024)
/-- Records 165888 through 166911 of the Gauges file, in little-endian order. -/
noncomputable def chunk00162 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 34816 1024)
/-- Records 166912 through 167935 of the Gauges file, in little-endian order. -/
noncomputable def chunk00163 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 35840 1024)
/-- Records 167936 through 168959 of the Gauges file, in little-endian order. -/
noncomputable def chunk00164 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 36864 1024)
/-- Records 168960 through 169983 of the Gauges file, in little-endian order. -/
noncomputable def chunk00165 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 37888 1024)
/-- Records 169984 through 171007 of the Gauges file, in little-endian order. -/
noncomputable def chunk00166 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 38912 1024)
/-- Records 171008 through 172031 of the Gauges file, in little-endian order. -/
noncomputable def chunk00167 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 39936 1024)
/-- Records 172032 through 173055 of the Gauges file, in little-endian order. -/
noncomputable def chunk00168 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 40960 1024)
/-- Records 173056 through 174079 of the Gauges file, in little-endian order. -/
noncomputable def chunk00169 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 41984 1024)
/-- Records 174080 through 175103 of the Gauges file, in little-endian order. -/
noncomputable def chunk00170 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 43008 1024)
/-- Records 175104 through 176127 of the Gauges file, in little-endian order. -/
noncomputable def chunk00171 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 44032 1024)
/-- Records 176128 through 177151 of the Gauges file, in little-endian order. -/
noncomputable def chunk00172 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 45056 1024)
/-- Records 177152 through 178175 of the Gauges file, in little-endian order. -/
noncomputable def chunk00173 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 46080 1024)
/-- Records 178176 through 179199 of the Gauges file, in little-endian order. -/
noncomputable def chunk00174 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 47104 1024)
/-- Records 179200 through 180223 of the Gauges file, in little-endian order. -/
noncomputable def chunk00175 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 48128 1024)
/-- Records 180224 through 181247 of the Gauges file, in little-endian order. -/
noncomputable def chunk00176 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 49152 1024)
/-- Records 181248 through 182271 of the Gauges file, in little-endian order. -/
noncomputable def chunk00177 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 50176 1024)
/-- Records 182272 through 183295 of the Gauges file, in little-endian order. -/
noncomputable def chunk00178 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 51200 1024)
/-- Records 183296 through 184319 of the Gauges file, in little-endian order. -/
noncomputable def chunk00179 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 52224 1024)
/-- Records 184320 through 185343 of the Gauges file, in little-endian order. -/
noncomputable def chunk00180 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 53248 1024)
/-- Records 185344 through 186367 of the Gauges file, in little-endian order. -/
noncomputable def chunk00181 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 54272 1024)
/-- Records 186368 through 187391 of the Gauges file, in little-endian order. -/
noncomputable def chunk00182 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 55296 1024)
/-- Records 187392 through 188415 of the Gauges file, in little-endian order. -/
noncomputable def chunk00183 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 56320 1024)
/-- Records 188416 through 189439 of the Gauges file, in little-endian order. -/
noncomputable def chunk00184 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 57344 1024)
/-- Records 189440 through 190463 of the Gauges file, in little-endian order. -/
noncomputable def chunk00185 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 58368 1024)
/-- Records 190464 through 191487 of the Gauges file, in little-endian order. -/
noncomputable def chunk00186 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 59392 1024)
/-- Records 191488 through 192511 of the Gauges file, in little-endian order. -/
noncomputable def chunk00187 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 60416 1024)
/-- Records 192512 through 193535 of the Gauges file, in little-endian order. -/
noncomputable def chunk00188 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 61440 1024)
/-- Records 193536 through 194559 of the Gauges file, in little-endian order. -/
noncomputable def chunk00189 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 62464 1024)
/-- Records 194560 through 195583 of the Gauges file, in little-endian order. -/
noncomputable def chunk00190 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 63488 1024)
/-- Records 195584 through 196607 of the Gauges file, in little-endian order. -/
noncomputable def chunk00191 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 64512 1024)
/-- Records 196608 through 197631 of the Gauges file, in little-endian order. -/
noncomputable def chunk00192 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 65536 1024)
/-- Records 197632 through 198655 of the Gauges file, in little-endian order. -/
noncomputable def chunk00193 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 66560 1024)
/-- Records 198656 through 199679 of the Gauges file, in little-endian order. -/
noncomputable def chunk00194 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 67584 1024)
/-- Records 199680 through 200703 of the Gauges file, in little-endian order. -/
noncomputable def chunk00195 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 68608 1024)
/-- Records 200704 through 201727 of the Gauges file, in little-endian order. -/
noncomputable def chunk00196 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 69632 1024)
/-- Records 201728 through 202751 of the Gauges file, in little-endian order. -/
noncomputable def chunk00197 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 70656 1024)
/-- Records 202752 through 203775 of the Gauges file, in little-endian order. -/
noncomputable def chunk00198 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 71680 1024)
/-- Records 203776 through 204799 of the Gauges file, in little-endian order. -/
noncomputable def chunk00199 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 72704 1024)
/-- Records 204800 through 205823 of the Gauges file, in little-endian order. -/
noncomputable def chunk00200 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 73728 1024)
/-- Records 205824 through 206847 of the Gauges file, in little-endian order. -/
noncomputable def chunk00201 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 74752 1024)
/-- Records 206848 through 207871 of the Gauges file, in little-endian order. -/
noncomputable def chunk00202 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 75776 1024)
/-- Records 207872 through 208895 of the Gauges file, in little-endian order. -/
noncomputable def chunk00203 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 76800 1024)
/-- Records 208896 through 209919 of the Gauges file, in little-endian order. -/
noncomputable def chunk00204 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 77824 1024)
/-- Records 209920 through 210943 of the Gauges file, in little-endian order. -/
noncomputable def chunk00205 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 78848 1024)
/-- Records 210944 through 211967 of the Gauges file, in little-endian order. -/
noncomputable def chunk00206 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 79872 1024)
/-- Records 211968 through 212991 of the Gauges file, in little-endian order. -/
noncomputable def chunk00207 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 80896 1024)
/-- Records 212992 through 214015 of the Gauges file, in little-endian order. -/
noncomputable def chunk00208 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 81920 1024)
/-- Records 214016 through 215039 of the Gauges file, in little-endian order. -/
noncomputable def chunk00209 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 82944 1024)
/-- Records 215040 through 216063 of the Gauges file, in little-endian order. -/
noncomputable def chunk00210 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 83968 1024)
/-- Records 216064 through 217087 of the Gauges file, in little-endian order. -/
noncomputable def chunk00211 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 84992 1024)
/-- Records 217088 through 218111 of the Gauges file, in little-endian order. -/
noncomputable def chunk00212 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 86016 1024)
/-- Records 218112 through 219135 of the Gauges file, in little-endian order. -/
noncomputable def chunk00213 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 87040 1024)
/-- Records 219136 through 220159 of the Gauges file, in little-endian order. -/
noncomputable def chunk00214 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 88064 1024)
/-- Records 220160 through 221183 of the Gauges file, in little-endian order. -/
noncomputable def chunk00215 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 89088 1024)
/-- Records 221184 through 222207 of the Gauges file, in little-endian order. -/
noncomputable def chunk00216 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 90112 1024)
/-- Records 222208 through 223231 of the Gauges file, in little-endian order. -/
noncomputable def chunk00217 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 91136 1024)
/-- Records 223232 through 224255 of the Gauges file, in little-endian order. -/
noncomputable def chunk00218 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 92160 1024)
/-- Records 224256 through 225279 of the Gauges file, in little-endian order. -/
noncomputable def chunk00219 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 93184 1024)
/-- Records 225280 through 226303 of the Gauges file, in little-endian order. -/
noncomputable def chunk00220 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 94208 1024)
/-- Records 226304 through 227327 of the Gauges file, in little-endian order. -/
noncomputable def chunk00221 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 95232 1024)
/-- Records 227328 through 228351 of the Gauges file, in little-endian order. -/
noncomputable def chunk00222 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 96256 1024)
/-- Records 228352 through 229375 of the Gauges file, in little-endian order. -/
noncomputable def chunk00223 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 97280 1024)
/-- Records 229376 through 230399 of the Gauges file, in little-endian order. -/
noncomputable def chunk00224 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 98304 1024)
/-- Records 230400 through 231423 of the Gauges file, in little-endian order. -/
noncomputable def chunk00225 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 99328 1024)
/-- Records 231424 through 232447 of the Gauges file, in little-endian order. -/
noncomputable def chunk00226 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 100352 1024)
/-- Records 232448 through 233471 of the Gauges file, in little-endian order. -/
noncomputable def chunk00227 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 101376 1024)
/-- Records 233472 through 234495 of the Gauges file, in little-endian order. -/
noncomputable def chunk00228 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 102400 1024)
/-- Records 234496 through 235519 of the Gauges file, in little-endian order. -/
noncomputable def chunk00229 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 103424 1024)
/-- Records 235520 through 236543 of the Gauges file, in little-endian order. -/
noncomputable def chunk00230 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 104448 1024)
/-- Records 236544 through 237567 of the Gauges file, in little-endian order. -/
noncomputable def chunk00231 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 105472 1024)
/-- Records 237568 through 238591 of the Gauges file, in little-endian order. -/
noncomputable def chunk00232 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 106496 1024)
/-- Records 238592 through 239615 of the Gauges file, in little-endian order. -/
noncomputable def chunk00233 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 107520 1024)
/-- Records 239616 through 240639 of the Gauges file, in little-endian order. -/
noncomputable def chunk00234 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 108544 1024)
/-- Records 240640 through 241663 of the Gauges file, in little-endian order. -/
noncomputable def chunk00235 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 109568 1024)
/-- Records 241664 through 242687 of the Gauges file, in little-endian order. -/
noncomputable def chunk00236 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 110592 1024)
/-- Records 242688 through 243711 of the Gauges file, in little-endian order. -/
noncomputable def chunk00237 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 111616 1024)
/-- Records 243712 through 244735 of the Gauges file, in little-endian order. -/
noncomputable def chunk00238 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 112640 1024)
/-- Records 244736 through 245759 of the Gauges file, in little-endian order. -/
noncomputable def chunk00239 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 113664 1024)
/-- Records 245760 through 246783 of the Gauges file, in little-endian order. -/
noncomputable def chunk00240 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 114688 1024)
/-- Records 246784 through 247807 of the Gauges file, in little-endian order. -/
noncomputable def chunk00241 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 115712 1024)
/-- Records 247808 through 248831 of the Gauges file, in little-endian order. -/
noncomputable def chunk00242 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 116736 1024)
/-- Records 248832 through 249855 of the Gauges file, in little-endian order. -/
noncomputable def chunk00243 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 117760 1024)
/-- Records 249856 through 250879 of the Gauges file, in little-endian order. -/
noncomputable def chunk00244 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 118784 1024)
/-- Records 250880 through 251903 of the Gauges file, in little-endian order. -/
noncomputable def chunk00245 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 119808 1024)
/-- Records 251904 through 252927 of the Gauges file, in little-endian order. -/
noncomputable def chunk00246 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 120832 1024)
/-- Records 252928 through 253951 of the Gauges file, in little-endian order. -/
noncomputable def chunk00247 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 121856 1024)
/-- Records 253952 through 254975 of the Gauges file, in little-endian order. -/
noncomputable def chunk00248 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 122880 1024)
/-- Records 254976 through 255999 of the Gauges file, in little-endian order. -/
noncomputable def chunk00249 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 123904 1024)
/-- Records 256000 through 257023 of the Gauges file, in little-endian order. -/
noncomputable def chunk00250 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 124928 1024)
/-- Records 257024 through 258047 of the Gauges file, in little-endian order. -/
noncomputable def chunk00251 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 125952 1024)
/-- Records 258048 through 259071 of the Gauges file, in little-endian order. -/
noncomputable def chunk00252 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 126976 1024)
/-- Records 259072 through 260095 of the Gauges file, in little-endian order. -/
noncomputable def chunk00253 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 128000 1024)
/-- Records 260096 through 261119 of the Gauges file, in little-endian order. -/
noncomputable def chunk00254 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 129024 1024)
/-- Records 261120 through 262143 of the Gauges file, in little-endian order. -/
noncomputable def chunk00255 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Gauges/Part001.bin" 131072 130048 1024)

end Growth1324.Upper.Data.Decode.Gauges

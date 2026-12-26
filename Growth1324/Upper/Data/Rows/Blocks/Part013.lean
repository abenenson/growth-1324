module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 309504
to 333311 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 309504 through 309759 of the Edges file, in little-endian order. -/
noncomputable def chunk01209 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 0 1408)
/-- Records 309760 through 310015 of the Edges file, in little-endian order. -/
noncomputable def chunk01210 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 1408 1408)
/-- Records 310016 through 310271 of the Edges file, in little-endian order. -/
noncomputable def chunk01211 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 2816 1408)
/-- Records 310272 through 310527 of the Edges file, in little-endian order. -/
noncomputable def chunk01212 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 4224 1408)
/-- Records 310528 through 310783 of the Edges file, in little-endian order. -/
noncomputable def chunk01213 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 5632 1408)
/-- Records 310784 through 311039 of the Edges file, in little-endian order. -/
noncomputable def chunk01214 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 7040 1408)
/-- Records 311040 through 311295 of the Edges file, in little-endian order. -/
noncomputable def chunk01215 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 8448 1408)
/-- Records 311296 through 311551 of the Edges file, in little-endian order. -/
noncomputable def chunk01216 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 9856 1408)
/-- Records 311552 through 311807 of the Edges file, in little-endian order. -/
noncomputable def chunk01217 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 11264 1408)
/-- Records 311808 through 312063 of the Edges file, in little-endian order. -/
noncomputable def chunk01218 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 12672 1408)
/-- Records 312064 through 312319 of the Edges file, in little-endian order. -/
noncomputable def chunk01219 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 14080 1408)
/-- Records 312320 through 312575 of the Edges file, in little-endian order. -/
noncomputable def chunk01220 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 15488 1408)
/-- Records 312576 through 312831 of the Edges file, in little-endian order. -/
noncomputable def chunk01221 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 16896 1408)
/-- Records 312832 through 313087 of the Edges file, in little-endian order. -/
noncomputable def chunk01222 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 18304 1408)
/-- Records 313088 through 313343 of the Edges file, in little-endian order. -/
noncomputable def chunk01223 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 19712 1408)
/-- Records 313344 through 313599 of the Edges file, in little-endian order. -/
noncomputable def chunk01224 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 21120 1408)
/-- Records 313600 through 313855 of the Edges file, in little-endian order. -/
noncomputable def chunk01225 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 22528 1408)
/-- Records 313856 through 314111 of the Edges file, in little-endian order. -/
noncomputable def chunk01226 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 23936 1408)
/-- Records 314112 through 314367 of the Edges file, in little-endian order. -/
noncomputable def chunk01227 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 25344 1408)
/-- Records 314368 through 314623 of the Edges file, in little-endian order. -/
noncomputable def chunk01228 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 26752 1408)
/-- Records 314624 through 314879 of the Edges file, in little-endian order. -/
noncomputable def chunk01229 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 28160 1408)
/-- Records 314880 through 315135 of the Edges file, in little-endian order. -/
noncomputable def chunk01230 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 29568 1408)
/-- Records 315136 through 315391 of the Edges file, in little-endian order. -/
noncomputable def chunk01231 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 30976 1408)
/-- Records 315392 through 315647 of the Edges file, in little-endian order. -/
noncomputable def chunk01232 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 32384 1408)
/-- Records 315648 through 315903 of the Edges file, in little-endian order. -/
noncomputable def chunk01233 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 33792 1408)
/-- Records 315904 through 316159 of the Edges file, in little-endian order. -/
noncomputable def chunk01234 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 35200 1408)
/-- Records 316160 through 316415 of the Edges file, in little-endian order. -/
noncomputable def chunk01235 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 36608 1408)
/-- Records 316416 through 316671 of the Edges file, in little-endian order. -/
noncomputable def chunk01236 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 38016 1408)
/-- Records 316672 through 316927 of the Edges file, in little-endian order. -/
noncomputable def chunk01237 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 39424 1408)
/-- Records 316928 through 317183 of the Edges file, in little-endian order. -/
noncomputable def chunk01238 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 40832 1408)
/-- Records 317184 through 317439 of the Edges file, in little-endian order. -/
noncomputable def chunk01239 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 42240 1408)
/-- Records 317440 through 317695 of the Edges file, in little-endian order. -/
noncomputable def chunk01240 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 43648 1408)
/-- Records 317696 through 317951 of the Edges file, in little-endian order. -/
noncomputable def chunk01241 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 45056 1408)
/-- Records 317952 through 318207 of the Edges file, in little-endian order. -/
noncomputable def chunk01242 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 46464 1408)
/-- Records 318208 through 318463 of the Edges file, in little-endian order. -/
noncomputable def chunk01243 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 47872 1408)
/-- Records 318464 through 318719 of the Edges file, in little-endian order. -/
noncomputable def chunk01244 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 49280 1408)
/-- Records 318720 through 318975 of the Edges file, in little-endian order. -/
noncomputable def chunk01245 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 50688 1408)
/-- Records 318976 through 319231 of the Edges file, in little-endian order. -/
noncomputable def chunk01246 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 52096 1408)
/-- Records 319232 through 319487 of the Edges file, in little-endian order. -/
noncomputable def chunk01247 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 53504 1408)
/-- Records 319488 through 319743 of the Edges file, in little-endian order. -/
noncomputable def chunk01248 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 54912 1408)
/-- Records 319744 through 319999 of the Edges file, in little-endian order. -/
noncomputable def chunk01249 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 56320 1408)
/-- Records 320000 through 320255 of the Edges file, in little-endian order. -/
noncomputable def chunk01250 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 57728 1408)
/-- Records 320256 through 320511 of the Edges file, in little-endian order. -/
noncomputable def chunk01251 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 59136 1408)
/-- Records 320512 through 320767 of the Edges file, in little-endian order. -/
noncomputable def chunk01252 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 60544 1408)
/-- Records 320768 through 321023 of the Edges file, in little-endian order. -/
noncomputable def chunk01253 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 61952 1408)
/-- Records 321024 through 321279 of the Edges file, in little-endian order. -/
noncomputable def chunk01254 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 63360 1408)
/-- Records 321280 through 321535 of the Edges file, in little-endian order. -/
noncomputable def chunk01255 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 64768 1408)
/-- Records 321536 through 321791 of the Edges file, in little-endian order. -/
noncomputable def chunk01256 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 66176 1408)
/-- Records 321792 through 322047 of the Edges file, in little-endian order. -/
noncomputable def chunk01257 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 67584 1408)
/-- Records 322048 through 322303 of the Edges file, in little-endian order. -/
noncomputable def chunk01258 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 68992 1408)
/-- Records 322304 through 322559 of the Edges file, in little-endian order. -/
noncomputable def chunk01259 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 70400 1408)
/-- Records 322560 through 322815 of the Edges file, in little-endian order. -/
noncomputable def chunk01260 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 71808 1408)
/-- Records 322816 through 323071 of the Edges file, in little-endian order. -/
noncomputable def chunk01261 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 73216 1408)
/-- Records 323072 through 323327 of the Edges file, in little-endian order. -/
noncomputable def chunk01262 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 74624 1408)
/-- Records 323328 through 323583 of the Edges file, in little-endian order. -/
noncomputable def chunk01263 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 76032 1408)
/-- Records 323584 through 323839 of the Edges file, in little-endian order. -/
noncomputable def chunk01264 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 77440 1408)
/-- Records 323840 through 324095 of the Edges file, in little-endian order. -/
noncomputable def chunk01265 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 78848 1408)
/-- Records 324096 through 324351 of the Edges file, in little-endian order. -/
noncomputable def chunk01266 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 80256 1408)
/-- Records 324352 through 324607 of the Edges file, in little-endian order. -/
noncomputable def chunk01267 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 81664 1408)
/-- Records 324608 through 324863 of the Edges file, in little-endian order. -/
noncomputable def chunk01268 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 83072 1408)
/-- Records 324864 through 325119 of the Edges file, in little-endian order. -/
noncomputable def chunk01269 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 84480 1408)
/-- Records 325120 through 325375 of the Edges file, in little-endian order. -/
noncomputable def chunk01270 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 85888 1408)
/-- Records 325376 through 325631 of the Edges file, in little-endian order. -/
noncomputable def chunk01271 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 87296 1408)
/-- Records 325632 through 325887 of the Edges file, in little-endian order. -/
noncomputable def chunk01272 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 88704 1408)
/-- Records 325888 through 326143 of the Edges file, in little-endian order. -/
noncomputable def chunk01273 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 90112 1408)
/-- Records 326144 through 326399 of the Edges file, in little-endian order. -/
noncomputable def chunk01274 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 91520 1408)
/-- Records 326400 through 326655 of the Edges file, in little-endian order. -/
noncomputable def chunk01275 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 92928 1408)
/-- Records 326656 through 326911 of the Edges file, in little-endian order. -/
noncomputable def chunk01276 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 94336 1408)
/-- Records 326912 through 327167 of the Edges file, in little-endian order. -/
noncomputable def chunk01277 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 95744 1408)
/-- Records 327168 through 327423 of the Edges file, in little-endian order. -/
noncomputable def chunk01278 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 97152 1408)
/-- Records 327424 through 327679 of the Edges file, in little-endian order. -/
noncomputable def chunk01279 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 98560 1408)
/-- Records 327680 through 327935 of the Edges file, in little-endian order. -/
noncomputable def chunk01280 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 99968 1408)
/-- Records 327936 through 328191 of the Edges file, in little-endian order. -/
noncomputable def chunk01281 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 101376 1408)
/-- Records 328192 through 328447 of the Edges file, in little-endian order. -/
noncomputable def chunk01282 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 102784 1408)
/-- Records 328448 through 328703 of the Edges file, in little-endian order. -/
noncomputable def chunk01283 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 104192 1408)
/-- Records 328704 through 328959 of the Edges file, in little-endian order. -/
noncomputable def chunk01284 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 105600 1408)
/-- Records 328960 through 329215 of the Edges file, in little-endian order. -/
noncomputable def chunk01285 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 107008 1408)
/-- Records 329216 through 329471 of the Edges file, in little-endian order. -/
noncomputable def chunk01286 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 108416 1408)
/-- Records 329472 through 329727 of the Edges file, in little-endian order. -/
noncomputable def chunk01287 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 109824 1408)
/-- Records 329728 through 329983 of the Edges file, in little-endian order. -/
noncomputable def chunk01288 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 111232 1408)
/-- Records 329984 through 330239 of the Edges file, in little-endian order. -/
noncomputable def chunk01289 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 112640 1408)
/-- Records 330240 through 330495 of the Edges file, in little-endian order. -/
noncomputable def chunk01290 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 114048 1408)
/-- Records 330496 through 330751 of the Edges file, in little-endian order. -/
noncomputable def chunk01291 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 115456 1408)
/-- Records 330752 through 331007 of the Edges file, in little-endian order. -/
noncomputable def chunk01292 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 116864 1408)
/-- Records 331008 through 331263 of the Edges file, in little-endian order. -/
noncomputable def chunk01293 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 118272 1408)
/-- Records 331264 through 331519 of the Edges file, in little-endian order. -/
noncomputable def chunk01294 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 119680 1408)
/-- Records 331520 through 331775 of the Edges file, in little-endian order. -/
noncomputable def chunk01295 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 121088 1408)
/-- Records 331776 through 332031 of the Edges file, in little-endian order. -/
noncomputable def chunk01296 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 122496 1408)
/-- Records 332032 through 332287 of the Edges file, in little-endian order. -/
noncomputable def chunk01297 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 123904 1408)
/-- Records 332288 through 332543 of the Edges file, in little-endian order. -/
noncomputable def chunk01298 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 125312 1408)
/-- Records 332544 through 332799 of the Edges file, in little-endian order. -/
noncomputable def chunk01299 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 126720 1408)
/-- Records 332800 through 333055 of the Edges file, in little-endian order. -/
noncomputable def chunk01300 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 128128 1408)
/-- Records 333056 through 333311 of the Edges file, in little-endian order. -/
noncomputable def chunk01301 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part013.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

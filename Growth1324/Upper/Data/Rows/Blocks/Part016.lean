module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 380928
to 392347 of 392348, 256 per full chunk, 156 in the last: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 380928 through 381183 of the Edges file, in little-endian order. -/
noncomputable def chunk01488 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 0 1408)
/-- Records 381184 through 381439 of the Edges file, in little-endian order. -/
noncomputable def chunk01489 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 1408 1408)
/-- Records 381440 through 381695 of the Edges file, in little-endian order. -/
noncomputable def chunk01490 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 2816 1408)
/-- Records 381696 through 381951 of the Edges file, in little-endian order. -/
noncomputable def chunk01491 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 4224 1408)
/-- Records 381952 through 382207 of the Edges file, in little-endian order. -/
noncomputable def chunk01492 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 5632 1408)
/-- Records 382208 through 382463 of the Edges file, in little-endian order. -/
noncomputable def chunk01493 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 7040 1408)
/-- Records 382464 through 382719 of the Edges file, in little-endian order. -/
noncomputable def chunk01494 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 8448 1408)
/-- Records 382720 through 382975 of the Edges file, in little-endian order. -/
noncomputable def chunk01495 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 9856 1408)
/-- Records 382976 through 383231 of the Edges file, in little-endian order. -/
noncomputable def chunk01496 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 11264 1408)
/-- Records 383232 through 383487 of the Edges file, in little-endian order. -/
noncomputable def chunk01497 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 12672 1408)
/-- Records 383488 through 383743 of the Edges file, in little-endian order. -/
noncomputable def chunk01498 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 14080 1408)
/-- Records 383744 through 383999 of the Edges file, in little-endian order. -/
noncomputable def chunk01499 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 15488 1408)
/-- Records 384000 through 384255 of the Edges file, in little-endian order. -/
noncomputable def chunk01500 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 16896 1408)
/-- Records 384256 through 384511 of the Edges file, in little-endian order. -/
noncomputable def chunk01501 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 18304 1408)
/-- Records 384512 through 384767 of the Edges file, in little-endian order. -/
noncomputable def chunk01502 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 19712 1408)
/-- Records 384768 through 385023 of the Edges file, in little-endian order. -/
noncomputable def chunk01503 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 21120 1408)
/-- Records 385024 through 385279 of the Edges file, in little-endian order. -/
noncomputable def chunk01504 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 22528 1408)
/-- Records 385280 through 385535 of the Edges file, in little-endian order. -/
noncomputable def chunk01505 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 23936 1408)
/-- Records 385536 through 385791 of the Edges file, in little-endian order. -/
noncomputable def chunk01506 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 25344 1408)
/-- Records 385792 through 386047 of the Edges file, in little-endian order. -/
noncomputable def chunk01507 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 26752 1408)
/-- Records 386048 through 386303 of the Edges file, in little-endian order. -/
noncomputable def chunk01508 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 28160 1408)
/-- Records 386304 through 386559 of the Edges file, in little-endian order. -/
noncomputable def chunk01509 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 29568 1408)
/-- Records 386560 through 386815 of the Edges file, in little-endian order. -/
noncomputable def chunk01510 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 30976 1408)
/-- Records 386816 through 387071 of the Edges file, in little-endian order. -/
noncomputable def chunk01511 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 32384 1408)
/-- Records 387072 through 387327 of the Edges file, in little-endian order. -/
noncomputable def chunk01512 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 33792 1408)
/-- Records 387328 through 387583 of the Edges file, in little-endian order. -/
noncomputable def chunk01513 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 35200 1408)
/-- Records 387584 through 387839 of the Edges file, in little-endian order. -/
noncomputable def chunk01514 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 36608 1408)
/-- Records 387840 through 388095 of the Edges file, in little-endian order. -/
noncomputable def chunk01515 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 38016 1408)
/-- Records 388096 through 388351 of the Edges file, in little-endian order. -/
noncomputable def chunk01516 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 39424 1408)
/-- Records 388352 through 388607 of the Edges file, in little-endian order. -/
noncomputable def chunk01517 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 40832 1408)
/-- Records 388608 through 388863 of the Edges file, in little-endian order. -/
noncomputable def chunk01518 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 42240 1408)
/-- Records 388864 through 389119 of the Edges file, in little-endian order. -/
noncomputable def chunk01519 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 43648 1408)
/-- Records 389120 through 389375 of the Edges file, in little-endian order. -/
noncomputable def chunk01520 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 45056 1408)
/-- Records 389376 through 389631 of the Edges file, in little-endian order. -/
noncomputable def chunk01521 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 46464 1408)
/-- Records 389632 through 389887 of the Edges file, in little-endian order. -/
noncomputable def chunk01522 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 47872 1408)
/-- Records 389888 through 390143 of the Edges file, in little-endian order. -/
noncomputable def chunk01523 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 49280 1408)
/-- Records 390144 through 390399 of the Edges file, in little-endian order. -/
noncomputable def chunk01524 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 50688 1408)
/-- Records 390400 through 390655 of the Edges file, in little-endian order. -/
noncomputable def chunk01525 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 52096 1408)
/-- Records 390656 through 390911 of the Edges file, in little-endian order. -/
noncomputable def chunk01526 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 53504 1408)
/-- Records 390912 through 391167 of the Edges file, in little-endian order. -/
noncomputable def chunk01527 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 54912 1408)
/-- Records 391168 through 391423 of the Edges file, in little-endian order. -/
noncomputable def chunk01528 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 56320 1408)
/-- Records 391424 through 391679 of the Edges file, in little-endian order. -/
noncomputable def chunk01529 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 57728 1408)
/-- Records 391680 through 391935 of the Edges file, in little-endian order. -/
noncomputable def chunk01530 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 59136 1408)
/-- Records 391936 through 392191 of the Edges file, in little-endian order. -/
noncomputable def chunk01531 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 60544 1408)
/-- Records 392192 through 392347 of the Edges file, in little-endian order. -/
noncomputable def chunk01532 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part016.bin" 62810 61952 858)

end Growth1324.Upper.Data.Decode.Edges

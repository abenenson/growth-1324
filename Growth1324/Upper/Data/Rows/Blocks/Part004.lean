module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 95232
to 119039 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 95232 through 95487 of the Edges file, in little-endian order. -/
noncomputable def chunk00372 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 0 1408)
/-- Records 95488 through 95743 of the Edges file, in little-endian order. -/
noncomputable def chunk00373 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 1408 1408)
/-- Records 95744 through 95999 of the Edges file, in little-endian order. -/
noncomputable def chunk00374 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 2816 1408)
/-- Records 96000 through 96255 of the Edges file, in little-endian order. -/
noncomputable def chunk00375 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 4224 1408)
/-- Records 96256 through 96511 of the Edges file, in little-endian order. -/
noncomputable def chunk00376 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 5632 1408)
/-- Records 96512 through 96767 of the Edges file, in little-endian order. -/
noncomputable def chunk00377 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 7040 1408)
/-- Records 96768 through 97023 of the Edges file, in little-endian order. -/
noncomputable def chunk00378 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 8448 1408)
/-- Records 97024 through 97279 of the Edges file, in little-endian order. -/
noncomputable def chunk00379 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 9856 1408)
/-- Records 97280 through 97535 of the Edges file, in little-endian order. -/
noncomputable def chunk00380 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 11264 1408)
/-- Records 97536 through 97791 of the Edges file, in little-endian order. -/
noncomputable def chunk00381 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 12672 1408)
/-- Records 97792 through 98047 of the Edges file, in little-endian order. -/
noncomputable def chunk00382 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 14080 1408)
/-- Records 98048 through 98303 of the Edges file, in little-endian order. -/
noncomputable def chunk00383 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 15488 1408)
/-- Records 98304 through 98559 of the Edges file, in little-endian order. -/
noncomputable def chunk00384 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 16896 1408)
/-- Records 98560 through 98815 of the Edges file, in little-endian order. -/
noncomputable def chunk00385 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 18304 1408)
/-- Records 98816 through 99071 of the Edges file, in little-endian order. -/
noncomputable def chunk00386 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 19712 1408)
/-- Records 99072 through 99327 of the Edges file, in little-endian order. -/
noncomputable def chunk00387 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 21120 1408)
/-- Records 99328 through 99583 of the Edges file, in little-endian order. -/
noncomputable def chunk00388 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 22528 1408)
/-- Records 99584 through 99839 of the Edges file, in little-endian order. -/
noncomputable def chunk00389 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 23936 1408)
/-- Records 99840 through 100095 of the Edges file, in little-endian order. -/
noncomputable def chunk00390 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 25344 1408)
/-- Records 100096 through 100351 of the Edges file, in little-endian order. -/
noncomputable def chunk00391 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 26752 1408)
/-- Records 100352 through 100607 of the Edges file, in little-endian order. -/
noncomputable def chunk00392 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 28160 1408)
/-- Records 100608 through 100863 of the Edges file, in little-endian order. -/
noncomputable def chunk00393 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 29568 1408)
/-- Records 100864 through 101119 of the Edges file, in little-endian order. -/
noncomputable def chunk00394 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 30976 1408)
/-- Records 101120 through 101375 of the Edges file, in little-endian order. -/
noncomputable def chunk00395 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 32384 1408)
/-- Records 101376 through 101631 of the Edges file, in little-endian order. -/
noncomputable def chunk00396 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 33792 1408)
/-- Records 101632 through 101887 of the Edges file, in little-endian order. -/
noncomputable def chunk00397 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 35200 1408)
/-- Records 101888 through 102143 of the Edges file, in little-endian order. -/
noncomputable def chunk00398 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 36608 1408)
/-- Records 102144 through 102399 of the Edges file, in little-endian order. -/
noncomputable def chunk00399 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 38016 1408)
/-- Records 102400 through 102655 of the Edges file, in little-endian order. -/
noncomputable def chunk00400 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 39424 1408)
/-- Records 102656 through 102911 of the Edges file, in little-endian order. -/
noncomputable def chunk00401 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 40832 1408)
/-- Records 102912 through 103167 of the Edges file, in little-endian order. -/
noncomputable def chunk00402 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 42240 1408)
/-- Records 103168 through 103423 of the Edges file, in little-endian order. -/
noncomputable def chunk00403 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 43648 1408)
/-- Records 103424 through 103679 of the Edges file, in little-endian order. -/
noncomputable def chunk00404 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 45056 1408)
/-- Records 103680 through 103935 of the Edges file, in little-endian order. -/
noncomputable def chunk00405 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 46464 1408)
/-- Records 103936 through 104191 of the Edges file, in little-endian order. -/
noncomputable def chunk00406 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 47872 1408)
/-- Records 104192 through 104447 of the Edges file, in little-endian order. -/
noncomputable def chunk00407 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 49280 1408)
/-- Records 104448 through 104703 of the Edges file, in little-endian order. -/
noncomputable def chunk00408 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 50688 1408)
/-- Records 104704 through 104959 of the Edges file, in little-endian order. -/
noncomputable def chunk00409 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 52096 1408)
/-- Records 104960 through 105215 of the Edges file, in little-endian order. -/
noncomputable def chunk00410 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 53504 1408)
/-- Records 105216 through 105471 of the Edges file, in little-endian order. -/
noncomputable def chunk00411 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 54912 1408)
/-- Records 105472 through 105727 of the Edges file, in little-endian order. -/
noncomputable def chunk00412 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 56320 1408)
/-- Records 105728 through 105983 of the Edges file, in little-endian order. -/
noncomputable def chunk00413 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 57728 1408)
/-- Records 105984 through 106239 of the Edges file, in little-endian order. -/
noncomputable def chunk00414 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 59136 1408)
/-- Records 106240 through 106495 of the Edges file, in little-endian order. -/
noncomputable def chunk00415 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 60544 1408)
/-- Records 106496 through 106751 of the Edges file, in little-endian order. -/
noncomputable def chunk00416 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 61952 1408)
/-- Records 106752 through 107007 of the Edges file, in little-endian order. -/
noncomputable def chunk00417 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 63360 1408)
/-- Records 107008 through 107263 of the Edges file, in little-endian order. -/
noncomputable def chunk00418 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 64768 1408)
/-- Records 107264 through 107519 of the Edges file, in little-endian order. -/
noncomputable def chunk00419 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 66176 1408)
/-- Records 107520 through 107775 of the Edges file, in little-endian order. -/
noncomputable def chunk00420 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 67584 1408)
/-- Records 107776 through 108031 of the Edges file, in little-endian order. -/
noncomputable def chunk00421 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 68992 1408)
/-- Records 108032 through 108287 of the Edges file, in little-endian order. -/
noncomputable def chunk00422 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 70400 1408)
/-- Records 108288 through 108543 of the Edges file, in little-endian order. -/
noncomputable def chunk00423 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 71808 1408)
/-- Records 108544 through 108799 of the Edges file, in little-endian order. -/
noncomputable def chunk00424 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 73216 1408)
/-- Records 108800 through 109055 of the Edges file, in little-endian order. -/
noncomputable def chunk00425 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 74624 1408)
/-- Records 109056 through 109311 of the Edges file, in little-endian order. -/
noncomputable def chunk00426 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 76032 1408)
/-- Records 109312 through 109567 of the Edges file, in little-endian order. -/
noncomputable def chunk00427 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 77440 1408)
/-- Records 109568 through 109823 of the Edges file, in little-endian order. -/
noncomputable def chunk00428 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 78848 1408)
/-- Records 109824 through 110079 of the Edges file, in little-endian order. -/
noncomputable def chunk00429 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 80256 1408)
/-- Records 110080 through 110335 of the Edges file, in little-endian order. -/
noncomputable def chunk00430 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 81664 1408)
/-- Records 110336 through 110591 of the Edges file, in little-endian order. -/
noncomputable def chunk00431 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 83072 1408)
/-- Records 110592 through 110847 of the Edges file, in little-endian order. -/
noncomputable def chunk00432 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 84480 1408)
/-- Records 110848 through 111103 of the Edges file, in little-endian order. -/
noncomputable def chunk00433 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 85888 1408)
/-- Records 111104 through 111359 of the Edges file, in little-endian order. -/
noncomputable def chunk00434 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 87296 1408)
/-- Records 111360 through 111615 of the Edges file, in little-endian order. -/
noncomputable def chunk00435 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 88704 1408)
/-- Records 111616 through 111871 of the Edges file, in little-endian order. -/
noncomputable def chunk00436 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 90112 1408)
/-- Records 111872 through 112127 of the Edges file, in little-endian order. -/
noncomputable def chunk00437 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 91520 1408)
/-- Records 112128 through 112383 of the Edges file, in little-endian order. -/
noncomputable def chunk00438 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 92928 1408)
/-- Records 112384 through 112639 of the Edges file, in little-endian order. -/
noncomputable def chunk00439 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 94336 1408)
/-- Records 112640 through 112895 of the Edges file, in little-endian order. -/
noncomputable def chunk00440 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 95744 1408)
/-- Records 112896 through 113151 of the Edges file, in little-endian order. -/
noncomputable def chunk00441 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 97152 1408)
/-- Records 113152 through 113407 of the Edges file, in little-endian order. -/
noncomputable def chunk00442 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 98560 1408)
/-- Records 113408 through 113663 of the Edges file, in little-endian order. -/
noncomputable def chunk00443 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 99968 1408)
/-- Records 113664 through 113919 of the Edges file, in little-endian order. -/
noncomputable def chunk00444 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 101376 1408)
/-- Records 113920 through 114175 of the Edges file, in little-endian order. -/
noncomputable def chunk00445 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 102784 1408)
/-- Records 114176 through 114431 of the Edges file, in little-endian order. -/
noncomputable def chunk00446 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 104192 1408)
/-- Records 114432 through 114687 of the Edges file, in little-endian order. -/
noncomputable def chunk00447 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 105600 1408)
/-- Records 114688 through 114943 of the Edges file, in little-endian order. -/
noncomputable def chunk00448 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 107008 1408)
/-- Records 114944 through 115199 of the Edges file, in little-endian order. -/
noncomputable def chunk00449 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 108416 1408)
/-- Records 115200 through 115455 of the Edges file, in little-endian order. -/
noncomputable def chunk00450 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 109824 1408)
/-- Records 115456 through 115711 of the Edges file, in little-endian order. -/
noncomputable def chunk00451 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 111232 1408)
/-- Records 115712 through 115967 of the Edges file, in little-endian order. -/
noncomputable def chunk00452 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 112640 1408)
/-- Records 115968 through 116223 of the Edges file, in little-endian order. -/
noncomputable def chunk00453 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 114048 1408)
/-- Records 116224 through 116479 of the Edges file, in little-endian order. -/
noncomputable def chunk00454 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 115456 1408)
/-- Records 116480 through 116735 of the Edges file, in little-endian order. -/
noncomputable def chunk00455 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 116864 1408)
/-- Records 116736 through 116991 of the Edges file, in little-endian order. -/
noncomputable def chunk00456 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 118272 1408)
/-- Records 116992 through 117247 of the Edges file, in little-endian order. -/
noncomputable def chunk00457 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 119680 1408)
/-- Records 117248 through 117503 of the Edges file, in little-endian order. -/
noncomputable def chunk00458 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 121088 1408)
/-- Records 117504 through 117759 of the Edges file, in little-endian order. -/
noncomputable def chunk00459 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 122496 1408)
/-- Records 117760 through 118015 of the Edges file, in little-endian order. -/
noncomputable def chunk00460 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 123904 1408)
/-- Records 118016 through 118271 of the Edges file, in little-endian order. -/
noncomputable def chunk00461 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 125312 1408)
/-- Records 118272 through 118527 of the Edges file, in little-endian order. -/
noncomputable def chunk00462 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 126720 1408)
/-- Records 118528 through 118783 of the Edges file, in little-endian order. -/
noncomputable def chunk00463 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 128128 1408)
/-- Records 118784 through 119039 of the Edges file, in little-endian order. -/
noncomputable def chunk00464 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part004.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

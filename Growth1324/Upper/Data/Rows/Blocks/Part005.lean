module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 119040
to 142847 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 119040 through 119295 of the Edges file, in little-endian order. -/
noncomputable def chunk00465 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 0 1408)
/-- Records 119296 through 119551 of the Edges file, in little-endian order. -/
noncomputable def chunk00466 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 1408 1408)
/-- Records 119552 through 119807 of the Edges file, in little-endian order. -/
noncomputable def chunk00467 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 2816 1408)
/-- Records 119808 through 120063 of the Edges file, in little-endian order. -/
noncomputable def chunk00468 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 4224 1408)
/-- Records 120064 through 120319 of the Edges file, in little-endian order. -/
noncomputable def chunk00469 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 5632 1408)
/-- Records 120320 through 120575 of the Edges file, in little-endian order. -/
noncomputable def chunk00470 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 7040 1408)
/-- Records 120576 through 120831 of the Edges file, in little-endian order. -/
noncomputable def chunk00471 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 8448 1408)
/-- Records 120832 through 121087 of the Edges file, in little-endian order. -/
noncomputable def chunk00472 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 9856 1408)
/-- Records 121088 through 121343 of the Edges file, in little-endian order. -/
noncomputable def chunk00473 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 11264 1408)
/-- Records 121344 through 121599 of the Edges file, in little-endian order. -/
noncomputable def chunk00474 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 12672 1408)
/-- Records 121600 through 121855 of the Edges file, in little-endian order. -/
noncomputable def chunk00475 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 14080 1408)
/-- Records 121856 through 122111 of the Edges file, in little-endian order. -/
noncomputable def chunk00476 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 15488 1408)
/-- Records 122112 through 122367 of the Edges file, in little-endian order. -/
noncomputable def chunk00477 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 16896 1408)
/-- Records 122368 through 122623 of the Edges file, in little-endian order. -/
noncomputable def chunk00478 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 18304 1408)
/-- Records 122624 through 122879 of the Edges file, in little-endian order. -/
noncomputable def chunk00479 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 19712 1408)
/-- Records 122880 through 123135 of the Edges file, in little-endian order. -/
noncomputable def chunk00480 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 21120 1408)
/-- Records 123136 through 123391 of the Edges file, in little-endian order. -/
noncomputable def chunk00481 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 22528 1408)
/-- Records 123392 through 123647 of the Edges file, in little-endian order. -/
noncomputable def chunk00482 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 23936 1408)
/-- Records 123648 through 123903 of the Edges file, in little-endian order. -/
noncomputable def chunk00483 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 25344 1408)
/-- Records 123904 through 124159 of the Edges file, in little-endian order. -/
noncomputable def chunk00484 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 26752 1408)
/-- Records 124160 through 124415 of the Edges file, in little-endian order. -/
noncomputable def chunk00485 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 28160 1408)
/-- Records 124416 through 124671 of the Edges file, in little-endian order. -/
noncomputable def chunk00486 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 29568 1408)
/-- Records 124672 through 124927 of the Edges file, in little-endian order. -/
noncomputable def chunk00487 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 30976 1408)
/-- Records 124928 through 125183 of the Edges file, in little-endian order. -/
noncomputable def chunk00488 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 32384 1408)
/-- Records 125184 through 125439 of the Edges file, in little-endian order. -/
noncomputable def chunk00489 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 33792 1408)
/-- Records 125440 through 125695 of the Edges file, in little-endian order. -/
noncomputable def chunk00490 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 35200 1408)
/-- Records 125696 through 125951 of the Edges file, in little-endian order. -/
noncomputable def chunk00491 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 36608 1408)
/-- Records 125952 through 126207 of the Edges file, in little-endian order. -/
noncomputable def chunk00492 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 38016 1408)
/-- Records 126208 through 126463 of the Edges file, in little-endian order. -/
noncomputable def chunk00493 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 39424 1408)
/-- Records 126464 through 126719 of the Edges file, in little-endian order. -/
noncomputable def chunk00494 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 40832 1408)
/-- Records 126720 through 126975 of the Edges file, in little-endian order. -/
noncomputable def chunk00495 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 42240 1408)
/-- Records 126976 through 127231 of the Edges file, in little-endian order. -/
noncomputable def chunk00496 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 43648 1408)
/-- Records 127232 through 127487 of the Edges file, in little-endian order. -/
noncomputable def chunk00497 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 45056 1408)
/-- Records 127488 through 127743 of the Edges file, in little-endian order. -/
noncomputable def chunk00498 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 46464 1408)
/-- Records 127744 through 127999 of the Edges file, in little-endian order. -/
noncomputable def chunk00499 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 47872 1408)
/-- Records 128000 through 128255 of the Edges file, in little-endian order. -/
noncomputable def chunk00500 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 49280 1408)
/-- Records 128256 through 128511 of the Edges file, in little-endian order. -/
noncomputable def chunk00501 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 50688 1408)
/-- Records 128512 through 128767 of the Edges file, in little-endian order. -/
noncomputable def chunk00502 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 52096 1408)
/-- Records 128768 through 129023 of the Edges file, in little-endian order. -/
noncomputable def chunk00503 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 53504 1408)
/-- Records 129024 through 129279 of the Edges file, in little-endian order. -/
noncomputable def chunk00504 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 54912 1408)
/-- Records 129280 through 129535 of the Edges file, in little-endian order. -/
noncomputable def chunk00505 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 56320 1408)
/-- Records 129536 through 129791 of the Edges file, in little-endian order. -/
noncomputable def chunk00506 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 57728 1408)
/-- Records 129792 through 130047 of the Edges file, in little-endian order. -/
noncomputable def chunk00507 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 59136 1408)
/-- Records 130048 through 130303 of the Edges file, in little-endian order. -/
noncomputable def chunk00508 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 60544 1408)
/-- Records 130304 through 130559 of the Edges file, in little-endian order. -/
noncomputable def chunk00509 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 61952 1408)
/-- Records 130560 through 130815 of the Edges file, in little-endian order. -/
noncomputable def chunk00510 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 63360 1408)
/-- Records 130816 through 131071 of the Edges file, in little-endian order. -/
noncomputable def chunk00511 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 64768 1408)
/-- Records 131072 through 131327 of the Edges file, in little-endian order. -/
noncomputable def chunk00512 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 66176 1408)
/-- Records 131328 through 131583 of the Edges file, in little-endian order. -/
noncomputable def chunk00513 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 67584 1408)
/-- Records 131584 through 131839 of the Edges file, in little-endian order. -/
noncomputable def chunk00514 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 68992 1408)
/-- Records 131840 through 132095 of the Edges file, in little-endian order. -/
noncomputable def chunk00515 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 70400 1408)
/-- Records 132096 through 132351 of the Edges file, in little-endian order. -/
noncomputable def chunk00516 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 71808 1408)
/-- Records 132352 through 132607 of the Edges file, in little-endian order. -/
noncomputable def chunk00517 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 73216 1408)
/-- Records 132608 through 132863 of the Edges file, in little-endian order. -/
noncomputable def chunk00518 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 74624 1408)
/-- Records 132864 through 133119 of the Edges file, in little-endian order. -/
noncomputable def chunk00519 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 76032 1408)
/-- Records 133120 through 133375 of the Edges file, in little-endian order. -/
noncomputable def chunk00520 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 77440 1408)
/-- Records 133376 through 133631 of the Edges file, in little-endian order. -/
noncomputable def chunk00521 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 78848 1408)
/-- Records 133632 through 133887 of the Edges file, in little-endian order. -/
noncomputable def chunk00522 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 80256 1408)
/-- Records 133888 through 134143 of the Edges file, in little-endian order. -/
noncomputable def chunk00523 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 81664 1408)
/-- Records 134144 through 134399 of the Edges file, in little-endian order. -/
noncomputable def chunk00524 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 83072 1408)
/-- Records 134400 through 134655 of the Edges file, in little-endian order. -/
noncomputable def chunk00525 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 84480 1408)
/-- Records 134656 through 134911 of the Edges file, in little-endian order. -/
noncomputable def chunk00526 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 85888 1408)
/-- Records 134912 through 135167 of the Edges file, in little-endian order. -/
noncomputable def chunk00527 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 87296 1408)
/-- Records 135168 through 135423 of the Edges file, in little-endian order. -/
noncomputable def chunk00528 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 88704 1408)
/-- Records 135424 through 135679 of the Edges file, in little-endian order. -/
noncomputable def chunk00529 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 90112 1408)
/-- Records 135680 through 135935 of the Edges file, in little-endian order. -/
noncomputable def chunk00530 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 91520 1408)
/-- Records 135936 through 136191 of the Edges file, in little-endian order. -/
noncomputable def chunk00531 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 92928 1408)
/-- Records 136192 through 136447 of the Edges file, in little-endian order. -/
noncomputable def chunk00532 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 94336 1408)
/-- Records 136448 through 136703 of the Edges file, in little-endian order. -/
noncomputable def chunk00533 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 95744 1408)
/-- Records 136704 through 136959 of the Edges file, in little-endian order. -/
noncomputable def chunk00534 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 97152 1408)
/-- Records 136960 through 137215 of the Edges file, in little-endian order. -/
noncomputable def chunk00535 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 98560 1408)
/-- Records 137216 through 137471 of the Edges file, in little-endian order. -/
noncomputable def chunk00536 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 99968 1408)
/-- Records 137472 through 137727 of the Edges file, in little-endian order. -/
noncomputable def chunk00537 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 101376 1408)
/-- Records 137728 through 137983 of the Edges file, in little-endian order. -/
noncomputable def chunk00538 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 102784 1408)
/-- Records 137984 through 138239 of the Edges file, in little-endian order. -/
noncomputable def chunk00539 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 104192 1408)
/-- Records 138240 through 138495 of the Edges file, in little-endian order. -/
noncomputable def chunk00540 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 105600 1408)
/-- Records 138496 through 138751 of the Edges file, in little-endian order. -/
noncomputable def chunk00541 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 107008 1408)
/-- Records 138752 through 139007 of the Edges file, in little-endian order. -/
noncomputable def chunk00542 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 108416 1408)
/-- Records 139008 through 139263 of the Edges file, in little-endian order. -/
noncomputable def chunk00543 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 109824 1408)
/-- Records 139264 through 139519 of the Edges file, in little-endian order. -/
noncomputable def chunk00544 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 111232 1408)
/-- Records 139520 through 139775 of the Edges file, in little-endian order. -/
noncomputable def chunk00545 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 112640 1408)
/-- Records 139776 through 140031 of the Edges file, in little-endian order. -/
noncomputable def chunk00546 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 114048 1408)
/-- Records 140032 through 140287 of the Edges file, in little-endian order. -/
noncomputable def chunk00547 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 115456 1408)
/-- Records 140288 through 140543 of the Edges file, in little-endian order. -/
noncomputable def chunk00548 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 116864 1408)
/-- Records 140544 through 140799 of the Edges file, in little-endian order. -/
noncomputable def chunk00549 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 118272 1408)
/-- Records 140800 through 141055 of the Edges file, in little-endian order. -/
noncomputable def chunk00550 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 119680 1408)
/-- Records 141056 through 141311 of the Edges file, in little-endian order. -/
noncomputable def chunk00551 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 121088 1408)
/-- Records 141312 through 141567 of the Edges file, in little-endian order. -/
noncomputable def chunk00552 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 122496 1408)
/-- Records 141568 through 141823 of the Edges file, in little-endian order. -/
noncomputable def chunk00553 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 123904 1408)
/-- Records 141824 through 142079 of the Edges file, in little-endian order. -/
noncomputable def chunk00554 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 125312 1408)
/-- Records 142080 through 142335 of the Edges file, in little-endian order. -/
noncomputable def chunk00555 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 126720 1408)
/-- Records 142336 through 142591 of the Edges file, in little-endian order. -/
noncomputable def chunk00556 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 128128 1408)
/-- Records 142592 through 142847 of the Edges file, in little-endian order. -/
noncomputable def chunk00557 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part005.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

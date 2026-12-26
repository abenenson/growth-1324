module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 142848
to 166655 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 142848 through 143103 of the Edges file, in little-endian order. -/
noncomputable def chunk00558 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 0 1408)
/-- Records 143104 through 143359 of the Edges file, in little-endian order. -/
noncomputable def chunk00559 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 1408 1408)
/-- Records 143360 through 143615 of the Edges file, in little-endian order. -/
noncomputable def chunk00560 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 2816 1408)
/-- Records 143616 through 143871 of the Edges file, in little-endian order. -/
noncomputable def chunk00561 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 4224 1408)
/-- Records 143872 through 144127 of the Edges file, in little-endian order. -/
noncomputable def chunk00562 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 5632 1408)
/-- Records 144128 through 144383 of the Edges file, in little-endian order. -/
noncomputable def chunk00563 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 7040 1408)
/-- Records 144384 through 144639 of the Edges file, in little-endian order. -/
noncomputable def chunk00564 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 8448 1408)
/-- Records 144640 through 144895 of the Edges file, in little-endian order. -/
noncomputable def chunk00565 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 9856 1408)
/-- Records 144896 through 145151 of the Edges file, in little-endian order. -/
noncomputable def chunk00566 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 11264 1408)
/-- Records 145152 through 145407 of the Edges file, in little-endian order. -/
noncomputable def chunk00567 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 12672 1408)
/-- Records 145408 through 145663 of the Edges file, in little-endian order. -/
noncomputable def chunk00568 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 14080 1408)
/-- Records 145664 through 145919 of the Edges file, in little-endian order. -/
noncomputable def chunk00569 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 15488 1408)
/-- Records 145920 through 146175 of the Edges file, in little-endian order. -/
noncomputable def chunk00570 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 16896 1408)
/-- Records 146176 through 146431 of the Edges file, in little-endian order. -/
noncomputable def chunk00571 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 18304 1408)
/-- Records 146432 through 146687 of the Edges file, in little-endian order. -/
noncomputable def chunk00572 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 19712 1408)
/-- Records 146688 through 146943 of the Edges file, in little-endian order. -/
noncomputable def chunk00573 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 21120 1408)
/-- Records 146944 through 147199 of the Edges file, in little-endian order. -/
noncomputable def chunk00574 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 22528 1408)
/-- Records 147200 through 147455 of the Edges file, in little-endian order. -/
noncomputable def chunk00575 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 23936 1408)
/-- Records 147456 through 147711 of the Edges file, in little-endian order. -/
noncomputable def chunk00576 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 25344 1408)
/-- Records 147712 through 147967 of the Edges file, in little-endian order. -/
noncomputable def chunk00577 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 26752 1408)
/-- Records 147968 through 148223 of the Edges file, in little-endian order. -/
noncomputable def chunk00578 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 28160 1408)
/-- Records 148224 through 148479 of the Edges file, in little-endian order. -/
noncomputable def chunk00579 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 29568 1408)
/-- Records 148480 through 148735 of the Edges file, in little-endian order. -/
noncomputable def chunk00580 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 30976 1408)
/-- Records 148736 through 148991 of the Edges file, in little-endian order. -/
noncomputable def chunk00581 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 32384 1408)
/-- Records 148992 through 149247 of the Edges file, in little-endian order. -/
noncomputable def chunk00582 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 33792 1408)
/-- Records 149248 through 149503 of the Edges file, in little-endian order. -/
noncomputable def chunk00583 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 35200 1408)
/-- Records 149504 through 149759 of the Edges file, in little-endian order. -/
noncomputable def chunk00584 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 36608 1408)
/-- Records 149760 through 150015 of the Edges file, in little-endian order. -/
noncomputable def chunk00585 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 38016 1408)
/-- Records 150016 through 150271 of the Edges file, in little-endian order. -/
noncomputable def chunk00586 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 39424 1408)
/-- Records 150272 through 150527 of the Edges file, in little-endian order. -/
noncomputable def chunk00587 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 40832 1408)
/-- Records 150528 through 150783 of the Edges file, in little-endian order. -/
noncomputable def chunk00588 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 42240 1408)
/-- Records 150784 through 151039 of the Edges file, in little-endian order. -/
noncomputable def chunk00589 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 43648 1408)
/-- Records 151040 through 151295 of the Edges file, in little-endian order. -/
noncomputable def chunk00590 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 45056 1408)
/-- Records 151296 through 151551 of the Edges file, in little-endian order. -/
noncomputable def chunk00591 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 46464 1408)
/-- Records 151552 through 151807 of the Edges file, in little-endian order. -/
noncomputable def chunk00592 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 47872 1408)
/-- Records 151808 through 152063 of the Edges file, in little-endian order. -/
noncomputable def chunk00593 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 49280 1408)
/-- Records 152064 through 152319 of the Edges file, in little-endian order. -/
noncomputable def chunk00594 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 50688 1408)
/-- Records 152320 through 152575 of the Edges file, in little-endian order. -/
noncomputable def chunk00595 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 52096 1408)
/-- Records 152576 through 152831 of the Edges file, in little-endian order. -/
noncomputable def chunk00596 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 53504 1408)
/-- Records 152832 through 153087 of the Edges file, in little-endian order. -/
noncomputable def chunk00597 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 54912 1408)
/-- Records 153088 through 153343 of the Edges file, in little-endian order. -/
noncomputable def chunk00598 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 56320 1408)
/-- Records 153344 through 153599 of the Edges file, in little-endian order. -/
noncomputable def chunk00599 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 57728 1408)
/-- Records 153600 through 153855 of the Edges file, in little-endian order. -/
noncomputable def chunk00600 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 59136 1408)
/-- Records 153856 through 154111 of the Edges file, in little-endian order. -/
noncomputable def chunk00601 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 60544 1408)
/-- Records 154112 through 154367 of the Edges file, in little-endian order. -/
noncomputable def chunk00602 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 61952 1408)
/-- Records 154368 through 154623 of the Edges file, in little-endian order. -/
noncomputable def chunk00603 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 63360 1408)
/-- Records 154624 through 154879 of the Edges file, in little-endian order. -/
noncomputable def chunk00604 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 64768 1408)
/-- Records 154880 through 155135 of the Edges file, in little-endian order. -/
noncomputable def chunk00605 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 66176 1408)
/-- Records 155136 through 155391 of the Edges file, in little-endian order. -/
noncomputable def chunk00606 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 67584 1408)
/-- Records 155392 through 155647 of the Edges file, in little-endian order. -/
noncomputable def chunk00607 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 68992 1408)
/-- Records 155648 through 155903 of the Edges file, in little-endian order. -/
noncomputable def chunk00608 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 70400 1408)
/-- Records 155904 through 156159 of the Edges file, in little-endian order. -/
noncomputable def chunk00609 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 71808 1408)
/-- Records 156160 through 156415 of the Edges file, in little-endian order. -/
noncomputable def chunk00610 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 73216 1408)
/-- Records 156416 through 156671 of the Edges file, in little-endian order. -/
noncomputable def chunk00611 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 74624 1408)
/-- Records 156672 through 156927 of the Edges file, in little-endian order. -/
noncomputable def chunk00612 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 76032 1408)
/-- Records 156928 through 157183 of the Edges file, in little-endian order. -/
noncomputable def chunk00613 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 77440 1408)
/-- Records 157184 through 157439 of the Edges file, in little-endian order. -/
noncomputable def chunk00614 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 78848 1408)
/-- Records 157440 through 157695 of the Edges file, in little-endian order. -/
noncomputable def chunk00615 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 80256 1408)
/-- Records 157696 through 157951 of the Edges file, in little-endian order. -/
noncomputable def chunk00616 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 81664 1408)
/-- Records 157952 through 158207 of the Edges file, in little-endian order. -/
noncomputable def chunk00617 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 83072 1408)
/-- Records 158208 through 158463 of the Edges file, in little-endian order. -/
noncomputable def chunk00618 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 84480 1408)
/-- Records 158464 through 158719 of the Edges file, in little-endian order. -/
noncomputable def chunk00619 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 85888 1408)
/-- Records 158720 through 158975 of the Edges file, in little-endian order. -/
noncomputable def chunk00620 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 87296 1408)
/-- Records 158976 through 159231 of the Edges file, in little-endian order. -/
noncomputable def chunk00621 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 88704 1408)
/-- Records 159232 through 159487 of the Edges file, in little-endian order. -/
noncomputable def chunk00622 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 90112 1408)
/-- Records 159488 through 159743 of the Edges file, in little-endian order. -/
noncomputable def chunk00623 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 91520 1408)
/-- Records 159744 through 159999 of the Edges file, in little-endian order. -/
noncomputable def chunk00624 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 92928 1408)
/-- Records 160000 through 160255 of the Edges file, in little-endian order. -/
noncomputable def chunk00625 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 94336 1408)
/-- Records 160256 through 160511 of the Edges file, in little-endian order. -/
noncomputable def chunk00626 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 95744 1408)
/-- Records 160512 through 160767 of the Edges file, in little-endian order. -/
noncomputable def chunk00627 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 97152 1408)
/-- Records 160768 through 161023 of the Edges file, in little-endian order. -/
noncomputable def chunk00628 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 98560 1408)
/-- Records 161024 through 161279 of the Edges file, in little-endian order. -/
noncomputable def chunk00629 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 99968 1408)
/-- Records 161280 through 161535 of the Edges file, in little-endian order. -/
noncomputable def chunk00630 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 101376 1408)
/-- Records 161536 through 161791 of the Edges file, in little-endian order. -/
noncomputable def chunk00631 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 102784 1408)
/-- Records 161792 through 162047 of the Edges file, in little-endian order. -/
noncomputable def chunk00632 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 104192 1408)
/-- Records 162048 through 162303 of the Edges file, in little-endian order. -/
noncomputable def chunk00633 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 105600 1408)
/-- Records 162304 through 162559 of the Edges file, in little-endian order. -/
noncomputable def chunk00634 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 107008 1408)
/-- Records 162560 through 162815 of the Edges file, in little-endian order. -/
noncomputable def chunk00635 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 108416 1408)
/-- Records 162816 through 163071 of the Edges file, in little-endian order. -/
noncomputable def chunk00636 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 109824 1408)
/-- Records 163072 through 163327 of the Edges file, in little-endian order. -/
noncomputable def chunk00637 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 111232 1408)
/-- Records 163328 through 163583 of the Edges file, in little-endian order. -/
noncomputable def chunk00638 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 112640 1408)
/-- Records 163584 through 163839 of the Edges file, in little-endian order. -/
noncomputable def chunk00639 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 114048 1408)
/-- Records 163840 through 164095 of the Edges file, in little-endian order. -/
noncomputable def chunk00640 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 115456 1408)
/-- Records 164096 through 164351 of the Edges file, in little-endian order. -/
noncomputable def chunk00641 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 116864 1408)
/-- Records 164352 through 164607 of the Edges file, in little-endian order. -/
noncomputable def chunk00642 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 118272 1408)
/-- Records 164608 through 164863 of the Edges file, in little-endian order. -/
noncomputable def chunk00643 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 119680 1408)
/-- Records 164864 through 165119 of the Edges file, in little-endian order. -/
noncomputable def chunk00644 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 121088 1408)
/-- Records 165120 through 165375 of the Edges file, in little-endian order. -/
noncomputable def chunk00645 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 122496 1408)
/-- Records 165376 through 165631 of the Edges file, in little-endian order. -/
noncomputable def chunk00646 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 123904 1408)
/-- Records 165632 through 165887 of the Edges file, in little-endian order. -/
noncomputable def chunk00647 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 125312 1408)
/-- Records 165888 through 166143 of the Edges file, in little-endian order. -/
noncomputable def chunk00648 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 126720 1408)
/-- Records 166144 through 166399 of the Edges file, in little-endian order. -/
noncomputable def chunk00649 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 128128 1408)
/-- Records 166400 through 166655 of the Edges file, in little-endian order. -/
noncomputable def chunk00650 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part006.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

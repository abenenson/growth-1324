module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 38400 to 43199 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 38400 through 38463 of the Copies file, in little-endian order. -/
noncomputable def chunk00600 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 0 1728)
/-- Records 38464 through 38527 of the Copies file, in little-endian order. -/
noncomputable def chunk00601 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 1728 1728)
/-- Records 38528 through 38591 of the Copies file, in little-endian order. -/
noncomputable def chunk00602 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 3456 1728)
/-- Records 38592 through 38655 of the Copies file, in little-endian order. -/
noncomputable def chunk00603 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 5184 1728)
/-- Records 38656 through 38719 of the Copies file, in little-endian order. -/
noncomputable def chunk00604 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 6912 1728)
/-- Records 38720 through 38783 of the Copies file, in little-endian order. -/
noncomputable def chunk00605 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 8640 1728)
/-- Records 38784 through 38847 of the Copies file, in little-endian order. -/
noncomputable def chunk00606 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 10368 1728)
/-- Records 38848 through 38911 of the Copies file, in little-endian order. -/
noncomputable def chunk00607 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 12096 1728)
/-- Records 38912 through 38975 of the Copies file, in little-endian order. -/
noncomputable def chunk00608 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 13824 1728)
/-- Records 38976 through 39039 of the Copies file, in little-endian order. -/
noncomputable def chunk00609 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 15552 1728)
/-- Records 39040 through 39103 of the Copies file, in little-endian order. -/
noncomputable def chunk00610 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 17280 1728)
/-- Records 39104 through 39167 of the Copies file, in little-endian order. -/
noncomputable def chunk00611 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 19008 1728)
/-- Records 39168 through 39231 of the Copies file, in little-endian order. -/
noncomputable def chunk00612 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 20736 1728)
/-- Records 39232 through 39295 of the Copies file, in little-endian order. -/
noncomputable def chunk00613 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 22464 1728)
/-- Records 39296 through 39359 of the Copies file, in little-endian order. -/
noncomputable def chunk00614 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 24192 1728)
/-- Records 39360 through 39423 of the Copies file, in little-endian order. -/
noncomputable def chunk00615 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 25920 1728)
/-- Records 39424 through 39487 of the Copies file, in little-endian order. -/
noncomputable def chunk00616 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 27648 1728)
/-- Records 39488 through 39551 of the Copies file, in little-endian order. -/
noncomputable def chunk00617 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 29376 1728)
/-- Records 39552 through 39615 of the Copies file, in little-endian order. -/
noncomputable def chunk00618 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 31104 1728)
/-- Records 39616 through 39679 of the Copies file, in little-endian order. -/
noncomputable def chunk00619 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 32832 1728)
/-- Records 39680 through 39743 of the Copies file, in little-endian order. -/
noncomputable def chunk00620 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 34560 1728)
/-- Records 39744 through 39807 of the Copies file, in little-endian order. -/
noncomputable def chunk00621 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 36288 1728)
/-- Records 39808 through 39871 of the Copies file, in little-endian order. -/
noncomputable def chunk00622 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 38016 1728)
/-- Records 39872 through 39935 of the Copies file, in little-endian order. -/
noncomputable def chunk00623 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 39744 1728)
/-- Records 39936 through 39999 of the Copies file, in little-endian order. -/
noncomputable def chunk00624 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 41472 1728)
/-- Records 40000 through 40063 of the Copies file, in little-endian order. -/
noncomputable def chunk00625 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 43200 1728)
/-- Records 40064 through 40127 of the Copies file, in little-endian order. -/
noncomputable def chunk00626 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 44928 1728)
/-- Records 40128 through 40191 of the Copies file, in little-endian order. -/
noncomputable def chunk00627 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 46656 1728)
/-- Records 40192 through 40255 of the Copies file, in little-endian order. -/
noncomputable def chunk00628 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 48384 1728)
/-- Records 40256 through 40319 of the Copies file, in little-endian order. -/
noncomputable def chunk00629 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 50112 1728)
/-- Records 40320 through 40383 of the Copies file, in little-endian order. -/
noncomputable def chunk00630 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 51840 1728)
/-- Records 40384 through 40447 of the Copies file, in little-endian order. -/
noncomputable def chunk00631 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 53568 1728)
/-- Records 40448 through 40511 of the Copies file, in little-endian order. -/
noncomputable def chunk00632 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 55296 1728)
/-- Records 40512 through 40575 of the Copies file, in little-endian order. -/
noncomputable def chunk00633 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 57024 1728)
/-- Records 40576 through 40639 of the Copies file, in little-endian order. -/
noncomputable def chunk00634 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 58752 1728)
/-- Records 40640 through 40703 of the Copies file, in little-endian order. -/
noncomputable def chunk00635 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 60480 1728)
/-- Records 40704 through 40767 of the Copies file, in little-endian order. -/
noncomputable def chunk00636 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 62208 1728)
/-- Records 40768 through 40831 of the Copies file, in little-endian order. -/
noncomputable def chunk00637 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 63936 1728)
/-- Records 40832 through 40895 of the Copies file, in little-endian order. -/
noncomputable def chunk00638 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 65664 1728)
/-- Records 40896 through 40959 of the Copies file, in little-endian order. -/
noncomputable def chunk00639 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 67392 1728)
/-- Records 40960 through 41023 of the Copies file, in little-endian order. -/
noncomputable def chunk00640 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 69120 1728)
/-- Records 41024 through 41087 of the Copies file, in little-endian order. -/
noncomputable def chunk00641 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 70848 1728)
/-- Records 41088 through 41151 of the Copies file, in little-endian order. -/
noncomputable def chunk00642 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 72576 1728)
/-- Records 41152 through 41215 of the Copies file, in little-endian order. -/
noncomputable def chunk00643 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 74304 1728)
/-- Records 41216 through 41279 of the Copies file, in little-endian order. -/
noncomputable def chunk00644 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 76032 1728)
/-- Records 41280 through 41343 of the Copies file, in little-endian order. -/
noncomputable def chunk00645 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 77760 1728)
/-- Records 41344 through 41407 of the Copies file, in little-endian order. -/
noncomputable def chunk00646 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 79488 1728)
/-- Records 41408 through 41471 of the Copies file, in little-endian order. -/
noncomputable def chunk00647 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 81216 1728)
/-- Records 41472 through 41535 of the Copies file, in little-endian order. -/
noncomputable def chunk00648 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 82944 1728)
/-- Records 41536 through 41599 of the Copies file, in little-endian order. -/
noncomputable def chunk00649 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 84672 1728)
/-- Records 41600 through 41663 of the Copies file, in little-endian order. -/
noncomputable def chunk00650 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 86400 1728)
/-- Records 41664 through 41727 of the Copies file, in little-endian order. -/
noncomputable def chunk00651 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 88128 1728)
/-- Records 41728 through 41791 of the Copies file, in little-endian order. -/
noncomputable def chunk00652 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 89856 1728)
/-- Records 41792 through 41855 of the Copies file, in little-endian order. -/
noncomputable def chunk00653 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 91584 1728)
/-- Records 41856 through 41919 of the Copies file, in little-endian order. -/
noncomputable def chunk00654 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 93312 1728)
/-- Records 41920 through 41983 of the Copies file, in little-endian order. -/
noncomputable def chunk00655 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 95040 1728)
/-- Records 41984 through 42047 of the Copies file, in little-endian order. -/
noncomputable def chunk00656 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 96768 1728)
/-- Records 42048 through 42111 of the Copies file, in little-endian order. -/
noncomputable def chunk00657 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 98496 1728)
/-- Records 42112 through 42175 of the Copies file, in little-endian order. -/
noncomputable def chunk00658 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 100224 1728)
/-- Records 42176 through 42239 of the Copies file, in little-endian order. -/
noncomputable def chunk00659 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 101952 1728)
/-- Records 42240 through 42303 of the Copies file, in little-endian order. -/
noncomputable def chunk00660 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 103680 1728)
/-- Records 42304 through 42367 of the Copies file, in little-endian order. -/
noncomputable def chunk00661 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 105408 1728)
/-- Records 42368 through 42431 of the Copies file, in little-endian order. -/
noncomputable def chunk00662 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 107136 1728)
/-- Records 42432 through 42495 of the Copies file, in little-endian order. -/
noncomputable def chunk00663 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 108864 1728)
/-- Records 42496 through 42559 of the Copies file, in little-endian order. -/
noncomputable def chunk00664 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 110592 1728)
/-- Records 42560 through 42623 of the Copies file, in little-endian order. -/
noncomputable def chunk00665 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 112320 1728)
/-- Records 42624 through 42687 of the Copies file, in little-endian order. -/
noncomputable def chunk00666 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 114048 1728)
/-- Records 42688 through 42751 of the Copies file, in little-endian order. -/
noncomputable def chunk00667 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 115776 1728)
/-- Records 42752 through 42815 of the Copies file, in little-endian order. -/
noncomputable def chunk00668 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 117504 1728)
/-- Records 42816 through 42879 of the Copies file, in little-endian order. -/
noncomputable def chunk00669 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 119232 1728)
/-- Records 42880 through 42943 of the Copies file, in little-endian order. -/
noncomputable def chunk00670 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 120960 1728)
/-- Records 42944 through 43007 of the Copies file, in little-endian order. -/
noncomputable def chunk00671 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 122688 1728)
/-- Records 43008 through 43071 of the Copies file, in little-endian order. -/
noncomputable def chunk00672 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 124416 1728)
/-- Records 43072 through 43135 of the Copies file, in little-endian order. -/
noncomputable def chunk00673 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 126144 1728)
/-- Records 43136 through 43199 of the Copies file, in little-endian order. -/
noncomputable def chunk00674 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part008.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 43200 to 47999 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 43200 through 43263 of the Copies file, in little-endian order. -/
noncomputable def chunk00675 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 0 1728)
/-- Records 43264 through 43327 of the Copies file, in little-endian order. -/
noncomputable def chunk00676 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 1728 1728)
/-- Records 43328 through 43391 of the Copies file, in little-endian order. -/
noncomputable def chunk00677 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 3456 1728)
/-- Records 43392 through 43455 of the Copies file, in little-endian order. -/
noncomputable def chunk00678 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 5184 1728)
/-- Records 43456 through 43519 of the Copies file, in little-endian order. -/
noncomputable def chunk00679 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 6912 1728)
/-- Records 43520 through 43583 of the Copies file, in little-endian order. -/
noncomputable def chunk00680 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 8640 1728)
/-- Records 43584 through 43647 of the Copies file, in little-endian order. -/
noncomputable def chunk00681 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 10368 1728)
/-- Records 43648 through 43711 of the Copies file, in little-endian order. -/
noncomputable def chunk00682 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 12096 1728)
/-- Records 43712 through 43775 of the Copies file, in little-endian order. -/
noncomputable def chunk00683 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 13824 1728)
/-- Records 43776 through 43839 of the Copies file, in little-endian order. -/
noncomputable def chunk00684 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 15552 1728)
/-- Records 43840 through 43903 of the Copies file, in little-endian order. -/
noncomputable def chunk00685 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 17280 1728)
/-- Records 43904 through 43967 of the Copies file, in little-endian order. -/
noncomputable def chunk00686 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 19008 1728)
/-- Records 43968 through 44031 of the Copies file, in little-endian order. -/
noncomputable def chunk00687 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 20736 1728)
/-- Records 44032 through 44095 of the Copies file, in little-endian order. -/
noncomputable def chunk00688 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 22464 1728)
/-- Records 44096 through 44159 of the Copies file, in little-endian order. -/
noncomputable def chunk00689 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 24192 1728)
/-- Records 44160 through 44223 of the Copies file, in little-endian order. -/
noncomputable def chunk00690 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 25920 1728)
/-- Records 44224 through 44287 of the Copies file, in little-endian order. -/
noncomputable def chunk00691 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 27648 1728)
/-- Records 44288 through 44351 of the Copies file, in little-endian order. -/
noncomputable def chunk00692 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 29376 1728)
/-- Records 44352 through 44415 of the Copies file, in little-endian order. -/
noncomputable def chunk00693 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 31104 1728)
/-- Records 44416 through 44479 of the Copies file, in little-endian order. -/
noncomputable def chunk00694 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 32832 1728)
/-- Records 44480 through 44543 of the Copies file, in little-endian order. -/
noncomputable def chunk00695 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 34560 1728)
/-- Records 44544 through 44607 of the Copies file, in little-endian order. -/
noncomputable def chunk00696 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 36288 1728)
/-- Records 44608 through 44671 of the Copies file, in little-endian order. -/
noncomputable def chunk00697 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 38016 1728)
/-- Records 44672 through 44735 of the Copies file, in little-endian order. -/
noncomputable def chunk00698 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 39744 1728)
/-- Records 44736 through 44799 of the Copies file, in little-endian order. -/
noncomputable def chunk00699 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 41472 1728)
/-- Records 44800 through 44863 of the Copies file, in little-endian order. -/
noncomputable def chunk00700 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 43200 1728)
/-- Records 44864 through 44927 of the Copies file, in little-endian order. -/
noncomputable def chunk00701 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 44928 1728)
/-- Records 44928 through 44991 of the Copies file, in little-endian order. -/
noncomputable def chunk00702 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 46656 1728)
/-- Records 44992 through 45055 of the Copies file, in little-endian order. -/
noncomputable def chunk00703 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 48384 1728)
/-- Records 45056 through 45119 of the Copies file, in little-endian order. -/
noncomputable def chunk00704 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 50112 1728)
/-- Records 45120 through 45183 of the Copies file, in little-endian order. -/
noncomputable def chunk00705 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 51840 1728)
/-- Records 45184 through 45247 of the Copies file, in little-endian order. -/
noncomputable def chunk00706 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 53568 1728)
/-- Records 45248 through 45311 of the Copies file, in little-endian order. -/
noncomputable def chunk00707 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 55296 1728)
/-- Records 45312 through 45375 of the Copies file, in little-endian order. -/
noncomputable def chunk00708 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 57024 1728)
/-- Records 45376 through 45439 of the Copies file, in little-endian order. -/
noncomputable def chunk00709 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 58752 1728)
/-- Records 45440 through 45503 of the Copies file, in little-endian order. -/
noncomputable def chunk00710 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 60480 1728)
/-- Records 45504 through 45567 of the Copies file, in little-endian order. -/
noncomputable def chunk00711 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 62208 1728)
/-- Records 45568 through 45631 of the Copies file, in little-endian order. -/
noncomputable def chunk00712 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 63936 1728)
/-- Records 45632 through 45695 of the Copies file, in little-endian order. -/
noncomputable def chunk00713 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 65664 1728)
/-- Records 45696 through 45759 of the Copies file, in little-endian order. -/
noncomputable def chunk00714 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 67392 1728)
/-- Records 45760 through 45823 of the Copies file, in little-endian order. -/
noncomputable def chunk00715 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 69120 1728)
/-- Records 45824 through 45887 of the Copies file, in little-endian order. -/
noncomputable def chunk00716 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 70848 1728)
/-- Records 45888 through 45951 of the Copies file, in little-endian order. -/
noncomputable def chunk00717 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 72576 1728)
/-- Records 45952 through 46015 of the Copies file, in little-endian order. -/
noncomputable def chunk00718 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 74304 1728)
/-- Records 46016 through 46079 of the Copies file, in little-endian order. -/
noncomputable def chunk00719 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 76032 1728)
/-- Records 46080 through 46143 of the Copies file, in little-endian order. -/
noncomputable def chunk00720 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 77760 1728)
/-- Records 46144 through 46207 of the Copies file, in little-endian order. -/
noncomputable def chunk00721 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 79488 1728)
/-- Records 46208 through 46271 of the Copies file, in little-endian order. -/
noncomputable def chunk00722 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 81216 1728)
/-- Records 46272 through 46335 of the Copies file, in little-endian order. -/
noncomputable def chunk00723 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 82944 1728)
/-- Records 46336 through 46399 of the Copies file, in little-endian order. -/
noncomputable def chunk00724 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 84672 1728)
/-- Records 46400 through 46463 of the Copies file, in little-endian order. -/
noncomputable def chunk00725 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 86400 1728)
/-- Records 46464 through 46527 of the Copies file, in little-endian order. -/
noncomputable def chunk00726 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 88128 1728)
/-- Records 46528 through 46591 of the Copies file, in little-endian order. -/
noncomputable def chunk00727 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 89856 1728)
/-- Records 46592 through 46655 of the Copies file, in little-endian order. -/
noncomputable def chunk00728 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 91584 1728)
/-- Records 46656 through 46719 of the Copies file, in little-endian order. -/
noncomputable def chunk00729 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 93312 1728)
/-- Records 46720 through 46783 of the Copies file, in little-endian order. -/
noncomputable def chunk00730 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 95040 1728)
/-- Records 46784 through 46847 of the Copies file, in little-endian order. -/
noncomputable def chunk00731 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 96768 1728)
/-- Records 46848 through 46911 of the Copies file, in little-endian order. -/
noncomputable def chunk00732 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 98496 1728)
/-- Records 46912 through 46975 of the Copies file, in little-endian order. -/
noncomputable def chunk00733 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 100224 1728)
/-- Records 46976 through 47039 of the Copies file, in little-endian order. -/
noncomputable def chunk00734 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 101952 1728)
/-- Records 47040 through 47103 of the Copies file, in little-endian order. -/
noncomputable def chunk00735 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 103680 1728)
/-- Records 47104 through 47167 of the Copies file, in little-endian order. -/
noncomputable def chunk00736 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 105408 1728)
/-- Records 47168 through 47231 of the Copies file, in little-endian order. -/
noncomputable def chunk00737 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 107136 1728)
/-- Records 47232 through 47295 of the Copies file, in little-endian order. -/
noncomputable def chunk00738 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 108864 1728)
/-- Records 47296 through 47359 of the Copies file, in little-endian order. -/
noncomputable def chunk00739 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 110592 1728)
/-- Records 47360 through 47423 of the Copies file, in little-endian order. -/
noncomputable def chunk00740 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 112320 1728)
/-- Records 47424 through 47487 of the Copies file, in little-endian order. -/
noncomputable def chunk00741 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 114048 1728)
/-- Records 47488 through 47551 of the Copies file, in little-endian order. -/
noncomputable def chunk00742 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 115776 1728)
/-- Records 47552 through 47615 of the Copies file, in little-endian order. -/
noncomputable def chunk00743 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 117504 1728)
/-- Records 47616 through 47679 of the Copies file, in little-endian order. -/
noncomputable def chunk00744 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 119232 1728)
/-- Records 47680 through 47743 of the Copies file, in little-endian order. -/
noncomputable def chunk00745 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 120960 1728)
/-- Records 47744 through 47807 of the Copies file, in little-endian order. -/
noncomputable def chunk00746 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 122688 1728)
/-- Records 47808 through 47871 of the Copies file, in little-endian order. -/
noncomputable def chunk00747 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 124416 1728)
/-- Records 47872 through 47935 of the Copies file, in little-endian order. -/
noncomputable def chunk00748 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 126144 1728)
/-- Records 47936 through 47999 of the Copies file, in little-endian order. -/
noncomputable def chunk00749 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part009.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

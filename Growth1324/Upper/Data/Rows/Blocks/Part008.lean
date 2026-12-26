module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 190464
to 214271 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 190464 through 190719 of the Edges file, in little-endian order. -/
noncomputable def chunk00744 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 0 1408)
/-- Records 190720 through 190975 of the Edges file, in little-endian order. -/
noncomputable def chunk00745 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 1408 1408)
/-- Records 190976 through 191231 of the Edges file, in little-endian order. -/
noncomputable def chunk00746 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 2816 1408)
/-- Records 191232 through 191487 of the Edges file, in little-endian order. -/
noncomputable def chunk00747 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 4224 1408)
/-- Records 191488 through 191743 of the Edges file, in little-endian order. -/
noncomputable def chunk00748 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 5632 1408)
/-- Records 191744 through 191999 of the Edges file, in little-endian order. -/
noncomputable def chunk00749 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 7040 1408)
/-- Records 192000 through 192255 of the Edges file, in little-endian order. -/
noncomputable def chunk00750 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 8448 1408)
/-- Records 192256 through 192511 of the Edges file, in little-endian order. -/
noncomputable def chunk00751 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 9856 1408)
/-- Records 192512 through 192767 of the Edges file, in little-endian order. -/
noncomputable def chunk00752 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 11264 1408)
/-- Records 192768 through 193023 of the Edges file, in little-endian order. -/
noncomputable def chunk00753 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 12672 1408)
/-- Records 193024 through 193279 of the Edges file, in little-endian order. -/
noncomputable def chunk00754 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 14080 1408)
/-- Records 193280 through 193535 of the Edges file, in little-endian order. -/
noncomputable def chunk00755 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 15488 1408)
/-- Records 193536 through 193791 of the Edges file, in little-endian order. -/
noncomputable def chunk00756 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 16896 1408)
/-- Records 193792 through 194047 of the Edges file, in little-endian order. -/
noncomputable def chunk00757 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 18304 1408)
/-- Records 194048 through 194303 of the Edges file, in little-endian order. -/
noncomputable def chunk00758 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 19712 1408)
/-- Records 194304 through 194559 of the Edges file, in little-endian order. -/
noncomputable def chunk00759 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 21120 1408)
/-- Records 194560 through 194815 of the Edges file, in little-endian order. -/
noncomputable def chunk00760 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 22528 1408)
/-- Records 194816 through 195071 of the Edges file, in little-endian order. -/
noncomputable def chunk00761 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 23936 1408)
/-- Records 195072 through 195327 of the Edges file, in little-endian order. -/
noncomputable def chunk00762 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 25344 1408)
/-- Records 195328 through 195583 of the Edges file, in little-endian order. -/
noncomputable def chunk00763 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 26752 1408)
/-- Records 195584 through 195839 of the Edges file, in little-endian order. -/
noncomputable def chunk00764 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 28160 1408)
/-- Records 195840 through 196095 of the Edges file, in little-endian order. -/
noncomputable def chunk00765 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 29568 1408)
/-- Records 196096 through 196351 of the Edges file, in little-endian order. -/
noncomputable def chunk00766 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 30976 1408)
/-- Records 196352 through 196607 of the Edges file, in little-endian order. -/
noncomputable def chunk00767 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 32384 1408)
/-- Records 196608 through 196863 of the Edges file, in little-endian order. -/
noncomputable def chunk00768 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 33792 1408)
/-- Records 196864 through 197119 of the Edges file, in little-endian order. -/
noncomputable def chunk00769 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 35200 1408)
/-- Records 197120 through 197375 of the Edges file, in little-endian order. -/
noncomputable def chunk00770 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 36608 1408)
/-- Records 197376 through 197631 of the Edges file, in little-endian order. -/
noncomputable def chunk00771 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 38016 1408)
/-- Records 197632 through 197887 of the Edges file, in little-endian order. -/
noncomputable def chunk00772 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 39424 1408)
/-- Records 197888 through 198143 of the Edges file, in little-endian order. -/
noncomputable def chunk00773 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 40832 1408)
/-- Records 198144 through 198399 of the Edges file, in little-endian order. -/
noncomputable def chunk00774 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 42240 1408)
/-- Records 198400 through 198655 of the Edges file, in little-endian order. -/
noncomputable def chunk00775 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 43648 1408)
/-- Records 198656 through 198911 of the Edges file, in little-endian order. -/
noncomputable def chunk00776 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 45056 1408)
/-- Records 198912 through 199167 of the Edges file, in little-endian order. -/
noncomputable def chunk00777 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 46464 1408)
/-- Records 199168 through 199423 of the Edges file, in little-endian order. -/
noncomputable def chunk00778 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 47872 1408)
/-- Records 199424 through 199679 of the Edges file, in little-endian order. -/
noncomputable def chunk00779 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 49280 1408)
/-- Records 199680 through 199935 of the Edges file, in little-endian order. -/
noncomputable def chunk00780 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 50688 1408)
/-- Records 199936 through 200191 of the Edges file, in little-endian order. -/
noncomputable def chunk00781 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 52096 1408)
/-- Records 200192 through 200447 of the Edges file, in little-endian order. -/
noncomputable def chunk00782 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 53504 1408)
/-- Records 200448 through 200703 of the Edges file, in little-endian order. -/
noncomputable def chunk00783 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 54912 1408)
/-- Records 200704 through 200959 of the Edges file, in little-endian order. -/
noncomputable def chunk00784 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 56320 1408)
/-- Records 200960 through 201215 of the Edges file, in little-endian order. -/
noncomputable def chunk00785 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 57728 1408)
/-- Records 201216 through 201471 of the Edges file, in little-endian order. -/
noncomputable def chunk00786 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 59136 1408)
/-- Records 201472 through 201727 of the Edges file, in little-endian order. -/
noncomputable def chunk00787 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 60544 1408)
/-- Records 201728 through 201983 of the Edges file, in little-endian order. -/
noncomputable def chunk00788 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 61952 1408)
/-- Records 201984 through 202239 of the Edges file, in little-endian order. -/
noncomputable def chunk00789 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 63360 1408)
/-- Records 202240 through 202495 of the Edges file, in little-endian order. -/
noncomputable def chunk00790 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 64768 1408)
/-- Records 202496 through 202751 of the Edges file, in little-endian order. -/
noncomputable def chunk00791 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 66176 1408)
/-- Records 202752 through 203007 of the Edges file, in little-endian order. -/
noncomputable def chunk00792 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 67584 1408)
/-- Records 203008 through 203263 of the Edges file, in little-endian order. -/
noncomputable def chunk00793 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 68992 1408)
/-- Records 203264 through 203519 of the Edges file, in little-endian order. -/
noncomputable def chunk00794 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 70400 1408)
/-- Records 203520 through 203775 of the Edges file, in little-endian order. -/
noncomputable def chunk00795 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 71808 1408)
/-- Records 203776 through 204031 of the Edges file, in little-endian order. -/
noncomputable def chunk00796 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 73216 1408)
/-- Records 204032 through 204287 of the Edges file, in little-endian order. -/
noncomputable def chunk00797 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 74624 1408)
/-- Records 204288 through 204543 of the Edges file, in little-endian order. -/
noncomputable def chunk00798 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 76032 1408)
/-- Records 204544 through 204799 of the Edges file, in little-endian order. -/
noncomputable def chunk00799 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 77440 1408)
/-- Records 204800 through 205055 of the Edges file, in little-endian order. -/
noncomputable def chunk00800 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 78848 1408)
/-- Records 205056 through 205311 of the Edges file, in little-endian order. -/
noncomputable def chunk00801 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 80256 1408)
/-- Records 205312 through 205567 of the Edges file, in little-endian order. -/
noncomputable def chunk00802 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 81664 1408)
/-- Records 205568 through 205823 of the Edges file, in little-endian order. -/
noncomputable def chunk00803 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 83072 1408)
/-- Records 205824 through 206079 of the Edges file, in little-endian order. -/
noncomputable def chunk00804 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 84480 1408)
/-- Records 206080 through 206335 of the Edges file, in little-endian order. -/
noncomputable def chunk00805 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 85888 1408)
/-- Records 206336 through 206591 of the Edges file, in little-endian order. -/
noncomputable def chunk00806 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 87296 1408)
/-- Records 206592 through 206847 of the Edges file, in little-endian order. -/
noncomputable def chunk00807 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 88704 1408)
/-- Records 206848 through 207103 of the Edges file, in little-endian order. -/
noncomputable def chunk00808 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 90112 1408)
/-- Records 207104 through 207359 of the Edges file, in little-endian order. -/
noncomputable def chunk00809 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 91520 1408)
/-- Records 207360 through 207615 of the Edges file, in little-endian order. -/
noncomputable def chunk00810 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 92928 1408)
/-- Records 207616 through 207871 of the Edges file, in little-endian order. -/
noncomputable def chunk00811 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 94336 1408)
/-- Records 207872 through 208127 of the Edges file, in little-endian order. -/
noncomputable def chunk00812 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 95744 1408)
/-- Records 208128 through 208383 of the Edges file, in little-endian order. -/
noncomputable def chunk00813 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 97152 1408)
/-- Records 208384 through 208639 of the Edges file, in little-endian order. -/
noncomputable def chunk00814 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 98560 1408)
/-- Records 208640 through 208895 of the Edges file, in little-endian order. -/
noncomputable def chunk00815 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 99968 1408)
/-- Records 208896 through 209151 of the Edges file, in little-endian order. -/
noncomputable def chunk00816 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 101376 1408)
/-- Records 209152 through 209407 of the Edges file, in little-endian order. -/
noncomputable def chunk00817 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 102784 1408)
/-- Records 209408 through 209663 of the Edges file, in little-endian order. -/
noncomputable def chunk00818 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 104192 1408)
/-- Records 209664 through 209919 of the Edges file, in little-endian order. -/
noncomputable def chunk00819 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 105600 1408)
/-- Records 209920 through 210175 of the Edges file, in little-endian order. -/
noncomputable def chunk00820 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 107008 1408)
/-- Records 210176 through 210431 of the Edges file, in little-endian order. -/
noncomputable def chunk00821 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 108416 1408)
/-- Records 210432 through 210687 of the Edges file, in little-endian order. -/
noncomputable def chunk00822 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 109824 1408)
/-- Records 210688 through 210943 of the Edges file, in little-endian order. -/
noncomputable def chunk00823 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 111232 1408)
/-- Records 210944 through 211199 of the Edges file, in little-endian order. -/
noncomputable def chunk00824 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 112640 1408)
/-- Records 211200 through 211455 of the Edges file, in little-endian order. -/
noncomputable def chunk00825 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 114048 1408)
/-- Records 211456 through 211711 of the Edges file, in little-endian order. -/
noncomputable def chunk00826 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 115456 1408)
/-- Records 211712 through 211967 of the Edges file, in little-endian order. -/
noncomputable def chunk00827 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 116864 1408)
/-- Records 211968 through 212223 of the Edges file, in little-endian order. -/
noncomputable def chunk00828 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 118272 1408)
/-- Records 212224 through 212479 of the Edges file, in little-endian order. -/
noncomputable def chunk00829 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 119680 1408)
/-- Records 212480 through 212735 of the Edges file, in little-endian order. -/
noncomputable def chunk00830 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 121088 1408)
/-- Records 212736 through 212991 of the Edges file, in little-endian order. -/
noncomputable def chunk00831 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 122496 1408)
/-- Records 212992 through 213247 of the Edges file, in little-endian order. -/
noncomputable def chunk00832 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 123904 1408)
/-- Records 213248 through 213503 of the Edges file, in little-endian order. -/
noncomputable def chunk00833 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 125312 1408)
/-- Records 213504 through 213759 of the Edges file, in little-endian order. -/
noncomputable def chunk00834 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 126720 1408)
/-- Records 213760 through 214015 of the Edges file, in little-endian order. -/
noncomputable def chunk00835 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 128128 1408)
/-- Records 214016 through 214271 of the Edges file, in little-endian order. -/
noncomputable def chunk00836 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part008.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

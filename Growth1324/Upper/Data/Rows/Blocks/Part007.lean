module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 166656
to 190463 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 166656 through 166911 of the Edges file, in little-endian order. -/
noncomputable def chunk00651 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 0 1408)
/-- Records 166912 through 167167 of the Edges file, in little-endian order. -/
noncomputable def chunk00652 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 1408 1408)
/-- Records 167168 through 167423 of the Edges file, in little-endian order. -/
noncomputable def chunk00653 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 2816 1408)
/-- Records 167424 through 167679 of the Edges file, in little-endian order. -/
noncomputable def chunk00654 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 4224 1408)
/-- Records 167680 through 167935 of the Edges file, in little-endian order. -/
noncomputable def chunk00655 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 5632 1408)
/-- Records 167936 through 168191 of the Edges file, in little-endian order. -/
noncomputable def chunk00656 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 7040 1408)
/-- Records 168192 through 168447 of the Edges file, in little-endian order. -/
noncomputable def chunk00657 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 8448 1408)
/-- Records 168448 through 168703 of the Edges file, in little-endian order. -/
noncomputable def chunk00658 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 9856 1408)
/-- Records 168704 through 168959 of the Edges file, in little-endian order. -/
noncomputable def chunk00659 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 11264 1408)
/-- Records 168960 through 169215 of the Edges file, in little-endian order. -/
noncomputable def chunk00660 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 12672 1408)
/-- Records 169216 through 169471 of the Edges file, in little-endian order. -/
noncomputable def chunk00661 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 14080 1408)
/-- Records 169472 through 169727 of the Edges file, in little-endian order. -/
noncomputable def chunk00662 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 15488 1408)
/-- Records 169728 through 169983 of the Edges file, in little-endian order. -/
noncomputable def chunk00663 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 16896 1408)
/-- Records 169984 through 170239 of the Edges file, in little-endian order. -/
noncomputable def chunk00664 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 18304 1408)
/-- Records 170240 through 170495 of the Edges file, in little-endian order. -/
noncomputable def chunk00665 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 19712 1408)
/-- Records 170496 through 170751 of the Edges file, in little-endian order. -/
noncomputable def chunk00666 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 21120 1408)
/-- Records 170752 through 171007 of the Edges file, in little-endian order. -/
noncomputable def chunk00667 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 22528 1408)
/-- Records 171008 through 171263 of the Edges file, in little-endian order. -/
noncomputable def chunk00668 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 23936 1408)
/-- Records 171264 through 171519 of the Edges file, in little-endian order. -/
noncomputable def chunk00669 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 25344 1408)
/-- Records 171520 through 171775 of the Edges file, in little-endian order. -/
noncomputable def chunk00670 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 26752 1408)
/-- Records 171776 through 172031 of the Edges file, in little-endian order. -/
noncomputable def chunk00671 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 28160 1408)
/-- Records 172032 through 172287 of the Edges file, in little-endian order. -/
noncomputable def chunk00672 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 29568 1408)
/-- Records 172288 through 172543 of the Edges file, in little-endian order. -/
noncomputable def chunk00673 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 30976 1408)
/-- Records 172544 through 172799 of the Edges file, in little-endian order. -/
noncomputable def chunk00674 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 32384 1408)
/-- Records 172800 through 173055 of the Edges file, in little-endian order. -/
noncomputable def chunk00675 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 33792 1408)
/-- Records 173056 through 173311 of the Edges file, in little-endian order. -/
noncomputable def chunk00676 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 35200 1408)
/-- Records 173312 through 173567 of the Edges file, in little-endian order. -/
noncomputable def chunk00677 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 36608 1408)
/-- Records 173568 through 173823 of the Edges file, in little-endian order. -/
noncomputable def chunk00678 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 38016 1408)
/-- Records 173824 through 174079 of the Edges file, in little-endian order. -/
noncomputable def chunk00679 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 39424 1408)
/-- Records 174080 through 174335 of the Edges file, in little-endian order. -/
noncomputable def chunk00680 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 40832 1408)
/-- Records 174336 through 174591 of the Edges file, in little-endian order. -/
noncomputable def chunk00681 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 42240 1408)
/-- Records 174592 through 174847 of the Edges file, in little-endian order. -/
noncomputable def chunk00682 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 43648 1408)
/-- Records 174848 through 175103 of the Edges file, in little-endian order. -/
noncomputable def chunk00683 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 45056 1408)
/-- Records 175104 through 175359 of the Edges file, in little-endian order. -/
noncomputable def chunk00684 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 46464 1408)
/-- Records 175360 through 175615 of the Edges file, in little-endian order. -/
noncomputable def chunk00685 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 47872 1408)
/-- Records 175616 through 175871 of the Edges file, in little-endian order. -/
noncomputable def chunk00686 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 49280 1408)
/-- Records 175872 through 176127 of the Edges file, in little-endian order. -/
noncomputable def chunk00687 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 50688 1408)
/-- Records 176128 through 176383 of the Edges file, in little-endian order. -/
noncomputable def chunk00688 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 52096 1408)
/-- Records 176384 through 176639 of the Edges file, in little-endian order. -/
noncomputable def chunk00689 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 53504 1408)
/-- Records 176640 through 176895 of the Edges file, in little-endian order. -/
noncomputable def chunk00690 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 54912 1408)
/-- Records 176896 through 177151 of the Edges file, in little-endian order. -/
noncomputable def chunk00691 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 56320 1408)
/-- Records 177152 through 177407 of the Edges file, in little-endian order. -/
noncomputable def chunk00692 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 57728 1408)
/-- Records 177408 through 177663 of the Edges file, in little-endian order. -/
noncomputable def chunk00693 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 59136 1408)
/-- Records 177664 through 177919 of the Edges file, in little-endian order. -/
noncomputable def chunk00694 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 60544 1408)
/-- Records 177920 through 178175 of the Edges file, in little-endian order. -/
noncomputable def chunk00695 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 61952 1408)
/-- Records 178176 through 178431 of the Edges file, in little-endian order. -/
noncomputable def chunk00696 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 63360 1408)
/-- Records 178432 through 178687 of the Edges file, in little-endian order. -/
noncomputable def chunk00697 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 64768 1408)
/-- Records 178688 through 178943 of the Edges file, in little-endian order. -/
noncomputable def chunk00698 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 66176 1408)
/-- Records 178944 through 179199 of the Edges file, in little-endian order. -/
noncomputable def chunk00699 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 67584 1408)
/-- Records 179200 through 179455 of the Edges file, in little-endian order. -/
noncomputable def chunk00700 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 68992 1408)
/-- Records 179456 through 179711 of the Edges file, in little-endian order. -/
noncomputable def chunk00701 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 70400 1408)
/-- Records 179712 through 179967 of the Edges file, in little-endian order. -/
noncomputable def chunk00702 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 71808 1408)
/-- Records 179968 through 180223 of the Edges file, in little-endian order. -/
noncomputable def chunk00703 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 73216 1408)
/-- Records 180224 through 180479 of the Edges file, in little-endian order. -/
noncomputable def chunk00704 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 74624 1408)
/-- Records 180480 through 180735 of the Edges file, in little-endian order. -/
noncomputable def chunk00705 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 76032 1408)
/-- Records 180736 through 180991 of the Edges file, in little-endian order. -/
noncomputable def chunk00706 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 77440 1408)
/-- Records 180992 through 181247 of the Edges file, in little-endian order. -/
noncomputable def chunk00707 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 78848 1408)
/-- Records 181248 through 181503 of the Edges file, in little-endian order. -/
noncomputable def chunk00708 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 80256 1408)
/-- Records 181504 through 181759 of the Edges file, in little-endian order. -/
noncomputable def chunk00709 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 81664 1408)
/-- Records 181760 through 182015 of the Edges file, in little-endian order. -/
noncomputable def chunk00710 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 83072 1408)
/-- Records 182016 through 182271 of the Edges file, in little-endian order. -/
noncomputable def chunk00711 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 84480 1408)
/-- Records 182272 through 182527 of the Edges file, in little-endian order. -/
noncomputable def chunk00712 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 85888 1408)
/-- Records 182528 through 182783 of the Edges file, in little-endian order. -/
noncomputable def chunk00713 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 87296 1408)
/-- Records 182784 through 183039 of the Edges file, in little-endian order. -/
noncomputable def chunk00714 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 88704 1408)
/-- Records 183040 through 183295 of the Edges file, in little-endian order. -/
noncomputable def chunk00715 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 90112 1408)
/-- Records 183296 through 183551 of the Edges file, in little-endian order. -/
noncomputable def chunk00716 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 91520 1408)
/-- Records 183552 through 183807 of the Edges file, in little-endian order. -/
noncomputable def chunk00717 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 92928 1408)
/-- Records 183808 through 184063 of the Edges file, in little-endian order. -/
noncomputable def chunk00718 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 94336 1408)
/-- Records 184064 through 184319 of the Edges file, in little-endian order. -/
noncomputable def chunk00719 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 95744 1408)
/-- Records 184320 through 184575 of the Edges file, in little-endian order. -/
noncomputable def chunk00720 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 97152 1408)
/-- Records 184576 through 184831 of the Edges file, in little-endian order. -/
noncomputable def chunk00721 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 98560 1408)
/-- Records 184832 through 185087 of the Edges file, in little-endian order. -/
noncomputable def chunk00722 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 99968 1408)
/-- Records 185088 through 185343 of the Edges file, in little-endian order. -/
noncomputable def chunk00723 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 101376 1408)
/-- Records 185344 through 185599 of the Edges file, in little-endian order. -/
noncomputable def chunk00724 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 102784 1408)
/-- Records 185600 through 185855 of the Edges file, in little-endian order. -/
noncomputable def chunk00725 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 104192 1408)
/-- Records 185856 through 186111 of the Edges file, in little-endian order. -/
noncomputable def chunk00726 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 105600 1408)
/-- Records 186112 through 186367 of the Edges file, in little-endian order. -/
noncomputable def chunk00727 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 107008 1408)
/-- Records 186368 through 186623 of the Edges file, in little-endian order. -/
noncomputable def chunk00728 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 108416 1408)
/-- Records 186624 through 186879 of the Edges file, in little-endian order. -/
noncomputable def chunk00729 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 109824 1408)
/-- Records 186880 through 187135 of the Edges file, in little-endian order. -/
noncomputable def chunk00730 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 111232 1408)
/-- Records 187136 through 187391 of the Edges file, in little-endian order. -/
noncomputable def chunk00731 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 112640 1408)
/-- Records 187392 through 187647 of the Edges file, in little-endian order. -/
noncomputable def chunk00732 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 114048 1408)
/-- Records 187648 through 187903 of the Edges file, in little-endian order. -/
noncomputable def chunk00733 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 115456 1408)
/-- Records 187904 through 188159 of the Edges file, in little-endian order. -/
noncomputable def chunk00734 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 116864 1408)
/-- Records 188160 through 188415 of the Edges file, in little-endian order. -/
noncomputable def chunk00735 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 118272 1408)
/-- Records 188416 through 188671 of the Edges file, in little-endian order. -/
noncomputable def chunk00736 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 119680 1408)
/-- Records 188672 through 188927 of the Edges file, in little-endian order. -/
noncomputable def chunk00737 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 121088 1408)
/-- Records 188928 through 189183 of the Edges file, in little-endian order. -/
noncomputable def chunk00738 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 122496 1408)
/-- Records 189184 through 189439 of the Edges file, in little-endian order. -/
noncomputable def chunk00739 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 123904 1408)
/-- Records 189440 through 189695 of the Edges file, in little-endian order. -/
noncomputable def chunk00740 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 125312 1408)
/-- Records 189696 through 189951 of the Edges file, in little-endian order. -/
noncomputable def chunk00741 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 126720 1408)
/-- Records 189952 through 190207 of the Edges file, in little-endian order. -/
noncomputable def chunk00742 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 128128 1408)
/-- Records 190208 through 190463 of the Edges file, in little-endian order. -/
noncomputable def chunk00743 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part007.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 214272
to 238079 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 214272 through 214527 of the Edges file, in little-endian order. -/
noncomputable def chunk00837 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 0 1408)
/-- Records 214528 through 214783 of the Edges file, in little-endian order. -/
noncomputable def chunk00838 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 1408 1408)
/-- Records 214784 through 215039 of the Edges file, in little-endian order. -/
noncomputable def chunk00839 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 2816 1408)
/-- Records 215040 through 215295 of the Edges file, in little-endian order. -/
noncomputable def chunk00840 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 4224 1408)
/-- Records 215296 through 215551 of the Edges file, in little-endian order. -/
noncomputable def chunk00841 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 5632 1408)
/-- Records 215552 through 215807 of the Edges file, in little-endian order. -/
noncomputable def chunk00842 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 7040 1408)
/-- Records 215808 through 216063 of the Edges file, in little-endian order. -/
noncomputable def chunk00843 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 8448 1408)
/-- Records 216064 through 216319 of the Edges file, in little-endian order. -/
noncomputable def chunk00844 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 9856 1408)
/-- Records 216320 through 216575 of the Edges file, in little-endian order. -/
noncomputable def chunk00845 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 11264 1408)
/-- Records 216576 through 216831 of the Edges file, in little-endian order. -/
noncomputable def chunk00846 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 12672 1408)
/-- Records 216832 through 217087 of the Edges file, in little-endian order. -/
noncomputable def chunk00847 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 14080 1408)
/-- Records 217088 through 217343 of the Edges file, in little-endian order. -/
noncomputable def chunk00848 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 15488 1408)
/-- Records 217344 through 217599 of the Edges file, in little-endian order. -/
noncomputable def chunk00849 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 16896 1408)
/-- Records 217600 through 217855 of the Edges file, in little-endian order. -/
noncomputable def chunk00850 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 18304 1408)
/-- Records 217856 through 218111 of the Edges file, in little-endian order. -/
noncomputable def chunk00851 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 19712 1408)
/-- Records 218112 through 218367 of the Edges file, in little-endian order. -/
noncomputable def chunk00852 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 21120 1408)
/-- Records 218368 through 218623 of the Edges file, in little-endian order. -/
noncomputable def chunk00853 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 22528 1408)
/-- Records 218624 through 218879 of the Edges file, in little-endian order. -/
noncomputable def chunk00854 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 23936 1408)
/-- Records 218880 through 219135 of the Edges file, in little-endian order. -/
noncomputable def chunk00855 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 25344 1408)
/-- Records 219136 through 219391 of the Edges file, in little-endian order. -/
noncomputable def chunk00856 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 26752 1408)
/-- Records 219392 through 219647 of the Edges file, in little-endian order. -/
noncomputable def chunk00857 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 28160 1408)
/-- Records 219648 through 219903 of the Edges file, in little-endian order. -/
noncomputable def chunk00858 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 29568 1408)
/-- Records 219904 through 220159 of the Edges file, in little-endian order. -/
noncomputable def chunk00859 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 30976 1408)
/-- Records 220160 through 220415 of the Edges file, in little-endian order. -/
noncomputable def chunk00860 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 32384 1408)
/-- Records 220416 through 220671 of the Edges file, in little-endian order. -/
noncomputable def chunk00861 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 33792 1408)
/-- Records 220672 through 220927 of the Edges file, in little-endian order. -/
noncomputable def chunk00862 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 35200 1408)
/-- Records 220928 through 221183 of the Edges file, in little-endian order. -/
noncomputable def chunk00863 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 36608 1408)
/-- Records 221184 through 221439 of the Edges file, in little-endian order. -/
noncomputable def chunk00864 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 38016 1408)
/-- Records 221440 through 221695 of the Edges file, in little-endian order. -/
noncomputable def chunk00865 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 39424 1408)
/-- Records 221696 through 221951 of the Edges file, in little-endian order. -/
noncomputable def chunk00866 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 40832 1408)
/-- Records 221952 through 222207 of the Edges file, in little-endian order. -/
noncomputable def chunk00867 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 42240 1408)
/-- Records 222208 through 222463 of the Edges file, in little-endian order. -/
noncomputable def chunk00868 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 43648 1408)
/-- Records 222464 through 222719 of the Edges file, in little-endian order. -/
noncomputable def chunk00869 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 45056 1408)
/-- Records 222720 through 222975 of the Edges file, in little-endian order. -/
noncomputable def chunk00870 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 46464 1408)
/-- Records 222976 through 223231 of the Edges file, in little-endian order. -/
noncomputable def chunk00871 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 47872 1408)
/-- Records 223232 through 223487 of the Edges file, in little-endian order. -/
noncomputable def chunk00872 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 49280 1408)
/-- Records 223488 through 223743 of the Edges file, in little-endian order. -/
noncomputable def chunk00873 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 50688 1408)
/-- Records 223744 through 223999 of the Edges file, in little-endian order. -/
noncomputable def chunk00874 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 52096 1408)
/-- Records 224000 through 224255 of the Edges file, in little-endian order. -/
noncomputable def chunk00875 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 53504 1408)
/-- Records 224256 through 224511 of the Edges file, in little-endian order. -/
noncomputable def chunk00876 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 54912 1408)
/-- Records 224512 through 224767 of the Edges file, in little-endian order. -/
noncomputable def chunk00877 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 56320 1408)
/-- Records 224768 through 225023 of the Edges file, in little-endian order. -/
noncomputable def chunk00878 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 57728 1408)
/-- Records 225024 through 225279 of the Edges file, in little-endian order. -/
noncomputable def chunk00879 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 59136 1408)
/-- Records 225280 through 225535 of the Edges file, in little-endian order. -/
noncomputable def chunk00880 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 60544 1408)
/-- Records 225536 through 225791 of the Edges file, in little-endian order. -/
noncomputable def chunk00881 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 61952 1408)
/-- Records 225792 through 226047 of the Edges file, in little-endian order. -/
noncomputable def chunk00882 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 63360 1408)
/-- Records 226048 through 226303 of the Edges file, in little-endian order. -/
noncomputable def chunk00883 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 64768 1408)
/-- Records 226304 through 226559 of the Edges file, in little-endian order. -/
noncomputable def chunk00884 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 66176 1408)
/-- Records 226560 through 226815 of the Edges file, in little-endian order. -/
noncomputable def chunk00885 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 67584 1408)
/-- Records 226816 through 227071 of the Edges file, in little-endian order. -/
noncomputable def chunk00886 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 68992 1408)
/-- Records 227072 through 227327 of the Edges file, in little-endian order. -/
noncomputable def chunk00887 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 70400 1408)
/-- Records 227328 through 227583 of the Edges file, in little-endian order. -/
noncomputable def chunk00888 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 71808 1408)
/-- Records 227584 through 227839 of the Edges file, in little-endian order. -/
noncomputable def chunk00889 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 73216 1408)
/-- Records 227840 through 228095 of the Edges file, in little-endian order. -/
noncomputable def chunk00890 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 74624 1408)
/-- Records 228096 through 228351 of the Edges file, in little-endian order. -/
noncomputable def chunk00891 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 76032 1408)
/-- Records 228352 through 228607 of the Edges file, in little-endian order. -/
noncomputable def chunk00892 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 77440 1408)
/-- Records 228608 through 228863 of the Edges file, in little-endian order. -/
noncomputable def chunk00893 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 78848 1408)
/-- Records 228864 through 229119 of the Edges file, in little-endian order. -/
noncomputable def chunk00894 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 80256 1408)
/-- Records 229120 through 229375 of the Edges file, in little-endian order. -/
noncomputable def chunk00895 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 81664 1408)
/-- Records 229376 through 229631 of the Edges file, in little-endian order. -/
noncomputable def chunk00896 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 83072 1408)
/-- Records 229632 through 229887 of the Edges file, in little-endian order. -/
noncomputable def chunk00897 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 84480 1408)
/-- Records 229888 through 230143 of the Edges file, in little-endian order. -/
noncomputable def chunk00898 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 85888 1408)
/-- Records 230144 through 230399 of the Edges file, in little-endian order. -/
noncomputable def chunk00899 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 87296 1408)
/-- Records 230400 through 230655 of the Edges file, in little-endian order. -/
noncomputable def chunk00900 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 88704 1408)
/-- Records 230656 through 230911 of the Edges file, in little-endian order. -/
noncomputable def chunk00901 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 90112 1408)
/-- Records 230912 through 231167 of the Edges file, in little-endian order. -/
noncomputable def chunk00902 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 91520 1408)
/-- Records 231168 through 231423 of the Edges file, in little-endian order. -/
noncomputable def chunk00903 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 92928 1408)
/-- Records 231424 through 231679 of the Edges file, in little-endian order. -/
noncomputable def chunk00904 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 94336 1408)
/-- Records 231680 through 231935 of the Edges file, in little-endian order. -/
noncomputable def chunk00905 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 95744 1408)
/-- Records 231936 through 232191 of the Edges file, in little-endian order. -/
noncomputable def chunk00906 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 97152 1408)
/-- Records 232192 through 232447 of the Edges file, in little-endian order. -/
noncomputable def chunk00907 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 98560 1408)
/-- Records 232448 through 232703 of the Edges file, in little-endian order. -/
noncomputable def chunk00908 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 99968 1408)
/-- Records 232704 through 232959 of the Edges file, in little-endian order. -/
noncomputable def chunk00909 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 101376 1408)
/-- Records 232960 through 233215 of the Edges file, in little-endian order. -/
noncomputable def chunk00910 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 102784 1408)
/-- Records 233216 through 233471 of the Edges file, in little-endian order. -/
noncomputable def chunk00911 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 104192 1408)
/-- Records 233472 through 233727 of the Edges file, in little-endian order. -/
noncomputable def chunk00912 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 105600 1408)
/-- Records 233728 through 233983 of the Edges file, in little-endian order. -/
noncomputable def chunk00913 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 107008 1408)
/-- Records 233984 through 234239 of the Edges file, in little-endian order. -/
noncomputable def chunk00914 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 108416 1408)
/-- Records 234240 through 234495 of the Edges file, in little-endian order. -/
noncomputable def chunk00915 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 109824 1408)
/-- Records 234496 through 234751 of the Edges file, in little-endian order. -/
noncomputable def chunk00916 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 111232 1408)
/-- Records 234752 through 235007 of the Edges file, in little-endian order. -/
noncomputable def chunk00917 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 112640 1408)
/-- Records 235008 through 235263 of the Edges file, in little-endian order. -/
noncomputable def chunk00918 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 114048 1408)
/-- Records 235264 through 235519 of the Edges file, in little-endian order. -/
noncomputable def chunk00919 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 115456 1408)
/-- Records 235520 through 235775 of the Edges file, in little-endian order. -/
noncomputable def chunk00920 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 116864 1408)
/-- Records 235776 through 236031 of the Edges file, in little-endian order. -/
noncomputable def chunk00921 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 118272 1408)
/-- Records 236032 through 236287 of the Edges file, in little-endian order. -/
noncomputable def chunk00922 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 119680 1408)
/-- Records 236288 through 236543 of the Edges file, in little-endian order. -/
noncomputable def chunk00923 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 121088 1408)
/-- Records 236544 through 236799 of the Edges file, in little-endian order. -/
noncomputable def chunk00924 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 122496 1408)
/-- Records 236800 through 237055 of the Edges file, in little-endian order. -/
noncomputable def chunk00925 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 123904 1408)
/-- Records 237056 through 237311 of the Edges file, in little-endian order. -/
noncomputable def chunk00926 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 125312 1408)
/-- Records 237312 through 237567 of the Edges file, in little-endian order. -/
noncomputable def chunk00927 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 126720 1408)
/-- Records 237568 through 237823 of the Edges file, in little-endian order. -/
noncomputable def chunk00928 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 128128 1408)
/-- Records 237824 through 238079 of the Edges file, in little-endian order. -/
noncomputable def chunk00929 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part009.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

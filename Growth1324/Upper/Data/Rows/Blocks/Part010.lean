module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 238080
to 261887 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 238080 through 238335 of the Edges file, in little-endian order. -/
noncomputable def chunk00930 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 0 1408)
/-- Records 238336 through 238591 of the Edges file, in little-endian order. -/
noncomputable def chunk00931 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 1408 1408)
/-- Records 238592 through 238847 of the Edges file, in little-endian order. -/
noncomputable def chunk00932 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 2816 1408)
/-- Records 238848 through 239103 of the Edges file, in little-endian order. -/
noncomputable def chunk00933 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 4224 1408)
/-- Records 239104 through 239359 of the Edges file, in little-endian order. -/
noncomputable def chunk00934 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 5632 1408)
/-- Records 239360 through 239615 of the Edges file, in little-endian order. -/
noncomputable def chunk00935 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 7040 1408)
/-- Records 239616 through 239871 of the Edges file, in little-endian order. -/
noncomputable def chunk00936 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 8448 1408)
/-- Records 239872 through 240127 of the Edges file, in little-endian order. -/
noncomputable def chunk00937 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 9856 1408)
/-- Records 240128 through 240383 of the Edges file, in little-endian order. -/
noncomputable def chunk00938 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 11264 1408)
/-- Records 240384 through 240639 of the Edges file, in little-endian order. -/
noncomputable def chunk00939 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 12672 1408)
/-- Records 240640 through 240895 of the Edges file, in little-endian order. -/
noncomputable def chunk00940 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 14080 1408)
/-- Records 240896 through 241151 of the Edges file, in little-endian order. -/
noncomputable def chunk00941 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 15488 1408)
/-- Records 241152 through 241407 of the Edges file, in little-endian order. -/
noncomputable def chunk00942 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 16896 1408)
/-- Records 241408 through 241663 of the Edges file, in little-endian order. -/
noncomputable def chunk00943 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 18304 1408)
/-- Records 241664 through 241919 of the Edges file, in little-endian order. -/
noncomputable def chunk00944 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 19712 1408)
/-- Records 241920 through 242175 of the Edges file, in little-endian order. -/
noncomputable def chunk00945 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 21120 1408)
/-- Records 242176 through 242431 of the Edges file, in little-endian order. -/
noncomputable def chunk00946 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 22528 1408)
/-- Records 242432 through 242687 of the Edges file, in little-endian order. -/
noncomputable def chunk00947 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 23936 1408)
/-- Records 242688 through 242943 of the Edges file, in little-endian order. -/
noncomputable def chunk00948 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 25344 1408)
/-- Records 242944 through 243199 of the Edges file, in little-endian order. -/
noncomputable def chunk00949 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 26752 1408)
/-- Records 243200 through 243455 of the Edges file, in little-endian order. -/
noncomputable def chunk00950 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 28160 1408)
/-- Records 243456 through 243711 of the Edges file, in little-endian order. -/
noncomputable def chunk00951 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 29568 1408)
/-- Records 243712 through 243967 of the Edges file, in little-endian order. -/
noncomputable def chunk00952 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 30976 1408)
/-- Records 243968 through 244223 of the Edges file, in little-endian order. -/
noncomputable def chunk00953 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 32384 1408)
/-- Records 244224 through 244479 of the Edges file, in little-endian order. -/
noncomputable def chunk00954 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 33792 1408)
/-- Records 244480 through 244735 of the Edges file, in little-endian order. -/
noncomputable def chunk00955 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 35200 1408)
/-- Records 244736 through 244991 of the Edges file, in little-endian order. -/
noncomputable def chunk00956 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 36608 1408)
/-- Records 244992 through 245247 of the Edges file, in little-endian order. -/
noncomputable def chunk00957 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 38016 1408)
/-- Records 245248 through 245503 of the Edges file, in little-endian order. -/
noncomputable def chunk00958 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 39424 1408)
/-- Records 245504 through 245759 of the Edges file, in little-endian order. -/
noncomputable def chunk00959 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 40832 1408)
/-- Records 245760 through 246015 of the Edges file, in little-endian order. -/
noncomputable def chunk00960 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 42240 1408)
/-- Records 246016 through 246271 of the Edges file, in little-endian order. -/
noncomputable def chunk00961 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 43648 1408)
/-- Records 246272 through 246527 of the Edges file, in little-endian order. -/
noncomputable def chunk00962 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 45056 1408)
/-- Records 246528 through 246783 of the Edges file, in little-endian order. -/
noncomputable def chunk00963 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 46464 1408)
/-- Records 246784 through 247039 of the Edges file, in little-endian order. -/
noncomputable def chunk00964 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 47872 1408)
/-- Records 247040 through 247295 of the Edges file, in little-endian order. -/
noncomputable def chunk00965 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 49280 1408)
/-- Records 247296 through 247551 of the Edges file, in little-endian order. -/
noncomputable def chunk00966 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 50688 1408)
/-- Records 247552 through 247807 of the Edges file, in little-endian order. -/
noncomputable def chunk00967 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 52096 1408)
/-- Records 247808 through 248063 of the Edges file, in little-endian order. -/
noncomputable def chunk00968 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 53504 1408)
/-- Records 248064 through 248319 of the Edges file, in little-endian order. -/
noncomputable def chunk00969 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 54912 1408)
/-- Records 248320 through 248575 of the Edges file, in little-endian order. -/
noncomputable def chunk00970 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 56320 1408)
/-- Records 248576 through 248831 of the Edges file, in little-endian order. -/
noncomputable def chunk00971 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 57728 1408)
/-- Records 248832 through 249087 of the Edges file, in little-endian order. -/
noncomputable def chunk00972 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 59136 1408)
/-- Records 249088 through 249343 of the Edges file, in little-endian order. -/
noncomputable def chunk00973 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 60544 1408)
/-- Records 249344 through 249599 of the Edges file, in little-endian order. -/
noncomputable def chunk00974 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 61952 1408)
/-- Records 249600 through 249855 of the Edges file, in little-endian order. -/
noncomputable def chunk00975 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 63360 1408)
/-- Records 249856 through 250111 of the Edges file, in little-endian order. -/
noncomputable def chunk00976 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 64768 1408)
/-- Records 250112 through 250367 of the Edges file, in little-endian order. -/
noncomputable def chunk00977 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 66176 1408)
/-- Records 250368 through 250623 of the Edges file, in little-endian order. -/
noncomputable def chunk00978 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 67584 1408)
/-- Records 250624 through 250879 of the Edges file, in little-endian order. -/
noncomputable def chunk00979 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 68992 1408)
/-- Records 250880 through 251135 of the Edges file, in little-endian order. -/
noncomputable def chunk00980 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 70400 1408)
/-- Records 251136 through 251391 of the Edges file, in little-endian order. -/
noncomputable def chunk00981 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 71808 1408)
/-- Records 251392 through 251647 of the Edges file, in little-endian order. -/
noncomputable def chunk00982 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 73216 1408)
/-- Records 251648 through 251903 of the Edges file, in little-endian order. -/
noncomputable def chunk00983 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 74624 1408)
/-- Records 251904 through 252159 of the Edges file, in little-endian order. -/
noncomputable def chunk00984 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 76032 1408)
/-- Records 252160 through 252415 of the Edges file, in little-endian order. -/
noncomputable def chunk00985 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 77440 1408)
/-- Records 252416 through 252671 of the Edges file, in little-endian order. -/
noncomputable def chunk00986 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 78848 1408)
/-- Records 252672 through 252927 of the Edges file, in little-endian order. -/
noncomputable def chunk00987 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 80256 1408)
/-- Records 252928 through 253183 of the Edges file, in little-endian order. -/
noncomputable def chunk00988 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 81664 1408)
/-- Records 253184 through 253439 of the Edges file, in little-endian order. -/
noncomputable def chunk00989 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 83072 1408)
/-- Records 253440 through 253695 of the Edges file, in little-endian order. -/
noncomputable def chunk00990 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 84480 1408)
/-- Records 253696 through 253951 of the Edges file, in little-endian order. -/
noncomputable def chunk00991 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 85888 1408)
/-- Records 253952 through 254207 of the Edges file, in little-endian order. -/
noncomputable def chunk00992 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 87296 1408)
/-- Records 254208 through 254463 of the Edges file, in little-endian order. -/
noncomputable def chunk00993 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 88704 1408)
/-- Records 254464 through 254719 of the Edges file, in little-endian order. -/
noncomputable def chunk00994 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 90112 1408)
/-- Records 254720 through 254975 of the Edges file, in little-endian order. -/
noncomputable def chunk00995 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 91520 1408)
/-- Records 254976 through 255231 of the Edges file, in little-endian order. -/
noncomputable def chunk00996 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 92928 1408)
/-- Records 255232 through 255487 of the Edges file, in little-endian order. -/
noncomputable def chunk00997 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 94336 1408)
/-- Records 255488 through 255743 of the Edges file, in little-endian order. -/
noncomputable def chunk00998 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 95744 1408)
/-- Records 255744 through 255999 of the Edges file, in little-endian order. -/
noncomputable def chunk00999 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 97152 1408)
/-- Records 256000 through 256255 of the Edges file, in little-endian order. -/
noncomputable def chunk01000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 98560 1408)
/-- Records 256256 through 256511 of the Edges file, in little-endian order. -/
noncomputable def chunk01001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 99968 1408)
/-- Records 256512 through 256767 of the Edges file, in little-endian order. -/
noncomputable def chunk01002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 101376 1408)
/-- Records 256768 through 257023 of the Edges file, in little-endian order. -/
noncomputable def chunk01003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 102784 1408)
/-- Records 257024 through 257279 of the Edges file, in little-endian order. -/
noncomputable def chunk01004 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 104192 1408)
/-- Records 257280 through 257535 of the Edges file, in little-endian order. -/
noncomputable def chunk01005 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 105600 1408)
/-- Records 257536 through 257791 of the Edges file, in little-endian order. -/
noncomputable def chunk01006 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 107008 1408)
/-- Records 257792 through 258047 of the Edges file, in little-endian order. -/
noncomputable def chunk01007 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 108416 1408)
/-- Records 258048 through 258303 of the Edges file, in little-endian order. -/
noncomputable def chunk01008 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 109824 1408)
/-- Records 258304 through 258559 of the Edges file, in little-endian order. -/
noncomputable def chunk01009 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 111232 1408)
/-- Records 258560 through 258815 of the Edges file, in little-endian order. -/
noncomputable def chunk01010 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 112640 1408)
/-- Records 258816 through 259071 of the Edges file, in little-endian order. -/
noncomputable def chunk01011 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 114048 1408)
/-- Records 259072 through 259327 of the Edges file, in little-endian order. -/
noncomputable def chunk01012 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 115456 1408)
/-- Records 259328 through 259583 of the Edges file, in little-endian order. -/
noncomputable def chunk01013 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 116864 1408)
/-- Records 259584 through 259839 of the Edges file, in little-endian order. -/
noncomputable def chunk01014 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 118272 1408)
/-- Records 259840 through 260095 of the Edges file, in little-endian order. -/
noncomputable def chunk01015 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 119680 1408)
/-- Records 260096 through 260351 of the Edges file, in little-endian order. -/
noncomputable def chunk01016 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 121088 1408)
/-- Records 260352 through 260607 of the Edges file, in little-endian order. -/
noncomputable def chunk01017 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 122496 1408)
/-- Records 260608 through 260863 of the Edges file, in little-endian order. -/
noncomputable def chunk01018 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 123904 1408)
/-- Records 260864 through 261119 of the Edges file, in little-endian order. -/
noncomputable def chunk01019 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 125312 1408)
/-- Records 261120 through 261375 of the Edges file, in little-endian order. -/
noncomputable def chunk01020 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 126720 1408)
/-- Records 261376 through 261631 of the Edges file, in little-endian order. -/
noncomputable def chunk01021 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 128128 1408)
/-- Records 261632 through 261887 of the Edges file, in little-endian order. -/
noncomputable def chunk01022 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part010.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

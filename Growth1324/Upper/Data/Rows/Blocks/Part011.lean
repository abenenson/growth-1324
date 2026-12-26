module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 261888
to 285695 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 261888 through 262143 of the Edges file, in little-endian order. -/
noncomputable def chunk01023 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 0 1408)
/-- Records 262144 through 262399 of the Edges file, in little-endian order. -/
noncomputable def chunk01024 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 1408 1408)
/-- Records 262400 through 262655 of the Edges file, in little-endian order. -/
noncomputable def chunk01025 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 2816 1408)
/-- Records 262656 through 262911 of the Edges file, in little-endian order. -/
noncomputable def chunk01026 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 4224 1408)
/-- Records 262912 through 263167 of the Edges file, in little-endian order. -/
noncomputable def chunk01027 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 5632 1408)
/-- Records 263168 through 263423 of the Edges file, in little-endian order. -/
noncomputable def chunk01028 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 7040 1408)
/-- Records 263424 through 263679 of the Edges file, in little-endian order. -/
noncomputable def chunk01029 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 8448 1408)
/-- Records 263680 through 263935 of the Edges file, in little-endian order. -/
noncomputable def chunk01030 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 9856 1408)
/-- Records 263936 through 264191 of the Edges file, in little-endian order. -/
noncomputable def chunk01031 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 11264 1408)
/-- Records 264192 through 264447 of the Edges file, in little-endian order. -/
noncomputable def chunk01032 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 12672 1408)
/-- Records 264448 through 264703 of the Edges file, in little-endian order. -/
noncomputable def chunk01033 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 14080 1408)
/-- Records 264704 through 264959 of the Edges file, in little-endian order. -/
noncomputable def chunk01034 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 15488 1408)
/-- Records 264960 through 265215 of the Edges file, in little-endian order. -/
noncomputable def chunk01035 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 16896 1408)
/-- Records 265216 through 265471 of the Edges file, in little-endian order. -/
noncomputable def chunk01036 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 18304 1408)
/-- Records 265472 through 265727 of the Edges file, in little-endian order. -/
noncomputable def chunk01037 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 19712 1408)
/-- Records 265728 through 265983 of the Edges file, in little-endian order. -/
noncomputable def chunk01038 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 21120 1408)
/-- Records 265984 through 266239 of the Edges file, in little-endian order. -/
noncomputable def chunk01039 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 22528 1408)
/-- Records 266240 through 266495 of the Edges file, in little-endian order. -/
noncomputable def chunk01040 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 23936 1408)
/-- Records 266496 through 266751 of the Edges file, in little-endian order. -/
noncomputable def chunk01041 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 25344 1408)
/-- Records 266752 through 267007 of the Edges file, in little-endian order. -/
noncomputable def chunk01042 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 26752 1408)
/-- Records 267008 through 267263 of the Edges file, in little-endian order. -/
noncomputable def chunk01043 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 28160 1408)
/-- Records 267264 through 267519 of the Edges file, in little-endian order. -/
noncomputable def chunk01044 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 29568 1408)
/-- Records 267520 through 267775 of the Edges file, in little-endian order. -/
noncomputable def chunk01045 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 30976 1408)
/-- Records 267776 through 268031 of the Edges file, in little-endian order. -/
noncomputable def chunk01046 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 32384 1408)
/-- Records 268032 through 268287 of the Edges file, in little-endian order. -/
noncomputable def chunk01047 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 33792 1408)
/-- Records 268288 through 268543 of the Edges file, in little-endian order. -/
noncomputable def chunk01048 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 35200 1408)
/-- Records 268544 through 268799 of the Edges file, in little-endian order. -/
noncomputable def chunk01049 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 36608 1408)
/-- Records 268800 through 269055 of the Edges file, in little-endian order. -/
noncomputable def chunk01050 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 38016 1408)
/-- Records 269056 through 269311 of the Edges file, in little-endian order. -/
noncomputable def chunk01051 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 39424 1408)
/-- Records 269312 through 269567 of the Edges file, in little-endian order. -/
noncomputable def chunk01052 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 40832 1408)
/-- Records 269568 through 269823 of the Edges file, in little-endian order. -/
noncomputable def chunk01053 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 42240 1408)
/-- Records 269824 through 270079 of the Edges file, in little-endian order. -/
noncomputable def chunk01054 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 43648 1408)
/-- Records 270080 through 270335 of the Edges file, in little-endian order. -/
noncomputable def chunk01055 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 45056 1408)
/-- Records 270336 through 270591 of the Edges file, in little-endian order. -/
noncomputable def chunk01056 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 46464 1408)
/-- Records 270592 through 270847 of the Edges file, in little-endian order. -/
noncomputable def chunk01057 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 47872 1408)
/-- Records 270848 through 271103 of the Edges file, in little-endian order. -/
noncomputable def chunk01058 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 49280 1408)
/-- Records 271104 through 271359 of the Edges file, in little-endian order. -/
noncomputable def chunk01059 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 50688 1408)
/-- Records 271360 through 271615 of the Edges file, in little-endian order. -/
noncomputable def chunk01060 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 52096 1408)
/-- Records 271616 through 271871 of the Edges file, in little-endian order. -/
noncomputable def chunk01061 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 53504 1408)
/-- Records 271872 through 272127 of the Edges file, in little-endian order. -/
noncomputable def chunk01062 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 54912 1408)
/-- Records 272128 through 272383 of the Edges file, in little-endian order. -/
noncomputable def chunk01063 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 56320 1408)
/-- Records 272384 through 272639 of the Edges file, in little-endian order. -/
noncomputable def chunk01064 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 57728 1408)
/-- Records 272640 through 272895 of the Edges file, in little-endian order. -/
noncomputable def chunk01065 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 59136 1408)
/-- Records 272896 through 273151 of the Edges file, in little-endian order. -/
noncomputable def chunk01066 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 60544 1408)
/-- Records 273152 through 273407 of the Edges file, in little-endian order. -/
noncomputable def chunk01067 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 61952 1408)
/-- Records 273408 through 273663 of the Edges file, in little-endian order. -/
noncomputable def chunk01068 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 63360 1408)
/-- Records 273664 through 273919 of the Edges file, in little-endian order. -/
noncomputable def chunk01069 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 64768 1408)
/-- Records 273920 through 274175 of the Edges file, in little-endian order. -/
noncomputable def chunk01070 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 66176 1408)
/-- Records 274176 through 274431 of the Edges file, in little-endian order. -/
noncomputable def chunk01071 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 67584 1408)
/-- Records 274432 through 274687 of the Edges file, in little-endian order. -/
noncomputable def chunk01072 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 68992 1408)
/-- Records 274688 through 274943 of the Edges file, in little-endian order. -/
noncomputable def chunk01073 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 70400 1408)
/-- Records 274944 through 275199 of the Edges file, in little-endian order. -/
noncomputable def chunk01074 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 71808 1408)
/-- Records 275200 through 275455 of the Edges file, in little-endian order. -/
noncomputable def chunk01075 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 73216 1408)
/-- Records 275456 through 275711 of the Edges file, in little-endian order. -/
noncomputable def chunk01076 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 74624 1408)
/-- Records 275712 through 275967 of the Edges file, in little-endian order. -/
noncomputable def chunk01077 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 76032 1408)
/-- Records 275968 through 276223 of the Edges file, in little-endian order. -/
noncomputable def chunk01078 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 77440 1408)
/-- Records 276224 through 276479 of the Edges file, in little-endian order. -/
noncomputable def chunk01079 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 78848 1408)
/-- Records 276480 through 276735 of the Edges file, in little-endian order. -/
noncomputable def chunk01080 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 80256 1408)
/-- Records 276736 through 276991 of the Edges file, in little-endian order. -/
noncomputable def chunk01081 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 81664 1408)
/-- Records 276992 through 277247 of the Edges file, in little-endian order. -/
noncomputable def chunk01082 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 83072 1408)
/-- Records 277248 through 277503 of the Edges file, in little-endian order. -/
noncomputable def chunk01083 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 84480 1408)
/-- Records 277504 through 277759 of the Edges file, in little-endian order. -/
noncomputable def chunk01084 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 85888 1408)
/-- Records 277760 through 278015 of the Edges file, in little-endian order. -/
noncomputable def chunk01085 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 87296 1408)
/-- Records 278016 through 278271 of the Edges file, in little-endian order. -/
noncomputable def chunk01086 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 88704 1408)
/-- Records 278272 through 278527 of the Edges file, in little-endian order. -/
noncomputable def chunk01087 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 90112 1408)
/-- Records 278528 through 278783 of the Edges file, in little-endian order. -/
noncomputable def chunk01088 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 91520 1408)
/-- Records 278784 through 279039 of the Edges file, in little-endian order. -/
noncomputable def chunk01089 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 92928 1408)
/-- Records 279040 through 279295 of the Edges file, in little-endian order. -/
noncomputable def chunk01090 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 94336 1408)
/-- Records 279296 through 279551 of the Edges file, in little-endian order. -/
noncomputable def chunk01091 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 95744 1408)
/-- Records 279552 through 279807 of the Edges file, in little-endian order. -/
noncomputable def chunk01092 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 97152 1408)
/-- Records 279808 through 280063 of the Edges file, in little-endian order. -/
noncomputable def chunk01093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 98560 1408)
/-- Records 280064 through 280319 of the Edges file, in little-endian order. -/
noncomputable def chunk01094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 99968 1408)
/-- Records 280320 through 280575 of the Edges file, in little-endian order. -/
noncomputable def chunk01095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 101376 1408)
/-- Records 280576 through 280831 of the Edges file, in little-endian order. -/
noncomputable def chunk01096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 102784 1408)
/-- Records 280832 through 281087 of the Edges file, in little-endian order. -/
noncomputable def chunk01097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 104192 1408)
/-- Records 281088 through 281343 of the Edges file, in little-endian order. -/
noncomputable def chunk01098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 105600 1408)
/-- Records 281344 through 281599 of the Edges file, in little-endian order. -/
noncomputable def chunk01099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 107008 1408)
/-- Records 281600 through 281855 of the Edges file, in little-endian order. -/
noncomputable def chunk01100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 108416 1408)
/-- Records 281856 through 282111 of the Edges file, in little-endian order. -/
noncomputable def chunk01101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 109824 1408)
/-- Records 282112 through 282367 of the Edges file, in little-endian order. -/
noncomputable def chunk01102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 111232 1408)
/-- Records 282368 through 282623 of the Edges file, in little-endian order. -/
noncomputable def chunk01103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 112640 1408)
/-- Records 282624 through 282879 of the Edges file, in little-endian order. -/
noncomputable def chunk01104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 114048 1408)
/-- Records 282880 through 283135 of the Edges file, in little-endian order. -/
noncomputable def chunk01105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 115456 1408)
/-- Records 283136 through 283391 of the Edges file, in little-endian order. -/
noncomputable def chunk01106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 116864 1408)
/-- Records 283392 through 283647 of the Edges file, in little-endian order. -/
noncomputable def chunk01107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 118272 1408)
/-- Records 283648 through 283903 of the Edges file, in little-endian order. -/
noncomputable def chunk01108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 119680 1408)
/-- Records 283904 through 284159 of the Edges file, in little-endian order. -/
noncomputable def chunk01109 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 121088 1408)
/-- Records 284160 through 284415 of the Edges file, in little-endian order. -/
noncomputable def chunk01110 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 122496 1408)
/-- Records 284416 through 284671 of the Edges file, in little-endian order. -/
noncomputable def chunk01111 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 123904 1408)
/-- Records 284672 through 284927 of the Edges file, in little-endian order. -/
noncomputable def chunk01112 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 125312 1408)
/-- Records 284928 through 285183 of the Edges file, in little-endian order. -/
noncomputable def chunk01113 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 126720 1408)
/-- Records 285184 through 285439 of the Edges file, in little-endian order. -/
noncomputable def chunk01114 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 128128 1408)
/-- Records 285440 through 285695 of the Edges file, in little-endian order. -/
noncomputable def chunk01115 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part011.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

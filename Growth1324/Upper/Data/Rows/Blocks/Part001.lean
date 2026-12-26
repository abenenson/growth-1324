module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 23808
to 47615 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 23808 through 24063 of the Edges file, in little-endian order. -/
noncomputable def chunk00093 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 0 1408)
/-- Records 24064 through 24319 of the Edges file, in little-endian order. -/
noncomputable def chunk00094 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 1408 1408)
/-- Records 24320 through 24575 of the Edges file, in little-endian order. -/
noncomputable def chunk00095 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 2816 1408)
/-- Records 24576 through 24831 of the Edges file, in little-endian order. -/
noncomputable def chunk00096 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 4224 1408)
/-- Records 24832 through 25087 of the Edges file, in little-endian order. -/
noncomputable def chunk00097 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 5632 1408)
/-- Records 25088 through 25343 of the Edges file, in little-endian order. -/
noncomputable def chunk00098 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 7040 1408)
/-- Records 25344 through 25599 of the Edges file, in little-endian order. -/
noncomputable def chunk00099 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 8448 1408)
/-- Records 25600 through 25855 of the Edges file, in little-endian order. -/
noncomputable def chunk00100 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 9856 1408)
/-- Records 25856 through 26111 of the Edges file, in little-endian order. -/
noncomputable def chunk00101 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 11264 1408)
/-- Records 26112 through 26367 of the Edges file, in little-endian order. -/
noncomputable def chunk00102 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 12672 1408)
/-- Records 26368 through 26623 of the Edges file, in little-endian order. -/
noncomputable def chunk00103 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 14080 1408)
/-- Records 26624 through 26879 of the Edges file, in little-endian order. -/
noncomputable def chunk00104 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 15488 1408)
/-- Records 26880 through 27135 of the Edges file, in little-endian order. -/
noncomputable def chunk00105 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 16896 1408)
/-- Records 27136 through 27391 of the Edges file, in little-endian order. -/
noncomputable def chunk00106 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 18304 1408)
/-- Records 27392 through 27647 of the Edges file, in little-endian order. -/
noncomputable def chunk00107 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 19712 1408)
/-- Records 27648 through 27903 of the Edges file, in little-endian order. -/
noncomputable def chunk00108 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 21120 1408)
/-- Records 27904 through 28159 of the Edges file, in little-endian order. -/
noncomputable def chunk00109 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 22528 1408)
/-- Records 28160 through 28415 of the Edges file, in little-endian order. -/
noncomputable def chunk00110 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 23936 1408)
/-- Records 28416 through 28671 of the Edges file, in little-endian order. -/
noncomputable def chunk00111 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 25344 1408)
/-- Records 28672 through 28927 of the Edges file, in little-endian order. -/
noncomputable def chunk00112 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 26752 1408)
/-- Records 28928 through 29183 of the Edges file, in little-endian order. -/
noncomputable def chunk00113 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 28160 1408)
/-- Records 29184 through 29439 of the Edges file, in little-endian order. -/
noncomputable def chunk00114 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 29568 1408)
/-- Records 29440 through 29695 of the Edges file, in little-endian order. -/
noncomputable def chunk00115 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 30976 1408)
/-- Records 29696 through 29951 of the Edges file, in little-endian order. -/
noncomputable def chunk00116 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 32384 1408)
/-- Records 29952 through 30207 of the Edges file, in little-endian order. -/
noncomputable def chunk00117 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 33792 1408)
/-- Records 30208 through 30463 of the Edges file, in little-endian order. -/
noncomputable def chunk00118 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 35200 1408)
/-- Records 30464 through 30719 of the Edges file, in little-endian order. -/
noncomputable def chunk00119 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 36608 1408)
/-- Records 30720 through 30975 of the Edges file, in little-endian order. -/
noncomputable def chunk00120 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 38016 1408)
/-- Records 30976 through 31231 of the Edges file, in little-endian order. -/
noncomputable def chunk00121 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 39424 1408)
/-- Records 31232 through 31487 of the Edges file, in little-endian order. -/
noncomputable def chunk00122 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 40832 1408)
/-- Records 31488 through 31743 of the Edges file, in little-endian order. -/
noncomputable def chunk00123 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 42240 1408)
/-- Records 31744 through 31999 of the Edges file, in little-endian order. -/
noncomputable def chunk00124 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 43648 1408)
/-- Records 32000 through 32255 of the Edges file, in little-endian order. -/
noncomputable def chunk00125 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 45056 1408)
/-- Records 32256 through 32511 of the Edges file, in little-endian order. -/
noncomputable def chunk00126 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 46464 1408)
/-- Records 32512 through 32767 of the Edges file, in little-endian order. -/
noncomputable def chunk00127 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 47872 1408)
/-- Records 32768 through 33023 of the Edges file, in little-endian order. -/
noncomputable def chunk00128 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 49280 1408)
/-- Records 33024 through 33279 of the Edges file, in little-endian order. -/
noncomputable def chunk00129 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 50688 1408)
/-- Records 33280 through 33535 of the Edges file, in little-endian order. -/
noncomputable def chunk00130 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 52096 1408)
/-- Records 33536 through 33791 of the Edges file, in little-endian order. -/
noncomputable def chunk00131 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 53504 1408)
/-- Records 33792 through 34047 of the Edges file, in little-endian order. -/
noncomputable def chunk00132 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 54912 1408)
/-- Records 34048 through 34303 of the Edges file, in little-endian order. -/
noncomputable def chunk00133 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 56320 1408)
/-- Records 34304 through 34559 of the Edges file, in little-endian order. -/
noncomputable def chunk00134 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 57728 1408)
/-- Records 34560 through 34815 of the Edges file, in little-endian order. -/
noncomputable def chunk00135 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 59136 1408)
/-- Records 34816 through 35071 of the Edges file, in little-endian order. -/
noncomputable def chunk00136 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 60544 1408)
/-- Records 35072 through 35327 of the Edges file, in little-endian order. -/
noncomputable def chunk00137 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 61952 1408)
/-- Records 35328 through 35583 of the Edges file, in little-endian order. -/
noncomputable def chunk00138 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 63360 1408)
/-- Records 35584 through 35839 of the Edges file, in little-endian order. -/
noncomputable def chunk00139 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 64768 1408)
/-- Records 35840 through 36095 of the Edges file, in little-endian order. -/
noncomputable def chunk00140 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 66176 1408)
/-- Records 36096 through 36351 of the Edges file, in little-endian order. -/
noncomputable def chunk00141 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 67584 1408)
/-- Records 36352 through 36607 of the Edges file, in little-endian order. -/
noncomputable def chunk00142 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 68992 1408)
/-- Records 36608 through 36863 of the Edges file, in little-endian order. -/
noncomputable def chunk00143 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 70400 1408)
/-- Records 36864 through 37119 of the Edges file, in little-endian order. -/
noncomputable def chunk00144 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 71808 1408)
/-- Records 37120 through 37375 of the Edges file, in little-endian order. -/
noncomputable def chunk00145 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 73216 1408)
/-- Records 37376 through 37631 of the Edges file, in little-endian order. -/
noncomputable def chunk00146 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 74624 1408)
/-- Records 37632 through 37887 of the Edges file, in little-endian order. -/
noncomputable def chunk00147 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 76032 1408)
/-- Records 37888 through 38143 of the Edges file, in little-endian order. -/
noncomputable def chunk00148 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 77440 1408)
/-- Records 38144 through 38399 of the Edges file, in little-endian order. -/
noncomputable def chunk00149 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 78848 1408)
/-- Records 38400 through 38655 of the Edges file, in little-endian order. -/
noncomputable def chunk00150 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 80256 1408)
/-- Records 38656 through 38911 of the Edges file, in little-endian order. -/
noncomputable def chunk00151 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 81664 1408)
/-- Records 38912 through 39167 of the Edges file, in little-endian order. -/
noncomputable def chunk00152 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 83072 1408)
/-- Records 39168 through 39423 of the Edges file, in little-endian order. -/
noncomputable def chunk00153 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 84480 1408)
/-- Records 39424 through 39679 of the Edges file, in little-endian order. -/
noncomputable def chunk00154 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 85888 1408)
/-- Records 39680 through 39935 of the Edges file, in little-endian order. -/
noncomputable def chunk00155 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 87296 1408)
/-- Records 39936 through 40191 of the Edges file, in little-endian order. -/
noncomputable def chunk00156 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 88704 1408)
/-- Records 40192 through 40447 of the Edges file, in little-endian order. -/
noncomputable def chunk00157 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 90112 1408)
/-- Records 40448 through 40703 of the Edges file, in little-endian order. -/
noncomputable def chunk00158 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 91520 1408)
/-- Records 40704 through 40959 of the Edges file, in little-endian order. -/
noncomputable def chunk00159 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 92928 1408)
/-- Records 40960 through 41215 of the Edges file, in little-endian order. -/
noncomputable def chunk00160 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 94336 1408)
/-- Records 41216 through 41471 of the Edges file, in little-endian order. -/
noncomputable def chunk00161 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 95744 1408)
/-- Records 41472 through 41727 of the Edges file, in little-endian order. -/
noncomputable def chunk00162 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 97152 1408)
/-- Records 41728 through 41983 of the Edges file, in little-endian order. -/
noncomputable def chunk00163 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 98560 1408)
/-- Records 41984 through 42239 of the Edges file, in little-endian order. -/
noncomputable def chunk00164 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 99968 1408)
/-- Records 42240 through 42495 of the Edges file, in little-endian order. -/
noncomputable def chunk00165 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 101376 1408)
/-- Records 42496 through 42751 of the Edges file, in little-endian order. -/
noncomputable def chunk00166 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 102784 1408)
/-- Records 42752 through 43007 of the Edges file, in little-endian order. -/
noncomputable def chunk00167 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 104192 1408)
/-- Records 43008 through 43263 of the Edges file, in little-endian order. -/
noncomputable def chunk00168 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 105600 1408)
/-- Records 43264 through 43519 of the Edges file, in little-endian order. -/
noncomputable def chunk00169 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 107008 1408)
/-- Records 43520 through 43775 of the Edges file, in little-endian order. -/
noncomputable def chunk00170 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 108416 1408)
/-- Records 43776 through 44031 of the Edges file, in little-endian order. -/
noncomputable def chunk00171 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 109824 1408)
/-- Records 44032 through 44287 of the Edges file, in little-endian order. -/
noncomputable def chunk00172 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 111232 1408)
/-- Records 44288 through 44543 of the Edges file, in little-endian order. -/
noncomputable def chunk00173 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 112640 1408)
/-- Records 44544 through 44799 of the Edges file, in little-endian order. -/
noncomputable def chunk00174 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 114048 1408)
/-- Records 44800 through 45055 of the Edges file, in little-endian order. -/
noncomputable def chunk00175 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 115456 1408)
/-- Records 45056 through 45311 of the Edges file, in little-endian order. -/
noncomputable def chunk00176 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 116864 1408)
/-- Records 45312 through 45567 of the Edges file, in little-endian order. -/
noncomputable def chunk00177 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 118272 1408)
/-- Records 45568 through 45823 of the Edges file, in little-endian order. -/
noncomputable def chunk00178 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 119680 1408)
/-- Records 45824 through 46079 of the Edges file, in little-endian order. -/
noncomputable def chunk00179 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 121088 1408)
/-- Records 46080 through 46335 of the Edges file, in little-endian order. -/
noncomputable def chunk00180 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 122496 1408)
/-- Records 46336 through 46591 of the Edges file, in little-endian order. -/
noncomputable def chunk00181 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 123904 1408)
/-- Records 46592 through 46847 of the Edges file, in little-endian order. -/
noncomputable def chunk00182 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 125312 1408)
/-- Records 46848 through 47103 of the Edges file, in little-endian order. -/
noncomputable def chunk00183 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 126720 1408)
/-- Records 47104 through 47359 of the Edges file, in little-endian order. -/
noncomputable def chunk00184 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 128128 1408)
/-- Records 47360 through 47615 of the Edges file, in little-endian order. -/
noncomputable def chunk00185 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part001.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

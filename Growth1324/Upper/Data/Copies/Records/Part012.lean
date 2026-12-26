module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 57600 to 62399 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 57600 through 57663 of the Copies file, in little-endian order. -/
noncomputable def chunk00900 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 0 1728)
/-- Records 57664 through 57727 of the Copies file, in little-endian order. -/
noncomputable def chunk00901 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 1728 1728)
/-- Records 57728 through 57791 of the Copies file, in little-endian order. -/
noncomputable def chunk00902 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 3456 1728)
/-- Records 57792 through 57855 of the Copies file, in little-endian order. -/
noncomputable def chunk00903 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 5184 1728)
/-- Records 57856 through 57919 of the Copies file, in little-endian order. -/
noncomputable def chunk00904 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 6912 1728)
/-- Records 57920 through 57983 of the Copies file, in little-endian order. -/
noncomputable def chunk00905 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 8640 1728)
/-- Records 57984 through 58047 of the Copies file, in little-endian order. -/
noncomputable def chunk00906 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 10368 1728)
/-- Records 58048 through 58111 of the Copies file, in little-endian order. -/
noncomputable def chunk00907 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 12096 1728)
/-- Records 58112 through 58175 of the Copies file, in little-endian order. -/
noncomputable def chunk00908 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 13824 1728)
/-- Records 58176 through 58239 of the Copies file, in little-endian order. -/
noncomputable def chunk00909 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 15552 1728)
/-- Records 58240 through 58303 of the Copies file, in little-endian order. -/
noncomputable def chunk00910 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 17280 1728)
/-- Records 58304 through 58367 of the Copies file, in little-endian order. -/
noncomputable def chunk00911 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 19008 1728)
/-- Records 58368 through 58431 of the Copies file, in little-endian order. -/
noncomputable def chunk00912 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 20736 1728)
/-- Records 58432 through 58495 of the Copies file, in little-endian order. -/
noncomputable def chunk00913 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 22464 1728)
/-- Records 58496 through 58559 of the Copies file, in little-endian order. -/
noncomputable def chunk00914 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 24192 1728)
/-- Records 58560 through 58623 of the Copies file, in little-endian order. -/
noncomputable def chunk00915 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 25920 1728)
/-- Records 58624 through 58687 of the Copies file, in little-endian order. -/
noncomputable def chunk00916 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 27648 1728)
/-- Records 58688 through 58751 of the Copies file, in little-endian order. -/
noncomputable def chunk00917 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 29376 1728)
/-- Records 58752 through 58815 of the Copies file, in little-endian order. -/
noncomputable def chunk00918 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 31104 1728)
/-- Records 58816 through 58879 of the Copies file, in little-endian order. -/
noncomputable def chunk00919 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 32832 1728)
/-- Records 58880 through 58943 of the Copies file, in little-endian order. -/
noncomputable def chunk00920 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 34560 1728)
/-- Records 58944 through 59007 of the Copies file, in little-endian order. -/
noncomputable def chunk00921 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 36288 1728)
/-- Records 59008 through 59071 of the Copies file, in little-endian order. -/
noncomputable def chunk00922 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 38016 1728)
/-- Records 59072 through 59135 of the Copies file, in little-endian order. -/
noncomputable def chunk00923 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 39744 1728)
/-- Records 59136 through 59199 of the Copies file, in little-endian order. -/
noncomputable def chunk00924 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 41472 1728)
/-- Records 59200 through 59263 of the Copies file, in little-endian order. -/
noncomputable def chunk00925 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 43200 1728)
/-- Records 59264 through 59327 of the Copies file, in little-endian order. -/
noncomputable def chunk00926 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 44928 1728)
/-- Records 59328 through 59391 of the Copies file, in little-endian order. -/
noncomputable def chunk00927 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 46656 1728)
/-- Records 59392 through 59455 of the Copies file, in little-endian order. -/
noncomputable def chunk00928 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 48384 1728)
/-- Records 59456 through 59519 of the Copies file, in little-endian order. -/
noncomputable def chunk00929 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 50112 1728)
/-- Records 59520 through 59583 of the Copies file, in little-endian order. -/
noncomputable def chunk00930 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 51840 1728)
/-- Records 59584 through 59647 of the Copies file, in little-endian order. -/
noncomputable def chunk00931 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 53568 1728)
/-- Records 59648 through 59711 of the Copies file, in little-endian order. -/
noncomputable def chunk00932 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 55296 1728)
/-- Records 59712 through 59775 of the Copies file, in little-endian order. -/
noncomputable def chunk00933 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 57024 1728)
/-- Records 59776 through 59839 of the Copies file, in little-endian order. -/
noncomputable def chunk00934 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 58752 1728)
/-- Records 59840 through 59903 of the Copies file, in little-endian order. -/
noncomputable def chunk00935 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 60480 1728)
/-- Records 59904 through 59967 of the Copies file, in little-endian order. -/
noncomputable def chunk00936 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 62208 1728)
/-- Records 59968 through 60031 of the Copies file, in little-endian order. -/
noncomputable def chunk00937 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 63936 1728)
/-- Records 60032 through 60095 of the Copies file, in little-endian order. -/
noncomputable def chunk00938 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 65664 1728)
/-- Records 60096 through 60159 of the Copies file, in little-endian order. -/
noncomputable def chunk00939 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 67392 1728)
/-- Records 60160 through 60223 of the Copies file, in little-endian order. -/
noncomputable def chunk00940 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 69120 1728)
/-- Records 60224 through 60287 of the Copies file, in little-endian order. -/
noncomputable def chunk00941 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 70848 1728)
/-- Records 60288 through 60351 of the Copies file, in little-endian order. -/
noncomputable def chunk00942 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 72576 1728)
/-- Records 60352 through 60415 of the Copies file, in little-endian order. -/
noncomputable def chunk00943 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 74304 1728)
/-- Records 60416 through 60479 of the Copies file, in little-endian order. -/
noncomputable def chunk00944 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 76032 1728)
/-- Records 60480 through 60543 of the Copies file, in little-endian order. -/
noncomputable def chunk00945 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 77760 1728)
/-- Records 60544 through 60607 of the Copies file, in little-endian order. -/
noncomputable def chunk00946 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 79488 1728)
/-- Records 60608 through 60671 of the Copies file, in little-endian order. -/
noncomputable def chunk00947 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 81216 1728)
/-- Records 60672 through 60735 of the Copies file, in little-endian order. -/
noncomputable def chunk00948 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 82944 1728)
/-- Records 60736 through 60799 of the Copies file, in little-endian order. -/
noncomputable def chunk00949 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 84672 1728)
/-- Records 60800 through 60863 of the Copies file, in little-endian order. -/
noncomputable def chunk00950 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 86400 1728)
/-- Records 60864 through 60927 of the Copies file, in little-endian order. -/
noncomputable def chunk00951 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 88128 1728)
/-- Records 60928 through 60991 of the Copies file, in little-endian order. -/
noncomputable def chunk00952 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 89856 1728)
/-- Records 60992 through 61055 of the Copies file, in little-endian order. -/
noncomputable def chunk00953 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 91584 1728)
/-- Records 61056 through 61119 of the Copies file, in little-endian order. -/
noncomputable def chunk00954 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 93312 1728)
/-- Records 61120 through 61183 of the Copies file, in little-endian order. -/
noncomputable def chunk00955 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 95040 1728)
/-- Records 61184 through 61247 of the Copies file, in little-endian order. -/
noncomputable def chunk00956 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 96768 1728)
/-- Records 61248 through 61311 of the Copies file, in little-endian order. -/
noncomputable def chunk00957 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 98496 1728)
/-- Records 61312 through 61375 of the Copies file, in little-endian order. -/
noncomputable def chunk00958 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 100224 1728)
/-- Records 61376 through 61439 of the Copies file, in little-endian order. -/
noncomputable def chunk00959 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 101952 1728)
/-- Records 61440 through 61503 of the Copies file, in little-endian order. -/
noncomputable def chunk00960 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 103680 1728)
/-- Records 61504 through 61567 of the Copies file, in little-endian order. -/
noncomputable def chunk00961 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 105408 1728)
/-- Records 61568 through 61631 of the Copies file, in little-endian order. -/
noncomputable def chunk00962 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 107136 1728)
/-- Records 61632 through 61695 of the Copies file, in little-endian order. -/
noncomputable def chunk00963 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 108864 1728)
/-- Records 61696 through 61759 of the Copies file, in little-endian order. -/
noncomputable def chunk00964 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 110592 1728)
/-- Records 61760 through 61823 of the Copies file, in little-endian order. -/
noncomputable def chunk00965 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 112320 1728)
/-- Records 61824 through 61887 of the Copies file, in little-endian order. -/
noncomputable def chunk00966 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 114048 1728)
/-- Records 61888 through 61951 of the Copies file, in little-endian order. -/
noncomputable def chunk00967 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 115776 1728)
/-- Records 61952 through 62015 of the Copies file, in little-endian order. -/
noncomputable def chunk00968 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 117504 1728)
/-- Records 62016 through 62079 of the Copies file, in little-endian order. -/
noncomputable def chunk00969 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 119232 1728)
/-- Records 62080 through 62143 of the Copies file, in little-endian order. -/
noncomputable def chunk00970 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 120960 1728)
/-- Records 62144 through 62207 of the Copies file, in little-endian order. -/
noncomputable def chunk00971 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 122688 1728)
/-- Records 62208 through 62271 of the Copies file, in little-endian order. -/
noncomputable def chunk00972 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 124416 1728)
/-- Records 62272 through 62335 of the Copies file, in little-endian order. -/
noncomputable def chunk00973 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 126144 1728)
/-- Records 62336 through 62399 of the Copies file, in little-endian order. -/
noncomputable def chunk00974 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part012.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

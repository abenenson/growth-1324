module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 62400 to 67199 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 62400 through 62463 of the Copies file, in little-endian order. -/
noncomputable def chunk00975 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 0 1728)
/-- Records 62464 through 62527 of the Copies file, in little-endian order. -/
noncomputable def chunk00976 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 1728 1728)
/-- Records 62528 through 62591 of the Copies file, in little-endian order. -/
noncomputable def chunk00977 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 3456 1728)
/-- Records 62592 through 62655 of the Copies file, in little-endian order. -/
noncomputable def chunk00978 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 5184 1728)
/-- Records 62656 through 62719 of the Copies file, in little-endian order. -/
noncomputable def chunk00979 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 6912 1728)
/-- Records 62720 through 62783 of the Copies file, in little-endian order. -/
noncomputable def chunk00980 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 8640 1728)
/-- Records 62784 through 62847 of the Copies file, in little-endian order. -/
noncomputable def chunk00981 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 10368 1728)
/-- Records 62848 through 62911 of the Copies file, in little-endian order. -/
noncomputable def chunk00982 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 12096 1728)
/-- Records 62912 through 62975 of the Copies file, in little-endian order. -/
noncomputable def chunk00983 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 13824 1728)
/-- Records 62976 through 63039 of the Copies file, in little-endian order. -/
noncomputable def chunk00984 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 15552 1728)
/-- Records 63040 through 63103 of the Copies file, in little-endian order. -/
noncomputable def chunk00985 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 17280 1728)
/-- Records 63104 through 63167 of the Copies file, in little-endian order. -/
noncomputable def chunk00986 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 19008 1728)
/-- Records 63168 through 63231 of the Copies file, in little-endian order. -/
noncomputable def chunk00987 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 20736 1728)
/-- Records 63232 through 63295 of the Copies file, in little-endian order. -/
noncomputable def chunk00988 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 22464 1728)
/-- Records 63296 through 63359 of the Copies file, in little-endian order. -/
noncomputable def chunk00989 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 24192 1728)
/-- Records 63360 through 63423 of the Copies file, in little-endian order. -/
noncomputable def chunk00990 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 25920 1728)
/-- Records 63424 through 63487 of the Copies file, in little-endian order. -/
noncomputable def chunk00991 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 27648 1728)
/-- Records 63488 through 63551 of the Copies file, in little-endian order. -/
noncomputable def chunk00992 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 29376 1728)
/-- Records 63552 through 63615 of the Copies file, in little-endian order. -/
noncomputable def chunk00993 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 31104 1728)
/-- Records 63616 through 63679 of the Copies file, in little-endian order. -/
noncomputable def chunk00994 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 32832 1728)
/-- Records 63680 through 63743 of the Copies file, in little-endian order. -/
noncomputable def chunk00995 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 34560 1728)
/-- Records 63744 through 63807 of the Copies file, in little-endian order. -/
noncomputable def chunk00996 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 36288 1728)
/-- Records 63808 through 63871 of the Copies file, in little-endian order. -/
noncomputable def chunk00997 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 38016 1728)
/-- Records 63872 through 63935 of the Copies file, in little-endian order. -/
noncomputable def chunk00998 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 39744 1728)
/-- Records 63936 through 63999 of the Copies file, in little-endian order. -/
noncomputable def chunk00999 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 41472 1728)
/-- Records 64000 through 64063 of the Copies file, in little-endian order. -/
noncomputable def chunk01000 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 43200 1728)
/-- Records 64064 through 64127 of the Copies file, in little-endian order. -/
noncomputable def chunk01001 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 44928 1728)
/-- Records 64128 through 64191 of the Copies file, in little-endian order. -/
noncomputable def chunk01002 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 46656 1728)
/-- Records 64192 through 64255 of the Copies file, in little-endian order. -/
noncomputable def chunk01003 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 48384 1728)
/-- Records 64256 through 64319 of the Copies file, in little-endian order. -/
noncomputable def chunk01004 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 50112 1728)
/-- Records 64320 through 64383 of the Copies file, in little-endian order. -/
noncomputable def chunk01005 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 51840 1728)
/-- Records 64384 through 64447 of the Copies file, in little-endian order. -/
noncomputable def chunk01006 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 53568 1728)
/-- Records 64448 through 64511 of the Copies file, in little-endian order. -/
noncomputable def chunk01007 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 55296 1728)
/-- Records 64512 through 64575 of the Copies file, in little-endian order. -/
noncomputable def chunk01008 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 57024 1728)
/-- Records 64576 through 64639 of the Copies file, in little-endian order. -/
noncomputable def chunk01009 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 58752 1728)
/-- Records 64640 through 64703 of the Copies file, in little-endian order. -/
noncomputable def chunk01010 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 60480 1728)
/-- Records 64704 through 64767 of the Copies file, in little-endian order. -/
noncomputable def chunk01011 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 62208 1728)
/-- Records 64768 through 64831 of the Copies file, in little-endian order. -/
noncomputable def chunk01012 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 63936 1728)
/-- Records 64832 through 64895 of the Copies file, in little-endian order. -/
noncomputable def chunk01013 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 65664 1728)
/-- Records 64896 through 64959 of the Copies file, in little-endian order. -/
noncomputable def chunk01014 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 67392 1728)
/-- Records 64960 through 65023 of the Copies file, in little-endian order. -/
noncomputable def chunk01015 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 69120 1728)
/-- Records 65024 through 65087 of the Copies file, in little-endian order. -/
noncomputable def chunk01016 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 70848 1728)
/-- Records 65088 through 65151 of the Copies file, in little-endian order. -/
noncomputable def chunk01017 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 72576 1728)
/-- Records 65152 through 65215 of the Copies file, in little-endian order. -/
noncomputable def chunk01018 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 74304 1728)
/-- Records 65216 through 65279 of the Copies file, in little-endian order. -/
noncomputable def chunk01019 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 76032 1728)
/-- Records 65280 through 65343 of the Copies file, in little-endian order. -/
noncomputable def chunk01020 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 77760 1728)
/-- Records 65344 through 65407 of the Copies file, in little-endian order. -/
noncomputable def chunk01021 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 79488 1728)
/-- Records 65408 through 65471 of the Copies file, in little-endian order. -/
noncomputable def chunk01022 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 81216 1728)
/-- Records 65472 through 65535 of the Copies file, in little-endian order. -/
noncomputable def chunk01023 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 82944 1728)
/-- Records 65536 through 65599 of the Copies file, in little-endian order. -/
noncomputable def chunk01024 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 84672 1728)
/-- Records 65600 through 65663 of the Copies file, in little-endian order. -/
noncomputable def chunk01025 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 86400 1728)
/-- Records 65664 through 65727 of the Copies file, in little-endian order. -/
noncomputable def chunk01026 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 88128 1728)
/-- Records 65728 through 65791 of the Copies file, in little-endian order. -/
noncomputable def chunk01027 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 89856 1728)
/-- Records 65792 through 65855 of the Copies file, in little-endian order. -/
noncomputable def chunk01028 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 91584 1728)
/-- Records 65856 through 65919 of the Copies file, in little-endian order. -/
noncomputable def chunk01029 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 93312 1728)
/-- Records 65920 through 65983 of the Copies file, in little-endian order. -/
noncomputable def chunk01030 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 95040 1728)
/-- Records 65984 through 66047 of the Copies file, in little-endian order. -/
noncomputable def chunk01031 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 96768 1728)
/-- Records 66048 through 66111 of the Copies file, in little-endian order. -/
noncomputable def chunk01032 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 98496 1728)
/-- Records 66112 through 66175 of the Copies file, in little-endian order. -/
noncomputable def chunk01033 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 100224 1728)
/-- Records 66176 through 66239 of the Copies file, in little-endian order. -/
noncomputable def chunk01034 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 101952 1728)
/-- Records 66240 through 66303 of the Copies file, in little-endian order. -/
noncomputable def chunk01035 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 103680 1728)
/-- Records 66304 through 66367 of the Copies file, in little-endian order. -/
noncomputable def chunk01036 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 105408 1728)
/-- Records 66368 through 66431 of the Copies file, in little-endian order. -/
noncomputable def chunk01037 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 107136 1728)
/-- Records 66432 through 66495 of the Copies file, in little-endian order. -/
noncomputable def chunk01038 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 108864 1728)
/-- Records 66496 through 66559 of the Copies file, in little-endian order. -/
noncomputable def chunk01039 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 110592 1728)
/-- Records 66560 through 66623 of the Copies file, in little-endian order. -/
noncomputable def chunk01040 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 112320 1728)
/-- Records 66624 through 66687 of the Copies file, in little-endian order. -/
noncomputable def chunk01041 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 114048 1728)
/-- Records 66688 through 66751 of the Copies file, in little-endian order. -/
noncomputable def chunk01042 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 115776 1728)
/-- Records 66752 through 66815 of the Copies file, in little-endian order. -/
noncomputable def chunk01043 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 117504 1728)
/-- Records 66816 through 66879 of the Copies file, in little-endian order. -/
noncomputable def chunk01044 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 119232 1728)
/-- Records 66880 through 66943 of the Copies file, in little-endian order. -/
noncomputable def chunk01045 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 120960 1728)
/-- Records 66944 through 67007 of the Copies file, in little-endian order. -/
noncomputable def chunk01046 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 122688 1728)
/-- Records 67008 through 67071 of the Copies file, in little-endian order. -/
noncomputable def chunk01047 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 124416 1728)
/-- Records 67072 through 67135 of the Copies file, in little-endian order. -/
noncomputable def chunk01048 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 126144 1728)
/-- Records 67136 through 67199 of the Copies file, in little-endian order. -/
noncomputable def chunk01049 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part013.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

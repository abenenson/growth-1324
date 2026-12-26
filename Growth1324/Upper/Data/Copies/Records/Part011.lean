module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 52800 to 57599 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 52800 through 52863 of the Copies file, in little-endian order. -/
noncomputable def chunk00825 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 0 1728)
/-- Records 52864 through 52927 of the Copies file, in little-endian order. -/
noncomputable def chunk00826 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 1728 1728)
/-- Records 52928 through 52991 of the Copies file, in little-endian order. -/
noncomputable def chunk00827 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 3456 1728)
/-- Records 52992 through 53055 of the Copies file, in little-endian order. -/
noncomputable def chunk00828 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 5184 1728)
/-- Records 53056 through 53119 of the Copies file, in little-endian order. -/
noncomputable def chunk00829 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 6912 1728)
/-- Records 53120 through 53183 of the Copies file, in little-endian order. -/
noncomputable def chunk00830 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 8640 1728)
/-- Records 53184 through 53247 of the Copies file, in little-endian order. -/
noncomputable def chunk00831 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 10368 1728)
/-- Records 53248 through 53311 of the Copies file, in little-endian order. -/
noncomputable def chunk00832 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 12096 1728)
/-- Records 53312 through 53375 of the Copies file, in little-endian order. -/
noncomputable def chunk00833 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 13824 1728)
/-- Records 53376 through 53439 of the Copies file, in little-endian order. -/
noncomputable def chunk00834 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 15552 1728)
/-- Records 53440 through 53503 of the Copies file, in little-endian order. -/
noncomputable def chunk00835 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 17280 1728)
/-- Records 53504 through 53567 of the Copies file, in little-endian order. -/
noncomputable def chunk00836 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 19008 1728)
/-- Records 53568 through 53631 of the Copies file, in little-endian order. -/
noncomputable def chunk00837 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 20736 1728)
/-- Records 53632 through 53695 of the Copies file, in little-endian order. -/
noncomputable def chunk00838 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 22464 1728)
/-- Records 53696 through 53759 of the Copies file, in little-endian order. -/
noncomputable def chunk00839 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 24192 1728)
/-- Records 53760 through 53823 of the Copies file, in little-endian order. -/
noncomputable def chunk00840 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 25920 1728)
/-- Records 53824 through 53887 of the Copies file, in little-endian order. -/
noncomputable def chunk00841 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 27648 1728)
/-- Records 53888 through 53951 of the Copies file, in little-endian order. -/
noncomputable def chunk00842 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 29376 1728)
/-- Records 53952 through 54015 of the Copies file, in little-endian order. -/
noncomputable def chunk00843 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 31104 1728)
/-- Records 54016 through 54079 of the Copies file, in little-endian order. -/
noncomputable def chunk00844 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 32832 1728)
/-- Records 54080 through 54143 of the Copies file, in little-endian order. -/
noncomputable def chunk00845 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 34560 1728)
/-- Records 54144 through 54207 of the Copies file, in little-endian order. -/
noncomputable def chunk00846 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 36288 1728)
/-- Records 54208 through 54271 of the Copies file, in little-endian order. -/
noncomputable def chunk00847 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 38016 1728)
/-- Records 54272 through 54335 of the Copies file, in little-endian order. -/
noncomputable def chunk00848 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 39744 1728)
/-- Records 54336 through 54399 of the Copies file, in little-endian order. -/
noncomputable def chunk00849 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 41472 1728)
/-- Records 54400 through 54463 of the Copies file, in little-endian order. -/
noncomputable def chunk00850 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 43200 1728)
/-- Records 54464 through 54527 of the Copies file, in little-endian order. -/
noncomputable def chunk00851 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 44928 1728)
/-- Records 54528 through 54591 of the Copies file, in little-endian order. -/
noncomputable def chunk00852 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 46656 1728)
/-- Records 54592 through 54655 of the Copies file, in little-endian order. -/
noncomputable def chunk00853 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 48384 1728)
/-- Records 54656 through 54719 of the Copies file, in little-endian order. -/
noncomputable def chunk00854 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 50112 1728)
/-- Records 54720 through 54783 of the Copies file, in little-endian order. -/
noncomputable def chunk00855 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 51840 1728)
/-- Records 54784 through 54847 of the Copies file, in little-endian order. -/
noncomputable def chunk00856 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 53568 1728)
/-- Records 54848 through 54911 of the Copies file, in little-endian order. -/
noncomputable def chunk00857 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 55296 1728)
/-- Records 54912 through 54975 of the Copies file, in little-endian order. -/
noncomputable def chunk00858 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 57024 1728)
/-- Records 54976 through 55039 of the Copies file, in little-endian order. -/
noncomputable def chunk00859 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 58752 1728)
/-- Records 55040 through 55103 of the Copies file, in little-endian order. -/
noncomputable def chunk00860 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 60480 1728)
/-- Records 55104 through 55167 of the Copies file, in little-endian order. -/
noncomputable def chunk00861 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 62208 1728)
/-- Records 55168 through 55231 of the Copies file, in little-endian order. -/
noncomputable def chunk00862 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 63936 1728)
/-- Records 55232 through 55295 of the Copies file, in little-endian order. -/
noncomputable def chunk00863 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 65664 1728)
/-- Records 55296 through 55359 of the Copies file, in little-endian order. -/
noncomputable def chunk00864 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 67392 1728)
/-- Records 55360 through 55423 of the Copies file, in little-endian order. -/
noncomputable def chunk00865 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 69120 1728)
/-- Records 55424 through 55487 of the Copies file, in little-endian order. -/
noncomputable def chunk00866 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 70848 1728)
/-- Records 55488 through 55551 of the Copies file, in little-endian order. -/
noncomputable def chunk00867 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 72576 1728)
/-- Records 55552 through 55615 of the Copies file, in little-endian order. -/
noncomputable def chunk00868 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 74304 1728)
/-- Records 55616 through 55679 of the Copies file, in little-endian order. -/
noncomputable def chunk00869 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 76032 1728)
/-- Records 55680 through 55743 of the Copies file, in little-endian order. -/
noncomputable def chunk00870 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 77760 1728)
/-- Records 55744 through 55807 of the Copies file, in little-endian order. -/
noncomputable def chunk00871 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 79488 1728)
/-- Records 55808 through 55871 of the Copies file, in little-endian order. -/
noncomputable def chunk00872 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 81216 1728)
/-- Records 55872 through 55935 of the Copies file, in little-endian order. -/
noncomputable def chunk00873 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 82944 1728)
/-- Records 55936 through 55999 of the Copies file, in little-endian order. -/
noncomputable def chunk00874 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 84672 1728)
/-- Records 56000 through 56063 of the Copies file, in little-endian order. -/
noncomputable def chunk00875 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 86400 1728)
/-- Records 56064 through 56127 of the Copies file, in little-endian order. -/
noncomputable def chunk00876 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 88128 1728)
/-- Records 56128 through 56191 of the Copies file, in little-endian order. -/
noncomputable def chunk00877 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 89856 1728)
/-- Records 56192 through 56255 of the Copies file, in little-endian order. -/
noncomputable def chunk00878 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 91584 1728)
/-- Records 56256 through 56319 of the Copies file, in little-endian order. -/
noncomputable def chunk00879 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 93312 1728)
/-- Records 56320 through 56383 of the Copies file, in little-endian order. -/
noncomputable def chunk00880 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 95040 1728)
/-- Records 56384 through 56447 of the Copies file, in little-endian order. -/
noncomputable def chunk00881 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 96768 1728)
/-- Records 56448 through 56511 of the Copies file, in little-endian order. -/
noncomputable def chunk00882 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 98496 1728)
/-- Records 56512 through 56575 of the Copies file, in little-endian order. -/
noncomputable def chunk00883 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 100224 1728)
/-- Records 56576 through 56639 of the Copies file, in little-endian order. -/
noncomputable def chunk00884 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 101952 1728)
/-- Records 56640 through 56703 of the Copies file, in little-endian order. -/
noncomputable def chunk00885 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 103680 1728)
/-- Records 56704 through 56767 of the Copies file, in little-endian order. -/
noncomputable def chunk00886 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 105408 1728)
/-- Records 56768 through 56831 of the Copies file, in little-endian order. -/
noncomputable def chunk00887 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 107136 1728)
/-- Records 56832 through 56895 of the Copies file, in little-endian order. -/
noncomputable def chunk00888 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 108864 1728)
/-- Records 56896 through 56959 of the Copies file, in little-endian order. -/
noncomputable def chunk00889 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 110592 1728)
/-- Records 56960 through 57023 of the Copies file, in little-endian order. -/
noncomputable def chunk00890 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 112320 1728)
/-- Records 57024 through 57087 of the Copies file, in little-endian order. -/
noncomputable def chunk00891 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 114048 1728)
/-- Records 57088 through 57151 of the Copies file, in little-endian order. -/
noncomputable def chunk00892 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 115776 1728)
/-- Records 57152 through 57215 of the Copies file, in little-endian order. -/
noncomputable def chunk00893 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 117504 1728)
/-- Records 57216 through 57279 of the Copies file, in little-endian order. -/
noncomputable def chunk00894 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 119232 1728)
/-- Records 57280 through 57343 of the Copies file, in little-endian order. -/
noncomputable def chunk00895 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 120960 1728)
/-- Records 57344 through 57407 of the Copies file, in little-endian order. -/
noncomputable def chunk00896 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 122688 1728)
/-- Records 57408 through 57471 of the Copies file, in little-endian order. -/
noncomputable def chunk00897 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 124416 1728)
/-- Records 57472 through 57535 of the Copies file, in little-endian order. -/
noncomputable def chunk00898 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 126144 1728)
/-- Records 57536 through 57599 of the Copies file, in little-endian order. -/
noncomputable def chunk00899 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part011.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

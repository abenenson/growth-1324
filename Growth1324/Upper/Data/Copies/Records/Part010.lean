module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 48000 to 52799 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 48000 through 48063 of the Copies file, in little-endian order. -/
noncomputable def chunk00750 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 0 1728)
/-- Records 48064 through 48127 of the Copies file, in little-endian order. -/
noncomputable def chunk00751 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 1728 1728)
/-- Records 48128 through 48191 of the Copies file, in little-endian order. -/
noncomputable def chunk00752 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 3456 1728)
/-- Records 48192 through 48255 of the Copies file, in little-endian order. -/
noncomputable def chunk00753 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 5184 1728)
/-- Records 48256 through 48319 of the Copies file, in little-endian order. -/
noncomputable def chunk00754 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 6912 1728)
/-- Records 48320 through 48383 of the Copies file, in little-endian order. -/
noncomputable def chunk00755 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 8640 1728)
/-- Records 48384 through 48447 of the Copies file, in little-endian order. -/
noncomputable def chunk00756 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 10368 1728)
/-- Records 48448 through 48511 of the Copies file, in little-endian order. -/
noncomputable def chunk00757 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 12096 1728)
/-- Records 48512 through 48575 of the Copies file, in little-endian order. -/
noncomputable def chunk00758 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 13824 1728)
/-- Records 48576 through 48639 of the Copies file, in little-endian order. -/
noncomputable def chunk00759 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 15552 1728)
/-- Records 48640 through 48703 of the Copies file, in little-endian order. -/
noncomputable def chunk00760 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 17280 1728)
/-- Records 48704 through 48767 of the Copies file, in little-endian order. -/
noncomputable def chunk00761 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 19008 1728)
/-- Records 48768 through 48831 of the Copies file, in little-endian order. -/
noncomputable def chunk00762 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 20736 1728)
/-- Records 48832 through 48895 of the Copies file, in little-endian order. -/
noncomputable def chunk00763 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 22464 1728)
/-- Records 48896 through 48959 of the Copies file, in little-endian order. -/
noncomputable def chunk00764 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 24192 1728)
/-- Records 48960 through 49023 of the Copies file, in little-endian order. -/
noncomputable def chunk00765 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 25920 1728)
/-- Records 49024 through 49087 of the Copies file, in little-endian order. -/
noncomputable def chunk00766 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 27648 1728)
/-- Records 49088 through 49151 of the Copies file, in little-endian order. -/
noncomputable def chunk00767 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 29376 1728)
/-- Records 49152 through 49215 of the Copies file, in little-endian order. -/
noncomputable def chunk00768 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 31104 1728)
/-- Records 49216 through 49279 of the Copies file, in little-endian order. -/
noncomputable def chunk00769 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 32832 1728)
/-- Records 49280 through 49343 of the Copies file, in little-endian order. -/
noncomputable def chunk00770 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 34560 1728)
/-- Records 49344 through 49407 of the Copies file, in little-endian order. -/
noncomputable def chunk00771 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 36288 1728)
/-- Records 49408 through 49471 of the Copies file, in little-endian order. -/
noncomputable def chunk00772 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 38016 1728)
/-- Records 49472 through 49535 of the Copies file, in little-endian order. -/
noncomputable def chunk00773 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 39744 1728)
/-- Records 49536 through 49599 of the Copies file, in little-endian order. -/
noncomputable def chunk00774 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 41472 1728)
/-- Records 49600 through 49663 of the Copies file, in little-endian order. -/
noncomputable def chunk00775 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 43200 1728)
/-- Records 49664 through 49727 of the Copies file, in little-endian order. -/
noncomputable def chunk00776 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 44928 1728)
/-- Records 49728 through 49791 of the Copies file, in little-endian order. -/
noncomputable def chunk00777 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 46656 1728)
/-- Records 49792 through 49855 of the Copies file, in little-endian order. -/
noncomputable def chunk00778 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 48384 1728)
/-- Records 49856 through 49919 of the Copies file, in little-endian order. -/
noncomputable def chunk00779 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 50112 1728)
/-- Records 49920 through 49983 of the Copies file, in little-endian order. -/
noncomputable def chunk00780 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 51840 1728)
/-- Records 49984 through 50047 of the Copies file, in little-endian order. -/
noncomputable def chunk00781 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 53568 1728)
/-- Records 50048 through 50111 of the Copies file, in little-endian order. -/
noncomputable def chunk00782 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 55296 1728)
/-- Records 50112 through 50175 of the Copies file, in little-endian order. -/
noncomputable def chunk00783 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 57024 1728)
/-- Records 50176 through 50239 of the Copies file, in little-endian order. -/
noncomputable def chunk00784 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 58752 1728)
/-- Records 50240 through 50303 of the Copies file, in little-endian order. -/
noncomputable def chunk00785 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 60480 1728)
/-- Records 50304 through 50367 of the Copies file, in little-endian order. -/
noncomputable def chunk00786 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 62208 1728)
/-- Records 50368 through 50431 of the Copies file, in little-endian order. -/
noncomputable def chunk00787 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 63936 1728)
/-- Records 50432 through 50495 of the Copies file, in little-endian order. -/
noncomputable def chunk00788 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 65664 1728)
/-- Records 50496 through 50559 of the Copies file, in little-endian order. -/
noncomputable def chunk00789 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 67392 1728)
/-- Records 50560 through 50623 of the Copies file, in little-endian order. -/
noncomputable def chunk00790 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 69120 1728)
/-- Records 50624 through 50687 of the Copies file, in little-endian order. -/
noncomputable def chunk00791 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 70848 1728)
/-- Records 50688 through 50751 of the Copies file, in little-endian order. -/
noncomputable def chunk00792 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 72576 1728)
/-- Records 50752 through 50815 of the Copies file, in little-endian order. -/
noncomputable def chunk00793 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 74304 1728)
/-- Records 50816 through 50879 of the Copies file, in little-endian order. -/
noncomputable def chunk00794 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 76032 1728)
/-- Records 50880 through 50943 of the Copies file, in little-endian order. -/
noncomputable def chunk00795 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 77760 1728)
/-- Records 50944 through 51007 of the Copies file, in little-endian order. -/
noncomputable def chunk00796 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 79488 1728)
/-- Records 51008 through 51071 of the Copies file, in little-endian order. -/
noncomputable def chunk00797 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 81216 1728)
/-- Records 51072 through 51135 of the Copies file, in little-endian order. -/
noncomputable def chunk00798 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 82944 1728)
/-- Records 51136 through 51199 of the Copies file, in little-endian order. -/
noncomputable def chunk00799 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 84672 1728)
/-- Records 51200 through 51263 of the Copies file, in little-endian order. -/
noncomputable def chunk00800 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 86400 1728)
/-- Records 51264 through 51327 of the Copies file, in little-endian order. -/
noncomputable def chunk00801 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 88128 1728)
/-- Records 51328 through 51391 of the Copies file, in little-endian order. -/
noncomputable def chunk00802 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 89856 1728)
/-- Records 51392 through 51455 of the Copies file, in little-endian order. -/
noncomputable def chunk00803 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 91584 1728)
/-- Records 51456 through 51519 of the Copies file, in little-endian order. -/
noncomputable def chunk00804 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 93312 1728)
/-- Records 51520 through 51583 of the Copies file, in little-endian order. -/
noncomputable def chunk00805 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 95040 1728)
/-- Records 51584 through 51647 of the Copies file, in little-endian order. -/
noncomputable def chunk00806 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 96768 1728)
/-- Records 51648 through 51711 of the Copies file, in little-endian order. -/
noncomputable def chunk00807 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 98496 1728)
/-- Records 51712 through 51775 of the Copies file, in little-endian order. -/
noncomputable def chunk00808 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 100224 1728)
/-- Records 51776 through 51839 of the Copies file, in little-endian order. -/
noncomputable def chunk00809 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 101952 1728)
/-- Records 51840 through 51903 of the Copies file, in little-endian order. -/
noncomputable def chunk00810 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 103680 1728)
/-- Records 51904 through 51967 of the Copies file, in little-endian order. -/
noncomputable def chunk00811 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 105408 1728)
/-- Records 51968 through 52031 of the Copies file, in little-endian order. -/
noncomputable def chunk00812 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 107136 1728)
/-- Records 52032 through 52095 of the Copies file, in little-endian order. -/
noncomputable def chunk00813 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 108864 1728)
/-- Records 52096 through 52159 of the Copies file, in little-endian order. -/
noncomputable def chunk00814 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 110592 1728)
/-- Records 52160 through 52223 of the Copies file, in little-endian order. -/
noncomputable def chunk00815 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 112320 1728)
/-- Records 52224 through 52287 of the Copies file, in little-endian order. -/
noncomputable def chunk00816 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 114048 1728)
/-- Records 52288 through 52351 of the Copies file, in little-endian order. -/
noncomputable def chunk00817 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 115776 1728)
/-- Records 52352 through 52415 of the Copies file, in little-endian order. -/
noncomputable def chunk00818 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 117504 1728)
/-- Records 52416 through 52479 of the Copies file, in little-endian order. -/
noncomputable def chunk00819 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 119232 1728)
/-- Records 52480 through 52543 of the Copies file, in little-endian order. -/
noncomputable def chunk00820 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 120960 1728)
/-- Records 52544 through 52607 of the Copies file, in little-endian order. -/
noncomputable def chunk00821 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 122688 1728)
/-- Records 52608 through 52671 of the Copies file, in little-endian order. -/
noncomputable def chunk00822 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 124416 1728)
/-- Records 52672 through 52735 of the Copies file, in little-endian order. -/
noncomputable def chunk00823 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 126144 1728)
/-- Records 52736 through 52799 of the Copies file, in little-endian order. -/
noncomputable def chunk00824 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part010.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 28800 to 33599 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 28800 through 28863 of the Copies file, in little-endian order. -/
noncomputable def chunk00450 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 0 1728)
/-- Records 28864 through 28927 of the Copies file, in little-endian order. -/
noncomputable def chunk00451 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 1728 1728)
/-- Records 28928 through 28991 of the Copies file, in little-endian order. -/
noncomputable def chunk00452 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 3456 1728)
/-- Records 28992 through 29055 of the Copies file, in little-endian order. -/
noncomputable def chunk00453 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 5184 1728)
/-- Records 29056 through 29119 of the Copies file, in little-endian order. -/
noncomputable def chunk00454 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 6912 1728)
/-- Records 29120 through 29183 of the Copies file, in little-endian order. -/
noncomputable def chunk00455 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 8640 1728)
/-- Records 29184 through 29247 of the Copies file, in little-endian order. -/
noncomputable def chunk00456 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 10368 1728)
/-- Records 29248 through 29311 of the Copies file, in little-endian order. -/
noncomputable def chunk00457 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 12096 1728)
/-- Records 29312 through 29375 of the Copies file, in little-endian order. -/
noncomputable def chunk00458 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 13824 1728)
/-- Records 29376 through 29439 of the Copies file, in little-endian order. -/
noncomputable def chunk00459 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 15552 1728)
/-- Records 29440 through 29503 of the Copies file, in little-endian order. -/
noncomputable def chunk00460 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 17280 1728)
/-- Records 29504 through 29567 of the Copies file, in little-endian order. -/
noncomputable def chunk00461 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 19008 1728)
/-- Records 29568 through 29631 of the Copies file, in little-endian order. -/
noncomputable def chunk00462 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 20736 1728)
/-- Records 29632 through 29695 of the Copies file, in little-endian order. -/
noncomputable def chunk00463 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 22464 1728)
/-- Records 29696 through 29759 of the Copies file, in little-endian order. -/
noncomputable def chunk00464 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 24192 1728)
/-- Records 29760 through 29823 of the Copies file, in little-endian order. -/
noncomputable def chunk00465 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 25920 1728)
/-- Records 29824 through 29887 of the Copies file, in little-endian order. -/
noncomputable def chunk00466 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 27648 1728)
/-- Records 29888 through 29951 of the Copies file, in little-endian order. -/
noncomputable def chunk00467 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 29376 1728)
/-- Records 29952 through 30015 of the Copies file, in little-endian order. -/
noncomputable def chunk00468 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 31104 1728)
/-- Records 30016 through 30079 of the Copies file, in little-endian order. -/
noncomputable def chunk00469 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 32832 1728)
/-- Records 30080 through 30143 of the Copies file, in little-endian order. -/
noncomputable def chunk00470 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 34560 1728)
/-- Records 30144 through 30207 of the Copies file, in little-endian order. -/
noncomputable def chunk00471 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 36288 1728)
/-- Records 30208 through 30271 of the Copies file, in little-endian order. -/
noncomputable def chunk00472 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 38016 1728)
/-- Records 30272 through 30335 of the Copies file, in little-endian order. -/
noncomputable def chunk00473 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 39744 1728)
/-- Records 30336 through 30399 of the Copies file, in little-endian order. -/
noncomputable def chunk00474 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 41472 1728)
/-- Records 30400 through 30463 of the Copies file, in little-endian order. -/
noncomputable def chunk00475 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 43200 1728)
/-- Records 30464 through 30527 of the Copies file, in little-endian order. -/
noncomputable def chunk00476 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 44928 1728)
/-- Records 30528 through 30591 of the Copies file, in little-endian order. -/
noncomputable def chunk00477 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 46656 1728)
/-- Records 30592 through 30655 of the Copies file, in little-endian order. -/
noncomputable def chunk00478 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 48384 1728)
/-- Records 30656 through 30719 of the Copies file, in little-endian order. -/
noncomputable def chunk00479 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 50112 1728)
/-- Records 30720 through 30783 of the Copies file, in little-endian order. -/
noncomputable def chunk00480 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 51840 1728)
/-- Records 30784 through 30847 of the Copies file, in little-endian order. -/
noncomputable def chunk00481 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 53568 1728)
/-- Records 30848 through 30911 of the Copies file, in little-endian order. -/
noncomputable def chunk00482 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 55296 1728)
/-- Records 30912 through 30975 of the Copies file, in little-endian order. -/
noncomputable def chunk00483 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 57024 1728)
/-- Records 30976 through 31039 of the Copies file, in little-endian order. -/
noncomputable def chunk00484 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 58752 1728)
/-- Records 31040 through 31103 of the Copies file, in little-endian order. -/
noncomputable def chunk00485 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 60480 1728)
/-- Records 31104 through 31167 of the Copies file, in little-endian order. -/
noncomputable def chunk00486 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 62208 1728)
/-- Records 31168 through 31231 of the Copies file, in little-endian order. -/
noncomputable def chunk00487 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 63936 1728)
/-- Records 31232 through 31295 of the Copies file, in little-endian order. -/
noncomputable def chunk00488 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 65664 1728)
/-- Records 31296 through 31359 of the Copies file, in little-endian order. -/
noncomputable def chunk00489 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 67392 1728)
/-- Records 31360 through 31423 of the Copies file, in little-endian order. -/
noncomputable def chunk00490 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 69120 1728)
/-- Records 31424 through 31487 of the Copies file, in little-endian order. -/
noncomputable def chunk00491 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 70848 1728)
/-- Records 31488 through 31551 of the Copies file, in little-endian order. -/
noncomputable def chunk00492 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 72576 1728)
/-- Records 31552 through 31615 of the Copies file, in little-endian order. -/
noncomputable def chunk00493 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 74304 1728)
/-- Records 31616 through 31679 of the Copies file, in little-endian order. -/
noncomputable def chunk00494 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 76032 1728)
/-- Records 31680 through 31743 of the Copies file, in little-endian order. -/
noncomputable def chunk00495 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 77760 1728)
/-- Records 31744 through 31807 of the Copies file, in little-endian order. -/
noncomputable def chunk00496 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 79488 1728)
/-- Records 31808 through 31871 of the Copies file, in little-endian order. -/
noncomputable def chunk00497 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 81216 1728)
/-- Records 31872 through 31935 of the Copies file, in little-endian order. -/
noncomputable def chunk00498 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 82944 1728)
/-- Records 31936 through 31999 of the Copies file, in little-endian order. -/
noncomputable def chunk00499 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 84672 1728)
/-- Records 32000 through 32063 of the Copies file, in little-endian order. -/
noncomputable def chunk00500 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 86400 1728)
/-- Records 32064 through 32127 of the Copies file, in little-endian order. -/
noncomputable def chunk00501 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 88128 1728)
/-- Records 32128 through 32191 of the Copies file, in little-endian order. -/
noncomputable def chunk00502 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 89856 1728)
/-- Records 32192 through 32255 of the Copies file, in little-endian order. -/
noncomputable def chunk00503 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 91584 1728)
/-- Records 32256 through 32319 of the Copies file, in little-endian order. -/
noncomputable def chunk00504 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 93312 1728)
/-- Records 32320 through 32383 of the Copies file, in little-endian order. -/
noncomputable def chunk00505 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 95040 1728)
/-- Records 32384 through 32447 of the Copies file, in little-endian order. -/
noncomputable def chunk00506 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 96768 1728)
/-- Records 32448 through 32511 of the Copies file, in little-endian order. -/
noncomputable def chunk00507 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 98496 1728)
/-- Records 32512 through 32575 of the Copies file, in little-endian order. -/
noncomputable def chunk00508 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 100224 1728)
/-- Records 32576 through 32639 of the Copies file, in little-endian order. -/
noncomputable def chunk00509 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 101952 1728)
/-- Records 32640 through 32703 of the Copies file, in little-endian order. -/
noncomputable def chunk00510 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 103680 1728)
/-- Records 32704 through 32767 of the Copies file, in little-endian order. -/
noncomputable def chunk00511 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 105408 1728)
/-- Records 32768 through 32831 of the Copies file, in little-endian order. -/
noncomputable def chunk00512 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 107136 1728)
/-- Records 32832 through 32895 of the Copies file, in little-endian order. -/
noncomputable def chunk00513 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 108864 1728)
/-- Records 32896 through 32959 of the Copies file, in little-endian order. -/
noncomputable def chunk00514 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 110592 1728)
/-- Records 32960 through 33023 of the Copies file, in little-endian order. -/
noncomputable def chunk00515 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 112320 1728)
/-- Records 33024 through 33087 of the Copies file, in little-endian order. -/
noncomputable def chunk00516 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 114048 1728)
/-- Records 33088 through 33151 of the Copies file, in little-endian order. -/
noncomputable def chunk00517 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 115776 1728)
/-- Records 33152 through 33215 of the Copies file, in little-endian order. -/
noncomputable def chunk00518 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 117504 1728)
/-- Records 33216 through 33279 of the Copies file, in little-endian order. -/
noncomputable def chunk00519 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 119232 1728)
/-- Records 33280 through 33343 of the Copies file, in little-endian order. -/
noncomputable def chunk00520 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 120960 1728)
/-- Records 33344 through 33407 of the Copies file, in little-endian order. -/
noncomputable def chunk00521 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 122688 1728)
/-- Records 33408 through 33471 of the Copies file, in little-endian order. -/
noncomputable def chunk00522 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 124416 1728)
/-- Records 33472 through 33535 of the Copies file, in little-endian order. -/
noncomputable def chunk00523 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 126144 1728)
/-- Records 33536 through 33599 of the Copies file, in little-endian order. -/
noncomputable def chunk00524 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part006.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

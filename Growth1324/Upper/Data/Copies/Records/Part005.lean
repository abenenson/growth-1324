module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 24000 to 28799 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 24000 through 24063 of the Copies file, in little-endian order. -/
noncomputable def chunk00375 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 0 1728)
/-- Records 24064 through 24127 of the Copies file, in little-endian order. -/
noncomputable def chunk00376 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 1728 1728)
/-- Records 24128 through 24191 of the Copies file, in little-endian order. -/
noncomputable def chunk00377 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 3456 1728)
/-- Records 24192 through 24255 of the Copies file, in little-endian order. -/
noncomputable def chunk00378 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 5184 1728)
/-- Records 24256 through 24319 of the Copies file, in little-endian order. -/
noncomputable def chunk00379 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 6912 1728)
/-- Records 24320 through 24383 of the Copies file, in little-endian order. -/
noncomputable def chunk00380 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 8640 1728)
/-- Records 24384 through 24447 of the Copies file, in little-endian order. -/
noncomputable def chunk00381 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 10368 1728)
/-- Records 24448 through 24511 of the Copies file, in little-endian order. -/
noncomputable def chunk00382 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 12096 1728)
/-- Records 24512 through 24575 of the Copies file, in little-endian order. -/
noncomputable def chunk00383 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 13824 1728)
/-- Records 24576 through 24639 of the Copies file, in little-endian order. -/
noncomputable def chunk00384 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 15552 1728)
/-- Records 24640 through 24703 of the Copies file, in little-endian order. -/
noncomputable def chunk00385 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 17280 1728)
/-- Records 24704 through 24767 of the Copies file, in little-endian order. -/
noncomputable def chunk00386 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 19008 1728)
/-- Records 24768 through 24831 of the Copies file, in little-endian order. -/
noncomputable def chunk00387 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 20736 1728)
/-- Records 24832 through 24895 of the Copies file, in little-endian order. -/
noncomputable def chunk00388 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 22464 1728)
/-- Records 24896 through 24959 of the Copies file, in little-endian order. -/
noncomputable def chunk00389 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 24192 1728)
/-- Records 24960 through 25023 of the Copies file, in little-endian order. -/
noncomputable def chunk00390 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 25920 1728)
/-- Records 25024 through 25087 of the Copies file, in little-endian order. -/
noncomputable def chunk00391 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 27648 1728)
/-- Records 25088 through 25151 of the Copies file, in little-endian order. -/
noncomputable def chunk00392 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 29376 1728)
/-- Records 25152 through 25215 of the Copies file, in little-endian order. -/
noncomputable def chunk00393 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 31104 1728)
/-- Records 25216 through 25279 of the Copies file, in little-endian order. -/
noncomputable def chunk00394 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 32832 1728)
/-- Records 25280 through 25343 of the Copies file, in little-endian order. -/
noncomputable def chunk00395 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 34560 1728)
/-- Records 25344 through 25407 of the Copies file, in little-endian order. -/
noncomputable def chunk00396 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 36288 1728)
/-- Records 25408 through 25471 of the Copies file, in little-endian order. -/
noncomputable def chunk00397 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 38016 1728)
/-- Records 25472 through 25535 of the Copies file, in little-endian order. -/
noncomputable def chunk00398 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 39744 1728)
/-- Records 25536 through 25599 of the Copies file, in little-endian order. -/
noncomputable def chunk00399 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 41472 1728)
/-- Records 25600 through 25663 of the Copies file, in little-endian order. -/
noncomputable def chunk00400 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 43200 1728)
/-- Records 25664 through 25727 of the Copies file, in little-endian order. -/
noncomputable def chunk00401 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 44928 1728)
/-- Records 25728 through 25791 of the Copies file, in little-endian order. -/
noncomputable def chunk00402 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 46656 1728)
/-- Records 25792 through 25855 of the Copies file, in little-endian order. -/
noncomputable def chunk00403 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 48384 1728)
/-- Records 25856 through 25919 of the Copies file, in little-endian order. -/
noncomputable def chunk00404 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 50112 1728)
/-- Records 25920 through 25983 of the Copies file, in little-endian order. -/
noncomputable def chunk00405 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 51840 1728)
/-- Records 25984 through 26047 of the Copies file, in little-endian order. -/
noncomputable def chunk00406 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 53568 1728)
/-- Records 26048 through 26111 of the Copies file, in little-endian order. -/
noncomputable def chunk00407 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 55296 1728)
/-- Records 26112 through 26175 of the Copies file, in little-endian order. -/
noncomputable def chunk00408 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 57024 1728)
/-- Records 26176 through 26239 of the Copies file, in little-endian order. -/
noncomputable def chunk00409 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 58752 1728)
/-- Records 26240 through 26303 of the Copies file, in little-endian order. -/
noncomputable def chunk00410 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 60480 1728)
/-- Records 26304 through 26367 of the Copies file, in little-endian order. -/
noncomputable def chunk00411 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 62208 1728)
/-- Records 26368 through 26431 of the Copies file, in little-endian order. -/
noncomputable def chunk00412 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 63936 1728)
/-- Records 26432 through 26495 of the Copies file, in little-endian order. -/
noncomputable def chunk00413 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 65664 1728)
/-- Records 26496 through 26559 of the Copies file, in little-endian order. -/
noncomputable def chunk00414 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 67392 1728)
/-- Records 26560 through 26623 of the Copies file, in little-endian order. -/
noncomputable def chunk00415 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 69120 1728)
/-- Records 26624 through 26687 of the Copies file, in little-endian order. -/
noncomputable def chunk00416 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 70848 1728)
/-- Records 26688 through 26751 of the Copies file, in little-endian order. -/
noncomputable def chunk00417 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 72576 1728)
/-- Records 26752 through 26815 of the Copies file, in little-endian order. -/
noncomputable def chunk00418 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 74304 1728)
/-- Records 26816 through 26879 of the Copies file, in little-endian order. -/
noncomputable def chunk00419 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 76032 1728)
/-- Records 26880 through 26943 of the Copies file, in little-endian order. -/
noncomputable def chunk00420 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 77760 1728)
/-- Records 26944 through 27007 of the Copies file, in little-endian order. -/
noncomputable def chunk00421 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 79488 1728)
/-- Records 27008 through 27071 of the Copies file, in little-endian order. -/
noncomputable def chunk00422 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 81216 1728)
/-- Records 27072 through 27135 of the Copies file, in little-endian order. -/
noncomputable def chunk00423 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 82944 1728)
/-- Records 27136 through 27199 of the Copies file, in little-endian order. -/
noncomputable def chunk00424 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 84672 1728)
/-- Records 27200 through 27263 of the Copies file, in little-endian order. -/
noncomputable def chunk00425 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 86400 1728)
/-- Records 27264 through 27327 of the Copies file, in little-endian order. -/
noncomputable def chunk00426 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 88128 1728)
/-- Records 27328 through 27391 of the Copies file, in little-endian order. -/
noncomputable def chunk00427 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 89856 1728)
/-- Records 27392 through 27455 of the Copies file, in little-endian order. -/
noncomputable def chunk00428 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 91584 1728)
/-- Records 27456 through 27519 of the Copies file, in little-endian order. -/
noncomputable def chunk00429 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 93312 1728)
/-- Records 27520 through 27583 of the Copies file, in little-endian order. -/
noncomputable def chunk00430 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 95040 1728)
/-- Records 27584 through 27647 of the Copies file, in little-endian order. -/
noncomputable def chunk00431 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 96768 1728)
/-- Records 27648 through 27711 of the Copies file, in little-endian order. -/
noncomputable def chunk00432 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 98496 1728)
/-- Records 27712 through 27775 of the Copies file, in little-endian order. -/
noncomputable def chunk00433 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 100224 1728)
/-- Records 27776 through 27839 of the Copies file, in little-endian order. -/
noncomputable def chunk00434 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 101952 1728)
/-- Records 27840 through 27903 of the Copies file, in little-endian order. -/
noncomputable def chunk00435 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 103680 1728)
/-- Records 27904 through 27967 of the Copies file, in little-endian order. -/
noncomputable def chunk00436 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 105408 1728)
/-- Records 27968 through 28031 of the Copies file, in little-endian order. -/
noncomputable def chunk00437 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 107136 1728)
/-- Records 28032 through 28095 of the Copies file, in little-endian order. -/
noncomputable def chunk00438 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 108864 1728)
/-- Records 28096 through 28159 of the Copies file, in little-endian order. -/
noncomputable def chunk00439 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 110592 1728)
/-- Records 28160 through 28223 of the Copies file, in little-endian order. -/
noncomputable def chunk00440 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 112320 1728)
/-- Records 28224 through 28287 of the Copies file, in little-endian order. -/
noncomputable def chunk00441 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 114048 1728)
/-- Records 28288 through 28351 of the Copies file, in little-endian order. -/
noncomputable def chunk00442 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 115776 1728)
/-- Records 28352 through 28415 of the Copies file, in little-endian order. -/
noncomputable def chunk00443 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 117504 1728)
/-- Records 28416 through 28479 of the Copies file, in little-endian order. -/
noncomputable def chunk00444 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 119232 1728)
/-- Records 28480 through 28543 of the Copies file, in little-endian order. -/
noncomputable def chunk00445 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 120960 1728)
/-- Records 28544 through 28607 of the Copies file, in little-endian order. -/
noncomputable def chunk00446 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 122688 1728)
/-- Records 28608 through 28671 of the Copies file, in little-endian order. -/
noncomputable def chunk00447 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 124416 1728)
/-- Records 28672 through 28735 of the Copies file, in little-endian order. -/
noncomputable def chunk00448 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 126144 1728)
/-- Records 28736 through 28799 of the Copies file, in little-endian order. -/
noncomputable def chunk00449 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part005.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

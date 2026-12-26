module

meta import Growth1324.Shared.RawNat

/-! Copy records, a gauge and 26 signed numbers of 64 bits. Records 33600 to 38399 of 74685, 64 to a chunk:
record `64*k+i` is `(chunk k >>> (1728*i)) % 2^1728`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Copies

/-- Records 33600 through 33663 of the Copies file, in little-endian order. -/
noncomputable def chunk00525 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 0 1728)
/-- Records 33664 through 33727 of the Copies file, in little-endian order. -/
noncomputable def chunk00526 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 1728 1728)
/-- Records 33728 through 33791 of the Copies file, in little-endian order. -/
noncomputable def chunk00527 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 3456 1728)
/-- Records 33792 through 33855 of the Copies file, in little-endian order. -/
noncomputable def chunk00528 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 5184 1728)
/-- Records 33856 through 33919 of the Copies file, in little-endian order. -/
noncomputable def chunk00529 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 6912 1728)
/-- Records 33920 through 33983 of the Copies file, in little-endian order. -/
noncomputable def chunk00530 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 8640 1728)
/-- Records 33984 through 34047 of the Copies file, in little-endian order. -/
noncomputable def chunk00531 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 10368 1728)
/-- Records 34048 through 34111 of the Copies file, in little-endian order. -/
noncomputable def chunk00532 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 12096 1728)
/-- Records 34112 through 34175 of the Copies file, in little-endian order. -/
noncomputable def chunk00533 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 13824 1728)
/-- Records 34176 through 34239 of the Copies file, in little-endian order. -/
noncomputable def chunk00534 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 15552 1728)
/-- Records 34240 through 34303 of the Copies file, in little-endian order. -/
noncomputable def chunk00535 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 17280 1728)
/-- Records 34304 through 34367 of the Copies file, in little-endian order. -/
noncomputable def chunk00536 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 19008 1728)
/-- Records 34368 through 34431 of the Copies file, in little-endian order. -/
noncomputable def chunk00537 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 20736 1728)
/-- Records 34432 through 34495 of the Copies file, in little-endian order. -/
noncomputable def chunk00538 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 22464 1728)
/-- Records 34496 through 34559 of the Copies file, in little-endian order. -/
noncomputable def chunk00539 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 24192 1728)
/-- Records 34560 through 34623 of the Copies file, in little-endian order. -/
noncomputable def chunk00540 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 25920 1728)
/-- Records 34624 through 34687 of the Copies file, in little-endian order. -/
noncomputable def chunk00541 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 27648 1728)
/-- Records 34688 through 34751 of the Copies file, in little-endian order. -/
noncomputable def chunk00542 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 29376 1728)
/-- Records 34752 through 34815 of the Copies file, in little-endian order. -/
noncomputable def chunk00543 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 31104 1728)
/-- Records 34816 through 34879 of the Copies file, in little-endian order. -/
noncomputable def chunk00544 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 32832 1728)
/-- Records 34880 through 34943 of the Copies file, in little-endian order. -/
noncomputable def chunk00545 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 34560 1728)
/-- Records 34944 through 35007 of the Copies file, in little-endian order. -/
noncomputable def chunk00546 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 36288 1728)
/-- Records 35008 through 35071 of the Copies file, in little-endian order. -/
noncomputable def chunk00547 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 38016 1728)
/-- Records 35072 through 35135 of the Copies file, in little-endian order. -/
noncomputable def chunk00548 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 39744 1728)
/-- Records 35136 through 35199 of the Copies file, in little-endian order. -/
noncomputable def chunk00549 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 41472 1728)
/-- Records 35200 through 35263 of the Copies file, in little-endian order. -/
noncomputable def chunk00550 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 43200 1728)
/-- Records 35264 through 35327 of the Copies file, in little-endian order. -/
noncomputable def chunk00551 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 44928 1728)
/-- Records 35328 through 35391 of the Copies file, in little-endian order. -/
noncomputable def chunk00552 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 46656 1728)
/-- Records 35392 through 35455 of the Copies file, in little-endian order. -/
noncomputable def chunk00553 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 48384 1728)
/-- Records 35456 through 35519 of the Copies file, in little-endian order. -/
noncomputable def chunk00554 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 50112 1728)
/-- Records 35520 through 35583 of the Copies file, in little-endian order. -/
noncomputable def chunk00555 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 51840 1728)
/-- Records 35584 through 35647 of the Copies file, in little-endian order. -/
noncomputable def chunk00556 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 53568 1728)
/-- Records 35648 through 35711 of the Copies file, in little-endian order. -/
noncomputable def chunk00557 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 55296 1728)
/-- Records 35712 through 35775 of the Copies file, in little-endian order. -/
noncomputable def chunk00558 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 57024 1728)
/-- Records 35776 through 35839 of the Copies file, in little-endian order. -/
noncomputable def chunk00559 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 58752 1728)
/-- Records 35840 through 35903 of the Copies file, in little-endian order. -/
noncomputable def chunk00560 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 60480 1728)
/-- Records 35904 through 35967 of the Copies file, in little-endian order. -/
noncomputable def chunk00561 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 62208 1728)
/-- Records 35968 through 36031 of the Copies file, in little-endian order. -/
noncomputable def chunk00562 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 63936 1728)
/-- Records 36032 through 36095 of the Copies file, in little-endian order. -/
noncomputable def chunk00563 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 65664 1728)
/-- Records 36096 through 36159 of the Copies file, in little-endian order. -/
noncomputable def chunk00564 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 67392 1728)
/-- Records 36160 through 36223 of the Copies file, in little-endian order. -/
noncomputable def chunk00565 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 69120 1728)
/-- Records 36224 through 36287 of the Copies file, in little-endian order. -/
noncomputable def chunk00566 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 70848 1728)
/-- Records 36288 through 36351 of the Copies file, in little-endian order. -/
noncomputable def chunk00567 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 72576 1728)
/-- Records 36352 through 36415 of the Copies file, in little-endian order. -/
noncomputable def chunk00568 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 74304 1728)
/-- Records 36416 through 36479 of the Copies file, in little-endian order. -/
noncomputable def chunk00569 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 76032 1728)
/-- Records 36480 through 36543 of the Copies file, in little-endian order. -/
noncomputable def chunk00570 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 77760 1728)
/-- Records 36544 through 36607 of the Copies file, in little-endian order. -/
noncomputable def chunk00571 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 79488 1728)
/-- Records 36608 through 36671 of the Copies file, in little-endian order. -/
noncomputable def chunk00572 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 81216 1728)
/-- Records 36672 through 36735 of the Copies file, in little-endian order. -/
noncomputable def chunk00573 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 82944 1728)
/-- Records 36736 through 36799 of the Copies file, in little-endian order. -/
noncomputable def chunk00574 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 84672 1728)
/-- Records 36800 through 36863 of the Copies file, in little-endian order. -/
noncomputable def chunk00575 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 86400 1728)
/-- Records 36864 through 36927 of the Copies file, in little-endian order. -/
noncomputable def chunk00576 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 88128 1728)
/-- Records 36928 through 36991 of the Copies file, in little-endian order. -/
noncomputable def chunk00577 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 89856 1728)
/-- Records 36992 through 37055 of the Copies file, in little-endian order. -/
noncomputable def chunk00578 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 91584 1728)
/-- Records 37056 through 37119 of the Copies file, in little-endian order. -/
noncomputable def chunk00579 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 93312 1728)
/-- Records 37120 through 37183 of the Copies file, in little-endian order. -/
noncomputable def chunk00580 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 95040 1728)
/-- Records 37184 through 37247 of the Copies file, in little-endian order. -/
noncomputable def chunk00581 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 96768 1728)
/-- Records 37248 through 37311 of the Copies file, in little-endian order. -/
noncomputable def chunk00582 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 98496 1728)
/-- Records 37312 through 37375 of the Copies file, in little-endian order. -/
noncomputable def chunk00583 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 100224 1728)
/-- Records 37376 through 37439 of the Copies file, in little-endian order. -/
noncomputable def chunk00584 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 101952 1728)
/-- Records 37440 through 37503 of the Copies file, in little-endian order. -/
noncomputable def chunk00585 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 103680 1728)
/-- Records 37504 through 37567 of the Copies file, in little-endian order. -/
noncomputable def chunk00586 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 105408 1728)
/-- Records 37568 through 37631 of the Copies file, in little-endian order. -/
noncomputable def chunk00587 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 107136 1728)
/-- Records 37632 through 37695 of the Copies file, in little-endian order. -/
noncomputable def chunk00588 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 108864 1728)
/-- Records 37696 through 37759 of the Copies file, in little-endian order. -/
noncomputable def chunk00589 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 110592 1728)
/-- Records 37760 through 37823 of the Copies file, in little-endian order. -/
noncomputable def chunk00590 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 112320 1728)
/-- Records 37824 through 37887 of the Copies file, in little-endian order. -/
noncomputable def chunk00591 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 114048 1728)
/-- Records 37888 through 37951 of the Copies file, in little-endian order. -/
noncomputable def chunk00592 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 115776 1728)
/-- Records 37952 through 38015 of the Copies file, in little-endian order. -/
noncomputable def chunk00593 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 117504 1728)
/-- Records 38016 through 38079 of the Copies file, in little-endian order. -/
noncomputable def chunk00594 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 119232 1728)
/-- Records 38080 through 38143 of the Copies file, in little-endian order. -/
noncomputable def chunk00595 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 120960 1728)
/-- Records 38144 through 38207 of the Copies file, in little-endian order. -/
noncomputable def chunk00596 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 122688 1728)
/-- Records 38208 through 38271 of the Copies file, in little-endian order. -/
noncomputable def chunk00597 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 124416 1728)
/-- Records 38272 through 38335 of the Copies file, in little-endian order. -/
noncomputable def chunk00598 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 126144 1728)
/-- Records 38336 through 38399 of the Copies file, in little-endian order. -/
noncomputable def chunk00599 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Copies/Part007.bin" 129600 127872 1728)

end Growth1324.Upper.Data.Decode.Copies

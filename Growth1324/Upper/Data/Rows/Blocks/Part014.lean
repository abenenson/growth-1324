module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 333312
to 357119 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 333312 through 333567 of the Edges file, in little-endian order. -/
noncomputable def chunk01302 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 0 1408)
/-- Records 333568 through 333823 of the Edges file, in little-endian order. -/
noncomputable def chunk01303 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 1408 1408)
/-- Records 333824 through 334079 of the Edges file, in little-endian order. -/
noncomputable def chunk01304 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 2816 1408)
/-- Records 334080 through 334335 of the Edges file, in little-endian order. -/
noncomputable def chunk01305 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 4224 1408)
/-- Records 334336 through 334591 of the Edges file, in little-endian order. -/
noncomputable def chunk01306 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 5632 1408)
/-- Records 334592 through 334847 of the Edges file, in little-endian order. -/
noncomputable def chunk01307 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 7040 1408)
/-- Records 334848 through 335103 of the Edges file, in little-endian order. -/
noncomputable def chunk01308 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 8448 1408)
/-- Records 335104 through 335359 of the Edges file, in little-endian order. -/
noncomputable def chunk01309 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 9856 1408)
/-- Records 335360 through 335615 of the Edges file, in little-endian order. -/
noncomputable def chunk01310 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 11264 1408)
/-- Records 335616 through 335871 of the Edges file, in little-endian order. -/
noncomputable def chunk01311 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 12672 1408)
/-- Records 335872 through 336127 of the Edges file, in little-endian order. -/
noncomputable def chunk01312 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 14080 1408)
/-- Records 336128 through 336383 of the Edges file, in little-endian order. -/
noncomputable def chunk01313 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 15488 1408)
/-- Records 336384 through 336639 of the Edges file, in little-endian order. -/
noncomputable def chunk01314 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 16896 1408)
/-- Records 336640 through 336895 of the Edges file, in little-endian order. -/
noncomputable def chunk01315 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 18304 1408)
/-- Records 336896 through 337151 of the Edges file, in little-endian order. -/
noncomputable def chunk01316 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 19712 1408)
/-- Records 337152 through 337407 of the Edges file, in little-endian order. -/
noncomputable def chunk01317 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 21120 1408)
/-- Records 337408 through 337663 of the Edges file, in little-endian order. -/
noncomputable def chunk01318 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 22528 1408)
/-- Records 337664 through 337919 of the Edges file, in little-endian order. -/
noncomputable def chunk01319 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 23936 1408)
/-- Records 337920 through 338175 of the Edges file, in little-endian order. -/
noncomputable def chunk01320 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 25344 1408)
/-- Records 338176 through 338431 of the Edges file, in little-endian order. -/
noncomputable def chunk01321 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 26752 1408)
/-- Records 338432 through 338687 of the Edges file, in little-endian order. -/
noncomputable def chunk01322 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 28160 1408)
/-- Records 338688 through 338943 of the Edges file, in little-endian order. -/
noncomputable def chunk01323 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 29568 1408)
/-- Records 338944 through 339199 of the Edges file, in little-endian order. -/
noncomputable def chunk01324 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 30976 1408)
/-- Records 339200 through 339455 of the Edges file, in little-endian order. -/
noncomputable def chunk01325 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 32384 1408)
/-- Records 339456 through 339711 of the Edges file, in little-endian order. -/
noncomputable def chunk01326 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 33792 1408)
/-- Records 339712 through 339967 of the Edges file, in little-endian order. -/
noncomputable def chunk01327 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 35200 1408)
/-- Records 339968 through 340223 of the Edges file, in little-endian order. -/
noncomputable def chunk01328 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 36608 1408)
/-- Records 340224 through 340479 of the Edges file, in little-endian order. -/
noncomputable def chunk01329 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 38016 1408)
/-- Records 340480 through 340735 of the Edges file, in little-endian order. -/
noncomputable def chunk01330 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 39424 1408)
/-- Records 340736 through 340991 of the Edges file, in little-endian order. -/
noncomputable def chunk01331 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 40832 1408)
/-- Records 340992 through 341247 of the Edges file, in little-endian order. -/
noncomputable def chunk01332 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 42240 1408)
/-- Records 341248 through 341503 of the Edges file, in little-endian order. -/
noncomputable def chunk01333 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 43648 1408)
/-- Records 341504 through 341759 of the Edges file, in little-endian order. -/
noncomputable def chunk01334 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 45056 1408)
/-- Records 341760 through 342015 of the Edges file, in little-endian order. -/
noncomputable def chunk01335 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 46464 1408)
/-- Records 342016 through 342271 of the Edges file, in little-endian order. -/
noncomputable def chunk01336 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 47872 1408)
/-- Records 342272 through 342527 of the Edges file, in little-endian order. -/
noncomputable def chunk01337 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 49280 1408)
/-- Records 342528 through 342783 of the Edges file, in little-endian order. -/
noncomputable def chunk01338 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 50688 1408)
/-- Records 342784 through 343039 of the Edges file, in little-endian order. -/
noncomputable def chunk01339 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 52096 1408)
/-- Records 343040 through 343295 of the Edges file, in little-endian order. -/
noncomputable def chunk01340 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 53504 1408)
/-- Records 343296 through 343551 of the Edges file, in little-endian order. -/
noncomputable def chunk01341 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 54912 1408)
/-- Records 343552 through 343807 of the Edges file, in little-endian order. -/
noncomputable def chunk01342 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 56320 1408)
/-- Records 343808 through 344063 of the Edges file, in little-endian order. -/
noncomputable def chunk01343 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 57728 1408)
/-- Records 344064 through 344319 of the Edges file, in little-endian order. -/
noncomputable def chunk01344 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 59136 1408)
/-- Records 344320 through 344575 of the Edges file, in little-endian order. -/
noncomputable def chunk01345 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 60544 1408)
/-- Records 344576 through 344831 of the Edges file, in little-endian order. -/
noncomputable def chunk01346 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 61952 1408)
/-- Records 344832 through 345087 of the Edges file, in little-endian order. -/
noncomputable def chunk01347 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 63360 1408)
/-- Records 345088 through 345343 of the Edges file, in little-endian order. -/
noncomputable def chunk01348 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 64768 1408)
/-- Records 345344 through 345599 of the Edges file, in little-endian order. -/
noncomputable def chunk01349 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 66176 1408)
/-- Records 345600 through 345855 of the Edges file, in little-endian order. -/
noncomputable def chunk01350 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 67584 1408)
/-- Records 345856 through 346111 of the Edges file, in little-endian order. -/
noncomputable def chunk01351 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 68992 1408)
/-- Records 346112 through 346367 of the Edges file, in little-endian order. -/
noncomputable def chunk01352 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 70400 1408)
/-- Records 346368 through 346623 of the Edges file, in little-endian order. -/
noncomputable def chunk01353 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 71808 1408)
/-- Records 346624 through 346879 of the Edges file, in little-endian order. -/
noncomputable def chunk01354 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 73216 1408)
/-- Records 346880 through 347135 of the Edges file, in little-endian order. -/
noncomputable def chunk01355 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 74624 1408)
/-- Records 347136 through 347391 of the Edges file, in little-endian order. -/
noncomputable def chunk01356 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 76032 1408)
/-- Records 347392 through 347647 of the Edges file, in little-endian order. -/
noncomputable def chunk01357 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 77440 1408)
/-- Records 347648 through 347903 of the Edges file, in little-endian order. -/
noncomputable def chunk01358 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 78848 1408)
/-- Records 347904 through 348159 of the Edges file, in little-endian order. -/
noncomputable def chunk01359 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 80256 1408)
/-- Records 348160 through 348415 of the Edges file, in little-endian order. -/
noncomputable def chunk01360 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 81664 1408)
/-- Records 348416 through 348671 of the Edges file, in little-endian order. -/
noncomputable def chunk01361 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 83072 1408)
/-- Records 348672 through 348927 of the Edges file, in little-endian order. -/
noncomputable def chunk01362 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 84480 1408)
/-- Records 348928 through 349183 of the Edges file, in little-endian order. -/
noncomputable def chunk01363 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 85888 1408)
/-- Records 349184 through 349439 of the Edges file, in little-endian order. -/
noncomputable def chunk01364 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 87296 1408)
/-- Records 349440 through 349695 of the Edges file, in little-endian order. -/
noncomputable def chunk01365 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 88704 1408)
/-- Records 349696 through 349951 of the Edges file, in little-endian order. -/
noncomputable def chunk01366 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 90112 1408)
/-- Records 349952 through 350207 of the Edges file, in little-endian order. -/
noncomputable def chunk01367 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 91520 1408)
/-- Records 350208 through 350463 of the Edges file, in little-endian order. -/
noncomputable def chunk01368 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 92928 1408)
/-- Records 350464 through 350719 of the Edges file, in little-endian order. -/
noncomputable def chunk01369 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 94336 1408)
/-- Records 350720 through 350975 of the Edges file, in little-endian order. -/
noncomputable def chunk01370 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 95744 1408)
/-- Records 350976 through 351231 of the Edges file, in little-endian order. -/
noncomputable def chunk01371 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 97152 1408)
/-- Records 351232 through 351487 of the Edges file, in little-endian order. -/
noncomputable def chunk01372 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 98560 1408)
/-- Records 351488 through 351743 of the Edges file, in little-endian order. -/
noncomputable def chunk01373 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 99968 1408)
/-- Records 351744 through 351999 of the Edges file, in little-endian order. -/
noncomputable def chunk01374 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 101376 1408)
/-- Records 352000 through 352255 of the Edges file, in little-endian order. -/
noncomputable def chunk01375 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 102784 1408)
/-- Records 352256 through 352511 of the Edges file, in little-endian order. -/
noncomputable def chunk01376 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 104192 1408)
/-- Records 352512 through 352767 of the Edges file, in little-endian order. -/
noncomputable def chunk01377 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 105600 1408)
/-- Records 352768 through 353023 of the Edges file, in little-endian order. -/
noncomputable def chunk01378 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 107008 1408)
/-- Records 353024 through 353279 of the Edges file, in little-endian order. -/
noncomputable def chunk01379 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 108416 1408)
/-- Records 353280 through 353535 of the Edges file, in little-endian order. -/
noncomputable def chunk01380 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 109824 1408)
/-- Records 353536 through 353791 of the Edges file, in little-endian order. -/
noncomputable def chunk01381 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 111232 1408)
/-- Records 353792 through 354047 of the Edges file, in little-endian order. -/
noncomputable def chunk01382 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 112640 1408)
/-- Records 354048 through 354303 of the Edges file, in little-endian order. -/
noncomputable def chunk01383 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 114048 1408)
/-- Records 354304 through 354559 of the Edges file, in little-endian order. -/
noncomputable def chunk01384 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 115456 1408)
/-- Records 354560 through 354815 of the Edges file, in little-endian order. -/
noncomputable def chunk01385 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 116864 1408)
/-- Records 354816 through 355071 of the Edges file, in little-endian order. -/
noncomputable def chunk01386 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 118272 1408)
/-- Records 355072 through 355327 of the Edges file, in little-endian order. -/
noncomputable def chunk01387 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 119680 1408)
/-- Records 355328 through 355583 of the Edges file, in little-endian order. -/
noncomputable def chunk01388 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 121088 1408)
/-- Records 355584 through 355839 of the Edges file, in little-endian order. -/
noncomputable def chunk01389 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 122496 1408)
/-- Records 355840 through 356095 of the Edges file, in little-endian order. -/
noncomputable def chunk01390 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 123904 1408)
/-- Records 356096 through 356351 of the Edges file, in little-endian order. -/
noncomputable def chunk01391 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 125312 1408)
/-- Records 356352 through 356607 of the Edges file, in little-endian order. -/
noncomputable def chunk01392 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 126720 1408)
/-- Records 356608 through 356863 of the Edges file, in little-endian order. -/
noncomputable def chunk01393 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 128128 1408)
/-- Records 356864 through 357119 of the Edges file, in little-endian order. -/
noncomputable def chunk01394 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part014.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

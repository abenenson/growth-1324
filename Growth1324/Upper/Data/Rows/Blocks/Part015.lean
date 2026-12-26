module

meta import Growth1324.Shared.RawNat

/-! Edge records of the blocks, eleven numbers of 32 bits: tier, use, copy use and eight codes. Records 357120
to 380927 of 392348, 256 to a chunk: record `256*k+i` is `(chunk k >>> (352*i)) % 2^352`. -/

set_option autoImplicit false

@[expose] public section
namespace Growth1324.Upper.Data.Decode.Edges

/-- Records 357120 through 357375 of the Edges file, in little-endian order. -/
noncomputable def chunk01395 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 0 1408)
/-- Records 357376 through 357631 of the Edges file, in little-endian order. -/
noncomputable def chunk01396 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 1408 1408)
/-- Records 357632 through 357887 of the Edges file, in little-endian order. -/
noncomputable def chunk01397 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 2816 1408)
/-- Records 357888 through 358143 of the Edges file, in little-endian order. -/
noncomputable def chunk01398 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 4224 1408)
/-- Records 358144 through 358399 of the Edges file, in little-endian order. -/
noncomputable def chunk01399 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 5632 1408)
/-- Records 358400 through 358655 of the Edges file, in little-endian order. -/
noncomputable def chunk01400 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 7040 1408)
/-- Records 358656 through 358911 of the Edges file, in little-endian order. -/
noncomputable def chunk01401 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 8448 1408)
/-- Records 358912 through 359167 of the Edges file, in little-endian order. -/
noncomputable def chunk01402 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 9856 1408)
/-- Records 359168 through 359423 of the Edges file, in little-endian order. -/
noncomputable def chunk01403 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 11264 1408)
/-- Records 359424 through 359679 of the Edges file, in little-endian order. -/
noncomputable def chunk01404 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 12672 1408)
/-- Records 359680 through 359935 of the Edges file, in little-endian order. -/
noncomputable def chunk01405 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 14080 1408)
/-- Records 359936 through 360191 of the Edges file, in little-endian order. -/
noncomputable def chunk01406 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 15488 1408)
/-- Records 360192 through 360447 of the Edges file, in little-endian order. -/
noncomputable def chunk01407 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 16896 1408)
/-- Records 360448 through 360703 of the Edges file, in little-endian order. -/
noncomputable def chunk01408 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 18304 1408)
/-- Records 360704 through 360959 of the Edges file, in little-endian order. -/
noncomputable def chunk01409 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 19712 1408)
/-- Records 360960 through 361215 of the Edges file, in little-endian order. -/
noncomputable def chunk01410 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 21120 1408)
/-- Records 361216 through 361471 of the Edges file, in little-endian order. -/
noncomputable def chunk01411 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 22528 1408)
/-- Records 361472 through 361727 of the Edges file, in little-endian order. -/
noncomputable def chunk01412 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 23936 1408)
/-- Records 361728 through 361983 of the Edges file, in little-endian order. -/
noncomputable def chunk01413 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 25344 1408)
/-- Records 361984 through 362239 of the Edges file, in little-endian order. -/
noncomputable def chunk01414 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 26752 1408)
/-- Records 362240 through 362495 of the Edges file, in little-endian order. -/
noncomputable def chunk01415 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 28160 1408)
/-- Records 362496 through 362751 of the Edges file, in little-endian order. -/
noncomputable def chunk01416 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 29568 1408)
/-- Records 362752 through 363007 of the Edges file, in little-endian order. -/
noncomputable def chunk01417 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 30976 1408)
/-- Records 363008 through 363263 of the Edges file, in little-endian order. -/
noncomputable def chunk01418 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 32384 1408)
/-- Records 363264 through 363519 of the Edges file, in little-endian order. -/
noncomputable def chunk01419 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 33792 1408)
/-- Records 363520 through 363775 of the Edges file, in little-endian order. -/
noncomputable def chunk01420 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 35200 1408)
/-- Records 363776 through 364031 of the Edges file, in little-endian order. -/
noncomputable def chunk01421 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 36608 1408)
/-- Records 364032 through 364287 of the Edges file, in little-endian order. -/
noncomputable def chunk01422 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 38016 1408)
/-- Records 364288 through 364543 of the Edges file, in little-endian order. -/
noncomputable def chunk01423 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 39424 1408)
/-- Records 364544 through 364799 of the Edges file, in little-endian order. -/
noncomputable def chunk01424 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 40832 1408)
/-- Records 364800 through 365055 of the Edges file, in little-endian order. -/
noncomputable def chunk01425 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 42240 1408)
/-- Records 365056 through 365311 of the Edges file, in little-endian order. -/
noncomputable def chunk01426 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 43648 1408)
/-- Records 365312 through 365567 of the Edges file, in little-endian order. -/
noncomputable def chunk01427 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 45056 1408)
/-- Records 365568 through 365823 of the Edges file, in little-endian order. -/
noncomputable def chunk01428 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 46464 1408)
/-- Records 365824 through 366079 of the Edges file, in little-endian order. -/
noncomputable def chunk01429 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 47872 1408)
/-- Records 366080 through 366335 of the Edges file, in little-endian order. -/
noncomputable def chunk01430 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 49280 1408)
/-- Records 366336 through 366591 of the Edges file, in little-endian order. -/
noncomputable def chunk01431 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 50688 1408)
/-- Records 366592 through 366847 of the Edges file, in little-endian order. -/
noncomputable def chunk01432 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 52096 1408)
/-- Records 366848 through 367103 of the Edges file, in little-endian order. -/
noncomputable def chunk01433 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 53504 1408)
/-- Records 367104 through 367359 of the Edges file, in little-endian order. -/
noncomputable def chunk01434 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 54912 1408)
/-- Records 367360 through 367615 of the Edges file, in little-endian order. -/
noncomputable def chunk01435 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 56320 1408)
/-- Records 367616 through 367871 of the Edges file, in little-endian order. -/
noncomputable def chunk01436 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 57728 1408)
/-- Records 367872 through 368127 of the Edges file, in little-endian order. -/
noncomputable def chunk01437 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 59136 1408)
/-- Records 368128 through 368383 of the Edges file, in little-endian order. -/
noncomputable def chunk01438 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 60544 1408)
/-- Records 368384 through 368639 of the Edges file, in little-endian order. -/
noncomputable def chunk01439 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 61952 1408)
/-- Records 368640 through 368895 of the Edges file, in little-endian order. -/
noncomputable def chunk01440 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 63360 1408)
/-- Records 368896 through 369151 of the Edges file, in little-endian order. -/
noncomputable def chunk01441 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 64768 1408)
/-- Records 369152 through 369407 of the Edges file, in little-endian order. -/
noncomputable def chunk01442 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 66176 1408)
/-- Records 369408 through 369663 of the Edges file, in little-endian order. -/
noncomputable def chunk01443 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 67584 1408)
/-- Records 369664 through 369919 of the Edges file, in little-endian order. -/
noncomputable def chunk01444 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 68992 1408)
/-- Records 369920 through 370175 of the Edges file, in little-endian order. -/
noncomputable def chunk01445 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 70400 1408)
/-- Records 370176 through 370431 of the Edges file, in little-endian order. -/
noncomputable def chunk01446 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 71808 1408)
/-- Records 370432 through 370687 of the Edges file, in little-endian order. -/
noncomputable def chunk01447 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 73216 1408)
/-- Records 370688 through 370943 of the Edges file, in little-endian order. -/
noncomputable def chunk01448 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 74624 1408)
/-- Records 370944 through 371199 of the Edges file, in little-endian order. -/
noncomputable def chunk01449 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 76032 1408)
/-- Records 371200 through 371455 of the Edges file, in little-endian order. -/
noncomputable def chunk01450 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 77440 1408)
/-- Records 371456 through 371711 of the Edges file, in little-endian order. -/
noncomputable def chunk01451 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 78848 1408)
/-- Records 371712 through 371967 of the Edges file, in little-endian order. -/
noncomputable def chunk01452 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 80256 1408)
/-- Records 371968 through 372223 of the Edges file, in little-endian order. -/
noncomputable def chunk01453 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 81664 1408)
/-- Records 372224 through 372479 of the Edges file, in little-endian order. -/
noncomputable def chunk01454 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 83072 1408)
/-- Records 372480 through 372735 of the Edges file, in little-endian order. -/
noncomputable def chunk01455 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 84480 1408)
/-- Records 372736 through 372991 of the Edges file, in little-endian order. -/
noncomputable def chunk01456 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 85888 1408)
/-- Records 372992 through 373247 of the Edges file, in little-endian order. -/
noncomputable def chunk01457 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 87296 1408)
/-- Records 373248 through 373503 of the Edges file, in little-endian order. -/
noncomputable def chunk01458 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 88704 1408)
/-- Records 373504 through 373759 of the Edges file, in little-endian order. -/
noncomputable def chunk01459 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 90112 1408)
/-- Records 373760 through 374015 of the Edges file, in little-endian order. -/
noncomputable def chunk01460 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 91520 1408)
/-- Records 374016 through 374271 of the Edges file, in little-endian order. -/
noncomputable def chunk01461 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 92928 1408)
/-- Records 374272 through 374527 of the Edges file, in little-endian order. -/
noncomputable def chunk01462 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 94336 1408)
/-- Records 374528 through 374783 of the Edges file, in little-endian order. -/
noncomputable def chunk01463 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 95744 1408)
/-- Records 374784 through 375039 of the Edges file, in little-endian order. -/
noncomputable def chunk01464 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 97152 1408)
/-- Records 375040 through 375295 of the Edges file, in little-endian order. -/
noncomputable def chunk01465 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 98560 1408)
/-- Records 375296 through 375551 of the Edges file, in little-endian order. -/
noncomputable def chunk01466 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 99968 1408)
/-- Records 375552 through 375807 of the Edges file, in little-endian order. -/
noncomputable def chunk01467 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 101376 1408)
/-- Records 375808 through 376063 of the Edges file, in little-endian order. -/
noncomputable def chunk01468 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 102784 1408)
/-- Records 376064 through 376319 of the Edges file, in little-endian order. -/
noncomputable def chunk01469 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 104192 1408)
/-- Records 376320 through 376575 of the Edges file, in little-endian order. -/
noncomputable def chunk01470 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 105600 1408)
/-- Records 376576 through 376831 of the Edges file, in little-endian order. -/
noncomputable def chunk01471 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 107008 1408)
/-- Records 376832 through 377087 of the Edges file, in little-endian order. -/
noncomputable def chunk01472 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 108416 1408)
/-- Records 377088 through 377343 of the Edges file, in little-endian order. -/
noncomputable def chunk01473 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 109824 1408)
/-- Records 377344 through 377599 of the Edges file, in little-endian order. -/
noncomputable def chunk01474 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 111232 1408)
/-- Records 377600 through 377855 of the Edges file, in little-endian order. -/
noncomputable def chunk01475 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 112640 1408)
/-- Records 377856 through 378111 of the Edges file, in little-endian order. -/
noncomputable def chunk01476 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 114048 1408)
/-- Records 378112 through 378367 of the Edges file, in little-endian order. -/
noncomputable def chunk01477 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 115456 1408)
/-- Records 378368 through 378623 of the Edges file, in little-endian order. -/
noncomputable def chunk01478 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 116864 1408)
/-- Records 378624 through 378879 of the Edges file, in little-endian order. -/
noncomputable def chunk01479 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 118272 1408)
/-- Records 378880 through 379135 of the Edges file, in little-endian order. -/
noncomputable def chunk01480 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 119680 1408)
/-- Records 379136 through 379391 of the Edges file, in little-endian order. -/
noncomputable def chunk01481 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 121088 1408)
/-- Records 379392 through 379647 of the Edges file, in little-endian order. -/
noncomputable def chunk01482 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 122496 1408)
/-- Records 379648 through 379903 of the Edges file, in little-endian order. -/
noncomputable def chunk01483 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 123904 1408)
/-- Records 379904 through 380159 of the Edges file, in little-endian order. -/
noncomputable def chunk01484 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 125312 1408)
/-- Records 380160 through 380415 of the Edges file, in little-endian order. -/
noncomputable def chunk01485 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 126720 1408)
/-- Records 380416 through 380671 of the Edges file, in little-endian order. -/
noncomputable def chunk01486 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 128128 1408)
/-- Records 380672 through 380927 of the Edges file, in little-endian order. -/
noncomputable def chunk01487 : Nat := (rawSlice% "raw/Growth1324/Upper/Data/Decode/Edges/Part015.bin" 130944 129536 1408)

end Growth1324.Upper.Data.Decode.Edges

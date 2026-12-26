import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006

/-! Rows 3072 to 4095 of the row test, window 3 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part003` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part003
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,2,3,11,12,13,14,15],[3],[0,1,2],[7,8,9,10,17,18,19,20,21,22,23,
    24,25,26,27,28,29,30,31,32,33,34,36,37,40,41,42,43,44,45,46,47,48,49,52,53,54,55,56,58,59,62,63,65,66,69,70,72,73,
    74,77,79,80,81,84,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,
    113,114,115,116,117,118,119,120,121,122,123,124,125,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,
    393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,
    421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,
    449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,474,475,476,
    477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,
    505,506,507,508,509,510,511],[0,1,2],[4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 11 (.fork 2 (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001))
    (.one 2 Edges.chunk00002)) (.fork 3 (.one 3 Edges.chunk00003) (.one 11 Edges.chunk00011))) (.fork 13 (.fork 12
    (.one 12 Edges.chunk00012) (.one 13 Edges.chunk00013)) (.fork 14 (.one 14 Edges.chunk00014) (.one 15
    Edges.chunk00015))))
  gauge := ChunkTree.get (.one 3 Gauges.chunk00003)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001)) (.one 2
    OutputStarts.chunk00002))
  out := ChunkTree.get (.fork 397 (.fork 88 (.fork 44 (.fork 27 (.fork 20 (.fork 10 (.fork 8 (.fork 7 (.one 7
    Outputs.chunk00007) (.one 8 Outputs.chunk00008)) (.fork 9 (.one 9 Outputs.chunk00009) (.one 10
    Outputs.chunk00010))) (.fork 18 (.fork 17 (.one 17 Outputs.chunk00017) (.one 18 Outputs.chunk00018)) (.fork 19
    (.one 19 Outputs.chunk00019) (.one 20 Outputs.chunk00020)))) (.fork 24 (.fork 22 (.fork 21 (.one 21
    Outputs.chunk00021) (.one 22 Outputs.chunk00022)) (.fork 23 (.one 23 Outputs.chunk00023) (.one 24
    Outputs.chunk00024))) (.fork 26 (.fork 25 (.one 25 Outputs.chunk00025) (.one 26 Outputs.chunk00026)) (.one 27
    Outputs.chunk00027)))) (.fork 34 (.fork 31 (.fork 29 (.fork 28 (.one 28 Outputs.chunk00028) (.one 29
    Outputs.chunk00029)) (.fork 30 (.one 30 Outputs.chunk00030) (.one 31 Outputs.chunk00031))) (.fork 33 (.fork 32
    (.one 32 Outputs.chunk00032) (.one 33 Outputs.chunk00033)) (.one 34 Outputs.chunk00034))) (.fork 41 (.fork 37
    (.fork 36 (.one 36 Outputs.chunk00036) (.one 37 Outputs.chunk00037)) (.fork 40 (.one 40 Outputs.chunk00040)
    (.one 41 Outputs.chunk00041))) (.fork 43 (.fork 42 (.one 42 Outputs.chunk00042) (.one 43 Outputs.chunk00043))
    (.one 44 Outputs.chunk00044))))) (.fork 65 (.fork 54 (.fork 48 (.fork 46 (.fork 45 (.one 45 Outputs.chunk00045)
    (.one 46 Outputs.chunk00046)) (.fork 47 (.one 47 Outputs.chunk00047) (.one 48 Outputs.chunk00048))) (.fork 52
    (.fork 49 (.one 49 Outputs.chunk00049) (.one 52 Outputs.chunk00052)) (.fork 53 (.one 53 Outputs.chunk00053)
    (.one 54 Outputs.chunk00054)))) (.fork 59 (.fork 56 (.fork 55 (.one 55 Outputs.chunk00055) (.one 56
    Outputs.chunk00056)) (.fork 58 (.one 58 Outputs.chunk00058) (.one 59 Outputs.chunk00059))) (.fork 63 (.fork 62
    (.one 62 Outputs.chunk00062) (.one 63 Outputs.chunk00063)) (.one 65 Outputs.chunk00065)))) (.fork 77 (.fork 72
    (.fork 69 (.fork 66 (.one 66 Outputs.chunk00066) (.one 69 Outputs.chunk00069)) (.fork 70 (.one 70
    Outputs.chunk00070) (.one 72 Outputs.chunk00072))) (.fork 74 (.fork 73 (.one 73 Outputs.chunk00073) (.one 74
    Outputs.chunk00074)) (.one 77 Outputs.chunk00077))) (.fork 84 (.fork 80 (.fork 79 (.one 79 Outputs.chunk00079)
    (.one 80 Outputs.chunk00080)) (.fork 81 (.one 81 Outputs.chunk00081) (.one 84 Outputs.chunk00084))) (.fork 87
    (.fork 86 (.one 86 Outputs.chunk00086) (.one 87 Outputs.chunk00087)) (.one 88 Outputs.chunk00088)))))) (.fork 117
    (.fork 103 (.fork 96 (.fork 92 (.fork 90 (.fork 89 (.one 89 Outputs.chunk00089) (.one 90 Outputs.chunk00090))
    (.fork 91 (.one 91 Outputs.chunk00091) (.one 92 Outputs.chunk00092))) (.fork 94 (.fork 93 (.one 93
    Outputs.chunk00093) (.one 94 Outputs.chunk00094)) (.fork 95 (.one 95 Outputs.chunk00095) (.one 96
    Outputs.chunk00096)))) (.fork 100 (.fork 98 (.fork 97 (.one 97 Outputs.chunk00097) (.one 98 Outputs.chunk00098))
    (.fork 99 (.one 99 Outputs.chunk00099) (.one 100 Outputs.chunk00100))) (.fork 102 (.fork 101 (.one 101
    Outputs.chunk00101) (.one 102 Outputs.chunk00102)) (.one 103 Outputs.chunk00103)))) (.fork 110 (.fork 107
    (.fork 105 (.fork 104 (.one 104 Outputs.chunk00104) (.one 105 Outputs.chunk00105)) (.fork 106 (.one 106
    Outputs.chunk00106) (.one 107 Outputs.chunk00107))) (.fork 109 (.fork 108 (.one 108 Outputs.chunk00108) (.one 109
    Outputs.chunk00109)) (.one 110 Outputs.chunk00110))) (.fork 114 (.fork 112 (.fork 111 (.one 111
    Outputs.chunk00111) (.one 112 Outputs.chunk00112)) (.fork 113 (.one 113 Outputs.chunk00113) (.one 114
    Outputs.chunk00114))) (.fork 116 (.fork 115 (.one 115 Outputs.chunk00115) (.one 116 Outputs.chunk00116))
    (.one 117 Outputs.chunk00117))))) (.fork 383 (.fork 124 (.fork 121 (.fork 119 (.fork 118 (.one 118
    Outputs.chunk00118) (.one 119 Outputs.chunk00119)) (.fork 120 (.one 120 Outputs.chunk00120) (.one 121
    Outputs.chunk00121))) (.fork 123 (.fork 122 (.one 122 Outputs.chunk00122) (.one 123 Outputs.chunk00123))
    (.one 124 Outputs.chunk00124))) (.fork 380 (.fork 378 (.fork 125 (.one 125 Outputs.chunk00125) (.one 378
    Outputs.chunk00378)) (.fork 379 (.one 379 Outputs.chunk00379) (.one 380 Outputs.chunk00380))) (.fork 382
    (.fork 381 (.one 381 Outputs.chunk00381) (.one 382 Outputs.chunk00382)) (.one 383 Outputs.chunk00383))))
    (.fork 390 (.fork 387 (.fork 385 (.fork 384 (.one 384 Outputs.chunk00384) (.one 385 Outputs.chunk00385))
    (.fork 386 (.one 386 Outputs.chunk00386) (.one 387 Outputs.chunk00387))) (.fork 389 (.fork 388 (.one 388
    Outputs.chunk00388) (.one 389 Outputs.chunk00389)) (.one 390 Outputs.chunk00390))) (.fork 394 (.fork 392
    (.fork 391 (.one 391 Outputs.chunk00391) (.one 392 Outputs.chunk00392)) (.fork 393 (.one 393 Outputs.chunk00393)
    (.one 394 Outputs.chunk00394))) (.fork 396 (.fork 395 (.one 395 Outputs.chunk00395) (.one 396
    Outputs.chunk00396)) (.one 397 Outputs.chunk00397))))))) (.fork 454 (.fork 426 (.fork 412 (.fork 405 (.fork 401
    (.fork 399 (.fork 398 (.one 398 Outputs.chunk00398) (.one 399 Outputs.chunk00399)) (.fork 400 (.one 400
    Outputs.chunk00400) (.one 401 Outputs.chunk00401))) (.fork 403 (.fork 402 (.one 402 Outputs.chunk00402) (.one 403
    Outputs.chunk00403)) (.fork 404 (.one 404 Outputs.chunk00404) (.one 405 Outputs.chunk00405)))) (.fork 409
    (.fork 407 (.fork 406 (.one 406 Outputs.chunk00406) (.one 407 Outputs.chunk00407)) (.fork 408 (.one 408
    Outputs.chunk00408) (.one 409 Outputs.chunk00409))) (.fork 411 (.fork 410 (.one 410 Outputs.chunk00410) (.one 411
    Outputs.chunk00411)) (.one 412 Outputs.chunk00412)))) (.fork 419 (.fork 416 (.fork 414 (.fork 413 (.one 413
    Outputs.chunk00413) (.one 414 Outputs.chunk00414)) (.fork 415 (.one 415 Outputs.chunk00415) (.one 416
    Outputs.chunk00416))) (.fork 418 (.fork 417 (.one 417 Outputs.chunk00417) (.one 418 Outputs.chunk00418))
    (.one 419 Outputs.chunk00419))) (.fork 423 (.fork 421 (.fork 420 (.one 420 Outputs.chunk00420) (.one 421
    Outputs.chunk00421)) (.fork 422 (.one 422 Outputs.chunk00422) (.one 423 Outputs.chunk00423))) (.fork 425
    (.fork 424 (.one 424 Outputs.chunk00424) (.one 425 Outputs.chunk00425)) (.one 426 Outputs.chunk00426)))))
    (.fork 440 (.fork 433 (.fork 430 (.fork 428 (.fork 427 (.one 427 Outputs.chunk00427) (.one 428
    Outputs.chunk00428)) (.fork 429 (.one 429 Outputs.chunk00429) (.one 430 Outputs.chunk00430))) (.fork 432
    (.fork 431 (.one 431 Outputs.chunk00431) (.one 432 Outputs.chunk00432)) (.one 433 Outputs.chunk00433)))
    (.fork 437 (.fork 435 (.fork 434 (.one 434 Outputs.chunk00434) (.one 435 Outputs.chunk00435)) (.fork 436
    (.one 436 Outputs.chunk00436) (.one 437 Outputs.chunk00437))) (.fork 439 (.fork 438 (.one 438 Outputs.chunk00438)
    (.one 439 Outputs.chunk00439)) (.one 440 Outputs.chunk00440)))) (.fork 447 (.fork 444 (.fork 442 (.fork 441
    (.one 441 Outputs.chunk00441) (.one 442 Outputs.chunk00442)) (.fork 443 (.one 443 Outputs.chunk00443) (.one 444
    Outputs.chunk00444))) (.fork 446 (.fork 445 (.one 445 Outputs.chunk00445) (.one 446 Outputs.chunk00446))
    (.one 447 Outputs.chunk00447))) (.fork 451 (.fork 449 (.fork 448 (.one 448 Outputs.chunk00448) (.one 449
    Outputs.chunk00449)) (.fork 450 (.one 450 Outputs.chunk00450) (.one 451 Outputs.chunk00451))) (.fork 453
    (.fork 452 (.one 452 Outputs.chunk00452) (.one 453 Outputs.chunk00453)) (.one 454 Outputs.chunk00454))))))
    (.fork 483 (.fork 469 (.fork 462 (.fork 458 (.fork 456 (.fork 455 (.one 455 Outputs.chunk00455) (.one 456
    Outputs.chunk00456)) (.fork 457 (.one 457 Outputs.chunk00457) (.one 458 Outputs.chunk00458))) (.fork 460
    (.fork 459 (.one 459 Outputs.chunk00459) (.one 460 Outputs.chunk00460)) (.fork 461 (.one 461 Outputs.chunk00461)
    (.one 462 Outputs.chunk00462)))) (.fork 466 (.fork 464 (.fork 463 (.one 463 Outputs.chunk00463) (.one 464
    Outputs.chunk00464)) (.fork 465 (.one 465 Outputs.chunk00465) (.one 466 Outputs.chunk00466))) (.fork 468
    (.fork 467 (.one 467 Outputs.chunk00467) (.one 468 Outputs.chunk00468)) (.one 469 Outputs.chunk00469))))
    (.fork 476 (.fork 473 (.fork 471 (.fork 470 (.one 470 Outputs.chunk00470) (.one 471 Outputs.chunk00471))
    (.fork 472 (.one 472 Outputs.chunk00472) (.one 473 Outputs.chunk00473))) (.fork 475 (.fork 474 (.one 474
    Outputs.chunk00474) (.one 475 Outputs.chunk00475)) (.one 476 Outputs.chunk00476))) (.fork 480 (.fork 478
    (.fork 477 (.one 477 Outputs.chunk00477) (.one 478 Outputs.chunk00478)) (.fork 479 (.one 479 Outputs.chunk00479)
    (.one 480 Outputs.chunk00480))) (.fork 482 (.fork 481 (.one 481 Outputs.chunk00481) (.one 482
    Outputs.chunk00482)) (.one 483 Outputs.chunk00483))))) (.fork 497 (.fork 490 (.fork 487 (.fork 485 (.fork 484
    (.one 484 Outputs.chunk00484) (.one 485 Outputs.chunk00485)) (.fork 486 (.one 486 Outputs.chunk00486) (.one 487
    Outputs.chunk00487))) (.fork 489 (.fork 488 (.one 488 Outputs.chunk00488) (.one 489 Outputs.chunk00489))
    (.one 490 Outputs.chunk00490))) (.fork 494 (.fork 492 (.fork 491 (.one 491 Outputs.chunk00491) (.one 492
    Outputs.chunk00492)) (.fork 493 (.one 493 Outputs.chunk00493) (.one 494 Outputs.chunk00494))) (.fork 496
    (.fork 495 (.one 495 Outputs.chunk00495) (.one 496 Outputs.chunk00496)) (.one 497 Outputs.chunk00497))))
    (.fork 504 (.fork 501 (.fork 499 (.fork 498 (.one 498 Outputs.chunk00498) (.one 499 Outputs.chunk00499))
    (.fork 500 (.one 500 Outputs.chunk00500) (.one 501 Outputs.chunk00501))) (.fork 503 (.fork 502 (.one 502
    Outputs.chunk00502) (.one 503 Outputs.chunk00503)) (.one 504 Outputs.chunk00504))) (.fork 508 (.fork 506
    (.fork 505 (.one 505 Outputs.chunk00505) (.one 506 Outputs.chunk00506)) (.fork 507 (.one 507 Outputs.chunk00507)
    (.one 508 Outputs.chunk00508))) (.fork 510 (.fork 509 (.one 509 Outputs.chunk00509) (.one 510
    Outputs.chunk00510)) (.one 511 Outputs.chunk00511))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.one 2
    CopyStarts.chunk00002))
  copy := ChunkTree.get (.fork 33 (.fork 19 (.fork 12 (.fork 8 (.fork 5 (.fork 4 (.one 4 Copies.chunk00004) (.one 5
    Copies.chunk00005)) (.fork 6 (.one 6 Copies.chunk00006) (.one 8 Copies.chunk00008))) (.fork 10 (.fork 9 (.one 9
    Copies.chunk00009) (.one 10 Copies.chunk00010)) (.fork 11 (.one 11 Copies.chunk00011) (.one 12
    Copies.chunk00012)))) (.fork 16 (.fork 14 (.fork 13 (.one 13 Copies.chunk00013) (.one 14 Copies.chunk00014))
    (.fork 15 (.one 15 Copies.chunk00015) (.one 16 Copies.chunk00016))) (.fork 18 (.fork 17 (.one 17
    Copies.chunk00017) (.one 18 Copies.chunk00018)) (.one 19 Copies.chunk00019)))) (.fork 26 (.fork 23 (.fork 21
    (.fork 20 (.one 20 Copies.chunk00020) (.one 21 Copies.chunk00021)) (.fork 22 (.one 22 Copies.chunk00022) (.one 23
    Copies.chunk00023))) (.fork 25 (.fork 24 (.one 24 Copies.chunk00024) (.one 25 Copies.chunk00025)) (.one 26
    Copies.chunk00026))) (.fork 30 (.fork 28 (.fork 27 (.one 27 Copies.chunk00027) (.one 28 Copies.chunk00028))
    (.fork 29 (.one 29 Copies.chunk00029) (.one 30 Copies.chunk00030))) (.fork 32 (.fork 31 (.one 31
    Copies.chunk00031) (.one 32 Copies.chunk00032)) (.one 33 Copies.chunk00033))))) (.fork 47 (.fork 40 (.fork 37
    (.fork 35 (.fork 34 (.one 34 Copies.chunk00034) (.one 35 Copies.chunk00035)) (.fork 36 (.one 36
    Copies.chunk00036) (.one 37 Copies.chunk00037))) (.fork 39 (.fork 38 (.one 38 Copies.chunk00038) (.one 39
    Copies.chunk00039)) (.one 40 Copies.chunk00040))) (.fork 44 (.fork 42 (.fork 41 (.one 41 Copies.chunk00041)
    (.one 42 Copies.chunk00042)) (.fork 43 (.one 43 Copies.chunk00043) (.one 44 Copies.chunk00044))) (.fork 46
    (.fork 45 (.one 45 Copies.chunk00045) (.one 46 Copies.chunk00046)) (.one 47 Copies.chunk00047)))) (.fork 54
    (.fork 51 (.fork 49 (.fork 48 (.one 48 Copies.chunk00048) (.one 49 Copies.chunk00049)) (.fork 50 (.one 50
    Copies.chunk00050) (.one 51 Copies.chunk00051))) (.fork 53 (.fork 52 (.one 52 Copies.chunk00052) (.one 53
    Copies.chunk00053)) (.one 54 Copies.chunk00054))) (.fork 58 (.fork 56 (.fork 55 (.one 55 Copies.chunk00055)
    (.one 56 Copies.chunk00056)) (.fork 57 (.one 57 Copies.chunk00057) (.one 58 Copies.chunk00058))) (.fork 60
    (.fork 59 (.one 59 Copies.chunk00059) (.one 60 Copies.chunk00060)) (.one 61 Copies.chunk00061))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 3072 to 3079. -/
theorem rows000 : run test 3072 8 = true := by decide +kernel
/-- Rows 3080 to 3087. -/
theorem rows001 : run test 3080 8 = true := by decide +kernel
/-- Rows 3088 to 3095. -/
theorem rows002 : run test 3088 8 = true := by decide +kernel
/-- Rows 3096 to 3103. -/
theorem rows003 : run test 3096 8 = true := by decide +kernel
/-- Rows 3104 to 3111. -/
theorem rows004 : run test 3104 8 = true := by decide +kernel
/-- Rows 3112 to 3119. -/
theorem rows005 : run test 3112 8 = true := by decide +kernel
/-- Rows 3120 to 3127. -/
theorem rows006 : run test 3120 8 = true := by decide +kernel
/-- Rows 3128 to 3135. -/
theorem rows007 : run test 3128 8 = true := by decide +kernel
/-- Rows 3136 to 3143. -/
theorem rows008 : run test 3136 8 = true := by decide +kernel
/-- Rows 3144 to 3151. -/
theorem rows009 : run test 3144 8 = true := by decide +kernel
/-- Rows 3152 to 3159. -/
theorem rows010 : run test 3152 8 = true := by decide +kernel
/-- Rows 3160 to 3167. -/
theorem rows011 : run test 3160 8 = true := by decide +kernel
/-- Rows 3168 to 3175. -/
theorem rows012 : run test 3168 8 = true := by decide +kernel
/-- Rows 3176 to 3183. -/
theorem rows013 : run test 3176 8 = true := by decide +kernel
/-- Rows 3184 to 3191. -/
theorem rows014 : run test 3184 8 = true := by decide +kernel
/-- Rows 3192 to 3199. -/
theorem rows015 : run test 3192 8 = true := by decide +kernel
/-- Rows 3200 to 3207. -/
theorem rows016 : run test 3200 8 = true := by decide +kernel
/-- Rows 3208 to 3215. -/
theorem rows017 : run test 3208 8 = true := by decide +kernel
/-- Rows 3216 to 3223. -/
theorem rows018 : run test 3216 8 = true := by decide +kernel
/-- Rows 3224 to 3231. -/
theorem rows019 : run test 3224 8 = true := by decide +kernel
/-- Rows 3232 to 3239. -/
theorem rows020 : run test 3232 8 = true := by decide +kernel
/-- Rows 3240 to 3247. -/
theorem rows021 : run test 3240 8 = true := by decide +kernel
/-- Rows 3248 to 3255. -/
theorem rows022 : run test 3248 8 = true := by decide +kernel
/-- Rows 3256 to 3263. -/
theorem rows023 : run test 3256 8 = true := by decide +kernel
/-- Rows 3264 to 3271. -/
theorem rows024 : run test 3264 8 = true := by decide +kernel
/-- Rows 3272 to 3279. -/
theorem rows025 : run test 3272 8 = true := by decide +kernel
/-- Rows 3280 to 3287. -/
theorem rows026 : run test 3280 8 = true := by decide +kernel
/-- Rows 3288 to 3295. -/
theorem rows027 : run test 3288 8 = true := by decide +kernel
/-- Rows 3296 to 3303. -/
theorem rows028 : run test 3296 8 = true := by decide +kernel
/-- Rows 3304 to 3311. -/
theorem rows029 : run test 3304 8 = true := by decide +kernel
/-- Rows 3312 to 3319. -/
theorem rows030 : run test 3312 8 = true := by decide +kernel
/-- Rows 3320 to 3327. -/
theorem rows031 : run test 3320 8 = true := by decide +kernel
/-- Rows 3328 to 3335. -/
theorem rows032 : run test 3328 8 = true := by decide +kernel
/-- Rows 3336 to 3343. -/
theorem rows033 : run test 3336 8 = true := by decide +kernel
/-- Rows 3344 to 3351. -/
theorem rows034 : run test 3344 8 = true := by decide +kernel
/-- Rows 3352 to 3359. -/
theorem rows035 : run test 3352 8 = true := by decide +kernel
/-- Rows 3360 to 3367. -/
theorem rows036 : run test 3360 8 = true := by decide +kernel
/-- Rows 3368 to 3375. -/
theorem rows037 : run test 3368 8 = true := by decide +kernel
/-- Rows 3376 to 3383. -/
theorem rows038 : run test 3376 8 = true := by decide +kernel
/-- Rows 3384 to 3391. -/
theorem rows039 : run test 3384 8 = true := by decide +kernel
/-- Rows 3392 to 3399. -/
theorem rows040 : run test 3392 8 = true := by decide +kernel
/-- Rows 3400 to 3407. -/
theorem rows041 : run test 3400 8 = true := by decide +kernel
/-- Rows 3408 to 3415. -/
theorem rows042 : run test 3408 8 = true := by decide +kernel
/-- Rows 3416 to 3423. -/
theorem rows043 : run test 3416 8 = true := by decide +kernel
/-- Rows 3424 to 3431. -/
theorem rows044 : run test 3424 8 = true := by decide +kernel
/-- Rows 3432 to 3439. -/
theorem rows045 : run test 3432 8 = true := by decide +kernel
/-- Rows 3440 to 3447. -/
theorem rows046 : run test 3440 8 = true := by decide +kernel
/-- Rows 3448 to 3455. -/
theorem rows047 : run test 3448 8 = true := by decide +kernel
/-- Rows 3456 to 3463. -/
theorem rows048 : run test 3456 8 = true := by decide +kernel
/-- Rows 3464 to 3471. -/
theorem rows049 : run test 3464 8 = true := by decide +kernel
/-- Rows 3472 to 3479. -/
theorem rows050 : run test 3472 8 = true := by decide +kernel
/-- Rows 3480 to 3487. -/
theorem rows051 : run test 3480 8 = true := by decide +kernel
/-- Rows 3488 to 3495. -/
theorem rows052 : run test 3488 8 = true := by decide +kernel
/-- Rows 3496 to 3503. -/
theorem rows053 : run test 3496 8 = true := by decide +kernel
/-- Rows 3504 to 3511. -/
theorem rows054 : run test 3504 8 = true := by decide +kernel
/-- Rows 3512 to 3519. -/
theorem rows055 : run test 3512 8 = true := by decide +kernel
/-- Rows 3520 to 3527. -/
theorem rows056 : run test 3520 8 = true := by decide +kernel
/-- Rows 3528 to 3535. -/
theorem rows057 : run test 3528 8 = true := by decide +kernel
/-- Rows 3536 to 3543. -/
theorem rows058 : run test 3536 8 = true := by decide +kernel
/-- Rows 3544 to 3551. -/
theorem rows059 : run test 3544 8 = true := by decide +kernel
/-- Rows 3552 to 3559. -/
theorem rows060 : run test 3552 8 = true := by decide +kernel
/-- Rows 3560 to 3567. -/
theorem rows061 : run test 3560 8 = true := by decide +kernel
/-- Rows 3568 to 3575. -/
theorem rows062 : run test 3568 8 = true := by decide +kernel
/-- Rows 3576 to 3583. -/
theorem rows063 : run test 3576 8 = true := by decide +kernel
/-- Rows 3584 to 3591. -/
theorem rows064 : run test 3584 8 = true := by decide +kernel
/-- Rows 3592 to 3599. -/
theorem rows065 : run test 3592 8 = true := by decide +kernel
/-- Rows 3600 to 3607. -/
theorem rows066 : run test 3600 8 = true := by decide +kernel
/-- Rows 3608 to 3615. -/
theorem rows067 : run test 3608 8 = true := by decide +kernel
/-- Rows 3616 to 3623. -/
theorem rows068 : run test 3616 8 = true := by decide +kernel
/-- Rows 3624 to 3631. -/
theorem rows069 : run test 3624 8 = true := by decide +kernel
/-- Rows 3632 to 3639. -/
theorem rows070 : run test 3632 8 = true := by decide +kernel
/-- Rows 3640 to 3647. -/
theorem rows071 : run test 3640 8 = true := by decide +kernel
/-- Rows 3648 to 3655. -/
theorem rows072 : run test 3648 8 = true := by decide +kernel
/-- Rows 3656 to 3663. -/
theorem rows073 : run test 3656 8 = true := by decide +kernel
/-- Rows 3664 to 3671. -/
theorem rows074 : run test 3664 8 = true := by decide +kernel
/-- Rows 3672 to 3679. -/
theorem rows075 : run test 3672 8 = true := by decide +kernel
/-- Rows 3680 to 3687. -/
theorem rows076 : run test 3680 8 = true := by decide +kernel
/-- Rows 3688 to 3695. -/
theorem rows077 : run test 3688 8 = true := by decide +kernel
/-- Rows 3696 to 3703. -/
theorem rows078 : run test 3696 8 = true := by decide +kernel
/-- Rows 3704 to 3711. -/
theorem rows079 : run test 3704 8 = true := by decide +kernel
/-- Rows 3712 to 3719. -/
theorem rows080 : run test 3712 8 = true := by decide +kernel
/-- Rows 3720 to 3727. -/
theorem rows081 : run test 3720 8 = true := by decide +kernel
/-- Rows 3728 to 3735. -/
theorem rows082 : run test 3728 8 = true := by decide +kernel
/-- Rows 3736 to 3743. -/
theorem rows083 : run test 3736 8 = true := by decide +kernel
/-- Rows 3744 to 3751. -/
theorem rows084 : run test 3744 8 = true := by decide +kernel
/-- Rows 3752 to 3759. -/
theorem rows085 : run test 3752 8 = true := by decide +kernel
/-- Rows 3760 to 3767. -/
theorem rows086 : run test 3760 8 = true := by decide +kernel
/-- Rows 3768 to 3775. -/
theorem rows087 : run test 3768 8 = true := by decide +kernel
/-- Rows 3776 to 3783. -/
theorem rows088 : run test 3776 8 = true := by decide +kernel
/-- Rows 3784 to 3791. -/
theorem rows089 : run test 3784 8 = true := by decide +kernel
/-- Rows 3792 to 3799. -/
theorem rows090 : run test 3792 8 = true := by decide +kernel
/-- Rows 3800 to 3807. -/
theorem rows091 : run test 3800 8 = true := by decide +kernel
/-- Rows 3808 to 3815. -/
theorem rows092 : run test 3808 8 = true := by decide +kernel
/-- Rows 3816 to 3823. -/
theorem rows093 : run test 3816 8 = true := by decide +kernel
/-- Rows 3824 to 3831. -/
theorem rows094 : run test 3824 8 = true := by decide +kernel
/-- Rows 3832 to 3839. -/
theorem rows095 : run test 3832 8 = true := by decide +kernel
/-- Rows 3840 to 3847. -/
theorem rows096 : run test 3840 8 = true := by decide +kernel
/-- Rows 3848 to 3855. -/
theorem rows097 : run test 3848 8 = true := by decide +kernel
/-- Rows 3856 to 3863. -/
theorem rows098 : run test 3856 8 = true := by decide +kernel
/-- Rows 3864 to 3871. -/
theorem rows099 : run test 3864 8 = true := by decide +kernel
/-- Rows 3872 to 3879. -/
theorem rows100 : run test 3872 8 = true := by decide +kernel
/-- Rows 3880 to 3887. -/
theorem rows101 : run test 3880 8 = true := by decide +kernel
/-- Rows 3888 to 3895. -/
theorem rows102 : run test 3888 8 = true := by decide +kernel
/-- Rows 3896 to 3903. -/
theorem rows103 : run test 3896 8 = true := by decide +kernel
/-- Rows 3904 to 3911. -/
theorem rows104 : run test 3904 8 = true := by decide +kernel
/-- Rows 3912 to 3919. -/
theorem rows105 : run test 3912 8 = true := by decide +kernel
/-- Rows 3920 to 3927. -/
theorem rows106 : run test 3920 8 = true := by decide +kernel
/-- Rows 3928 to 3935. -/
theorem rows107 : run test 3928 8 = true := by decide +kernel
/-- Rows 3936 to 3943. -/
theorem rows108 : run test 3936 8 = true := by decide +kernel
/-- Rows 3944 to 3951. -/
theorem rows109 : run test 3944 8 = true := by decide +kernel
/-- Rows 3952 to 3959. -/
theorem rows110 : run test 3952 8 = true := by decide +kernel
/-- Rows 3960 to 3967. -/
theorem rows111 : run test 3960 8 = true := by decide +kernel
/-- Rows 3968 to 3975. -/
theorem rows112 : run test 3968 8 = true := by decide +kernel
/-- Rows 3976 to 3983. -/
theorem rows113 : run test 3976 8 = true := by decide +kernel
/-- Rows 3984 to 3991. -/
theorem rows114 : run test 3984 8 = true := by decide +kernel
/-- Rows 3992 to 3999. -/
theorem rows115 : run test 3992 8 = true := by decide +kernel
/-- Rows 4000 to 4007. -/
theorem rows116 : run test 4000 8 = true := by decide +kernel
/-- Rows 4008 to 4015. -/
theorem rows117 : run test 4008 8 = true := by decide +kernel
/-- Rows 4016 to 4023. -/
theorem rows118 : run test 4016 8 = true := by decide +kernel
/-- Rows 4024 to 4031. -/
theorem rows119 : run test 4024 8 = true := by decide +kernel
/-- Rows 4032 to 4039. -/
theorem rows120 : run test 4032 8 = true := by decide +kernel
/-- Rows 4040 to 4047. -/
theorem rows121 : run test 4040 8 = true := by decide +kernel
/-- Rows 4048 to 4055. -/
theorem rows122 : run test 4048 8 = true := by decide +kernel
/-- Rows 4056 to 4063. -/
theorem rows123 : run test 4056 8 = true := by decide +kernel
/-- Rows 4064 to 4071. -/
theorem rows124 : run test 4064 8 = true := by decide +kernel
/-- Rows 4072 to 4079. -/
theorem rows125 : run test 4072 8 = true := by decide +kernel
/-- Rows 4080 to 4087. -/
theorem rows126 : run test 4080 8 = true := by decide +kernel
/-- Rows 4088 to 4095. -/
theorem rows127 : run test 4088 8 = true := by decide +kernel

/-- Rows 3072 to 3199 pass. -/
theorem upto0016 : Upto test 3072 128 :=
  Upto.nil (p := test) (a := 3072) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 3072 to 3327 pass. -/
theorem upto0032 : Upto test 3072 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 3072 to 3455 pass. -/
theorem upto0048 : Upto test 3072 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 3072 to 3583 pass. -/
theorem upto0064 : Upto test 3072 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 3072 to 3711 pass. -/
theorem upto0080 : Upto test 3072 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 3072 to 3839 pass. -/
theorem upto0096 : Upto test 3072 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 3072 to 3967 pass. -/
theorem upto0112 : Upto test 3072 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 3072 to 4095 pass. -/
theorem rows : Upto test 3072 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part003

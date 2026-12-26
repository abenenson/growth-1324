import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part070

/-! Rows 102400 to 103423 of the row test, window 100 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part100` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part100
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[293,294,295,388,390,391,392,394,397,398,399,400,401,402,403],[100],
    [36,48,49,50],[3128,3129,3134,3135,3146,3147,3152,3153,3154,3155,3156,3158,3159,3162,3163,3164,3165,3166,3167,
    3168,3169,3170,5325,5326,5327,5328,5329,5330,5331,5332,5333,5334,5335,5336,5337,5338,5339,5340,5341,5347,5348,
    5349,5350,5351,5352,5353,5354,5355,5356,5357,5358,5359,5360,5361,5362,5369,5370,5371,5372,5373,5374,5375,5376,
    5382,5383,5384,5385,5386,5387,5388,5389,5402,5403,5404,5405,5406,5407,5408,5409,5410,5411,5412,5413,5414,5415,
    5416,5417,5418,5419,5420,5421,5422,5423,5424,5425,5426,5428,5429,5430,5431,5432,5433,5434,5435,5436,5437,5438,
    5439,5440,5441,5442,5443,5444,5445,5446,5447,5448,5449,5450,5451,5452,5453,5454,5455,5456,5457,5458,5459,5460,
    5461,5462,5463,5464,5465,5466,5467,5468,5469,5470,5471,5472,5473,5474,5475,5476,5477,5478,5479,5480,5481,5482,
    5483,5484,5485,5486],[36,48,49,50],[251,255,263,267,269,270,439,440,441,442,443,444,445,446,447,448,449,450,451,
    452,453,454,455,456,457,458,459,460],[0,9,43,66,76,98],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 394 (.fork 388 (.fork 294 (.fork 293 (.one 293 Edges.chunk00293) (.one 294
    Edges.chunk00294)) (.fork 295 (.one 295 Edges.chunk00295) (.one 388 Edges.chunk00388))) (.fork 391 (.fork 390
    (.one 390 Edges.chunk00390) (.one 391 Edges.chunk00391)) (.fork 392 (.one 392 Edges.chunk00392) (.one 394
    Edges.chunk00394)))) (.fork 400 (.fork 398 (.fork 397 (.one 397 Edges.chunk00397) (.one 398 Edges.chunk00398))
    (.fork 399 (.one 399 Edges.chunk00399) (.one 400 Edges.chunk00400))) (.fork 402 (.fork 401 (.one 401
    Edges.chunk00401) (.one 402 Edges.chunk00402)) (.one 403 Edges.chunk00403))))
  gauge := ChunkTree.get (.one 100 Gauges.chunk00100)
  start := ChunkTree.get (.fork 48 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 48 OutputStarts.chunk00048))
    (.fork 49 (.one 49 OutputStarts.chunk00049) (.one 50 OutputStarts.chunk00050)))
  out := ChunkTree.get (.fork 5408 (.fork 5341 (.fork 3168 (.fork 3155 (.fork 3146 (.fork 3134 (.fork 3129
    (.fork 3128 (.one 3128 Outputs.chunk03128) (.one 3129 Outputs.chunk03129)) (.one 3134 Outputs.chunk03134))
    (.fork 3135 (.one 3135 Outputs.chunk03135) (.one 3146 Outputs.chunk03146))) (.fork 3153 (.fork 3152 (.fork 3147
    (.one 3147 Outputs.chunk03147) (.one 3152 Outputs.chunk03152)) (.one 3153 Outputs.chunk03153)) (.fork 3154
    (.one 3154 Outputs.chunk03154) (.one 3155 Outputs.chunk03155)))) (.fork 3163 (.fork 3159 (.fork 3158 (.fork 3156
    (.one 3156 Outputs.chunk03156) (.one 3158 Outputs.chunk03158)) (.one 3159 Outputs.chunk03159)) (.fork 3162
    (.one 3162 Outputs.chunk03162) (.one 3163 Outputs.chunk03163))) (.fork 3166 (.fork 3165 (.fork 3164 (.one 3164
    Outputs.chunk03164) (.one 3165 Outputs.chunk03165)) (.one 3166 Outputs.chunk03166)) (.fork 3167 (.one 3167
    Outputs.chunk03167) (.one 3168 Outputs.chunk03168))))) (.fork 5332 (.fork 5327 (.fork 5325 (.fork 3170
    (.fork 3169 (.one 3169 Outputs.chunk03169) (.one 3170 Outputs.chunk03170)) (.one 5325 Outputs.chunk05325))
    (.fork 5326 (.one 5326 Outputs.chunk05326) (.one 5327 Outputs.chunk05327))) (.fork 5330 (.fork 5329 (.fork 5328
    (.one 5328 Outputs.chunk05328) (.one 5329 Outputs.chunk05329)) (.one 5330 Outputs.chunk05330)) (.fork 5331
    (.one 5331 Outputs.chunk05331) (.one 5332 Outputs.chunk05332)))) (.fork 5337 (.fork 5335 (.fork 5334 (.fork 5333
    (.one 5333 Outputs.chunk05333) (.one 5334 Outputs.chunk05334)) (.one 5335 Outputs.chunk05335)) (.fork 5336
    (.one 5336 Outputs.chunk05336) (.one 5337 Outputs.chunk05337))) (.fork 5339 (.fork 5338 (.one 5338
    Outputs.chunk05338) (.one 5339 Outputs.chunk05339)) (.fork 5340 (.one 5340 Outputs.chunk05340) (.one 5341
    Outputs.chunk05341)))))) (.fork 5372 (.fork 5356 (.fork 5351 (.fork 5349 (.fork 5348 (.fork 5347 (.one 5347
    Outputs.chunk05347) (.one 5348 Outputs.chunk05348)) (.one 5349 Outputs.chunk05349)) (.fork 5350 (.one 5350
    Outputs.chunk05350) (.one 5351 Outputs.chunk05351))) (.fork 5354 (.fork 5353 (.fork 5352 (.one 5352
    Outputs.chunk05352) (.one 5353 Outputs.chunk05353)) (.one 5354 Outputs.chunk05354)) (.fork 5355 (.one 5355
    Outputs.chunk05355) (.one 5356 Outputs.chunk05356)))) (.fork 5361 (.fork 5359 (.fork 5358 (.fork 5357 (.one 5357
    Outputs.chunk05357) (.one 5358 Outputs.chunk05358)) (.one 5359 Outputs.chunk05359)) (.fork 5360 (.one 5360
    Outputs.chunk05360) (.one 5361 Outputs.chunk05361))) (.fork 5370 (.fork 5369 (.fork 5362 (.one 5362
    Outputs.chunk05362) (.one 5369 Outputs.chunk05369)) (.one 5370 Outputs.chunk05370)) (.fork 5371 (.one 5371
    Outputs.chunk05371) (.one 5372 Outputs.chunk05372))))) (.fork 5387 (.fork 5382 (.fork 5375 (.fork 5374
    (.fork 5373 (.one 5373 Outputs.chunk05373) (.one 5374 Outputs.chunk05374)) (.one 5375 Outputs.chunk05375))
    (.fork 5376 (.one 5376 Outputs.chunk05376) (.one 5382 Outputs.chunk05382))) (.fork 5385 (.fork 5384 (.fork 5383
    (.one 5383 Outputs.chunk05383) (.one 5384 Outputs.chunk05384)) (.one 5385 Outputs.chunk05385)) (.fork 5386
    (.one 5386 Outputs.chunk05386) (.one 5387 Outputs.chunk05387)))) (.fork 5404 (.fork 5402 (.fork 5389 (.fork 5388
    (.one 5388 Outputs.chunk05388) (.one 5389 Outputs.chunk05389)) (.one 5402 Outputs.chunk05402)) (.fork 5403
    (.one 5403 Outputs.chunk05403) (.one 5404 Outputs.chunk05404))) (.fork 5406 (.fork 5405 (.one 5405
    Outputs.chunk05405) (.one 5406 Outputs.chunk05406)) (.fork 5407 (.one 5407 Outputs.chunk05407) (.one 5408
    Outputs.chunk05408))))))) (.fork 5448 (.fork 5429 (.fork 5418 (.fork 5413 (.fork 5411 (.fork 5410 (.fork 5409
    (.one 5409 Outputs.chunk05409) (.one 5410 Outputs.chunk05410)) (.one 5411 Outputs.chunk05411)) (.fork 5412
    (.one 5412 Outputs.chunk05412) (.one 5413 Outputs.chunk05413))) (.fork 5416 (.fork 5415 (.fork 5414 (.one 5414
    Outputs.chunk05414) (.one 5415 Outputs.chunk05415)) (.one 5416 Outputs.chunk05416)) (.fork 5417 (.one 5417
    Outputs.chunk05417) (.one 5418 Outputs.chunk05418)))) (.fork 5423 (.fork 5421 (.fork 5420 (.fork 5419 (.one 5419
    Outputs.chunk05419) (.one 5420 Outputs.chunk05420)) (.one 5421 Outputs.chunk05421)) (.fork 5422 (.one 5422
    Outputs.chunk05422) (.one 5423 Outputs.chunk05423))) (.fork 5426 (.fork 5425 (.fork 5424 (.one 5424
    Outputs.chunk05424) (.one 5425 Outputs.chunk05425)) (.one 5426 Outputs.chunk05426)) (.fork 5428 (.one 5428
    Outputs.chunk05428) (.one 5429 Outputs.chunk05429))))) (.fork 5439 (.fork 5434 (.fork 5432 (.fork 5431
    (.fork 5430 (.one 5430 Outputs.chunk05430) (.one 5431 Outputs.chunk05431)) (.one 5432 Outputs.chunk05432))
    (.fork 5433 (.one 5433 Outputs.chunk05433) (.one 5434 Outputs.chunk05434))) (.fork 5437 (.fork 5436 (.fork 5435
    (.one 5435 Outputs.chunk05435) (.one 5436 Outputs.chunk05436)) (.one 5437 Outputs.chunk05437)) (.fork 5438
    (.one 5438 Outputs.chunk05438) (.one 5439 Outputs.chunk05439)))) (.fork 5444 (.fork 5442 (.fork 5441 (.fork 5440
    (.one 5440 Outputs.chunk05440) (.one 5441 Outputs.chunk05441)) (.one 5442 Outputs.chunk05442)) (.fork 5443
    (.one 5443 Outputs.chunk05443) (.one 5444 Outputs.chunk05444))) (.fork 5446 (.fork 5445 (.one 5445
    Outputs.chunk05445) (.one 5446 Outputs.chunk05446)) (.fork 5447 (.one 5447 Outputs.chunk05447) (.one 5448
    Outputs.chunk05448)))))) (.fork 5467 (.fork 5458 (.fork 5453 (.fork 5451 (.fork 5450 (.fork 5449 (.one 5449
    Outputs.chunk05449) (.one 5450 Outputs.chunk05450)) (.one 5451 Outputs.chunk05451)) (.fork 5452 (.one 5452
    Outputs.chunk05452) (.one 5453 Outputs.chunk05453))) (.fork 5456 (.fork 5455 (.fork 5454 (.one 5454
    Outputs.chunk05454) (.one 5455 Outputs.chunk05455)) (.one 5456 Outputs.chunk05456)) (.fork 5457 (.one 5457
    Outputs.chunk05457) (.one 5458 Outputs.chunk05458)))) (.fork 5463 (.fork 5461 (.fork 5460 (.fork 5459 (.one 5459
    Outputs.chunk05459) (.one 5460 Outputs.chunk05460)) (.one 5461 Outputs.chunk05461)) (.fork 5462 (.one 5462
    Outputs.chunk05462) (.one 5463 Outputs.chunk05463))) (.fork 5465 (.fork 5464 (.one 5464 Outputs.chunk05464)
    (.one 5465 Outputs.chunk05465)) (.fork 5466 (.one 5466 Outputs.chunk05466) (.one 5467 Outputs.chunk05467)))))
    (.fork 5477 (.fork 5472 (.fork 5470 (.fork 5469 (.fork 5468 (.one 5468 Outputs.chunk05468) (.one 5469
    Outputs.chunk05469)) (.one 5470 Outputs.chunk05470)) (.fork 5471 (.one 5471 Outputs.chunk05471) (.one 5472
    Outputs.chunk05472))) (.fork 5475 (.fork 5474 (.fork 5473 (.one 5473 Outputs.chunk05473) (.one 5474
    Outputs.chunk05474)) (.one 5475 Outputs.chunk05475)) (.fork 5476 (.one 5476 Outputs.chunk05476) (.one 5477
    Outputs.chunk05477)))) (.fork 5482 (.fork 5480 (.fork 5479 (.fork 5478 (.one 5478 Outputs.chunk05478) (.one 5479
    Outputs.chunk05479)) (.one 5480 Outputs.chunk05480)) (.fork 5481 (.one 5481 Outputs.chunk05481) (.one 5482
    Outputs.chunk05482))) (.fork 5484 (.fork 5483 (.one 5483 Outputs.chunk05483) (.one 5484 Outputs.chunk05484))
    (.fork 5485 (.one 5485 Outputs.chunk05485) (.one 5486 Outputs.chunk05486))))))))
  cstart := ChunkTree.get (.fork 48 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 48 CopyStarts.chunk00048))
    (.fork 49 (.one 49 CopyStarts.chunk00049) (.one 50 CopyStarts.chunk00050)))
  copy := ChunkTree.get (.fork 446 (.fork 439 (.fork 267 (.fork 255 (.fork 251 (.one 251 Copies.chunk00251) (.one 255
    Copies.chunk00255)) (.fork 263 (.one 263 Copies.chunk00263) (.one 267 Copies.chunk00267))) (.fork 270 (.fork 269
    (.one 269 Copies.chunk00269) (.one 270 Copies.chunk00270)) (.one 439 Copies.chunk00439))) (.fork 443 (.fork 441
    (.fork 440 (.one 440 Copies.chunk00440) (.one 441 Copies.chunk00441)) (.fork 442 (.one 442 Copies.chunk00442)
    (.one 443 Copies.chunk00443))) (.fork 445 (.fork 444 (.one 444 Copies.chunk00444) (.one 445 Copies.chunk00445))
    (.one 446 Copies.chunk00446)))) (.fork 453 (.fork 450 (.fork 448 (.fork 447 (.one 447 Copies.chunk00447)
    (.one 448 Copies.chunk00448)) (.fork 449 (.one 449 Copies.chunk00449) (.one 450 Copies.chunk00450))) (.fork 452
    (.fork 451 (.one 451 Copies.chunk00451) (.one 452 Copies.chunk00452)) (.one 453 Copies.chunk00453))) (.fork 457
    (.fork 455 (.fork 454 (.one 454 Copies.chunk00454) (.one 455 Copies.chunk00455)) (.fork 456 (.one 456
    Copies.chunk00456) (.one 457 Copies.chunk00457))) (.fork 459 (.fork 458 (.one 458 Copies.chunk00458) (.one 459
    Copies.chunk00459)) (.one 460 Copies.chunk00460)))))
  label := ChunkTree.get (.fork 43 (.fork 9 (.fork 0 (.one 0 Labels.chunk00000) (.one 9 Labels.chunk00009)) (.one 43
    Labels.chunk00043)) (.fork 76 (.fork 66 (.one 66 Labels.chunk00066) (.one 76 Labels.chunk00076)) (.one 98
    Labels.chunk00098)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 102400 to 102407. -/
theorem rows000 : run test 102400 8 = true := by decide +kernel
/-- Rows 102408 to 102415. -/
theorem rows001 : run test 102408 8 = true := by decide +kernel
/-- Rows 102416 to 102423. -/
theorem rows002 : run test 102416 8 = true := by decide +kernel
/-- Rows 102424 to 102431. -/
theorem rows003 : run test 102424 8 = true := by decide +kernel
/-- Rows 102432 to 102439. -/
theorem rows004 : run test 102432 8 = true := by decide +kernel
/-- Rows 102440 to 102447. -/
theorem rows005 : run test 102440 8 = true := by decide +kernel
/-- Rows 102448 to 102455. -/
theorem rows006 : run test 102448 8 = true := by decide +kernel
/-- Rows 102456 to 102463. -/
theorem rows007 : run test 102456 8 = true := by decide +kernel
/-- Rows 102464 to 102471. -/
theorem rows008 : run test 102464 8 = true := by decide +kernel
/-- Rows 102472 to 102479. -/
theorem rows009 : run test 102472 8 = true := by decide +kernel
/-- Rows 102480 to 102487. -/
theorem rows010 : run test 102480 8 = true := by decide +kernel
/-- Rows 102488 to 102495. -/
theorem rows011 : run test 102488 8 = true := by decide +kernel
/-- Rows 102496 to 102503. -/
theorem rows012 : run test 102496 8 = true := by decide +kernel
/-- Rows 102504 to 102511. -/
theorem rows013 : run test 102504 8 = true := by decide +kernel
/-- Rows 102512 to 102519. -/
theorem rows014 : run test 102512 8 = true := by decide +kernel
/-- Rows 102520 to 102527. -/
theorem rows015 : run test 102520 8 = true := by decide +kernel
/-- Rows 102528 to 102535. -/
theorem rows016 : run test 102528 8 = true := by decide +kernel
/-- Rows 102536 to 102543. -/
theorem rows017 : run test 102536 8 = true := by decide +kernel
/-- Rows 102544 to 102551. -/
theorem rows018 : run test 102544 8 = true := by decide +kernel
/-- Rows 102552 to 102559. -/
theorem rows019 : run test 102552 8 = true := by decide +kernel
/-- Rows 102560 to 102567. -/
theorem rows020 : run test 102560 8 = true := by decide +kernel
/-- Rows 102568 to 102575. -/
theorem rows021 : run test 102568 8 = true := by decide +kernel
/-- Rows 102576 to 102583. -/
theorem rows022 : run test 102576 8 = true := by decide +kernel
/-- Rows 102584 to 102591. -/
theorem rows023 : run test 102584 8 = true := by decide +kernel
/-- Rows 102592 to 102599. -/
theorem rows024 : run test 102592 8 = true := by decide +kernel
/-- Rows 102600 to 102607. -/
theorem rows025 : run test 102600 8 = true := by decide +kernel
/-- Rows 102608 to 102615. -/
theorem rows026 : run test 102608 8 = true := by decide +kernel
/-- Rows 102616 to 102623. -/
theorem rows027 : run test 102616 8 = true := by decide +kernel
/-- Rows 102624 to 102631. -/
theorem rows028 : run test 102624 8 = true := by decide +kernel
/-- Rows 102632 to 102639. -/
theorem rows029 : run test 102632 8 = true := by decide +kernel
/-- Rows 102640 to 102647. -/
theorem rows030 : run test 102640 8 = true := by decide +kernel
/-- Rows 102648 to 102655. -/
theorem rows031 : run test 102648 8 = true := by decide +kernel
/-- Rows 102656 to 102663. -/
theorem rows032 : run test 102656 8 = true := by decide +kernel
/-- Rows 102664 to 102671. -/
theorem rows033 : run test 102664 8 = true := by decide +kernel
/-- Rows 102672 to 102679. -/
theorem rows034 : run test 102672 8 = true := by decide +kernel
/-- Rows 102680 to 102687. -/
theorem rows035 : run test 102680 8 = true := by decide +kernel
/-- Rows 102688 to 102695. -/
theorem rows036 : run test 102688 8 = true := by decide +kernel
/-- Rows 102696 to 102703. -/
theorem rows037 : run test 102696 8 = true := by decide +kernel
/-- Rows 102704 to 102711. -/
theorem rows038 : run test 102704 8 = true := by decide +kernel
/-- Rows 102712 to 102719. -/
theorem rows039 : run test 102712 8 = true := by decide +kernel
/-- Rows 102720 to 102727. -/
theorem rows040 : run test 102720 8 = true := by decide +kernel
/-- Rows 102728 to 102735. -/
theorem rows041 : run test 102728 8 = true := by decide +kernel
/-- Rows 102736 to 102743. -/
theorem rows042 : run test 102736 8 = true := by decide +kernel
/-- Rows 102744 to 102751. -/
theorem rows043 : run test 102744 8 = true := by decide +kernel
/-- Rows 102752 to 102759. -/
theorem rows044 : run test 102752 8 = true := by decide +kernel
/-- Rows 102760 to 102767. -/
theorem rows045 : run test 102760 8 = true := by decide +kernel
/-- Rows 102768 to 102775. -/
theorem rows046 : run test 102768 8 = true := by decide +kernel
/-- Rows 102776 to 102783. -/
theorem rows047 : run test 102776 8 = true := by decide +kernel
/-- Rows 102784 to 102791. -/
theorem rows048 : run test 102784 8 = true := by decide +kernel
/-- Rows 102792 to 102799. -/
theorem rows049 : run test 102792 8 = true := by decide +kernel
/-- Rows 102800 to 102807. -/
theorem rows050 : run test 102800 8 = true := by decide +kernel
/-- Rows 102808 to 102815. -/
theorem rows051 : run test 102808 8 = true := by decide +kernel
/-- Rows 102816 to 102823. -/
theorem rows052 : run test 102816 8 = true := by decide +kernel
/-- Rows 102824 to 102831. -/
theorem rows053 : run test 102824 8 = true := by decide +kernel
/-- Rows 102832 to 102839. -/
theorem rows054 : run test 102832 8 = true := by decide +kernel
/-- Rows 102840 to 102847. -/
theorem rows055 : run test 102840 8 = true := by decide +kernel
/-- Rows 102848 to 102855. -/
theorem rows056 : run test 102848 8 = true := by decide +kernel
/-- Rows 102856 to 102863. -/
theorem rows057 : run test 102856 8 = true := by decide +kernel
/-- Rows 102864 to 102871. -/
theorem rows058 : run test 102864 8 = true := by decide +kernel
/-- Rows 102872 to 102879. -/
theorem rows059 : run test 102872 8 = true := by decide +kernel
/-- Rows 102880 to 102887. -/
theorem rows060 : run test 102880 8 = true := by decide +kernel
/-- Rows 102888 to 102895. -/
theorem rows061 : run test 102888 8 = true := by decide +kernel
/-- Rows 102896 to 102903. -/
theorem rows062 : run test 102896 8 = true := by decide +kernel
/-- Rows 102904 to 102911. -/
theorem rows063 : run test 102904 8 = true := by decide +kernel
/-- Rows 102912 to 102919. -/
theorem rows064 : run test 102912 8 = true := by decide +kernel
/-- Rows 102920 to 102927. -/
theorem rows065 : run test 102920 8 = true := by decide +kernel
/-- Rows 102928 to 102935. -/
theorem rows066 : run test 102928 8 = true := by decide +kernel
/-- Rows 102936 to 102943. -/
theorem rows067 : run test 102936 8 = true := by decide +kernel
/-- Rows 102944 to 102951. -/
theorem rows068 : run test 102944 8 = true := by decide +kernel
/-- Rows 102952 to 102959. -/
theorem rows069 : run test 102952 8 = true := by decide +kernel
/-- Rows 102960 to 102967. -/
theorem rows070 : run test 102960 8 = true := by decide +kernel
/-- Rows 102968 to 102975. -/
theorem rows071 : run test 102968 8 = true := by decide +kernel
/-- Rows 102976 to 102983. -/
theorem rows072 : run test 102976 8 = true := by decide +kernel
/-- Rows 102984 to 102991. -/
theorem rows073 : run test 102984 8 = true := by decide +kernel
/-- Rows 102992 to 102999. -/
theorem rows074 : run test 102992 8 = true := by decide +kernel
/-- Rows 103000 to 103007. -/
theorem rows075 : run test 103000 8 = true := by decide +kernel
/-- Rows 103008 to 103015. -/
theorem rows076 : run test 103008 8 = true := by decide +kernel
/-- Rows 103016 to 103023. -/
theorem rows077 : run test 103016 8 = true := by decide +kernel
/-- Rows 103024 to 103031. -/
theorem rows078 : run test 103024 8 = true := by decide +kernel
/-- Rows 103032 to 103039. -/
theorem rows079 : run test 103032 8 = true := by decide +kernel
/-- Rows 103040 to 103047. -/
theorem rows080 : run test 103040 8 = true := by decide +kernel
/-- Rows 103048 to 103055. -/
theorem rows081 : run test 103048 8 = true := by decide +kernel
/-- Rows 103056 to 103063. -/
theorem rows082 : run test 103056 8 = true := by decide +kernel
/-- Rows 103064 to 103071. -/
theorem rows083 : run test 103064 8 = true := by decide +kernel
/-- Rows 103072 to 103079. -/
theorem rows084 : run test 103072 8 = true := by decide +kernel
/-- Rows 103080 to 103087. -/
theorem rows085 : run test 103080 8 = true := by decide +kernel
/-- Rows 103088 to 103095. -/
theorem rows086 : run test 103088 8 = true := by decide +kernel
/-- Rows 103096 to 103103. -/
theorem rows087 : run test 103096 8 = true := by decide +kernel
/-- Rows 103104 to 103111. -/
theorem rows088 : run test 103104 8 = true := by decide +kernel
/-- Rows 103112 to 103119. -/
theorem rows089 : run test 103112 8 = true := by decide +kernel
/-- Rows 103120 to 103127. -/
theorem rows090 : run test 103120 8 = true := by decide +kernel
/-- Rows 103128 to 103135. -/
theorem rows091 : run test 103128 8 = true := by decide +kernel
/-- Rows 103136 to 103143. -/
theorem rows092 : run test 103136 8 = true := by decide +kernel
/-- Rows 103144 to 103151. -/
theorem rows093 : run test 103144 8 = true := by decide +kernel
/-- Rows 103152 to 103159. -/
theorem rows094 : run test 103152 8 = true := by decide +kernel
/-- Rows 103160 to 103167. -/
theorem rows095 : run test 103160 8 = true := by decide +kernel
/-- Rows 103168 to 103175. -/
theorem rows096 : run test 103168 8 = true := by decide +kernel
/-- Rows 103176 to 103183. -/
theorem rows097 : run test 103176 8 = true := by decide +kernel
/-- Rows 103184 to 103191. -/
theorem rows098 : run test 103184 8 = true := by decide +kernel
/-- Rows 103192 to 103199. -/
theorem rows099 : run test 103192 8 = true := by decide +kernel
/-- Rows 103200 to 103207. -/
theorem rows100 : run test 103200 8 = true := by decide +kernel
/-- Rows 103208 to 103215. -/
theorem rows101 : run test 103208 8 = true := by decide +kernel
/-- Rows 103216 to 103223. -/
theorem rows102 : run test 103216 8 = true := by decide +kernel
/-- Rows 103224 to 103231. -/
theorem rows103 : run test 103224 8 = true := by decide +kernel
/-- Rows 103232 to 103239. -/
theorem rows104 : run test 103232 8 = true := by decide +kernel
/-- Rows 103240 to 103247. -/
theorem rows105 : run test 103240 8 = true := by decide +kernel
/-- Rows 103248 to 103255. -/
theorem rows106 : run test 103248 8 = true := by decide +kernel
/-- Rows 103256 to 103263. -/
theorem rows107 : run test 103256 8 = true := by decide +kernel
/-- Rows 103264 to 103271. -/
theorem rows108 : run test 103264 8 = true := by decide +kernel
/-- Rows 103272 to 103279. -/
theorem rows109 : run test 103272 8 = true := by decide +kernel
/-- Rows 103280 to 103287. -/
theorem rows110 : run test 103280 8 = true := by decide +kernel
/-- Rows 103288 to 103295. -/
theorem rows111 : run test 103288 8 = true := by decide +kernel
/-- Rows 103296 to 103303. -/
theorem rows112 : run test 103296 8 = true := by decide +kernel
/-- Rows 103304 to 103311. -/
theorem rows113 : run test 103304 8 = true := by decide +kernel
/-- Rows 103312 to 103319. -/
theorem rows114 : run test 103312 8 = true := by decide +kernel
/-- Rows 103320 to 103327. -/
theorem rows115 : run test 103320 8 = true := by decide +kernel
/-- Rows 103328 to 103335. -/
theorem rows116 : run test 103328 8 = true := by decide +kernel
/-- Rows 103336 to 103343. -/
theorem rows117 : run test 103336 8 = true := by decide +kernel
/-- Rows 103344 to 103351. -/
theorem rows118 : run test 103344 8 = true := by decide +kernel
/-- Rows 103352 to 103359. -/
theorem rows119 : run test 103352 8 = true := by decide +kernel
/-- Rows 103360 to 103367. -/
theorem rows120 : run test 103360 8 = true := by decide +kernel
/-- Rows 103368 to 103375. -/
theorem rows121 : run test 103368 8 = true := by decide +kernel
/-- Rows 103376 to 103383. -/
theorem rows122 : run test 103376 8 = true := by decide +kernel
/-- Rows 103384 to 103391. -/
theorem rows123 : run test 103384 8 = true := by decide +kernel
/-- Rows 103392 to 103399. -/
theorem rows124 : run test 103392 8 = true := by decide +kernel
/-- Rows 103400 to 103407. -/
theorem rows125 : run test 103400 8 = true := by decide +kernel
/-- Rows 103408 to 103415. -/
theorem rows126 : run test 103408 8 = true := by decide +kernel
/-- Rows 103416 to 103423. -/
theorem rows127 : run test 103416 8 = true := by decide +kernel

/-- Rows 102400 to 102527 pass. -/
theorem upto0016 : Upto test 102400 128 :=
  Upto.nil (p := test) (a := 102400) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 102400 to 102655 pass. -/
theorem upto0032 : Upto test 102400 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 102400 to 102783 pass. -/
theorem upto0048 : Upto test 102400 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 102400 to 102911 pass. -/
theorem upto0064 : Upto test 102400 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 102400 to 103039 pass. -/
theorem upto0080 : Upto test 102400 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 102400 to 103167 pass. -/
theorem upto0096 : Upto test 102400 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 102400 to 103295 pass. -/
theorem upto0112 : Upto test 102400 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 102400 to 103423 pass. -/
theorem rows : Upto test 102400 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part100

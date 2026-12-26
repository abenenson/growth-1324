import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part145
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part147
import Growth1324.Upper.Data.Rows.Outputs.Part148
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part181

/-! Rows 306176 to 307199 of the row test, window 299 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part299` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part299
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[857,859,860,861,862,866,867,869,870,872,879,1154,1155,1156,1157,1158,
    1195,1196,1197,1198,1199],[299],[107,108,109,144,149,150],[11321,11322,11337,11338,11339,11340,11341,11342,11343,
    11350,11351,11352,11353,11354,11355,11356,11357,11363,11364,11365,11366,11367,11368,11369,11370,11383,11384,11385,
    11386,11387,11388,11389,11390,11391,11392,11393,11394,11395,11396,11397,11398,11399,11400,11401,11402,11403,11404,
    11405,11406,11407,11408,11409,11410,11411,11412,11413,11414,11415,11416,11417,11418,11419,11420,11421,11422,11423,
    11424,11425,11426,11427,11428,11429,11430,11431,11432,11438,11439,11440,11441,11442,11443,11444,11445,11446,11447,
    11448,11449,11450,11451,11452,11453,11454,11455,11456,11457,11458,11459,11460,11461,11462,11463,11464,11465,11466,
    11467,11468,11469,11470,11477,11478,11479,11480,11481,11482,11483,11484,11485,11531,11532,11533,11534,11535,11536,
    11537,11538,11539,11540,11541,11542,11543,11544,11545,11546,11547,11548,13794,13797,13798,13799,13800,13801,13803,
    13804,13805,13806,13807,13808,13809,13810,13811,13812,13813,13814,13815,13816,13817,13818,13819,13826,13827,13828,
    14098,14100,14102,14103,14104,14105,14106,14107,14108,14109,14110,14111,14112,14113,14114,14115,14116,14117,14118,
    14119,14120,14121,14122,14123,14124,14125,14126,14127,14128,14129,14130],[108,109,144,149,150],[790,791,792,793,
    794,796,798,799,953,954,955,956,957],[64,65],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 879 (.fork 866 (.fork 860 (.fork 859 (.fork 857 (.one 857 Edges.chunk00857) (.one 859
    Edges.chunk00859)) (.one 860 Edges.chunk00860)) (.fork 862 (.fork 861 (.one 861 Edges.chunk00861) (.one 862
    Edges.chunk00862)) (.one 866 Edges.chunk00866))) (.fork 870 (.fork 869 (.fork 867 (.one 867 Edges.chunk00867)
    (.one 869 Edges.chunk00869)) (.one 870 Edges.chunk00870)) (.fork 872 (.one 872 Edges.chunk00872) (.one 879
    Edges.chunk00879)))) (.fork 1158 (.fork 1156 (.fork 1155 (.fork 1154 (.one 1154 Edges.chunk01154) (.one 1155
    Edges.chunk01155)) (.one 1156 Edges.chunk01156)) (.fork 1157 (.one 1157 Edges.chunk01157) (.one 1158
    Edges.chunk01158))) (.fork 1197 (.fork 1196 (.fork 1195 (.one 1195 Edges.chunk01195) (.one 1196
    Edges.chunk01196)) (.one 1197 Edges.chunk01197)) (.fork 1198 (.one 1198 Edges.chunk01198) (.one 1199
    Edges.chunk01199)))))
  gauge := ChunkTree.get (.one 299 Gauges.chunk00299)
  start := ChunkTree.get (.fork 109 (.fork 108 (.fork 107 (.one 107 OutputStarts.chunk00107) (.one 108
    OutputStarts.chunk00108)) (.one 109 OutputStarts.chunk00109)) (.fork 149 (.fork 144 (.one 144
    OutputStarts.chunk00144) (.one 149 OutputStarts.chunk00149)) (.one 150 OutputStarts.chunk00150)))
  out := ChunkTree.get (.fork 11458 (.fork 11405 (.fork 11369 (.fork 11352 (.fork 11340 (.fork 11337 (.fork 11322
    (.fork 11321 (.one 11321 Outputs.chunk11321) (.one 11322 Outputs.chunk11322)) (.one 11337 Outputs.chunk11337))
    (.fork 11339 (.fork 11338 (.one 11338 Outputs.chunk11338) (.one 11339 Outputs.chunk11339)) (.one 11340
    Outputs.chunk11340))) (.fork 11343 (.fork 11342 (.fork 11341 (.one 11341 Outputs.chunk11341) (.one 11342
    Outputs.chunk11342)) (.one 11343 Outputs.chunk11343)) (.fork 11351 (.fork 11350 (.one 11350 Outputs.chunk11350)
    (.one 11351 Outputs.chunk11351)) (.one 11352 Outputs.chunk11352)))) (.fork 11363 (.fork 11355 (.fork 11354
    (.fork 11353 (.one 11353 Outputs.chunk11353) (.one 11354 Outputs.chunk11354)) (.one 11355 Outputs.chunk11355))
    (.fork 11357 (.fork 11356 (.one 11356 Outputs.chunk11356) (.one 11357 Outputs.chunk11357)) (.one 11363
    Outputs.chunk11363))) (.fork 11366 (.fork 11365 (.fork 11364 (.one 11364 Outputs.chunk11364) (.one 11365
    Outputs.chunk11365)) (.one 11366 Outputs.chunk11366)) (.fork 11368 (.fork 11367 (.one 11367 Outputs.chunk11367)
    (.one 11368 Outputs.chunk11368)) (.one 11369 Outputs.chunk11369))))) (.fork 11393 (.fork 11387 (.fork 11384
    (.fork 11383 (.fork 11370 (.one 11370 Outputs.chunk11370) (.one 11383 Outputs.chunk11383)) (.one 11384
    Outputs.chunk11384)) (.fork 11386 (.fork 11385 (.one 11385 Outputs.chunk11385) (.one 11386 Outputs.chunk11386))
    (.one 11387 Outputs.chunk11387))) (.fork 11390 (.fork 11389 (.fork 11388 (.one 11388 Outputs.chunk11388)
    (.one 11389 Outputs.chunk11389)) (.one 11390 Outputs.chunk11390)) (.fork 11392 (.fork 11391 (.one 11391
    Outputs.chunk11391) (.one 11392 Outputs.chunk11392)) (.one 11393 Outputs.chunk11393)))) (.fork 11399 (.fork 11396
    (.fork 11395 (.fork 11394 (.one 11394 Outputs.chunk11394) (.one 11395 Outputs.chunk11395)) (.one 11396
    Outputs.chunk11396)) (.fork 11398 (.fork 11397 (.one 11397 Outputs.chunk11397) (.one 11398 Outputs.chunk11398))
    (.one 11399 Outputs.chunk11399))) (.fork 11402 (.fork 11401 (.fork 11400 (.one 11400 Outputs.chunk11400)
    (.one 11401 Outputs.chunk11401)) (.one 11402 Outputs.chunk11402)) (.fork 11404 (.fork 11403 (.one 11403
    Outputs.chunk11403) (.one 11404 Outputs.chunk11404)) (.one 11405 Outputs.chunk11405)))))) (.fork 11429
    (.fork 11417 (.fork 11411 (.fork 11408 (.fork 11407 (.fork 11406 (.one 11406 Outputs.chunk11406) (.one 11407
    Outputs.chunk11407)) (.one 11408 Outputs.chunk11408)) (.fork 11410 (.fork 11409 (.one 11409 Outputs.chunk11409)
    (.one 11410 Outputs.chunk11410)) (.one 11411 Outputs.chunk11411))) (.fork 11414 (.fork 11413 (.fork 11412
    (.one 11412 Outputs.chunk11412) (.one 11413 Outputs.chunk11413)) (.one 11414 Outputs.chunk11414)) (.fork 11416
    (.fork 11415 (.one 11415 Outputs.chunk11415) (.one 11416 Outputs.chunk11416)) (.one 11417 Outputs.chunk11417))))
    (.fork 11423 (.fork 11420 (.fork 11419 (.fork 11418 (.one 11418 Outputs.chunk11418) (.one 11419
    Outputs.chunk11419)) (.one 11420 Outputs.chunk11420)) (.fork 11422 (.fork 11421 (.one 11421 Outputs.chunk11421)
    (.one 11422 Outputs.chunk11422)) (.one 11423 Outputs.chunk11423))) (.fork 11426 (.fork 11425 (.fork 11424
    (.one 11424 Outputs.chunk11424) (.one 11425 Outputs.chunk11425)) (.one 11426 Outputs.chunk11426)) (.fork 11428
    (.fork 11427 (.one 11427 Outputs.chunk11427) (.one 11428 Outputs.chunk11428)) (.one 11429 Outputs.chunk11429)))))
    (.fork 11446 (.fork 11440 (.fork 11432 (.fork 11431 (.fork 11430 (.one 11430 Outputs.chunk11430) (.one 11431
    Outputs.chunk11431)) (.one 11432 Outputs.chunk11432)) (.fork 11439 (.fork 11438 (.one 11438 Outputs.chunk11438)
    (.one 11439 Outputs.chunk11439)) (.one 11440 Outputs.chunk11440))) (.fork 11443 (.fork 11442 (.fork 11441
    (.one 11441 Outputs.chunk11441) (.one 11442 Outputs.chunk11442)) (.one 11443 Outputs.chunk11443)) (.fork 11445
    (.fork 11444 (.one 11444 Outputs.chunk11444) (.one 11445 Outputs.chunk11445)) (.one 11446 Outputs.chunk11446))))
    (.fork 11452 (.fork 11449 (.fork 11448 (.fork 11447 (.one 11447 Outputs.chunk11447) (.one 11448
    Outputs.chunk11448)) (.one 11449 Outputs.chunk11449)) (.fork 11451 (.fork 11450 (.one 11450 Outputs.chunk11450)
    (.one 11451 Outputs.chunk11451)) (.one 11452 Outputs.chunk11452))) (.fork 11455 (.fork 11454 (.fork 11453
    (.one 11453 Outputs.chunk11453) (.one 11454 Outputs.chunk11454)) (.one 11455 Outputs.chunk11455)) (.fork 11457
    (.fork 11456 (.one 11456 Outputs.chunk11456) (.one 11457 Outputs.chunk11457)) (.one 11458
    Outputs.chunk11458))))))) (.fork 13805 (.fork 11533 (.fork 11470 (.fork 11464 (.fork 11461 (.fork 11460
    (.fork 11459 (.one 11459 Outputs.chunk11459) (.one 11460 Outputs.chunk11460)) (.one 11461 Outputs.chunk11461))
    (.fork 11463 (.fork 11462 (.one 11462 Outputs.chunk11462) (.one 11463 Outputs.chunk11463)) (.one 11464
    Outputs.chunk11464))) (.fork 11467 (.fork 11466 (.fork 11465 (.one 11465 Outputs.chunk11465) (.one 11466
    Outputs.chunk11466)) (.one 11467 Outputs.chunk11467)) (.fork 11469 (.fork 11468 (.one 11468 Outputs.chunk11468)
    (.one 11469 Outputs.chunk11469)) (.one 11470 Outputs.chunk11470)))) (.fork 11482 (.fork 11479 (.fork 11478
    (.fork 11477 (.one 11477 Outputs.chunk11477) (.one 11478 Outputs.chunk11478)) (.one 11479 Outputs.chunk11479))
    (.fork 11481 (.fork 11480 (.one 11480 Outputs.chunk11480) (.one 11481 Outputs.chunk11481)) (.one 11482
    Outputs.chunk11482))) (.fork 11485 (.fork 11484 (.fork 11483 (.one 11483 Outputs.chunk11483) (.one 11484
    Outputs.chunk11484)) (.one 11485 Outputs.chunk11485)) (.fork 11532 (.fork 11531 (.one 11531 Outputs.chunk11531)
    (.one 11532 Outputs.chunk11532)) (.one 11533 Outputs.chunk11533))))) (.fork 11545 (.fork 11539 (.fork 11536
    (.fork 11535 (.fork 11534 (.one 11534 Outputs.chunk11534) (.one 11535 Outputs.chunk11535)) (.one 11536
    Outputs.chunk11536)) (.fork 11538 (.fork 11537 (.one 11537 Outputs.chunk11537) (.one 11538 Outputs.chunk11538))
    (.one 11539 Outputs.chunk11539))) (.fork 11542 (.fork 11541 (.fork 11540 (.one 11540 Outputs.chunk11540)
    (.one 11541 Outputs.chunk11541)) (.one 11542 Outputs.chunk11542)) (.fork 11544 (.fork 11543 (.one 11543
    Outputs.chunk11543) (.one 11544 Outputs.chunk11544)) (.one 11545 Outputs.chunk11545)))) (.fork 13798 (.fork 11548
    (.fork 11547 (.fork 11546 (.one 11546 Outputs.chunk11546) (.one 11547 Outputs.chunk11547)) (.one 11548
    Outputs.chunk11548)) (.fork 13797 (.fork 13794 (.one 13794 Outputs.chunk13794) (.one 13797 Outputs.chunk13797))
    (.one 13798 Outputs.chunk13798))) (.fork 13801 (.fork 13800 (.fork 13799 (.one 13799 Outputs.chunk13799)
    (.one 13800 Outputs.chunk13800)) (.one 13801 Outputs.chunk13801)) (.fork 13804 (.fork 13803 (.one 13803
    Outputs.chunk13803) (.one 13804 Outputs.chunk13804)) (.one 13805 Outputs.chunk13805)))))) (.fork 14106
    (.fork 13817 (.fork 13811 (.fork 13808 (.fork 13807 (.fork 13806 (.one 13806 Outputs.chunk13806) (.one 13807
    Outputs.chunk13807)) (.one 13808 Outputs.chunk13808)) (.fork 13810 (.fork 13809 (.one 13809 Outputs.chunk13809)
    (.one 13810 Outputs.chunk13810)) (.one 13811 Outputs.chunk13811))) (.fork 13814 (.fork 13813 (.fork 13812
    (.one 13812 Outputs.chunk13812) (.one 13813 Outputs.chunk13813)) (.one 13814 Outputs.chunk13814)) (.fork 13816
    (.fork 13815 (.one 13815 Outputs.chunk13815) (.one 13816 Outputs.chunk13816)) (.one 13817 Outputs.chunk13817))))
    (.fork 14098 (.fork 13826 (.fork 13819 (.fork 13818 (.one 13818 Outputs.chunk13818) (.one 13819
    Outputs.chunk13819)) (.one 13826 Outputs.chunk13826)) (.fork 13828 (.fork 13827 (.one 13827 Outputs.chunk13827)
    (.one 13828 Outputs.chunk13828)) (.one 14098 Outputs.chunk14098))) (.fork 14103 (.fork 14102 (.fork 14100
    (.one 14100 Outputs.chunk14100) (.one 14102 Outputs.chunk14102)) (.one 14103 Outputs.chunk14103)) (.fork 14105
    (.fork 14104 (.one 14104 Outputs.chunk14104) (.one 14105 Outputs.chunk14105)) (.one 14106 Outputs.chunk14106)))))
    (.fork 14118 (.fork 14112 (.fork 14109 (.fork 14108 (.fork 14107 (.one 14107 Outputs.chunk14107) (.one 14108
    Outputs.chunk14108)) (.one 14109 Outputs.chunk14109)) (.fork 14111 (.fork 14110 (.one 14110 Outputs.chunk14110)
    (.one 14111 Outputs.chunk14111)) (.one 14112 Outputs.chunk14112))) (.fork 14115 (.fork 14114 (.fork 14113
    (.one 14113 Outputs.chunk14113) (.one 14114 Outputs.chunk14114)) (.one 14115 Outputs.chunk14115)) (.fork 14117
    (.fork 14116 (.one 14116 Outputs.chunk14116) (.one 14117 Outputs.chunk14117)) (.one 14118 Outputs.chunk14118))))
    (.fork 14124 (.fork 14121 (.fork 14120 (.fork 14119 (.one 14119 Outputs.chunk14119) (.one 14120
    Outputs.chunk14120)) (.one 14121 Outputs.chunk14121)) (.fork 14123 (.fork 14122 (.one 14122 Outputs.chunk14122)
    (.one 14123 Outputs.chunk14123)) (.one 14124 Outputs.chunk14124))) (.fork 14127 (.fork 14126 (.fork 14125
    (.one 14125 Outputs.chunk14125) (.one 14126 Outputs.chunk14126)) (.one 14127 Outputs.chunk14127)) (.fork 14129
    (.fork 14128 (.one 14128 Outputs.chunk14128) (.one 14129 Outputs.chunk14129)) (.one 14130
    Outputs.chunk14130))))))))
  cstart := ChunkTree.get (.fork 144 (.fork 109 (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 109
    CopyStarts.chunk00109)) (.one 144 CopyStarts.chunk00144)) (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 150
    CopyStarts.chunk00150)))
  copy := ChunkTree.get (.fork 798 (.fork 793 (.fork 791 (.fork 790 (.one 790 Copies.chunk00790) (.one 791
    Copies.chunk00791)) (.fork 792 (.one 792 Copies.chunk00792) (.one 793 Copies.chunk00793))) (.fork 796 (.fork 794
    (.one 794 Copies.chunk00794) (.one 796 Copies.chunk00796)) (.one 798 Copies.chunk00798))) (.fork 954 (.fork 953
    (.fork 799 (.one 799 Copies.chunk00799) (.one 953 Copies.chunk00953)) (.one 954 Copies.chunk00954)) (.fork 956
    (.fork 955 (.one 955 Copies.chunk00955) (.one 956 Copies.chunk00956)) (.one 957 Copies.chunk00957))))
  label := ChunkTree.get (.fork 64 (.one 64 Labels.chunk00064) (.one 65 Labels.chunk00065))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 306176 to 306183. -/
theorem rows000 : run test 306176 8 = true := by decide +kernel
/-- Rows 306184 to 306191. -/
theorem rows001 : run test 306184 8 = true := by decide +kernel
/-- Rows 306192 to 306199. -/
theorem rows002 : run test 306192 8 = true := by decide +kernel
/-- Rows 306200 to 306207. -/
theorem rows003 : run test 306200 8 = true := by decide +kernel
/-- Rows 306208 to 306215. -/
theorem rows004 : run test 306208 8 = true := by decide +kernel
/-- Rows 306216 to 306223. -/
theorem rows005 : run test 306216 8 = true := by decide +kernel
/-- Rows 306224 to 306231. -/
theorem rows006 : run test 306224 8 = true := by decide +kernel
/-- Rows 306232 to 306239. -/
theorem rows007 : run test 306232 8 = true := by decide +kernel
/-- Rows 306240 to 306247. -/
theorem rows008 : run test 306240 8 = true := by decide +kernel
/-- Rows 306248 to 306255. -/
theorem rows009 : run test 306248 8 = true := by decide +kernel
/-- Rows 306256 to 306263. -/
theorem rows010 : run test 306256 8 = true := by decide +kernel
/-- Rows 306264 to 306271. -/
theorem rows011 : run test 306264 8 = true := by decide +kernel
/-- Rows 306272 to 306279. -/
theorem rows012 : run test 306272 8 = true := by decide +kernel
/-- Rows 306280 to 306287. -/
theorem rows013 : run test 306280 8 = true := by decide +kernel
/-- Rows 306288 to 306295. -/
theorem rows014 : run test 306288 8 = true := by decide +kernel
/-- Rows 306296 to 306303. -/
theorem rows015 : run test 306296 8 = true := by decide +kernel
/-- Rows 306304 to 306311. -/
theorem rows016 : run test 306304 8 = true := by decide +kernel
/-- Rows 306312 to 306319. -/
theorem rows017 : run test 306312 8 = true := by decide +kernel
/-- Rows 306320 to 306327. -/
theorem rows018 : run test 306320 8 = true := by decide +kernel
/-- Rows 306328 to 306335. -/
theorem rows019 : run test 306328 8 = true := by decide +kernel
/-- Rows 306336 to 306343. -/
theorem rows020 : run test 306336 8 = true := by decide +kernel
/-- Rows 306344 to 306351. -/
theorem rows021 : run test 306344 8 = true := by decide +kernel
/-- Rows 306352 to 306359. -/
theorem rows022 : run test 306352 8 = true := by decide +kernel
/-- Rows 306360 to 306367. -/
theorem rows023 : run test 306360 8 = true := by decide +kernel
/-- Rows 306368 to 306375. -/
theorem rows024 : run test 306368 8 = true := by decide +kernel
/-- Rows 306376 to 306383. -/
theorem rows025 : run test 306376 8 = true := by decide +kernel
/-- Rows 306384 to 306391. -/
theorem rows026 : run test 306384 8 = true := by decide +kernel
/-- Rows 306392 to 306399. -/
theorem rows027 : run test 306392 8 = true := by decide +kernel
/-- Rows 306400 to 306407. -/
theorem rows028 : run test 306400 8 = true := by decide +kernel
/-- Rows 306408 to 306415. -/
theorem rows029 : run test 306408 8 = true := by decide +kernel
/-- Rows 306416 to 306423. -/
theorem rows030 : run test 306416 8 = true := by decide +kernel
/-- Rows 306424 to 306431. -/
theorem rows031 : run test 306424 8 = true := by decide +kernel
/-- Rows 306432 to 306439. -/
theorem rows032 : run test 306432 8 = true := by decide +kernel
/-- Rows 306440 to 306447. -/
theorem rows033 : run test 306440 8 = true := by decide +kernel
/-- Rows 306448 to 306455. -/
theorem rows034 : run test 306448 8 = true := by decide +kernel
/-- Rows 306456 to 306463. -/
theorem rows035 : run test 306456 8 = true := by decide +kernel
/-- Rows 306464 to 306471. -/
theorem rows036 : run test 306464 8 = true := by decide +kernel
/-- Rows 306472 to 306479. -/
theorem rows037 : run test 306472 8 = true := by decide +kernel
/-- Rows 306480 to 306487. -/
theorem rows038 : run test 306480 8 = true := by decide +kernel
/-- Rows 306488 to 306495. -/
theorem rows039 : run test 306488 8 = true := by decide +kernel
/-- Rows 306496 to 306503. -/
theorem rows040 : run test 306496 8 = true := by decide +kernel
/-- Rows 306504 to 306511. -/
theorem rows041 : run test 306504 8 = true := by decide +kernel
/-- Rows 306512 to 306519. -/
theorem rows042 : run test 306512 8 = true := by decide +kernel
/-- Rows 306520 to 306527. -/
theorem rows043 : run test 306520 8 = true := by decide +kernel
/-- Rows 306528 to 306535. -/
theorem rows044 : run test 306528 8 = true := by decide +kernel
/-- Rows 306536 to 306543. -/
theorem rows045 : run test 306536 8 = true := by decide +kernel
/-- Rows 306544 to 306551. -/
theorem rows046 : run test 306544 8 = true := by decide +kernel
/-- Rows 306552 to 306559. -/
theorem rows047 : run test 306552 8 = true := by decide +kernel
/-- Rows 306560 to 306567. -/
theorem rows048 : run test 306560 8 = true := by decide +kernel
/-- Rows 306568 to 306575. -/
theorem rows049 : run test 306568 8 = true := by decide +kernel
/-- Rows 306576 to 306583. -/
theorem rows050 : run test 306576 8 = true := by decide +kernel
/-- Rows 306584 to 306591. -/
theorem rows051 : run test 306584 8 = true := by decide +kernel
/-- Rows 306592 to 306599. -/
theorem rows052 : run test 306592 8 = true := by decide +kernel
/-- Rows 306600 to 306607. -/
theorem rows053 : run test 306600 8 = true := by decide +kernel
/-- Rows 306608 to 306615. -/
theorem rows054 : run test 306608 8 = true := by decide +kernel
/-- Rows 306616 to 306623. -/
theorem rows055 : run test 306616 8 = true := by decide +kernel
/-- Rows 306624 to 306631. -/
theorem rows056 : run test 306624 8 = true := by decide +kernel
/-- Rows 306632 to 306639. -/
theorem rows057 : run test 306632 8 = true := by decide +kernel
/-- Rows 306640 to 306647. -/
theorem rows058 : run test 306640 8 = true := by decide +kernel
/-- Rows 306648 to 306655. -/
theorem rows059 : run test 306648 8 = true := by decide +kernel
/-- Rows 306656 to 306663. -/
theorem rows060 : run test 306656 8 = true := by decide +kernel
/-- Rows 306664 to 306671. -/
theorem rows061 : run test 306664 8 = true := by decide +kernel
/-- Rows 306672 to 306679. -/
theorem rows062 : run test 306672 8 = true := by decide +kernel
/-- Rows 306680 to 306687. -/
theorem rows063 : run test 306680 8 = true := by decide +kernel
/-- Rows 306688 to 306695. -/
theorem rows064 : run test 306688 8 = true := by decide +kernel
/-- Rows 306696 to 306703. -/
theorem rows065 : run test 306696 8 = true := by decide +kernel
/-- Rows 306704 to 306711. -/
theorem rows066 : run test 306704 8 = true := by decide +kernel
/-- Rows 306712 to 306719. -/
theorem rows067 : run test 306712 8 = true := by decide +kernel
/-- Rows 306720 to 306727. -/
theorem rows068 : run test 306720 8 = true := by decide +kernel
/-- Rows 306728 to 306735. -/
theorem rows069 : run test 306728 8 = true := by decide +kernel
/-- Rows 306736 to 306743. -/
theorem rows070 : run test 306736 8 = true := by decide +kernel
/-- Rows 306744 to 306751. -/
theorem rows071 : run test 306744 8 = true := by decide +kernel
/-- Rows 306752 to 306759. -/
theorem rows072 : run test 306752 8 = true := by decide +kernel
/-- Rows 306760 to 306767. -/
theorem rows073 : run test 306760 8 = true := by decide +kernel
/-- Rows 306768 to 306775. -/
theorem rows074 : run test 306768 8 = true := by decide +kernel
/-- Rows 306776 to 306783. -/
theorem rows075 : run test 306776 8 = true := by decide +kernel
/-- Rows 306784 to 306791. -/
theorem rows076 : run test 306784 8 = true := by decide +kernel
/-- Rows 306792 to 306799. -/
theorem rows077 : run test 306792 8 = true := by decide +kernel
/-- Rows 306800 to 306807. -/
theorem rows078 : run test 306800 8 = true := by decide +kernel
/-- Rows 306808 to 306815. -/
theorem rows079 : run test 306808 8 = true := by decide +kernel
/-- Rows 306816 to 306823. -/
theorem rows080 : run test 306816 8 = true := by decide +kernel
/-- Rows 306824 to 306831. -/
theorem rows081 : run test 306824 8 = true := by decide +kernel
/-- Rows 306832 to 306839. -/
theorem rows082 : run test 306832 8 = true := by decide +kernel
/-- Rows 306840 to 306847. -/
theorem rows083 : run test 306840 8 = true := by decide +kernel
/-- Rows 306848 to 306855. -/
theorem rows084 : run test 306848 8 = true := by decide +kernel
/-- Rows 306856 to 306863. -/
theorem rows085 : run test 306856 8 = true := by decide +kernel
/-- Rows 306864 to 306871. -/
theorem rows086 : run test 306864 8 = true := by decide +kernel
/-- Rows 306872 to 306879. -/
theorem rows087 : run test 306872 8 = true := by decide +kernel
/-- Rows 306880 to 306887. -/
theorem rows088 : run test 306880 8 = true := by decide +kernel
/-- Rows 306888 to 306895. -/
theorem rows089 : run test 306888 8 = true := by decide +kernel
/-- Rows 306896 to 306903. -/
theorem rows090 : run test 306896 8 = true := by decide +kernel
/-- Rows 306904 to 306911. -/
theorem rows091 : run test 306904 8 = true := by decide +kernel
/-- Rows 306912 to 306919. -/
theorem rows092 : run test 306912 8 = true := by decide +kernel
/-- Rows 306920 to 306927. -/
theorem rows093 : run test 306920 8 = true := by decide +kernel
/-- Rows 306928 to 306935. -/
theorem rows094 : run test 306928 8 = true := by decide +kernel
/-- Rows 306936 to 306943. -/
theorem rows095 : run test 306936 8 = true := by decide +kernel
/-- Rows 306944 to 306951. -/
theorem rows096 : run test 306944 8 = true := by decide +kernel
/-- Rows 306952 to 306959. -/
theorem rows097 : run test 306952 8 = true := by decide +kernel
/-- Rows 306960 to 306967. -/
theorem rows098 : run test 306960 8 = true := by decide +kernel
/-- Rows 306968 to 306975. -/
theorem rows099 : run test 306968 8 = true := by decide +kernel
/-- Rows 306976 to 306983. -/
theorem rows100 : run test 306976 8 = true := by decide +kernel
/-- Rows 306984 to 306991. -/
theorem rows101 : run test 306984 8 = true := by decide +kernel
/-- Rows 306992 to 306999. -/
theorem rows102 : run test 306992 8 = true := by decide +kernel
/-- Rows 307000 to 307007. -/
theorem rows103 : run test 307000 8 = true := by decide +kernel
/-- Rows 307008 to 307015. -/
theorem rows104 : run test 307008 8 = true := by decide +kernel
/-- Rows 307016 to 307023. -/
theorem rows105 : run test 307016 8 = true := by decide +kernel
/-- Rows 307024 to 307031. -/
theorem rows106 : run test 307024 8 = true := by decide +kernel
/-- Rows 307032 to 307039. -/
theorem rows107 : run test 307032 8 = true := by decide +kernel
/-- Rows 307040 to 307047. -/
theorem rows108 : run test 307040 8 = true := by decide +kernel
/-- Rows 307048 to 307055. -/
theorem rows109 : run test 307048 8 = true := by decide +kernel
/-- Rows 307056 to 307063. -/
theorem rows110 : run test 307056 8 = true := by decide +kernel
/-- Rows 307064 to 307071. -/
theorem rows111 : run test 307064 8 = true := by decide +kernel
/-- Rows 307072 to 307079. -/
theorem rows112 : run test 307072 8 = true := by decide +kernel
/-- Rows 307080 to 307087. -/
theorem rows113 : run test 307080 8 = true := by decide +kernel
/-- Rows 307088 to 307095. -/
theorem rows114 : run test 307088 8 = true := by decide +kernel
/-- Rows 307096 to 307103. -/
theorem rows115 : run test 307096 8 = true := by decide +kernel
/-- Rows 307104 to 307111. -/
theorem rows116 : run test 307104 8 = true := by decide +kernel
/-- Rows 307112 to 307119. -/
theorem rows117 : run test 307112 8 = true := by decide +kernel
/-- Rows 307120 to 307127. -/
theorem rows118 : run test 307120 8 = true := by decide +kernel
/-- Rows 307128 to 307135. -/
theorem rows119 : run test 307128 8 = true := by decide +kernel
/-- Rows 307136 to 307143. -/
theorem rows120 : run test 307136 8 = true := by decide +kernel
/-- Rows 307144 to 307151. -/
theorem rows121 : run test 307144 8 = true := by decide +kernel
/-- Rows 307152 to 307159. -/
theorem rows122 : run test 307152 8 = true := by decide +kernel
/-- Rows 307160 to 307167. -/
theorem rows123 : run test 307160 8 = true := by decide +kernel
/-- Rows 307168 to 307175. -/
theorem rows124 : run test 307168 8 = true := by decide +kernel
/-- Rows 307176 to 307183. -/
theorem rows125 : run test 307176 8 = true := by decide +kernel
/-- Rows 307184 to 307191. -/
theorem rows126 : run test 307184 8 = true := by decide +kernel
/-- Rows 307192 to 307199. -/
theorem rows127 : run test 307192 8 = true := by decide +kernel

/-- Rows 306176 to 306303 pass. -/
theorem upto0016 : Upto test 306176 128 :=
  Upto.nil (p := test) (a := 306176) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 306176 to 306431 pass. -/
theorem upto0032 : Upto test 306176 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 306176 to 306559 pass. -/
theorem upto0048 : Upto test 306176 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 306176 to 306687 pass. -/
theorem upto0064 : Upto test 306176 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 306176 to 306815 pass. -/
theorem upto0080 : Upto test 306176 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 306176 to 306943 pass. -/
theorem upto0096 : Upto test 306176 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 306176 to 307071 pass. -/
theorem upto0112 : Upto test 306176 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 306176 to 307199 pass. -/
theorem rows : Upto test 306176 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part299

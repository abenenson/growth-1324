import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part158
import Growth1324.Upper.Data.Rows.Outputs.Part159
import Growth1324.Upper.Data.Rows.Outputs.Part160
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part162
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182

/-! Rows 312320 to 313343 of the row test, window 305 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part305` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part305
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[972,973,975,977,980,982,984,987,989,995,996,997,1001,1019,1021,1023,
    1026,1028,1046,1173,1174,1175,1176,1177,1180,1181,1184,1205,1206,1207,1208,1209,1212,1213,1219,1220,1221,1222,
    1223],[305],[121,122,123,124,125,127,128,130,146,147,148,150,151,152,153],[12368,12369,12376,12377,12378,12379,
    12380,12381,12382,12389,12390,12391,12392,12393,12394,12395,12396,12402,12403,12404,12405,12406,12407,12408,12409,
    12422,12423,12424,12425,12426,12427,12428,12429,12435,12436,12437,12438,12439,12440,12441,12442,12449,12450,12451,
    12452,12453,12454,12455,12456,12468,12469,12470,12471,12472,12473,12474,12475,12482,12483,12484,12485,12486,12487,
    12488,12489,12514,12515,12516,12517,12518,12519,12520,12521,12527,12528,12529,12530,12531,12532,12533,12534,12554,
    12555,12556,12557,12558,12666,12667,12668,12669,12670,12671,12672,12673,12679,12680,12681,12682,12683,12684,12685,
    12686,12692,12693,12694,12695,12696,12697,12698,12699,12712,12713,12714,12715,12716,12717,12718,12719,12725,12726,
    12727,12728,12729,12730,12731,12732,12889,12890,12891,12892,12893,12894,12895,12896,12897,12898,12899,12900,12901,
    12902,12903,12904,12905,13952,13954,13956,13958,13960,13961,13963,13964,13965,13967,13968,13969,13974,13976,13979,
    13995,13996,13997,13998,13999,14000,14002,14004,14028,14029,14030,14161,14163,14165,14167,14170,14172,14174,14176,
    14178,14183,14185,14204,14206,14208,14211,14213,14248,14249,14250,14251,14252,14253,14254,14255,14256,14257,14258,
    14259,14260,14261,14262,14263,14264,14265,14266,14267],[130,146,147,148,152,153],[849,850,974,975,976,977,979,980,
    984],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1173 (.fork 995 (.fork 980 (.fork 975 (.fork 973 (.fork 972 (.one 972
    Edges.chunk00972) (.one 973 Edges.chunk00973)) (.one 975 Edges.chunk00975)) (.fork 977 (.one 977
    Edges.chunk00977) (.one 980 Edges.chunk00980))) (.fork 987 (.fork 984 (.fork 982 (.one 982 Edges.chunk00982)
    (.one 984 Edges.chunk00984)) (.one 987 Edges.chunk00987)) (.fork 989 (.one 989 Edges.chunk00989) (.one 995
    Edges.chunk00995)))) (.fork 1021 (.fork 1001 (.fork 997 (.fork 996 (.one 996 Edges.chunk00996) (.one 997
    Edges.chunk00997)) (.one 1001 Edges.chunk01001)) (.fork 1019 (.one 1019 Edges.chunk01019) (.one 1021
    Edges.chunk01021))) (.fork 1028 (.fork 1026 (.fork 1023 (.one 1023 Edges.chunk01023) (.one 1026
    Edges.chunk01026)) (.one 1028 Edges.chunk01028)) (.fork 1046 (.one 1046 Edges.chunk01046) (.one 1173
    Edges.chunk01173))))) (.fork 1207 (.fork 1180 (.fork 1176 (.fork 1175 (.fork 1174 (.one 1174 Edges.chunk01174)
    (.one 1175 Edges.chunk01175)) (.one 1176 Edges.chunk01176)) (.fork 1177 (.one 1177 Edges.chunk01177) (.one 1180
    Edges.chunk01180))) (.fork 1205 (.fork 1184 (.fork 1181 (.one 1181 Edges.chunk01181) (.one 1184
    Edges.chunk01184)) (.one 1205 Edges.chunk01205)) (.fork 1206 (.one 1206 Edges.chunk01206) (.one 1207
    Edges.chunk01207)))) (.fork 1219 (.fork 1212 (.fork 1209 (.fork 1208 (.one 1208 Edges.chunk01208) (.one 1209
    Edges.chunk01209)) (.one 1212 Edges.chunk01212)) (.fork 1213 (.one 1213 Edges.chunk01213) (.one 1219
    Edges.chunk01219))) (.fork 1221 (.fork 1220 (.one 1220 Edges.chunk01220) (.one 1221 Edges.chunk01221))
    (.fork 1222 (.one 1222 Edges.chunk01222) (.one 1223 Edges.chunk01223))))))
  gauge := ChunkTree.get (.one 305 Gauges.chunk00305)
  start := ChunkTree.get (.fork 130 (.fork 124 (.fork 122 (.fork 121 (.one 121 OutputStarts.chunk00121) (.one 122
    OutputStarts.chunk00122)) (.fork 123 (.one 123 OutputStarts.chunk00123) (.one 124 OutputStarts.chunk00124)))
    (.fork 127 (.fork 125 (.one 125 OutputStarts.chunk00125) (.one 127 OutputStarts.chunk00127)) (.fork 128 (.one 128
    OutputStarts.chunk00128) (.one 130 OutputStarts.chunk00130)))) (.fork 150 (.fork 147 (.fork 146 (.one 146
    OutputStarts.chunk00146) (.one 147 OutputStarts.chunk00147)) (.fork 148 (.one 148 OutputStarts.chunk00148)
    (.one 150 OutputStarts.chunk00150))) (.fork 152 (.fork 151 (.one 151 OutputStarts.chunk00151) (.one 152
    OutputStarts.chunk00152)) (.one 153 OutputStarts.chunk00153))))
  out := ChunkTree.get (.fork 12692 (.fork 12470 (.fork 12422 (.fork 12392 (.fork 12380 (.fork 12377 (.fork 12369
    (.fork 12368 (.one 12368 Outputs.chunk12368) (.one 12369 Outputs.chunk12369)) (.fork 12376 (.one 12376
    Outputs.chunk12376) (.one 12377 Outputs.chunk12377))) (.fork 12379 (.fork 12378 (.one 12378 Outputs.chunk12378)
    (.one 12379 Outputs.chunk12379)) (.one 12380 Outputs.chunk12380))) (.fork 12389 (.fork 12382 (.fork 12381
    (.one 12381 Outputs.chunk12381) (.one 12382 Outputs.chunk12382)) (.one 12389 Outputs.chunk12389)) (.fork 12391
    (.fork 12390 (.one 12390 Outputs.chunk12390) (.one 12391 Outputs.chunk12391)) (.one 12392 Outputs.chunk12392))))
    (.fork 12404 (.fork 12396 (.fork 12394 (.fork 12393 (.one 12393 Outputs.chunk12393) (.one 12394
    Outputs.chunk12394)) (.fork 12395 (.one 12395 Outputs.chunk12395) (.one 12396 Outputs.chunk12396))) (.fork 12403
    (.fork 12402 (.one 12402 Outputs.chunk12402) (.one 12403 Outputs.chunk12403)) (.one 12404 Outputs.chunk12404)))
    (.fork 12407 (.fork 12406 (.fork 12405 (.one 12405 Outputs.chunk12405) (.one 12406 Outputs.chunk12406))
    (.one 12407 Outputs.chunk12407)) (.fork 12409 (.fork 12408 (.one 12408 Outputs.chunk12408) (.one 12409
    Outputs.chunk12409)) (.one 12422 Outputs.chunk12422))))) (.fork 12440 (.fork 12429 (.fork 12426 (.fork 12424
    (.fork 12423 (.one 12423 Outputs.chunk12423) (.one 12424 Outputs.chunk12424)) (.fork 12425 (.one 12425
    Outputs.chunk12425) (.one 12426 Outputs.chunk12426))) (.fork 12428 (.fork 12427 (.one 12427 Outputs.chunk12427)
    (.one 12428 Outputs.chunk12428)) (.one 12429 Outputs.chunk12429))) (.fork 12437 (.fork 12436 (.fork 12435
    (.one 12435 Outputs.chunk12435) (.one 12436 Outputs.chunk12436)) (.one 12437 Outputs.chunk12437)) (.fork 12439
    (.fork 12438 (.one 12438 Outputs.chunk12438) (.one 12439 Outputs.chunk12439)) (.one 12440 Outputs.chunk12440))))
    (.fork 12453 (.fork 12450 (.fork 12442 (.fork 12441 (.one 12441 Outputs.chunk12441) (.one 12442
    Outputs.chunk12442)) (.fork 12449 (.one 12449 Outputs.chunk12449) (.one 12450 Outputs.chunk12450))) (.fork 12452
    (.fork 12451 (.one 12451 Outputs.chunk12451) (.one 12452 Outputs.chunk12452)) (.one 12453 Outputs.chunk12453)))
    (.fork 12456 (.fork 12455 (.fork 12454 (.one 12454 Outputs.chunk12454) (.one 12455 Outputs.chunk12455))
    (.one 12456 Outputs.chunk12456)) (.fork 12469 (.fork 12468 (.one 12468 Outputs.chunk12468) (.one 12469
    Outputs.chunk12469)) (.one 12470 Outputs.chunk12470)))))) (.fork 12531 (.fork 12489 (.fork 12483 (.fork 12474
    (.fork 12472 (.fork 12471 (.one 12471 Outputs.chunk12471) (.one 12472 Outputs.chunk12472)) (.fork 12473
    (.one 12473 Outputs.chunk12473) (.one 12474 Outputs.chunk12474))) (.fork 12482 (.fork 12475 (.one 12475
    Outputs.chunk12475) (.one 12482 Outputs.chunk12482)) (.one 12483 Outputs.chunk12483))) (.fork 12486 (.fork 12485
    (.fork 12484 (.one 12484 Outputs.chunk12484) (.one 12485 Outputs.chunk12485)) (.one 12486 Outputs.chunk12486))
    (.fork 12488 (.fork 12487 (.one 12487 Outputs.chunk12487) (.one 12488 Outputs.chunk12488)) (.one 12489
    Outputs.chunk12489)))) (.fork 12520 (.fork 12517 (.fork 12515 (.fork 12514 (.one 12514 Outputs.chunk12514)
    (.one 12515 Outputs.chunk12515)) (.fork 12516 (.one 12516 Outputs.chunk12516) (.one 12517 Outputs.chunk12517)))
    (.fork 12519 (.fork 12518 (.one 12518 Outputs.chunk12518) (.one 12519 Outputs.chunk12519)) (.one 12520
    Outputs.chunk12520))) (.fork 12528 (.fork 12527 (.fork 12521 (.one 12521 Outputs.chunk12521) (.one 12527
    Outputs.chunk12527)) (.one 12528 Outputs.chunk12528)) (.fork 12530 (.fork 12529 (.one 12529 Outputs.chunk12529)
    (.one 12530 Outputs.chunk12530)) (.one 12531 Outputs.chunk12531))))) (.fork 12670 (.fork 12557 (.fork 12554
    (.fork 12533 (.fork 12532 (.one 12532 Outputs.chunk12532) (.one 12533 Outputs.chunk12533)) (.fork 12534
    (.one 12534 Outputs.chunk12534) (.one 12554 Outputs.chunk12554))) (.fork 12556 (.fork 12555 (.one 12555
    Outputs.chunk12555) (.one 12556 Outputs.chunk12556)) (.one 12557 Outputs.chunk12557))) (.fork 12667 (.fork 12666
    (.fork 12558 (.one 12558 Outputs.chunk12558) (.one 12666 Outputs.chunk12666)) (.one 12667 Outputs.chunk12667))
    (.fork 12669 (.fork 12668 (.one 12668 Outputs.chunk12668) (.one 12669 Outputs.chunk12669)) (.one 12670
    Outputs.chunk12670)))) (.fork 12681 (.fork 12673 (.fork 12672 (.fork 12671 (.one 12671 Outputs.chunk12671)
    (.one 12672 Outputs.chunk12672)) (.one 12673 Outputs.chunk12673)) (.fork 12680 (.fork 12679 (.one 12679
    Outputs.chunk12679) (.one 12680 Outputs.chunk12680)) (.one 12681 Outputs.chunk12681))) (.fork 12684 (.fork 12683
    (.fork 12682 (.one 12682 Outputs.chunk12682) (.one 12683 Outputs.chunk12683)) (.one 12684 Outputs.chunk12684))
    (.fork 12686 (.fork 12685 (.one 12685 Outputs.chunk12685) (.one 12686 Outputs.chunk12686)) (.one 12692
    Outputs.chunk12692))))))) (.fork 13968 (.fork 12891 (.fork 12717 (.fork 12699 (.fork 12696 (.fork 12694
    (.fork 12693 (.one 12693 Outputs.chunk12693) (.one 12694 Outputs.chunk12694)) (.fork 12695 (.one 12695
    Outputs.chunk12695) (.one 12696 Outputs.chunk12696))) (.fork 12698 (.fork 12697 (.one 12697 Outputs.chunk12697)
    (.one 12698 Outputs.chunk12698)) (.one 12699 Outputs.chunk12699))) (.fork 12714 (.fork 12713 (.fork 12712
    (.one 12712 Outputs.chunk12712) (.one 12713 Outputs.chunk12713)) (.one 12714 Outputs.chunk12714)) (.fork 12716
    (.fork 12715 (.one 12715 Outputs.chunk12715) (.one 12716 Outputs.chunk12716)) (.one 12717 Outputs.chunk12717))))
    (.fork 12729 (.fork 12726 (.fork 12719 (.fork 12718 (.one 12718 Outputs.chunk12718) (.one 12719
    Outputs.chunk12719)) (.fork 12725 (.one 12725 Outputs.chunk12725) (.one 12726 Outputs.chunk12726))) (.fork 12728
    (.fork 12727 (.one 12727 Outputs.chunk12727) (.one 12728 Outputs.chunk12728)) (.one 12729 Outputs.chunk12729)))
    (.fork 12732 (.fork 12731 (.fork 12730 (.one 12730 Outputs.chunk12730) (.one 12731 Outputs.chunk12731))
    (.one 12732 Outputs.chunk12732)) (.fork 12890 (.fork 12889 (.one 12889 Outputs.chunk12889) (.one 12890
    Outputs.chunk12890)) (.one 12891 Outputs.chunk12891))))) (.fork 12904 (.fork 12898 (.fork 12895 (.fork 12893
    (.fork 12892 (.one 12892 Outputs.chunk12892) (.one 12893 Outputs.chunk12893)) (.fork 12894 (.one 12894
    Outputs.chunk12894) (.one 12895 Outputs.chunk12895))) (.fork 12897 (.fork 12896 (.one 12896 Outputs.chunk12896)
    (.one 12897 Outputs.chunk12897)) (.one 12898 Outputs.chunk12898))) (.fork 12901 (.fork 12900 (.fork 12899
    (.one 12899 Outputs.chunk12899) (.one 12900 Outputs.chunk12900)) (.one 12901 Outputs.chunk12901)) (.fork 12903
    (.fork 12902 (.one 12902 Outputs.chunk12902) (.one 12903 Outputs.chunk12903)) (.one 12904 Outputs.chunk12904))))
    (.fork 13960 (.fork 13954 (.fork 13952 (.fork 12905 (.one 12905 Outputs.chunk12905) (.one 13952
    Outputs.chunk13952)) (.one 13954 Outputs.chunk13954)) (.fork 13958 (.fork 13956 (.one 13956 Outputs.chunk13956)
    (.one 13958 Outputs.chunk13958)) (.one 13960 Outputs.chunk13960))) (.fork 13964 (.fork 13963 (.fork 13961
    (.one 13961 Outputs.chunk13961) (.one 13963 Outputs.chunk13963)) (.one 13964 Outputs.chunk13964)) (.fork 13967
    (.fork 13965 (.one 13965 Outputs.chunk13965) (.one 13967 Outputs.chunk13967)) (.one 13968
    Outputs.chunk13968)))))) (.fork 14185 (.fork 14028 (.fork 13997 (.fork 13979 (.fork 13974 (.fork 13969
    (.one 13969 Outputs.chunk13969) (.one 13974 Outputs.chunk13974)) (.fork 13976 (.one 13976 Outputs.chunk13976)
    (.one 13979 Outputs.chunk13979))) (.fork 13996 (.fork 13995 (.one 13995 Outputs.chunk13995) (.one 13996
    Outputs.chunk13996)) (.one 13997 Outputs.chunk13997))) (.fork 14000 (.fork 13999 (.fork 13998 (.one 13998
    Outputs.chunk13998) (.one 13999 Outputs.chunk13999)) (.one 14000 Outputs.chunk14000)) (.fork 14004 (.fork 14002
    (.one 14002 Outputs.chunk14002) (.one 14004 Outputs.chunk14004)) (.one 14028 Outputs.chunk14028)))) (.fork 14170
    (.fork 14163 (.fork 14030 (.fork 14029 (.one 14029 Outputs.chunk14029) (.one 14030 Outputs.chunk14030))
    (.fork 14161 (.one 14161 Outputs.chunk14161) (.one 14163 Outputs.chunk14163))) (.fork 14167 (.fork 14165
    (.one 14165 Outputs.chunk14165) (.one 14167 Outputs.chunk14167)) (.one 14170 Outputs.chunk14170))) (.fork 14176
    (.fork 14174 (.fork 14172 (.one 14172 Outputs.chunk14172) (.one 14174 Outputs.chunk14174)) (.one 14176
    Outputs.chunk14176)) (.fork 14183 (.fork 14178 (.one 14178 Outputs.chunk14178) (.one 14183 Outputs.chunk14183))
    (.one 14185 Outputs.chunk14185))))) (.fork 14255 (.fork 14249 (.fork 14211 (.fork 14206 (.fork 14204 (.one 14204
    Outputs.chunk14204) (.one 14206 Outputs.chunk14206)) (.fork 14208 (.one 14208 Outputs.chunk14208) (.one 14211
    Outputs.chunk14211))) (.fork 14248 (.fork 14213 (.one 14213 Outputs.chunk14213) (.one 14248 Outputs.chunk14248))
    (.one 14249 Outputs.chunk14249))) (.fork 14252 (.fork 14251 (.fork 14250 (.one 14250 Outputs.chunk14250)
    (.one 14251 Outputs.chunk14251)) (.one 14252 Outputs.chunk14252)) (.fork 14254 (.fork 14253 (.one 14253
    Outputs.chunk14253) (.one 14254 Outputs.chunk14254)) (.one 14255 Outputs.chunk14255)))) (.fork 14261 (.fork 14258
    (.fork 14257 (.fork 14256 (.one 14256 Outputs.chunk14256) (.one 14257 Outputs.chunk14257)) (.one 14258
    Outputs.chunk14258)) (.fork 14260 (.fork 14259 (.one 14259 Outputs.chunk14259) (.one 14260 Outputs.chunk14260))
    (.one 14261 Outputs.chunk14261))) (.fork 14264 (.fork 14263 (.fork 14262 (.one 14262 Outputs.chunk14262)
    (.one 14263 Outputs.chunk14263)) (.one 14264 Outputs.chunk14264)) (.fork 14266 (.fork 14265 (.one 14265
    Outputs.chunk14265) (.one 14266 Outputs.chunk14266)) (.one 14267 Outputs.chunk14267))))))))
  cstart := ChunkTree.get (.fork 147 (.fork 146 (.fork 130 (.one 130 CopyStarts.chunk00130) (.one 146
    CopyStarts.chunk00146)) (.one 147 CopyStarts.chunk00147)) (.fork 152 (.fork 148 (.one 148 CopyStarts.chunk00148)
    (.one 152 CopyStarts.chunk00152)) (.one 153 CopyStarts.chunk00153)))
  copy := ChunkTree.get (.fork 976 (.fork 974 (.fork 850 (.fork 849 (.one 849 Copies.chunk00849) (.one 850
    Copies.chunk00850)) (.one 974 Copies.chunk00974)) (.fork 975 (.one 975 Copies.chunk00975) (.one 976
    Copies.chunk00976))) (.fork 979 (.fork 977 (.one 977 Copies.chunk00977) (.one 979 Copies.chunk00979)) (.fork 980
    (.one 980 Copies.chunk00980) (.one 984 Copies.chunk00984))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 312320 to 312327. -/
theorem rows000 : run test 312320 8 = true := by decide +kernel
/-- Rows 312328 to 312335. -/
theorem rows001 : run test 312328 8 = true := by decide +kernel
/-- Rows 312336 to 312343. -/
theorem rows002 : run test 312336 8 = true := by decide +kernel
/-- Rows 312344 to 312351. -/
theorem rows003 : run test 312344 8 = true := by decide +kernel
/-- Rows 312352 to 312359. -/
theorem rows004 : run test 312352 8 = true := by decide +kernel
/-- Rows 312360 to 312367. -/
theorem rows005 : run test 312360 8 = true := by decide +kernel
/-- Rows 312368 to 312375. -/
theorem rows006 : run test 312368 8 = true := by decide +kernel
/-- Rows 312376 to 312383. -/
theorem rows007 : run test 312376 8 = true := by decide +kernel
/-- Rows 312384 to 312391. -/
theorem rows008 : run test 312384 8 = true := by decide +kernel
/-- Rows 312392 to 312399. -/
theorem rows009 : run test 312392 8 = true := by decide +kernel
/-- Rows 312400 to 312407. -/
theorem rows010 : run test 312400 8 = true := by decide +kernel
/-- Rows 312408 to 312415. -/
theorem rows011 : run test 312408 8 = true := by decide +kernel
/-- Rows 312416 to 312423. -/
theorem rows012 : run test 312416 8 = true := by decide +kernel
/-- Rows 312424 to 312431. -/
theorem rows013 : run test 312424 8 = true := by decide +kernel
/-- Rows 312432 to 312439. -/
theorem rows014 : run test 312432 8 = true := by decide +kernel
/-- Rows 312440 to 312447. -/
theorem rows015 : run test 312440 8 = true := by decide +kernel
/-- Rows 312448 to 312455. -/
theorem rows016 : run test 312448 8 = true := by decide +kernel
/-- Rows 312456 to 312463. -/
theorem rows017 : run test 312456 8 = true := by decide +kernel
/-- Rows 312464 to 312471. -/
theorem rows018 : run test 312464 8 = true := by decide +kernel
/-- Rows 312472 to 312479. -/
theorem rows019 : run test 312472 8 = true := by decide +kernel
/-- Rows 312480 to 312487. -/
theorem rows020 : run test 312480 8 = true := by decide +kernel
/-- Rows 312488 to 312495. -/
theorem rows021 : run test 312488 8 = true := by decide +kernel
/-- Rows 312496 to 312503. -/
theorem rows022 : run test 312496 8 = true := by decide +kernel
/-- Rows 312504 to 312511. -/
theorem rows023 : run test 312504 8 = true := by decide +kernel
/-- Rows 312512 to 312519. -/
theorem rows024 : run test 312512 8 = true := by decide +kernel
/-- Rows 312520 to 312527. -/
theorem rows025 : run test 312520 8 = true := by decide +kernel
/-- Rows 312528 to 312535. -/
theorem rows026 : run test 312528 8 = true := by decide +kernel
/-- Rows 312536 to 312543. -/
theorem rows027 : run test 312536 8 = true := by decide +kernel
/-- Rows 312544 to 312551. -/
theorem rows028 : run test 312544 8 = true := by decide +kernel
/-- Rows 312552 to 312559. -/
theorem rows029 : run test 312552 8 = true := by decide +kernel
/-- Rows 312560 to 312567. -/
theorem rows030 : run test 312560 8 = true := by decide +kernel
/-- Rows 312568 to 312575. -/
theorem rows031 : run test 312568 8 = true := by decide +kernel
/-- Rows 312576 to 312583. -/
theorem rows032 : run test 312576 8 = true := by decide +kernel
/-- Rows 312584 to 312591. -/
theorem rows033 : run test 312584 8 = true := by decide +kernel
/-- Rows 312592 to 312599. -/
theorem rows034 : run test 312592 8 = true := by decide +kernel
/-- Rows 312600 to 312607. -/
theorem rows035 : run test 312600 8 = true := by decide +kernel
/-- Rows 312608 to 312615. -/
theorem rows036 : run test 312608 8 = true := by decide +kernel
/-- Rows 312616 to 312623. -/
theorem rows037 : run test 312616 8 = true := by decide +kernel
/-- Rows 312624 to 312631. -/
theorem rows038 : run test 312624 8 = true := by decide +kernel
/-- Rows 312632 to 312639. -/
theorem rows039 : run test 312632 8 = true := by decide +kernel
/-- Rows 312640 to 312647. -/
theorem rows040 : run test 312640 8 = true := by decide +kernel
/-- Rows 312648 to 312655. -/
theorem rows041 : run test 312648 8 = true := by decide +kernel
/-- Rows 312656 to 312663. -/
theorem rows042 : run test 312656 8 = true := by decide +kernel
/-- Rows 312664 to 312671. -/
theorem rows043 : run test 312664 8 = true := by decide +kernel
/-- Rows 312672 to 312679. -/
theorem rows044 : run test 312672 8 = true := by decide +kernel
/-- Rows 312680 to 312687. -/
theorem rows045 : run test 312680 8 = true := by decide +kernel
/-- Rows 312688 to 312695. -/
theorem rows046 : run test 312688 8 = true := by decide +kernel
/-- Rows 312696 to 312703. -/
theorem rows047 : run test 312696 8 = true := by decide +kernel
/-- Rows 312704 to 312711. -/
theorem rows048 : run test 312704 8 = true := by decide +kernel
/-- Rows 312712 to 312719. -/
theorem rows049 : run test 312712 8 = true := by decide +kernel
/-- Rows 312720 to 312727. -/
theorem rows050 : run test 312720 8 = true := by decide +kernel
/-- Rows 312728 to 312735. -/
theorem rows051 : run test 312728 8 = true := by decide +kernel
/-- Rows 312736 to 312743. -/
theorem rows052 : run test 312736 8 = true := by decide +kernel
/-- Rows 312744 to 312751. -/
theorem rows053 : run test 312744 8 = true := by decide +kernel
/-- Rows 312752 to 312759. -/
theorem rows054 : run test 312752 8 = true := by decide +kernel
/-- Rows 312760 to 312767. -/
theorem rows055 : run test 312760 8 = true := by decide +kernel
/-- Rows 312768 to 312775. -/
theorem rows056 : run test 312768 8 = true := by decide +kernel
/-- Rows 312776 to 312783. -/
theorem rows057 : run test 312776 8 = true := by decide +kernel
/-- Rows 312784 to 312791. -/
theorem rows058 : run test 312784 8 = true := by decide +kernel
/-- Rows 312792 to 312799. -/
theorem rows059 : run test 312792 8 = true := by decide +kernel
/-- Rows 312800 to 312807. -/
theorem rows060 : run test 312800 8 = true := by decide +kernel
/-- Rows 312808 to 312815. -/
theorem rows061 : run test 312808 8 = true := by decide +kernel
/-- Rows 312816 to 312823. -/
theorem rows062 : run test 312816 8 = true := by decide +kernel
/-- Rows 312824 to 312831. -/
theorem rows063 : run test 312824 8 = true := by decide +kernel
/-- Rows 312832 to 312839. -/
theorem rows064 : run test 312832 8 = true := by decide +kernel
/-- Rows 312840 to 312847. -/
theorem rows065 : run test 312840 8 = true := by decide +kernel
/-- Rows 312848 to 312855. -/
theorem rows066 : run test 312848 8 = true := by decide +kernel
/-- Rows 312856 to 312863. -/
theorem rows067 : run test 312856 8 = true := by decide +kernel
/-- Rows 312864 to 312871. -/
theorem rows068 : run test 312864 8 = true := by decide +kernel
/-- Rows 312872 to 312879. -/
theorem rows069 : run test 312872 8 = true := by decide +kernel
/-- Rows 312880 to 312887. -/
theorem rows070 : run test 312880 8 = true := by decide +kernel
/-- Rows 312888 to 312895. -/
theorem rows071 : run test 312888 8 = true := by decide +kernel
/-- Rows 312896 to 312903. -/
theorem rows072 : run test 312896 8 = true := by decide +kernel
/-- Rows 312904 to 312911. -/
theorem rows073 : run test 312904 8 = true := by decide +kernel
/-- Rows 312912 to 312919. -/
theorem rows074 : run test 312912 8 = true := by decide +kernel
/-- Rows 312920 to 312927. -/
theorem rows075 : run test 312920 8 = true := by decide +kernel
/-- Rows 312928 to 312935. -/
theorem rows076 : run test 312928 8 = true := by decide +kernel
/-- Rows 312936 to 312943. -/
theorem rows077 : run test 312936 8 = true := by decide +kernel
/-- Rows 312944 to 312951. -/
theorem rows078 : run test 312944 8 = true := by decide +kernel
/-- Rows 312952 to 312959. -/
theorem rows079 : run test 312952 8 = true := by decide +kernel
/-- Rows 312960 to 312967. -/
theorem rows080 : run test 312960 8 = true := by decide +kernel
/-- Rows 312968 to 312975. -/
theorem rows081 : run test 312968 8 = true := by decide +kernel
/-- Rows 312976 to 312983. -/
theorem rows082 : run test 312976 8 = true := by decide +kernel
/-- Rows 312984 to 312991. -/
theorem rows083 : run test 312984 8 = true := by decide +kernel
/-- Rows 312992 to 312999. -/
theorem rows084 : run test 312992 8 = true := by decide +kernel
/-- Rows 313000 to 313007. -/
theorem rows085 : run test 313000 8 = true := by decide +kernel
/-- Rows 313008 to 313015. -/
theorem rows086 : run test 313008 8 = true := by decide +kernel
/-- Rows 313016 to 313023. -/
theorem rows087 : run test 313016 8 = true := by decide +kernel
/-- Rows 313024 to 313031. -/
theorem rows088 : run test 313024 8 = true := by decide +kernel
/-- Rows 313032 to 313039. -/
theorem rows089 : run test 313032 8 = true := by decide +kernel
/-- Rows 313040 to 313047. -/
theorem rows090 : run test 313040 8 = true := by decide +kernel
/-- Rows 313048 to 313055. -/
theorem rows091 : run test 313048 8 = true := by decide +kernel
/-- Rows 313056 to 313063. -/
theorem rows092 : run test 313056 8 = true := by decide +kernel
/-- Rows 313064 to 313071. -/
theorem rows093 : run test 313064 8 = true := by decide +kernel
/-- Rows 313072 to 313079. -/
theorem rows094 : run test 313072 8 = true := by decide +kernel
/-- Rows 313080 to 313087. -/
theorem rows095 : run test 313080 8 = true := by decide +kernel
/-- Rows 313088 to 313095. -/
theorem rows096 : run test 313088 8 = true := by decide +kernel
/-- Rows 313096 to 313103. -/
theorem rows097 : run test 313096 8 = true := by decide +kernel
/-- Rows 313104 to 313111. -/
theorem rows098 : run test 313104 8 = true := by decide +kernel
/-- Rows 313112 to 313119. -/
theorem rows099 : run test 313112 8 = true := by decide +kernel
/-- Rows 313120 to 313127. -/
theorem rows100 : run test 313120 8 = true := by decide +kernel
/-- Rows 313128 to 313135. -/
theorem rows101 : run test 313128 8 = true := by decide +kernel
/-- Rows 313136 to 313143. -/
theorem rows102 : run test 313136 8 = true := by decide +kernel
/-- Rows 313144 to 313151. -/
theorem rows103 : run test 313144 8 = true := by decide +kernel
/-- Rows 313152 to 313159. -/
theorem rows104 : run test 313152 8 = true := by decide +kernel
/-- Rows 313160 to 313167. -/
theorem rows105 : run test 313160 8 = true := by decide +kernel
/-- Rows 313168 to 313175. -/
theorem rows106 : run test 313168 8 = true := by decide +kernel
/-- Rows 313176 to 313183. -/
theorem rows107 : run test 313176 8 = true := by decide +kernel
/-- Rows 313184 to 313191. -/
theorem rows108 : run test 313184 8 = true := by decide +kernel
/-- Rows 313192 to 313199. -/
theorem rows109 : run test 313192 8 = true := by decide +kernel
/-- Rows 313200 to 313207. -/
theorem rows110 : run test 313200 8 = true := by decide +kernel
/-- Rows 313208 to 313215. -/
theorem rows111 : run test 313208 8 = true := by decide +kernel
/-- Rows 313216 to 313223. -/
theorem rows112 : run test 313216 8 = true := by decide +kernel
/-- Rows 313224 to 313231. -/
theorem rows113 : run test 313224 8 = true := by decide +kernel
/-- Rows 313232 to 313239. -/
theorem rows114 : run test 313232 8 = true := by decide +kernel
/-- Rows 313240 to 313247. -/
theorem rows115 : run test 313240 8 = true := by decide +kernel
/-- Rows 313248 to 313255. -/
theorem rows116 : run test 313248 8 = true := by decide +kernel
/-- Rows 313256 to 313263. -/
theorem rows117 : run test 313256 8 = true := by decide +kernel
/-- Rows 313264 to 313271. -/
theorem rows118 : run test 313264 8 = true := by decide +kernel
/-- Rows 313272 to 313279. -/
theorem rows119 : run test 313272 8 = true := by decide +kernel
/-- Rows 313280 to 313287. -/
theorem rows120 : run test 313280 8 = true := by decide +kernel
/-- Rows 313288 to 313295. -/
theorem rows121 : run test 313288 8 = true := by decide +kernel
/-- Rows 313296 to 313303. -/
theorem rows122 : run test 313296 8 = true := by decide +kernel
/-- Rows 313304 to 313311. -/
theorem rows123 : run test 313304 8 = true := by decide +kernel
/-- Rows 313312 to 313319. -/
theorem rows124 : run test 313312 8 = true := by decide +kernel
/-- Rows 313320 to 313327. -/
theorem rows125 : run test 313320 8 = true := by decide +kernel
/-- Rows 313328 to 313335. -/
theorem rows126 : run test 313328 8 = true := by decide +kernel
/-- Rows 313336 to 313343. -/
theorem rows127 : run test 313336 8 = true := by decide +kernel

/-- Rows 312320 to 312447 pass. -/
theorem upto0016 : Upto test 312320 128 :=
  Upto.nil (p := test) (a := 312320) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 312320 to 312575 pass. -/
theorem upto0032 : Upto test 312320 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 312320 to 312703 pass. -/
theorem upto0048 : Upto test 312320 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 312320 to 312831 pass. -/
theorem upto0064 : Upto test 312320 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 312320 to 312959 pass. -/
theorem upto0080 : Upto test 312320 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 312320 to 313087 pass. -/
theorem upto0096 : Upto test 312320 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 312320 to 313215 pass. -/
theorem upto0112 : Upto test 312320 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 312320 to 313343 pass. -/
theorem rows : Upto test 312320 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part305

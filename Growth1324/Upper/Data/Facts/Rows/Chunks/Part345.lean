import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part186
import Growth1324.Upper.Data.Rows.Outputs.Part187
import Growth1324.Upper.Data.Rows.Outputs.Part188
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part192
import Growth1324.Upper.Data.Rows.Outputs.Part196

/-! Rows 353280 to 354303 of the row test, window 345 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part345` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part345
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,
    1274,1275,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1288,1289,1290,1291,1292,1293,1298,1338,1339,1340,
    1379,1380,1381,1382,1383],[345],[157,158,159,160,161,162,167,172,173],[14531,14535,14536,14537,14538,14539,14540,
    14541,14542,14544,14546,14548,14550,14551,14552,14553,14557,14558,14559,14561,14563,14564,14565,14567,14568,14569,
    14570,14571,14572,14573,14574,14576,14577,14578,14579,14580,14582,14583,14584,14585,14589,14590,14591,14592,14593,
    14594,14595,14598,14599,14600,14602,14604,14605,14606,14607,14611,14613,14614,14615,14617,14618,14619,14620,14628,
    14629,14630,14631,14632,14633,14634,14635,14636,14637,14639,14641,14643,14645,14647,14648,14650,14651,14652,14654,
    14655,14656,14657,14661,14662,14663,14665,14666,14667,14669,14670,14671,14672,14673,14674,14676,14678,14682,14683,
    14684,14685,14686,14687,14689,14690,14691,14700,14702,14703,14704,14705,14706,14708,14709,14710,14711,14712,14715,
    14716,14717,14721,14722,14723,14724,14725,14728,14729,14730,14751,14752,14990,14991,14992,14993,14994,14996,14997,
    14998,15000,15001,15315,15316,15317,15318,15319,15320,15321,15322,15323,15324,15325,15326,15327,15328,15329,15330,
    15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15344,15345,15346,15347,15348,15349,
    15350,15351,15352],[157,158,159,160,161,162,167,172,173],[1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,
    1037,1038,1039,1040,1041,1042,1043,1071,1072,1114,1115,1116,1117,1118,1119,1120],[95,96,97,98,99,101,102,103,104,
    105,106,107],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1281 (.fork 1270 (.fork 1265 (.fork 1263 (.fork 1262 (.fork 1261 (.one 1261
    Edges.chunk01261) (.one 1262 Edges.chunk01262)) (.one 1263 Edges.chunk01263)) (.fork 1264 (.one 1264
    Edges.chunk01264) (.one 1265 Edges.chunk01265))) (.fork 1268 (.fork 1267 (.fork 1266 (.one 1266 Edges.chunk01266)
    (.one 1267 Edges.chunk01267)) (.one 1268 Edges.chunk01268)) (.fork 1269 (.one 1269 Edges.chunk01269) (.one 1270
    Edges.chunk01270)))) (.fork 1275 (.fork 1273 (.fork 1272 (.fork 1271 (.one 1271 Edges.chunk01271) (.one 1272
    Edges.chunk01272)) (.one 1273 Edges.chunk01273)) (.fork 1274 (.one 1274 Edges.chunk01274) (.one 1275
    Edges.chunk01275))) (.fork 1279 (.fork 1278 (.fork 1277 (.one 1277 Edges.chunk01277) (.one 1278
    Edges.chunk01278)) (.one 1279 Edges.chunk01279)) (.fork 1280 (.one 1280 Edges.chunk01280) (.one 1281
    Edges.chunk01281))))) (.fork 1292 (.fork 1286 (.fork 1284 (.fork 1283 (.fork 1282 (.one 1282 Edges.chunk01282)
    (.one 1283 Edges.chunk01283)) (.one 1284 Edges.chunk01284)) (.fork 1285 (.one 1285 Edges.chunk01285) (.one 1286
    Edges.chunk01286))) (.fork 1290 (.fork 1289 (.fork 1288 (.one 1288 Edges.chunk01288) (.one 1289
    Edges.chunk01289)) (.one 1290 Edges.chunk01290)) (.fork 1291 (.one 1291 Edges.chunk01291) (.one 1292
    Edges.chunk01292)))) (.fork 1340 (.fork 1338 (.fork 1298 (.fork 1293 (.one 1293 Edges.chunk01293) (.one 1298
    Edges.chunk01298)) (.one 1338 Edges.chunk01338)) (.fork 1339 (.one 1339 Edges.chunk01339) (.one 1340
    Edges.chunk01340))) (.fork 1381 (.fork 1380 (.fork 1379 (.one 1379 Edges.chunk01379) (.one 1380
    Edges.chunk01380)) (.one 1381 Edges.chunk01381)) (.fork 1382 (.one 1382 Edges.chunk01382) (.one 1383
    Edges.chunk01383))))))
  gauge := ChunkTree.get (.one 345 Gauges.chunk00345)
  start := ChunkTree.get (.fork 161 (.fork 159 (.fork 158 (.fork 157 (.one 157 OutputStarts.chunk00157) (.one 158
    OutputStarts.chunk00158)) (.one 159 OutputStarts.chunk00159)) (.fork 160 (.one 160 OutputStarts.chunk00160)
    (.one 161 OutputStarts.chunk00161))) (.fork 167 (.fork 162 (.one 162 OutputStarts.chunk00162) (.one 167
    OutputStarts.chunk00167)) (.fork 172 (.one 172 OutputStarts.chunk00172) (.one 173 OutputStarts.chunk00173))))
  out := ChunkTree.get (.fork 14666 (.fork 14594 (.fork 14565 (.fork 14548 (.fork 14539 (.fork 14536 (.fork 14535
    (.fork 14531 (.one 14531 Outputs.chunk14531) (.one 14535 Outputs.chunk14535)) (.one 14536 Outputs.chunk14536))
    (.fork 14538 (.fork 14537 (.one 14537 Outputs.chunk14537) (.one 14538 Outputs.chunk14538)) (.one 14539
    Outputs.chunk14539))) (.fork 14542 (.fork 14541 (.fork 14540 (.one 14540 Outputs.chunk14540) (.one 14541
    Outputs.chunk14541)) (.one 14542 Outputs.chunk14542)) (.fork 14546 (.fork 14544 (.one 14544 Outputs.chunk14544)
    (.one 14546 Outputs.chunk14546)) (.one 14548 Outputs.chunk14548)))) (.fork 14558 (.fork 14552 (.fork 14551
    (.fork 14550 (.one 14550 Outputs.chunk14550) (.one 14551 Outputs.chunk14551)) (.one 14552 Outputs.chunk14552))
    (.fork 14557 (.fork 14553 (.one 14553 Outputs.chunk14553) (.one 14557 Outputs.chunk14557)) (.one 14558
    Outputs.chunk14558))) (.fork 14563 (.fork 14561 (.fork 14559 (.one 14559 Outputs.chunk14559) (.one 14561
    Outputs.chunk14561)) (.one 14563 Outputs.chunk14563)) (.fork 14564 (.one 14564 Outputs.chunk14564) (.one 14565
    Outputs.chunk14565))))) (.fork 14579 (.fork 14572 (.fork 14569 (.fork 14568 (.fork 14567 (.one 14567
    Outputs.chunk14567) (.one 14568 Outputs.chunk14568)) (.one 14569 Outputs.chunk14569)) (.fork 14571 (.fork 14570
    (.one 14570 Outputs.chunk14570) (.one 14571 Outputs.chunk14571)) (.one 14572 Outputs.chunk14572))) (.fork 14576
    (.fork 14574 (.fork 14573 (.one 14573 Outputs.chunk14573) (.one 14574 Outputs.chunk14574)) (.one 14576
    Outputs.chunk14576)) (.fork 14578 (.fork 14577 (.one 14577 Outputs.chunk14577) (.one 14578 Outputs.chunk14578))
    (.one 14579 Outputs.chunk14579)))) (.fork 14589 (.fork 14583 (.fork 14582 (.fork 14580 (.one 14580
    Outputs.chunk14580) (.one 14582 Outputs.chunk14582)) (.one 14583 Outputs.chunk14583)) (.fork 14585 (.fork 14584
    (.one 14584 Outputs.chunk14584) (.one 14585 Outputs.chunk14585)) (.one 14589 Outputs.chunk14589))) (.fork 14592
    (.fork 14591 (.fork 14590 (.one 14590 Outputs.chunk14590) (.one 14591 Outputs.chunk14591)) (.one 14592
    Outputs.chunk14592)) (.fork 14593 (.one 14593 Outputs.chunk14593) (.one 14594 Outputs.chunk14594))))))
    (.fork 14633 (.fork 14614 (.fork 14604 (.fork 14599 (.fork 14598 (.fork 14595 (.one 14595 Outputs.chunk14595)
    (.one 14598 Outputs.chunk14598)) (.one 14599 Outputs.chunk14599)) (.fork 14602 (.fork 14600 (.one 14600
    Outputs.chunk14600) (.one 14602 Outputs.chunk14602)) (.one 14604 Outputs.chunk14604))) (.fork 14607 (.fork 14606
    (.fork 14605 (.one 14605 Outputs.chunk14605) (.one 14606 Outputs.chunk14606)) (.one 14607 Outputs.chunk14607))
    (.fork 14613 (.fork 14611 (.one 14611 Outputs.chunk14611) (.one 14613 Outputs.chunk14613)) (.one 14614
    Outputs.chunk14614)))) (.fork 14628 (.fork 14618 (.fork 14617 (.fork 14615 (.one 14615 Outputs.chunk14615)
    (.one 14617 Outputs.chunk14617)) (.one 14618 Outputs.chunk14618)) (.fork 14620 (.fork 14619 (.one 14619
    Outputs.chunk14619) (.one 14620 Outputs.chunk14620)) (.one 14628 Outputs.chunk14628))) (.fork 14631 (.fork 14630
    (.fork 14629 (.one 14629 Outputs.chunk14629) (.one 14630 Outputs.chunk14630)) (.one 14631 Outputs.chunk14631))
    (.fork 14632 (.one 14632 Outputs.chunk14632) (.one 14633 Outputs.chunk14633))))) (.fork 14650 (.fork 14641
    (.fork 14636 (.fork 14635 (.fork 14634 (.one 14634 Outputs.chunk14634) (.one 14635 Outputs.chunk14635))
    (.one 14636 Outputs.chunk14636)) (.fork 14639 (.fork 14637 (.one 14637 Outputs.chunk14637) (.one 14639
    Outputs.chunk14639)) (.one 14641 Outputs.chunk14641))) (.fork 14647 (.fork 14645 (.fork 14643 (.one 14643
    Outputs.chunk14643) (.one 14645 Outputs.chunk14645)) (.one 14647 Outputs.chunk14647)) (.fork 14648 (.one 14648
    Outputs.chunk14648) (.one 14650 Outputs.chunk14650)))) (.fork 14657 (.fork 14654 (.fork 14652 (.fork 14651
    (.one 14651 Outputs.chunk14651) (.one 14652 Outputs.chunk14652)) (.one 14654 Outputs.chunk14654)) (.fork 14656
    (.fork 14655 (.one 14655 Outputs.chunk14655) (.one 14656 Outputs.chunk14656)) (.one 14657 Outputs.chunk14657)))
    (.fork 14663 (.fork 14662 (.fork 14661 (.one 14661 Outputs.chunk14661) (.one 14662 Outputs.chunk14662))
    (.one 14663 Outputs.chunk14663)) (.fork 14665 (.one 14665 Outputs.chunk14665) (.one 14666
    Outputs.chunk14666))))))) (.fork 14992 (.fork 14705 (.fork 14684 (.fork 14673 (.fork 14670 (.fork 14669
    (.fork 14667 (.one 14667 Outputs.chunk14667) (.one 14669 Outputs.chunk14669)) (.one 14670 Outputs.chunk14670))
    (.fork 14672 (.fork 14671 (.one 14671 Outputs.chunk14671) (.one 14672 Outputs.chunk14672)) (.one 14673
    Outputs.chunk14673))) (.fork 14678 (.fork 14676 (.fork 14674 (.one 14674 Outputs.chunk14674) (.one 14676
    Outputs.chunk14676)) (.one 14678 Outputs.chunk14678)) (.fork 14683 (.fork 14682 (.one 14682 Outputs.chunk14682)
    (.one 14683 Outputs.chunk14683)) (.one 14684 Outputs.chunk14684)))) (.fork 14691 (.fork 14687 (.fork 14686
    (.fork 14685 (.one 14685 Outputs.chunk14685) (.one 14686 Outputs.chunk14686)) (.one 14687 Outputs.chunk14687))
    (.fork 14690 (.fork 14689 (.one 14689 Outputs.chunk14689) (.one 14690 Outputs.chunk14690)) (.one 14691
    Outputs.chunk14691))) (.fork 14703 (.fork 14702 (.fork 14700 (.one 14700 Outputs.chunk14700) (.one 14702
    Outputs.chunk14702)) (.one 14703 Outputs.chunk14703)) (.fork 14704 (.one 14704 Outputs.chunk14704) (.one 14705
    Outputs.chunk14705))))) (.fork 14722 (.fork 14712 (.fork 14709 (.fork 14708 (.fork 14706 (.one 14706
    Outputs.chunk14706) (.one 14708 Outputs.chunk14708)) (.one 14709 Outputs.chunk14709)) (.fork 14711 (.fork 14710
    (.one 14710 Outputs.chunk14710) (.one 14711 Outputs.chunk14711)) (.one 14712 Outputs.chunk14712))) (.fork 14717
    (.fork 14716 (.fork 14715 (.one 14715 Outputs.chunk14715) (.one 14716 Outputs.chunk14716)) (.one 14717
    Outputs.chunk14717)) (.fork 14721 (.one 14721 Outputs.chunk14721) (.one 14722 Outputs.chunk14722)))) (.fork 14730
    (.fork 14725 (.fork 14724 (.fork 14723 (.one 14723 Outputs.chunk14723) (.one 14724 Outputs.chunk14724))
    (.one 14725 Outputs.chunk14725)) (.fork 14729 (.fork 14728 (.one 14728 Outputs.chunk14728) (.one 14729
    Outputs.chunk14729)) (.one 14730 Outputs.chunk14730))) (.fork 14990 (.fork 14752 (.fork 14751 (.one 14751
    Outputs.chunk14751) (.one 14752 Outputs.chunk14752)) (.one 14990 Outputs.chunk14990)) (.fork 14991 (.one 14991
    Outputs.chunk14991) (.one 14992 Outputs.chunk14992)))))) (.fork 15330 (.fork 15319 (.fork 15000 (.fork 14996
    (.fork 14994 (.fork 14993 (.one 14993 Outputs.chunk14993) (.one 14994 Outputs.chunk14994)) (.one 14996
    Outputs.chunk14996)) (.fork 14998 (.fork 14997 (.one 14997 Outputs.chunk14997) (.one 14998 Outputs.chunk14998))
    (.one 15000 Outputs.chunk15000))) (.fork 15316 (.fork 15315 (.fork 15001 (.one 15001 Outputs.chunk15001)
    (.one 15315 Outputs.chunk15315)) (.one 15316 Outputs.chunk15316)) (.fork 15318 (.fork 15317 (.one 15317
    Outputs.chunk15317) (.one 15318 Outputs.chunk15318)) (.one 15319 Outputs.chunk15319)))) (.fork 15325 (.fork 15322
    (.fork 15321 (.fork 15320 (.one 15320 Outputs.chunk15320) (.one 15321 Outputs.chunk15321)) (.one 15322
    Outputs.chunk15322)) (.fork 15324 (.fork 15323 (.one 15323 Outputs.chunk15323) (.one 15324 Outputs.chunk15324))
    (.one 15325 Outputs.chunk15325))) (.fork 15328 (.fork 15327 (.fork 15326 (.one 15326 Outputs.chunk15326)
    (.one 15327 Outputs.chunk15327)) (.one 15328 Outputs.chunk15328)) (.fork 15329 (.one 15329 Outputs.chunk15329)
    (.one 15330 Outputs.chunk15330))))) (.fork 15341 (.fork 15336 (.fork 15333 (.fork 15332 (.fork 15331 (.one 15331
    Outputs.chunk15331) (.one 15332 Outputs.chunk15332)) (.one 15333 Outputs.chunk15333)) (.fork 15335 (.fork 15334
    (.one 15334 Outputs.chunk15334) (.one 15335 Outputs.chunk15335)) (.one 15336 Outputs.chunk15336))) (.fork 15339
    (.fork 15338 (.fork 15337 (.one 15337 Outputs.chunk15337) (.one 15338 Outputs.chunk15338)) (.one 15339
    Outputs.chunk15339)) (.fork 15340 (.one 15340 Outputs.chunk15340) (.one 15341 Outputs.chunk15341)))) (.fork 15347
    (.fork 15344 (.fork 15343 (.fork 15342 (.one 15342 Outputs.chunk15342) (.one 15343 Outputs.chunk15343))
    (.one 15344 Outputs.chunk15344)) (.fork 15346 (.fork 15345 (.one 15345 Outputs.chunk15345) (.one 15346
    Outputs.chunk15346)) (.one 15347 Outputs.chunk15347))) (.fork 15350 (.fork 15349 (.fork 15348 (.one 15348
    Outputs.chunk15348) (.one 15349 Outputs.chunk15349)) (.one 15350 Outputs.chunk15350)) (.fork 15351 (.one 15351
    Outputs.chunk15351) (.one 15352 Outputs.chunk15352))))))))
  cstart := ChunkTree.get (.fork 161 (.fork 159 (.fork 158 (.fork 157 (.one 157 CopyStarts.chunk00157) (.one 158
    CopyStarts.chunk00158)) (.one 159 CopyStarts.chunk00159)) (.fork 160 (.one 160 CopyStarts.chunk00160) (.one 161
    CopyStarts.chunk00161))) (.fork 167 (.fork 162 (.one 162 CopyStarts.chunk00162) (.one 167 CopyStarts.chunk00167))
    (.fork 172 (.one 172 CopyStarts.chunk00172) (.one 173 CopyStarts.chunk00173))))
  copy := ChunkTree.get (.fork 1039 (.fork 1032 (.fork 1029 (.fork 1027 (.fork 1026 (.one 1026 Copies.chunk01026)
    (.one 1027 Copies.chunk01027)) (.fork 1028 (.one 1028 Copies.chunk01028) (.one 1029 Copies.chunk01029)))
    (.fork 1031 (.fork 1030 (.one 1030 Copies.chunk01030) (.one 1031 Copies.chunk01031)) (.one 1032
    Copies.chunk01032))) (.fork 1036 (.fork 1034 (.fork 1033 (.one 1033 Copies.chunk01033) (.one 1034
    Copies.chunk01034)) (.fork 1035 (.one 1035 Copies.chunk01035) (.one 1036 Copies.chunk01036))) (.fork 1038
    (.fork 1037 (.one 1037 Copies.chunk01037) (.one 1038 Copies.chunk01038)) (.one 1039 Copies.chunk01039))))
    (.fork 1114 (.fork 1043 (.fork 1041 (.fork 1040 (.one 1040 Copies.chunk01040) (.one 1041 Copies.chunk01041))
    (.fork 1042 (.one 1042 Copies.chunk01042) (.one 1043 Copies.chunk01043))) (.fork 1072 (.fork 1071 (.one 1071
    Copies.chunk01071) (.one 1072 Copies.chunk01072)) (.one 1114 Copies.chunk01114))) (.fork 1117 (.fork 1116
    (.fork 1115 (.one 1115 Copies.chunk01115) (.one 1116 Copies.chunk01116)) (.one 1117 Copies.chunk01117))
    (.fork 1119 (.fork 1118 (.one 1118 Copies.chunk01118) (.one 1119 Copies.chunk01119)) (.one 1120
    Copies.chunk01120)))))
  label := ChunkTree.get (.fork 101 (.fork 97 (.fork 96 (.fork 95 (.one 95 Labels.chunk00095) (.one 96
    Labels.chunk00096)) (.one 97 Labels.chunk00097)) (.fork 99 (.fork 98 (.one 98 Labels.chunk00098) (.one 99
    Labels.chunk00099)) (.one 101 Labels.chunk00101))) (.fork 104 (.fork 103 (.fork 102 (.one 102 Labels.chunk00102)
    (.one 103 Labels.chunk00103)) (.one 104 Labels.chunk00104)) (.fork 106 (.fork 105 (.one 105 Labels.chunk00105)
    (.one 106 Labels.chunk00106)) (.one 107 Labels.chunk00107))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 353280 to 353287. -/
theorem rows000 : run test 353280 8 = true := by decide +kernel
/-- Rows 353288 to 353295. -/
theorem rows001 : run test 353288 8 = true := by decide +kernel
/-- Rows 353296 to 353303. -/
theorem rows002 : run test 353296 8 = true := by decide +kernel
/-- Rows 353304 to 353311. -/
theorem rows003 : run test 353304 8 = true := by decide +kernel
/-- Rows 353312 to 353319. -/
theorem rows004 : run test 353312 8 = true := by decide +kernel
/-- Rows 353320 to 353327. -/
theorem rows005 : run test 353320 8 = true := by decide +kernel
/-- Rows 353328 to 353335. -/
theorem rows006 : run test 353328 8 = true := by decide +kernel
/-- Rows 353336 to 353343. -/
theorem rows007 : run test 353336 8 = true := by decide +kernel
/-- Rows 353344 to 353351. -/
theorem rows008 : run test 353344 8 = true := by decide +kernel
/-- Rows 353352 to 353359. -/
theorem rows009 : run test 353352 8 = true := by decide +kernel
/-- Rows 353360 to 353367. -/
theorem rows010 : run test 353360 8 = true := by decide +kernel
/-- Rows 353368 to 353375. -/
theorem rows011 : run test 353368 8 = true := by decide +kernel
/-- Rows 353376 to 353383. -/
theorem rows012 : run test 353376 8 = true := by decide +kernel
/-- Rows 353384 to 353391. -/
theorem rows013 : run test 353384 8 = true := by decide +kernel
/-- Rows 353392 to 353399. -/
theorem rows014 : run test 353392 8 = true := by decide +kernel
/-- Rows 353400 to 353407. -/
theorem rows015 : run test 353400 8 = true := by decide +kernel
/-- Rows 353408 to 353415. -/
theorem rows016 : run test 353408 8 = true := by decide +kernel
/-- Rows 353416 to 353423. -/
theorem rows017 : run test 353416 8 = true := by decide +kernel
/-- Rows 353424 to 353431. -/
theorem rows018 : run test 353424 8 = true := by decide +kernel
/-- Rows 353432 to 353439. -/
theorem rows019 : run test 353432 8 = true := by decide +kernel
/-- Rows 353440 to 353447. -/
theorem rows020 : run test 353440 8 = true := by decide +kernel
/-- Rows 353448 to 353455. -/
theorem rows021 : run test 353448 8 = true := by decide +kernel
/-- Rows 353456 to 353463. -/
theorem rows022 : run test 353456 8 = true := by decide +kernel
/-- Rows 353464 to 353471. -/
theorem rows023 : run test 353464 8 = true := by decide +kernel
/-- Rows 353472 to 353479. -/
theorem rows024 : run test 353472 8 = true := by decide +kernel
/-- Rows 353480 to 353487. -/
theorem rows025 : run test 353480 8 = true := by decide +kernel
/-- Rows 353488 to 353495. -/
theorem rows026 : run test 353488 8 = true := by decide +kernel
/-- Rows 353496 to 353503. -/
theorem rows027 : run test 353496 8 = true := by decide +kernel
/-- Rows 353504 to 353511. -/
theorem rows028 : run test 353504 8 = true := by decide +kernel
/-- Rows 353512 to 353519. -/
theorem rows029 : run test 353512 8 = true := by decide +kernel
/-- Rows 353520 to 353527. -/
theorem rows030 : run test 353520 8 = true := by decide +kernel
/-- Rows 353528 to 353535. -/
theorem rows031 : run test 353528 8 = true := by decide +kernel
/-- Rows 353536 to 353543. -/
theorem rows032 : run test 353536 8 = true := by decide +kernel
/-- Rows 353544 to 353551. -/
theorem rows033 : run test 353544 8 = true := by decide +kernel
/-- Rows 353552 to 353559. -/
theorem rows034 : run test 353552 8 = true := by decide +kernel
/-- Rows 353560 to 353567. -/
theorem rows035 : run test 353560 8 = true := by decide +kernel
/-- Rows 353568 to 353575. -/
theorem rows036 : run test 353568 8 = true := by decide +kernel
/-- Rows 353576 to 353583. -/
theorem rows037 : run test 353576 8 = true := by decide +kernel
/-- Rows 353584 to 353591. -/
theorem rows038 : run test 353584 8 = true := by decide +kernel
/-- Rows 353592 to 353599. -/
theorem rows039 : run test 353592 8 = true := by decide +kernel
/-- Rows 353600 to 353607. -/
theorem rows040 : run test 353600 8 = true := by decide +kernel
/-- Rows 353608 to 353615. -/
theorem rows041 : run test 353608 8 = true := by decide +kernel
/-- Rows 353616 to 353623. -/
theorem rows042 : run test 353616 8 = true := by decide +kernel
/-- Rows 353624 to 353631. -/
theorem rows043 : run test 353624 8 = true := by decide +kernel
/-- Rows 353632 to 353639. -/
theorem rows044 : run test 353632 8 = true := by decide +kernel
/-- Rows 353640 to 353647. -/
theorem rows045 : run test 353640 8 = true := by decide +kernel
/-- Rows 353648 to 353655. -/
theorem rows046 : run test 353648 8 = true := by decide +kernel
/-- Rows 353656 to 353663. -/
theorem rows047 : run test 353656 8 = true := by decide +kernel
/-- Rows 353664 to 353671. -/
theorem rows048 : run test 353664 8 = true := by decide +kernel
/-- Rows 353672 to 353679. -/
theorem rows049 : run test 353672 8 = true := by decide +kernel
/-- Rows 353680 to 353687. -/
theorem rows050 : run test 353680 8 = true := by decide +kernel
/-- Rows 353688 to 353695. -/
theorem rows051 : run test 353688 8 = true := by decide +kernel
/-- Rows 353696 to 353703. -/
theorem rows052 : run test 353696 8 = true := by decide +kernel
/-- Rows 353704 to 353711. -/
theorem rows053 : run test 353704 8 = true := by decide +kernel
/-- Rows 353712 to 353719. -/
theorem rows054 : run test 353712 8 = true := by decide +kernel
/-- Rows 353720 to 353727. -/
theorem rows055 : run test 353720 8 = true := by decide +kernel
/-- Rows 353728 to 353735. -/
theorem rows056 : run test 353728 8 = true := by decide +kernel
/-- Rows 353736 to 353743. -/
theorem rows057 : run test 353736 8 = true := by decide +kernel
/-- Rows 353744 to 353751. -/
theorem rows058 : run test 353744 8 = true := by decide +kernel
/-- Rows 353752 to 353759. -/
theorem rows059 : run test 353752 8 = true := by decide +kernel
/-- Rows 353760 to 353767. -/
theorem rows060 : run test 353760 8 = true := by decide +kernel
/-- Rows 353768 to 353775. -/
theorem rows061 : run test 353768 8 = true := by decide +kernel
/-- Rows 353776 to 353783. -/
theorem rows062 : run test 353776 8 = true := by decide +kernel
/-- Rows 353784 to 353791. -/
theorem rows063 : run test 353784 8 = true := by decide +kernel
/-- Rows 353792 to 353799. -/
theorem rows064 : run test 353792 8 = true := by decide +kernel
/-- Rows 353800 to 353807. -/
theorem rows065 : run test 353800 8 = true := by decide +kernel
/-- Rows 353808 to 353815. -/
theorem rows066 : run test 353808 8 = true := by decide +kernel
/-- Rows 353816 to 353823. -/
theorem rows067 : run test 353816 8 = true := by decide +kernel
/-- Rows 353824 to 353831. -/
theorem rows068 : run test 353824 8 = true := by decide +kernel
/-- Rows 353832 to 353839. -/
theorem rows069 : run test 353832 8 = true := by decide +kernel
/-- Rows 353840 to 353847. -/
theorem rows070 : run test 353840 8 = true := by decide +kernel
/-- Rows 353848 to 353855. -/
theorem rows071 : run test 353848 8 = true := by decide +kernel
/-- Rows 353856 to 353863. -/
theorem rows072 : run test 353856 8 = true := by decide +kernel
/-- Rows 353864 to 353871. -/
theorem rows073 : run test 353864 8 = true := by decide +kernel
/-- Rows 353872 to 353879. -/
theorem rows074 : run test 353872 8 = true := by decide +kernel
/-- Rows 353880 to 353887. -/
theorem rows075 : run test 353880 8 = true := by decide +kernel
/-- Rows 353888 to 353895. -/
theorem rows076 : run test 353888 8 = true := by decide +kernel
/-- Rows 353896 to 353903. -/
theorem rows077 : run test 353896 8 = true := by decide +kernel
/-- Rows 353904 to 353911. -/
theorem rows078 : run test 353904 8 = true := by decide +kernel
/-- Rows 353912 to 353919. -/
theorem rows079 : run test 353912 8 = true := by decide +kernel
/-- Rows 353920 to 353927. -/
theorem rows080 : run test 353920 8 = true := by decide +kernel
/-- Rows 353928 to 353935. -/
theorem rows081 : run test 353928 8 = true := by decide +kernel
/-- Rows 353936 to 353943. -/
theorem rows082 : run test 353936 8 = true := by decide +kernel
/-- Rows 353944 to 353951. -/
theorem rows083 : run test 353944 8 = true := by decide +kernel
/-- Rows 353952 to 353959. -/
theorem rows084 : run test 353952 8 = true := by decide +kernel
/-- Rows 353960 to 353967. -/
theorem rows085 : run test 353960 8 = true := by decide +kernel
/-- Rows 353968 to 353975. -/
theorem rows086 : run test 353968 8 = true := by decide +kernel
/-- Rows 353976 to 353983. -/
theorem rows087 : run test 353976 8 = true := by decide +kernel
/-- Rows 353984 to 353991. -/
theorem rows088 : run test 353984 8 = true := by decide +kernel
/-- Rows 353992 to 353999. -/
theorem rows089 : run test 353992 8 = true := by decide +kernel
/-- Rows 354000 to 354007. -/
theorem rows090 : run test 354000 8 = true := by decide +kernel
/-- Rows 354008 to 354015. -/
theorem rows091 : run test 354008 8 = true := by decide +kernel
/-- Rows 354016 to 354023. -/
theorem rows092 : run test 354016 8 = true := by decide +kernel
/-- Rows 354024 to 354031. -/
theorem rows093 : run test 354024 8 = true := by decide +kernel
/-- Rows 354032 to 354039. -/
theorem rows094 : run test 354032 8 = true := by decide +kernel
/-- Rows 354040 to 354047. -/
theorem rows095 : run test 354040 8 = true := by decide +kernel
/-- Rows 354048 to 354055. -/
theorem rows096 : run test 354048 8 = true := by decide +kernel
/-- Rows 354056 to 354063. -/
theorem rows097 : run test 354056 8 = true := by decide +kernel
/-- Rows 354064 to 354071. -/
theorem rows098 : run test 354064 8 = true := by decide +kernel
/-- Rows 354072 to 354079. -/
theorem rows099 : run test 354072 8 = true := by decide +kernel
/-- Rows 354080 to 354087. -/
theorem rows100 : run test 354080 8 = true := by decide +kernel
/-- Rows 354088 to 354095. -/
theorem rows101 : run test 354088 8 = true := by decide +kernel
/-- Rows 354096 to 354103. -/
theorem rows102 : run test 354096 8 = true := by decide +kernel
/-- Rows 354104 to 354111. -/
theorem rows103 : run test 354104 8 = true := by decide +kernel
/-- Rows 354112 to 354119. -/
theorem rows104 : run test 354112 8 = true := by decide +kernel
/-- Rows 354120 to 354127. -/
theorem rows105 : run test 354120 8 = true := by decide +kernel
/-- Rows 354128 to 354135. -/
theorem rows106 : run test 354128 8 = true := by decide +kernel
/-- Rows 354136 to 354143. -/
theorem rows107 : run test 354136 8 = true := by decide +kernel
/-- Rows 354144 to 354151. -/
theorem rows108 : run test 354144 8 = true := by decide +kernel
/-- Rows 354152 to 354159. -/
theorem rows109 : run test 354152 8 = true := by decide +kernel
/-- Rows 354160 to 354167. -/
theorem rows110 : run test 354160 8 = true := by decide +kernel
/-- Rows 354168 to 354175. -/
theorem rows111 : run test 354168 8 = true := by decide +kernel
/-- Rows 354176 to 354183. -/
theorem rows112 : run test 354176 8 = true := by decide +kernel
/-- Rows 354184 to 354191. -/
theorem rows113 : run test 354184 8 = true := by decide +kernel
/-- Rows 354192 to 354199. -/
theorem rows114 : run test 354192 8 = true := by decide +kernel
/-- Rows 354200 to 354207. -/
theorem rows115 : run test 354200 8 = true := by decide +kernel
/-- Rows 354208 to 354215. -/
theorem rows116 : run test 354208 8 = true := by decide +kernel
/-- Rows 354216 to 354223. -/
theorem rows117 : run test 354216 8 = true := by decide +kernel
/-- Rows 354224 to 354231. -/
theorem rows118 : run test 354224 8 = true := by decide +kernel
/-- Rows 354232 to 354239. -/
theorem rows119 : run test 354232 8 = true := by decide +kernel
/-- Rows 354240 to 354247. -/
theorem rows120 : run test 354240 8 = true := by decide +kernel
/-- Rows 354248 to 354255. -/
theorem rows121 : run test 354248 8 = true := by decide +kernel
/-- Rows 354256 to 354263. -/
theorem rows122 : run test 354256 8 = true := by decide +kernel
/-- Rows 354264 to 354271. -/
theorem rows123 : run test 354264 8 = true := by decide +kernel
/-- Rows 354272 to 354279. -/
theorem rows124 : run test 354272 8 = true := by decide +kernel
/-- Rows 354280 to 354287. -/
theorem rows125 : run test 354280 8 = true := by decide +kernel
/-- Rows 354288 to 354295. -/
theorem rows126 : run test 354288 8 = true := by decide +kernel
/-- Rows 354296 to 354303. -/
theorem rows127 : run test 354296 8 = true := by decide +kernel

/-- Rows 353280 to 353407 pass. -/
theorem upto0016 : Upto test 353280 128 :=
  Upto.nil (p := test) (a := 353280) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 353280 to 353535 pass. -/
theorem upto0032 : Upto test 353280 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 353280 to 353663 pass. -/
theorem upto0048 : Upto test 353280 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 353280 to 353791 pass. -/
theorem upto0064 : Upto test 353280 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 353280 to 353919 pass. -/
theorem upto0080 : Upto test 353280 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 353280 to 354047 pass. -/
theorem upto0096 : Upto test 353280 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 353280 to 354175 pass. -/
theorem upto0112 : Upto test 353280 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 353280 to 354303 pass. -/
theorem rows : Upto test 353280 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part345

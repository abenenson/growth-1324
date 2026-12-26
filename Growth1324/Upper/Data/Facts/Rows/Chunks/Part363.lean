import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part186
import Growth1324.Upper.Data.Rows.Outputs.Part187
import Growth1324.Upper.Data.Rows.Outputs.Part188
import Growth1324.Upper.Data.Rows.Outputs.Part192
import Growth1324.Upper.Data.Rows.Outputs.Part196
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201

/-! Rows 371712 to 372735 of the row test, window 363 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part363` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part363
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,
    1272,1273,1274,1275,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1288,1289,1290,1291,1292,1293,1338,1339,
    1378,1379,1380,1381,1429,1430,1431,1432,1433,1434,1435,1441,1451,1452,1453,1454,1455],[363],[157,158,159,160,161,
    167,172,178,179,180,181,182],[14516,14517,14518,14519,14520,14522,14524,14525,14526,14527,14528,14529,14530,14531,
    14532,14533,14535,14536,14537,14538,14539,14540,14541,14542,14544,14546,14548,14550,14551,14552,14553,14557,14559,
    14561,14563,14564,14565,14567,14568,14569,14570,14571,14572,14573,14574,14576,14577,14578,14579,14580,14582,14583,
    14584,14585,14589,14590,14591,14592,14593,14594,14595,14598,14599,14600,14602,14604,14605,14606,14607,14611,14613,
    14614,14615,14617,14618,14619,14620,14628,14629,14630,14631,14632,14633,14634,14635,14636,14637,14639,14641,14643,
    14645,14647,14648,14649,14650,14651,14652,14654,14655,14656,14657,14661,14662,14663,14665,14666,14667,14669,14670,
    14671,14672,14673,14674,14676,14678,14682,14683,14684,14685,14686,14687,14689,14690,14691,14700,14702,14703,14704,
    14705,14706,14708,14709,14710,14711,14712,14715,14716,14717,14721,14722,14723,14724,14725,14728,14729,14730,14990,
    14991,14992,14993,14994,14996,14997,14998,15297,15298,15299,15300,15301,15302,15303,15304,15305,15306,15307,15308,
    15309,15310,15311,15312,15313,15314,15315,15316,15317,15318,15319,15320,15321,15322,15324,15325,15326,15327,15328,
    15329,15330,15331,15332,15333,15334,15335,15336,15337,15338,15339,15340,15341,15342,15343,15607,15608,15609,15610,
    15611,15612,15613,15614,15615,15616,15617,15618,15619,15620,15621,15623,15624,15625,15626,15627,15628,15629,15630,
    15631,15632,15633,15634,15635,15636,15637,15674,15675,15730,15731,15732,15733,15734,15735,15736,15737,15738,15739,
    15740,15741,15742,15743,15744,15745,15746,15747,15748,15749,15750],[157,158,159,160,161,167,172,181,182],[1025,
    1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1071,1072,1111,1112,
    1113,1114,1115,1116,1117,1118,1119,1120],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1285 (.fork 1271 (.fork 1265 (.fork 1262 (.fork 1260 (.fork 1259 (.one 1259
    Edges.chunk01259) (.one 1260 Edges.chunk01260)) (.fork 1261 (.one 1261 Edges.chunk01261) (.one 1262
    Edges.chunk01262))) (.fork 1264 (.fork 1263 (.one 1263 Edges.chunk01263) (.one 1264 Edges.chunk01264)) (.one 1265
    Edges.chunk01265))) (.fork 1268 (.fork 1267 (.fork 1266 (.one 1266 Edges.chunk01266) (.one 1267
    Edges.chunk01267)) (.one 1268 Edges.chunk01268)) (.fork 1270 (.fork 1269 (.one 1269 Edges.chunk01269) (.one 1270
    Edges.chunk01270)) (.one 1271 Edges.chunk01271)))) (.fork 1279 (.fork 1275 (.fork 1273 (.fork 1272 (.one 1272
    Edges.chunk01272) (.one 1273 Edges.chunk01273)) (.fork 1274 (.one 1274 Edges.chunk01274) (.one 1275
    Edges.chunk01275))) (.fork 1278 (.fork 1277 (.one 1277 Edges.chunk01277) (.one 1278 Edges.chunk01278)) (.one 1279
    Edges.chunk01279))) (.fork 1282 (.fork 1281 (.fork 1280 (.one 1280 Edges.chunk01280) (.one 1281
    Edges.chunk01281)) (.one 1282 Edges.chunk01282)) (.fork 1284 (.fork 1283 (.one 1283 Edges.chunk01283) (.one 1284
    Edges.chunk01284)) (.one 1285 Edges.chunk01285))))) (.fork 1381 (.fork 1293 (.fork 1290 (.fork 1288 (.fork 1286
    (.one 1286 Edges.chunk01286) (.one 1288 Edges.chunk01288)) (.fork 1289 (.one 1289 Edges.chunk01289) (.one 1290
    Edges.chunk01290))) (.fork 1292 (.fork 1291 (.one 1291 Edges.chunk01291) (.one 1292 Edges.chunk01292)) (.one 1293
    Edges.chunk01293))) (.fork 1378 (.fork 1339 (.fork 1338 (.one 1338 Edges.chunk01338) (.one 1339
    Edges.chunk01339)) (.one 1378 Edges.chunk01378)) (.fork 1380 (.fork 1379 (.one 1379 Edges.chunk01379) (.one 1380
    Edges.chunk01380)) (.one 1381 Edges.chunk01381)))) (.fork 1435 (.fork 1432 (.fork 1430 (.fork 1429 (.one 1429
    Edges.chunk01429) (.one 1430 Edges.chunk01430)) (.fork 1431 (.one 1431 Edges.chunk01431) (.one 1432
    Edges.chunk01432))) (.fork 1434 (.fork 1433 (.one 1433 Edges.chunk01433) (.one 1434 Edges.chunk01434)) (.one 1435
    Edges.chunk01435))) (.fork 1452 (.fork 1451 (.fork 1441 (.one 1441 Edges.chunk01441) (.one 1451
    Edges.chunk01451)) (.one 1452 Edges.chunk01452)) (.fork 1454 (.fork 1453 (.one 1453 Edges.chunk01453) (.one 1454
    Edges.chunk01454)) (.one 1455 Edges.chunk01455))))))
  gauge := ChunkTree.get (.one 363 Gauges.chunk00363)
  start := ChunkTree.get (.fork 167 (.fork 159 (.fork 158 (.fork 157 (.one 157 OutputStarts.chunk00157) (.one 158
    OutputStarts.chunk00158)) (.one 159 OutputStarts.chunk00159)) (.fork 161 (.fork 160 (.one 160
    OutputStarts.chunk00160) (.one 161 OutputStarts.chunk00161)) (.one 167 OutputStarts.chunk00167))) (.fork 179
    (.fork 178 (.fork 172 (.one 172 OutputStarts.chunk00172) (.one 178 OutputStarts.chunk00178)) (.one 179
    OutputStarts.chunk00179)) (.fork 181 (.fork 180 (.one 180 OutputStarts.chunk00180) (.one 181
    OutputStarts.chunk00181)) (.one 182 OutputStarts.chunk00182))))
  out := ChunkTree.get (.fork 14703 (.fork 14600 (.fork 14557 (.fork 14533 (.fork 14525 (.fork 14519 (.fork 14517
    (.fork 14516 (.one 14516 Outputs.chunk14516) (.one 14517 Outputs.chunk14517)) (.fork 14518 (.one 14518
    Outputs.chunk14518) (.one 14519 Outputs.chunk14519))) (.fork 14522 (.fork 14520 (.one 14520 Outputs.chunk14520)
    (.one 14522 Outputs.chunk14522)) (.fork 14524 (.one 14524 Outputs.chunk14524) (.one 14525 Outputs.chunk14525))))
    (.fork 14529 (.fork 14527 (.fork 14526 (.one 14526 Outputs.chunk14526) (.one 14527 Outputs.chunk14527))
    (.fork 14528 (.one 14528 Outputs.chunk14528) (.one 14529 Outputs.chunk14529))) (.fork 14531 (.fork 14530
    (.one 14530 Outputs.chunk14530) (.one 14531 Outputs.chunk14531)) (.fork 14532 (.one 14532 Outputs.chunk14532)
    (.one 14533 Outputs.chunk14533))))) (.fork 14542 (.fork 14538 (.fork 14536 (.fork 14535 (.one 14535
    Outputs.chunk14535) (.one 14536 Outputs.chunk14536)) (.fork 14537 (.one 14537 Outputs.chunk14537) (.one 14538
    Outputs.chunk14538))) (.fork 14540 (.fork 14539 (.one 14539 Outputs.chunk14539) (.one 14540 Outputs.chunk14540))
    (.fork 14541 (.one 14541 Outputs.chunk14541) (.one 14542 Outputs.chunk14542)))) (.fork 14550 (.fork 14546
    (.fork 14544 (.one 14544 Outputs.chunk14544) (.one 14546 Outputs.chunk14546)) (.fork 14548 (.one 14548
    Outputs.chunk14548) (.one 14550 Outputs.chunk14550))) (.fork 14552 (.fork 14551 (.one 14551 Outputs.chunk14551)
    (.one 14552 Outputs.chunk14552)) (.fork 14553 (.one 14553 Outputs.chunk14553) (.one 14557
    Outputs.chunk14557)))))) (.fork 14578 (.fork 14569 (.fork 14564 (.fork 14561 (.fork 14559 (.one 14559
    Outputs.chunk14559) (.one 14561 Outputs.chunk14561)) (.fork 14563 (.one 14563 Outputs.chunk14563) (.one 14564
    Outputs.chunk14564))) (.fork 14567 (.fork 14565 (.one 14565 Outputs.chunk14565) (.one 14567 Outputs.chunk14567))
    (.fork 14568 (.one 14568 Outputs.chunk14568) (.one 14569 Outputs.chunk14569)))) (.fork 14573 (.fork 14571
    (.fork 14570 (.one 14570 Outputs.chunk14570) (.one 14571 Outputs.chunk14571)) (.fork 14572 (.one 14572
    Outputs.chunk14572) (.one 14573 Outputs.chunk14573))) (.fork 14576 (.fork 14574 (.one 14574 Outputs.chunk14574)
    (.one 14576 Outputs.chunk14576)) (.fork 14577 (.one 14577 Outputs.chunk14577) (.one 14578 Outputs.chunk14578)))))
    (.fork 14590 (.fork 14583 (.fork 14580 (.fork 14579 (.one 14579 Outputs.chunk14579) (.one 14580
    Outputs.chunk14580)) (.fork 14582 (.one 14582 Outputs.chunk14582) (.one 14583 Outputs.chunk14583))) (.fork 14585
    (.fork 14584 (.one 14584 Outputs.chunk14584) (.one 14585 Outputs.chunk14585)) (.fork 14589 (.one 14589
    Outputs.chunk14589) (.one 14590 Outputs.chunk14590)))) (.fork 14594 (.fork 14592 (.fork 14591 (.one 14591
    Outputs.chunk14591) (.one 14592 Outputs.chunk14592)) (.fork 14593 (.one 14593 Outputs.chunk14593) (.one 14594
    Outputs.chunk14594))) (.fork 14598 (.fork 14595 (.one 14595 Outputs.chunk14595) (.one 14598 Outputs.chunk14598))
    (.fork 14599 (.one 14599 Outputs.chunk14599) (.one 14600 Outputs.chunk14600))))))) (.fork 14651 (.fork 14630
    (.fork 14614 (.fork 14606 (.fork 14604 (.fork 14602 (.one 14602 Outputs.chunk14602) (.one 14604
    Outputs.chunk14604)) (.fork 14605 (.one 14605 Outputs.chunk14605) (.one 14606 Outputs.chunk14606))) (.fork 14611
    (.fork 14607 (.one 14607 Outputs.chunk14607) (.one 14611 Outputs.chunk14611)) (.fork 14613 (.one 14613
    Outputs.chunk14613) (.one 14614 Outputs.chunk14614)))) (.fork 14619 (.fork 14617 (.fork 14615 (.one 14615
    Outputs.chunk14615) (.one 14617 Outputs.chunk14617)) (.fork 14618 (.one 14618 Outputs.chunk14618) (.one 14619
    Outputs.chunk14619))) (.fork 14628 (.fork 14620 (.one 14620 Outputs.chunk14620) (.one 14628 Outputs.chunk14628))
    (.fork 14629 (.one 14629 Outputs.chunk14629) (.one 14630 Outputs.chunk14630))))) (.fork 14639 (.fork 14634
    (.fork 14632 (.fork 14631 (.one 14631 Outputs.chunk14631) (.one 14632 Outputs.chunk14632)) (.fork 14633
    (.one 14633 Outputs.chunk14633) (.one 14634 Outputs.chunk14634))) (.fork 14636 (.fork 14635 (.one 14635
    Outputs.chunk14635) (.one 14636 Outputs.chunk14636)) (.fork 14637 (.one 14637 Outputs.chunk14637) (.one 14639
    Outputs.chunk14639)))) (.fork 14647 (.fork 14643 (.fork 14641 (.one 14641 Outputs.chunk14641) (.one 14643
    Outputs.chunk14643)) (.fork 14645 (.one 14645 Outputs.chunk14645) (.one 14647 Outputs.chunk14647))) (.fork 14649
    (.fork 14648 (.one 14648 Outputs.chunk14648) (.one 14649 Outputs.chunk14649)) (.fork 14650 (.one 14650
    Outputs.chunk14650) (.one 14651 Outputs.chunk14651)))))) (.fork 14673 (.fork 14663 (.fork 14656 (.fork 14654
    (.fork 14652 (.one 14652 Outputs.chunk14652) (.one 14654 Outputs.chunk14654)) (.fork 14655 (.one 14655
    Outputs.chunk14655) (.one 14656 Outputs.chunk14656))) (.fork 14661 (.fork 14657 (.one 14657 Outputs.chunk14657)
    (.one 14661 Outputs.chunk14661)) (.fork 14662 (.one 14662 Outputs.chunk14662) (.one 14663 Outputs.chunk14663))))
    (.fork 14669 (.fork 14666 (.fork 14665 (.one 14665 Outputs.chunk14665) (.one 14666 Outputs.chunk14666))
    (.fork 14667 (.one 14667 Outputs.chunk14667) (.one 14669 Outputs.chunk14669))) (.fork 14671 (.fork 14670
    (.one 14670 Outputs.chunk14670) (.one 14671 Outputs.chunk14671)) (.fork 14672 (.one 14672 Outputs.chunk14672)
    (.one 14673 Outputs.chunk14673))))) (.fork 14686 (.fork 14682 (.fork 14676 (.fork 14674 (.one 14674
    Outputs.chunk14674) (.one 14676 Outputs.chunk14676)) (.fork 14678 (.one 14678 Outputs.chunk14678) (.one 14682
    Outputs.chunk14682))) (.fork 14684 (.fork 14683 (.one 14683 Outputs.chunk14683) (.one 14684 Outputs.chunk14684))
    (.fork 14685 (.one 14685 Outputs.chunk14685) (.one 14686 Outputs.chunk14686)))) (.fork 14691 (.fork 14689
    (.fork 14687 (.one 14687 Outputs.chunk14687) (.one 14689 Outputs.chunk14689)) (.fork 14690 (.one 14690
    Outputs.chunk14690) (.one 14691 Outputs.chunk14691))) (.fork 14702 (.fork 14700 (.one 14700 Outputs.chunk14700)
    (.one 14702 Outputs.chunk14702)) (.one 14703 Outputs.chunk14703))))))) (.fork 15333 (.fork 15301 (.fork 14725
    (.fork 14712 (.fork 14708 (.fork 14705 (.fork 14704 (.one 14704 Outputs.chunk14704) (.one 14705
    Outputs.chunk14705)) (.fork 14706 (.one 14706 Outputs.chunk14706) (.one 14708 Outputs.chunk14708))) (.fork 14710
    (.fork 14709 (.one 14709 Outputs.chunk14709) (.one 14710 Outputs.chunk14710)) (.fork 14711 (.one 14711
    Outputs.chunk14711) (.one 14712 Outputs.chunk14712)))) (.fork 14721 (.fork 14716 (.fork 14715 (.one 14715
    Outputs.chunk14715) (.one 14716 Outputs.chunk14716)) (.fork 14717 (.one 14717 Outputs.chunk14717) (.one 14721
    Outputs.chunk14721))) (.fork 14723 (.fork 14722 (.one 14722 Outputs.chunk14722) (.one 14723 Outputs.chunk14723))
    (.fork 14724 (.one 14724 Outputs.chunk14724) (.one 14725 Outputs.chunk14725))))) (.fork 14994 (.fork 14990
    (.fork 14729 (.fork 14728 (.one 14728 Outputs.chunk14728) (.one 14729 Outputs.chunk14729)) (.fork 14730
    (.one 14730 Outputs.chunk14730) (.one 14990 Outputs.chunk14990))) (.fork 14992 (.fork 14991 (.one 14991
    Outputs.chunk14991) (.one 14992 Outputs.chunk14992)) (.fork 14993 (.one 14993 Outputs.chunk14993) (.one 14994
    Outputs.chunk14994)))) (.fork 15297 (.fork 14997 (.fork 14996 (.one 14996 Outputs.chunk14996) (.one 14997
    Outputs.chunk14997)) (.fork 14998 (.one 14998 Outputs.chunk14998) (.one 15297 Outputs.chunk15297))) (.fork 15299
    (.fork 15298 (.one 15298 Outputs.chunk15298) (.one 15299 Outputs.chunk15299)) (.fork 15300 (.one 15300
    Outputs.chunk15300) (.one 15301 Outputs.chunk15301)))))) (.fork 15317 (.fork 15309 (.fork 15305 (.fork 15303
    (.fork 15302 (.one 15302 Outputs.chunk15302) (.one 15303 Outputs.chunk15303)) (.fork 15304 (.one 15304
    Outputs.chunk15304) (.one 15305 Outputs.chunk15305))) (.fork 15307 (.fork 15306 (.one 15306 Outputs.chunk15306)
    (.one 15307 Outputs.chunk15307)) (.fork 15308 (.one 15308 Outputs.chunk15308) (.one 15309 Outputs.chunk15309))))
    (.fork 15313 (.fork 15311 (.fork 15310 (.one 15310 Outputs.chunk15310) (.one 15311 Outputs.chunk15311))
    (.fork 15312 (.one 15312 Outputs.chunk15312) (.one 15313 Outputs.chunk15313))) (.fork 15315 (.fork 15314
    (.one 15314 Outputs.chunk15314) (.one 15315 Outputs.chunk15315)) (.fork 15316 (.one 15316 Outputs.chunk15316)
    (.one 15317 Outputs.chunk15317))))) (.fork 15326 (.fork 15321 (.fork 15319 (.fork 15318 (.one 15318
    Outputs.chunk15318) (.one 15319 Outputs.chunk15319)) (.fork 15320 (.one 15320 Outputs.chunk15320) (.one 15321
    Outputs.chunk15321))) (.fork 15324 (.fork 15322 (.one 15322 Outputs.chunk15322) (.one 15324 Outputs.chunk15324))
    (.fork 15325 (.one 15325 Outputs.chunk15325) (.one 15326 Outputs.chunk15326)))) (.fork 15330 (.fork 15328
    (.fork 15327 (.one 15327 Outputs.chunk15327) (.one 15328 Outputs.chunk15328)) (.fork 15329 (.one 15329
    Outputs.chunk15329) (.one 15330 Outputs.chunk15330))) (.fork 15332 (.fork 15331 (.one 15331 Outputs.chunk15331)
    (.one 15332 Outputs.chunk15332)) (.one 15333 Outputs.chunk15333)))))) (.fork 15629 (.fork 15612 (.fork 15341
    (.fork 15337 (.fork 15335 (.fork 15334 (.one 15334 Outputs.chunk15334) (.one 15335 Outputs.chunk15335))
    (.fork 15336 (.one 15336 Outputs.chunk15336) (.one 15337 Outputs.chunk15337))) (.fork 15339 (.fork 15338
    (.one 15338 Outputs.chunk15338) (.one 15339 Outputs.chunk15339)) (.fork 15340 (.one 15340 Outputs.chunk15340)
    (.one 15341 Outputs.chunk15341)))) (.fork 15608 (.fork 15343 (.fork 15342 (.one 15342 Outputs.chunk15342)
    (.one 15343 Outputs.chunk15343)) (.fork 15607 (.one 15607 Outputs.chunk15607) (.one 15608 Outputs.chunk15608)))
    (.fork 15610 (.fork 15609 (.one 15609 Outputs.chunk15609) (.one 15610 Outputs.chunk15610)) (.fork 15611
    (.one 15611 Outputs.chunk15611) (.one 15612 Outputs.chunk15612))))) (.fork 15620 (.fork 15616 (.fork 15614
    (.fork 15613 (.one 15613 Outputs.chunk15613) (.one 15614 Outputs.chunk15614)) (.fork 15615 (.one 15615
    Outputs.chunk15615) (.one 15616 Outputs.chunk15616))) (.fork 15618 (.fork 15617 (.one 15617 Outputs.chunk15617)
    (.one 15618 Outputs.chunk15618)) (.fork 15619 (.one 15619 Outputs.chunk15619) (.one 15620 Outputs.chunk15620))))
    (.fork 15625 (.fork 15623 (.fork 15621 (.one 15621 Outputs.chunk15621) (.one 15623 Outputs.chunk15623))
    (.fork 15624 (.one 15624 Outputs.chunk15624) (.one 15625 Outputs.chunk15625))) (.fork 15627 (.fork 15626
    (.one 15626 Outputs.chunk15626) (.one 15627 Outputs.chunk15627)) (.fork 15628 (.one 15628 Outputs.chunk15628)
    (.one 15629 Outputs.chunk15629)))))) (.fork 15735 (.fork 15637 (.fork 15633 (.fork 15631 (.fork 15630 (.one 15630
    Outputs.chunk15630) (.one 15631 Outputs.chunk15631)) (.fork 15632 (.one 15632 Outputs.chunk15632) (.one 15633
    Outputs.chunk15633))) (.fork 15635 (.fork 15634 (.one 15634 Outputs.chunk15634) (.one 15635 Outputs.chunk15635))
    (.fork 15636 (.one 15636 Outputs.chunk15636) (.one 15637 Outputs.chunk15637)))) (.fork 15731 (.fork 15675
    (.fork 15674 (.one 15674 Outputs.chunk15674) (.one 15675 Outputs.chunk15675)) (.fork 15730 (.one 15730
    Outputs.chunk15730) (.one 15731 Outputs.chunk15731))) (.fork 15733 (.fork 15732 (.one 15732 Outputs.chunk15732)
    (.one 15733 Outputs.chunk15733)) (.fork 15734 (.one 15734 Outputs.chunk15734) (.one 15735 Outputs.chunk15735)))))
    (.fork 15743 (.fork 15739 (.fork 15737 (.fork 15736 (.one 15736 Outputs.chunk15736) (.one 15737
    Outputs.chunk15737)) (.fork 15738 (.one 15738 Outputs.chunk15738) (.one 15739 Outputs.chunk15739))) (.fork 15741
    (.fork 15740 (.one 15740 Outputs.chunk15740) (.one 15741 Outputs.chunk15741)) (.fork 15742 (.one 15742
    Outputs.chunk15742) (.one 15743 Outputs.chunk15743)))) (.fork 15747 (.fork 15745 (.fork 15744 (.one 15744
    Outputs.chunk15744) (.one 15745 Outputs.chunk15745)) (.fork 15746 (.one 15746 Outputs.chunk15746) (.one 15747
    Outputs.chunk15747))) (.fork 15749 (.fork 15748 (.one 15748 Outputs.chunk15748) (.one 15749 Outputs.chunk15749))
    (.one 15750 Outputs.chunk15750))))))))
  cstart := ChunkTree.get (.fork 161 (.fork 159 (.fork 158 (.fork 157 (.one 157 CopyStarts.chunk00157) (.one 158
    CopyStarts.chunk00158)) (.one 159 CopyStarts.chunk00159)) (.fork 160 (.one 160 CopyStarts.chunk00160) (.one 161
    CopyStarts.chunk00161))) (.fork 172 (.fork 167 (.one 167 CopyStarts.chunk00167) (.one 172 CopyStarts.chunk00172))
    (.fork 181 (.one 181 CopyStarts.chunk00181) (.one 182 CopyStarts.chunk00182))))
  copy := ChunkTree.get (.fork 1040 (.fork 1032 (.fork 1028 (.fork 1026 (.fork 1025 (.one 1025 Copies.chunk01025)
    (.one 1026 Copies.chunk01026)) (.fork 1027 (.one 1027 Copies.chunk01027) (.one 1028 Copies.chunk01028)))
    (.fork 1030 (.fork 1029 (.one 1029 Copies.chunk01029) (.one 1030 Copies.chunk01030)) (.fork 1031 (.one 1031
    Copies.chunk01031) (.one 1032 Copies.chunk01032)))) (.fork 1036 (.fork 1034 (.fork 1033 (.one 1033
    Copies.chunk01033) (.one 1034 Copies.chunk01034)) (.fork 1035 (.one 1035 Copies.chunk01035) (.one 1036
    Copies.chunk01036))) (.fork 1038 (.fork 1037 (.one 1037 Copies.chunk01037) (.one 1038 Copies.chunk01038))
    (.fork 1039 (.one 1039 Copies.chunk01039) (.one 1040 Copies.chunk01040))))) (.fork 1113 (.fork 1071 (.fork 1042
    (.fork 1041 (.one 1041 Copies.chunk01041) (.one 1042 Copies.chunk01042)) (.fork 1043 (.one 1043
    Copies.chunk01043) (.one 1071 Copies.chunk01071))) (.fork 1111 (.fork 1072 (.one 1072 Copies.chunk01072)
    (.one 1111 Copies.chunk01111)) (.fork 1112 (.one 1112 Copies.chunk01112) (.one 1113 Copies.chunk01113))))
    (.fork 1117 (.fork 1115 (.fork 1114 (.one 1114 Copies.chunk01114) (.one 1115 Copies.chunk01115)) (.fork 1116
    (.one 1116 Copies.chunk01116) (.one 1117 Copies.chunk01117))) (.fork 1119 (.fork 1118 (.one 1118
    Copies.chunk01118) (.one 1119 Copies.chunk01119)) (.one 1120 Copies.chunk01120)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 371712 to 371719. -/
theorem rows000 : run test 371712 8 = true := by decide +kernel
/-- Rows 371720 to 371727. -/
theorem rows001 : run test 371720 8 = true := by decide +kernel
/-- Rows 371728 to 371735. -/
theorem rows002 : run test 371728 8 = true := by decide +kernel
/-- Rows 371736 to 371743. -/
theorem rows003 : run test 371736 8 = true := by decide +kernel
/-- Rows 371744 to 371751. -/
theorem rows004 : run test 371744 8 = true := by decide +kernel
/-- Rows 371752 to 371759. -/
theorem rows005 : run test 371752 8 = true := by decide +kernel
/-- Rows 371760 to 371767. -/
theorem rows006 : run test 371760 8 = true := by decide +kernel
/-- Rows 371768 to 371775. -/
theorem rows007 : run test 371768 8 = true := by decide +kernel
/-- Rows 371776 to 371783. -/
theorem rows008 : run test 371776 8 = true := by decide +kernel
/-- Rows 371784 to 371791. -/
theorem rows009 : run test 371784 8 = true := by decide +kernel
/-- Rows 371792 to 371799. -/
theorem rows010 : run test 371792 8 = true := by decide +kernel
/-- Rows 371800 to 371807. -/
theorem rows011 : run test 371800 8 = true := by decide +kernel
/-- Rows 371808 to 371815. -/
theorem rows012 : run test 371808 8 = true := by decide +kernel
/-- Rows 371816 to 371823. -/
theorem rows013 : run test 371816 8 = true := by decide +kernel
/-- Rows 371824 to 371831. -/
theorem rows014 : run test 371824 8 = true := by decide +kernel
/-- Rows 371832 to 371839. -/
theorem rows015 : run test 371832 8 = true := by decide +kernel
/-- Rows 371840 to 371847. -/
theorem rows016 : run test 371840 8 = true := by decide +kernel
/-- Rows 371848 to 371855. -/
theorem rows017 : run test 371848 8 = true := by decide +kernel
/-- Rows 371856 to 371863. -/
theorem rows018 : run test 371856 8 = true := by decide +kernel
/-- Rows 371864 to 371871. -/
theorem rows019 : run test 371864 8 = true := by decide +kernel
/-- Rows 371872 to 371879. -/
theorem rows020 : run test 371872 8 = true := by decide +kernel
/-- Rows 371880 to 371887. -/
theorem rows021 : run test 371880 8 = true := by decide +kernel
/-- Rows 371888 to 371895. -/
theorem rows022 : run test 371888 8 = true := by decide +kernel
/-- Rows 371896 to 371903. -/
theorem rows023 : run test 371896 8 = true := by decide +kernel
/-- Rows 371904 to 371911. -/
theorem rows024 : run test 371904 8 = true := by decide +kernel
/-- Rows 371912 to 371919. -/
theorem rows025 : run test 371912 8 = true := by decide +kernel
/-- Rows 371920 to 371927. -/
theorem rows026 : run test 371920 8 = true := by decide +kernel
/-- Rows 371928 to 371935. -/
theorem rows027 : run test 371928 8 = true := by decide +kernel
/-- Rows 371936 to 371943. -/
theorem rows028 : run test 371936 8 = true := by decide +kernel
/-- Rows 371944 to 371951. -/
theorem rows029 : run test 371944 8 = true := by decide +kernel
/-- Rows 371952 to 371959. -/
theorem rows030 : run test 371952 8 = true := by decide +kernel
/-- Rows 371960 to 371967. -/
theorem rows031 : run test 371960 8 = true := by decide +kernel
/-- Rows 371968 to 371975. -/
theorem rows032 : run test 371968 8 = true := by decide +kernel
/-- Rows 371976 to 371983. -/
theorem rows033 : run test 371976 8 = true := by decide +kernel
/-- Rows 371984 to 371991. -/
theorem rows034 : run test 371984 8 = true := by decide +kernel
/-- Rows 371992 to 371999. -/
theorem rows035 : run test 371992 8 = true := by decide +kernel
/-- Rows 372000 to 372007. -/
theorem rows036 : run test 372000 8 = true := by decide +kernel
/-- Rows 372008 to 372015. -/
theorem rows037 : run test 372008 8 = true := by decide +kernel
/-- Rows 372016 to 372023. -/
theorem rows038 : run test 372016 8 = true := by decide +kernel
/-- Rows 372024 to 372031. -/
theorem rows039 : run test 372024 8 = true := by decide +kernel
/-- Rows 372032 to 372039. -/
theorem rows040 : run test 372032 8 = true := by decide +kernel
/-- Rows 372040 to 372047. -/
theorem rows041 : run test 372040 8 = true := by decide +kernel
/-- Rows 372048 to 372055. -/
theorem rows042 : run test 372048 8 = true := by decide +kernel
/-- Rows 372056 to 372063. -/
theorem rows043 : run test 372056 8 = true := by decide +kernel
/-- Rows 372064 to 372071. -/
theorem rows044 : run test 372064 8 = true := by decide +kernel
/-- Rows 372072 to 372079. -/
theorem rows045 : run test 372072 8 = true := by decide +kernel
/-- Rows 372080 to 372087. -/
theorem rows046 : run test 372080 8 = true := by decide +kernel
/-- Rows 372088 to 372095. -/
theorem rows047 : run test 372088 8 = true := by decide +kernel
/-- Rows 372096 to 372103. -/
theorem rows048 : run test 372096 8 = true := by decide +kernel
/-- Rows 372104 to 372111. -/
theorem rows049 : run test 372104 8 = true := by decide +kernel
/-- Rows 372112 to 372119. -/
theorem rows050 : run test 372112 8 = true := by decide +kernel
/-- Rows 372120 to 372127. -/
theorem rows051 : run test 372120 8 = true := by decide +kernel
/-- Rows 372128 to 372135. -/
theorem rows052 : run test 372128 8 = true := by decide +kernel
/-- Rows 372136 to 372143. -/
theorem rows053 : run test 372136 8 = true := by decide +kernel
/-- Rows 372144 to 372151. -/
theorem rows054 : run test 372144 8 = true := by decide +kernel
/-- Rows 372152 to 372159. -/
theorem rows055 : run test 372152 8 = true := by decide +kernel
/-- Rows 372160 to 372167. -/
theorem rows056 : run test 372160 8 = true := by decide +kernel
/-- Rows 372168 to 372175. -/
theorem rows057 : run test 372168 8 = true := by decide +kernel
/-- Rows 372176 to 372183. -/
theorem rows058 : run test 372176 8 = true := by decide +kernel
/-- Rows 372184 to 372191. -/
theorem rows059 : run test 372184 8 = true := by decide +kernel
/-- Rows 372192 to 372199. -/
theorem rows060 : run test 372192 8 = true := by decide +kernel
/-- Rows 372200 to 372207. -/
theorem rows061 : run test 372200 8 = true := by decide +kernel
/-- Rows 372208 to 372215. -/
theorem rows062 : run test 372208 8 = true := by decide +kernel
/-- Rows 372216 to 372223. -/
theorem rows063 : run test 372216 8 = true := by decide +kernel
/-- Rows 372224 to 372231. -/
theorem rows064 : run test 372224 8 = true := by decide +kernel
/-- Rows 372232 to 372239. -/
theorem rows065 : run test 372232 8 = true := by decide +kernel
/-- Rows 372240 to 372247. -/
theorem rows066 : run test 372240 8 = true := by decide +kernel
/-- Rows 372248 to 372255. -/
theorem rows067 : run test 372248 8 = true := by decide +kernel
/-- Rows 372256 to 372263. -/
theorem rows068 : run test 372256 8 = true := by decide +kernel
/-- Rows 372264 to 372271. -/
theorem rows069 : run test 372264 8 = true := by decide +kernel
/-- Rows 372272 to 372279. -/
theorem rows070 : run test 372272 8 = true := by decide +kernel
/-- Rows 372280 to 372287. -/
theorem rows071 : run test 372280 8 = true := by decide +kernel
/-- Rows 372288 to 372295. -/
theorem rows072 : run test 372288 8 = true := by decide +kernel
/-- Rows 372296 to 372303. -/
theorem rows073 : run test 372296 8 = true := by decide +kernel
/-- Rows 372304 to 372311. -/
theorem rows074 : run test 372304 8 = true := by decide +kernel
/-- Rows 372312 to 372319. -/
theorem rows075 : run test 372312 8 = true := by decide +kernel
/-- Rows 372320 to 372327. -/
theorem rows076 : run test 372320 8 = true := by decide +kernel
/-- Rows 372328 to 372335. -/
theorem rows077 : run test 372328 8 = true := by decide +kernel
/-- Rows 372336 to 372343. -/
theorem rows078 : run test 372336 8 = true := by decide +kernel
/-- Rows 372344 to 372351. -/
theorem rows079 : run test 372344 8 = true := by decide +kernel
/-- Rows 372352 to 372359. -/
theorem rows080 : run test 372352 8 = true := by decide +kernel
/-- Rows 372360 to 372367. -/
theorem rows081 : run test 372360 8 = true := by decide +kernel
/-- Rows 372368 to 372375. -/
theorem rows082 : run test 372368 8 = true := by decide +kernel
/-- Rows 372376 to 372383. -/
theorem rows083 : run test 372376 8 = true := by decide +kernel
/-- Rows 372384 to 372391. -/
theorem rows084 : run test 372384 8 = true := by decide +kernel
/-- Rows 372392 to 372399. -/
theorem rows085 : run test 372392 8 = true := by decide +kernel
/-- Rows 372400 to 372407. -/
theorem rows086 : run test 372400 8 = true := by decide +kernel
/-- Rows 372408 to 372415. -/
theorem rows087 : run test 372408 8 = true := by decide +kernel
/-- Rows 372416 to 372423. -/
theorem rows088 : run test 372416 8 = true := by decide +kernel
/-- Rows 372424 to 372431. -/
theorem rows089 : run test 372424 8 = true := by decide +kernel
/-- Rows 372432 to 372439. -/
theorem rows090 : run test 372432 8 = true := by decide +kernel
/-- Rows 372440 to 372447. -/
theorem rows091 : run test 372440 8 = true := by decide +kernel
/-- Rows 372448 to 372455. -/
theorem rows092 : run test 372448 8 = true := by decide +kernel
/-- Rows 372456 to 372463. -/
theorem rows093 : run test 372456 8 = true := by decide +kernel
/-- Rows 372464 to 372471. -/
theorem rows094 : run test 372464 8 = true := by decide +kernel
/-- Rows 372472 to 372479. -/
theorem rows095 : run test 372472 8 = true := by decide +kernel
/-- Rows 372480 to 372487. -/
theorem rows096 : run test 372480 8 = true := by decide +kernel
/-- Rows 372488 to 372495. -/
theorem rows097 : run test 372488 8 = true := by decide +kernel
/-- Rows 372496 to 372503. -/
theorem rows098 : run test 372496 8 = true := by decide +kernel
/-- Rows 372504 to 372511. -/
theorem rows099 : run test 372504 8 = true := by decide +kernel
/-- Rows 372512 to 372519. -/
theorem rows100 : run test 372512 8 = true := by decide +kernel
/-- Rows 372520 to 372527. -/
theorem rows101 : run test 372520 8 = true := by decide +kernel
/-- Rows 372528 to 372535. -/
theorem rows102 : run test 372528 8 = true := by decide +kernel
/-- Rows 372536 to 372543. -/
theorem rows103 : run test 372536 8 = true := by decide +kernel
/-- Rows 372544 to 372551. -/
theorem rows104 : run test 372544 8 = true := by decide +kernel
/-- Rows 372552 to 372559. -/
theorem rows105 : run test 372552 8 = true := by decide +kernel
/-- Rows 372560 to 372567. -/
theorem rows106 : run test 372560 8 = true := by decide +kernel
/-- Rows 372568 to 372575. -/
theorem rows107 : run test 372568 8 = true := by decide +kernel
/-- Rows 372576 to 372583. -/
theorem rows108 : run test 372576 8 = true := by decide +kernel
/-- Rows 372584 to 372591. -/
theorem rows109 : run test 372584 8 = true := by decide +kernel
/-- Rows 372592 to 372599. -/
theorem rows110 : run test 372592 8 = true := by decide +kernel
/-- Rows 372600 to 372607. -/
theorem rows111 : run test 372600 8 = true := by decide +kernel
/-- Rows 372608 to 372615. -/
theorem rows112 : run test 372608 8 = true := by decide +kernel
/-- Rows 372616 to 372623. -/
theorem rows113 : run test 372616 8 = true := by decide +kernel
/-- Rows 372624 to 372631. -/
theorem rows114 : run test 372624 8 = true := by decide +kernel
/-- Rows 372632 to 372639. -/
theorem rows115 : run test 372632 8 = true := by decide +kernel
/-- Rows 372640 to 372647. -/
theorem rows116 : run test 372640 8 = true := by decide +kernel
/-- Rows 372648 to 372655. -/
theorem rows117 : run test 372648 8 = true := by decide +kernel
/-- Rows 372656 to 372663. -/
theorem rows118 : run test 372656 8 = true := by decide +kernel
/-- Rows 372664 to 372671. -/
theorem rows119 : run test 372664 8 = true := by decide +kernel
/-- Rows 372672 to 372679. -/
theorem rows120 : run test 372672 8 = true := by decide +kernel
/-- Rows 372680 to 372687. -/
theorem rows121 : run test 372680 8 = true := by decide +kernel
/-- Rows 372688 to 372695. -/
theorem rows122 : run test 372688 8 = true := by decide +kernel
/-- Rows 372696 to 372703. -/
theorem rows123 : run test 372696 8 = true := by decide +kernel
/-- Rows 372704 to 372711. -/
theorem rows124 : run test 372704 8 = true := by decide +kernel
/-- Rows 372712 to 372719. -/
theorem rows125 : run test 372712 8 = true := by decide +kernel
/-- Rows 372720 to 372727. -/
theorem rows126 : run test 372720 8 = true := by decide +kernel
/-- Rows 372728 to 372735. -/
theorem rows127 : run test 372728 8 = true := by decide +kernel

/-- Rows 371712 to 371839 pass. -/
theorem upto0016 : Upto test 371712 128 :=
  Upto.nil (p := test) (a := 371712) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 371712 to 371967 pass. -/
theorem upto0032 : Upto test 371712 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 371712 to 372095 pass. -/
theorem upto0048 : Upto test 371712 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 371712 to 372223 pass. -/
theorem upto0064 : Upto test 371712 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 371712 to 372351 pass. -/
theorem upto0080 : Upto test 371712 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 371712 to 372479 pass. -/
theorem upto0096 : Upto test 371712 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 371712 to 372607 pass. -/
theorem upto0112 : Upto test 371712 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 371712 to 372735 pass. -/
theorem rows : Upto test 371712 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part363

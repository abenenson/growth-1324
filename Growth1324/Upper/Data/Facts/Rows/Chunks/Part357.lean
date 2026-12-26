import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part199
import Growth1324.Upper.Data.Rows.Outputs.Part200

/-! Rows 365568 to 366591 of the row test, window 357 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part357` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part357
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,
    1116,1117,1118,1119,1120,1121,1427,1428,1429,1430,1431],[357],[137,138,139,140,178,179],[13352,13353,13354,13355,
    13356,13357,13358,13359,13360,13361,13362,13363,13364,13365,13366,13367,13368,13369,13370,13371,13372,13373,13374,
    13375,13376,13377,13378,13380,13381,13382,13383,13384,13385,13386,13387,13388,13389,13390,13391,13392,13393,13395,
    13396,13397,13398,13399,13400,13401,13403,13404,13405,13406,13408,13410,13411,13412,13414,13415,13416,13417,13418,
    13419,13421,13422,13423,13427,13428,13429,13430,13431,13432,13433,13435,13436,13437,13438,13439,13440,13441,13442,
    13443,13444,13445,13446,13447,13448,13449,13450,13451,13452,13453,13454,13455,13456,13457,13458,13459,13460,13461,
    13462,13463,13464,13465,13466,13467,13468,13469,13470,13471,13473,13474,13475,13476,13477,13478,13479,13480,13481,
    13482,13483,13484,13485,13486,13487,13488,13489,13490,13491,13492,13493,13494,13495,13496,13497,13498,13500,13501,
    13502,13504,13505,13506,13507,13508,13509,13510,13511,13512,13513,13514,13515,13516,13517,13518,13519,13520,13527,
    15596,15597,15598,15599,15600,15601,15602,15603,15604,15605,15606,15607,15608,15609,15610,15611,15612,15613,15614,
    15615,15616,15617,15618,15619,15620],[137,138,139,140,178,179],[907,908,909,910,911,912,913,914,915,916,917,918,
    919,920,921,922,923,924],[101,102,103,104],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1114 (.fork 1108 (.fork 1105 (.fork 1104 (.fork 1103 (.one 1103 Edges.chunk01103)
    (.one 1104 Edges.chunk01104)) (.one 1105 Edges.chunk01105)) (.fork 1107 (.fork 1106 (.one 1106 Edges.chunk01106)
    (.one 1107 Edges.chunk01107)) (.one 1108 Edges.chunk01108))) (.fork 1111 (.fork 1110 (.fork 1109 (.one 1109
    Edges.chunk01109) (.one 1110 Edges.chunk01110)) (.one 1111 Edges.chunk01111)) (.fork 1113 (.fork 1112 (.one 1112
    Edges.chunk01112) (.one 1113 Edges.chunk01113)) (.one 1114 Edges.chunk01114)))) (.fork 1120 (.fork 1117
    (.fork 1116 (.fork 1115 (.one 1115 Edges.chunk01115) (.one 1116 Edges.chunk01116)) (.one 1117 Edges.chunk01117))
    (.fork 1119 (.fork 1118 (.one 1118 Edges.chunk01118) (.one 1119 Edges.chunk01119)) (.one 1120 Edges.chunk01120)))
    (.fork 1428 (.fork 1427 (.fork 1121 (.one 1121 Edges.chunk01121) (.one 1427 Edges.chunk01427)) (.one 1428
    Edges.chunk01428)) (.fork 1430 (.fork 1429 (.one 1429 Edges.chunk01429) (.one 1430 Edges.chunk01430)) (.one 1431
    Edges.chunk01431)))))
  gauge := ChunkTree.get (.one 357 Gauges.chunk00357)
  start := ChunkTree.get (.fork 139 (.fork 138 (.fork 137 (.one 137 OutputStarts.chunk00137) (.one 138
    OutputStarts.chunk00138)) (.one 139 OutputStarts.chunk00139)) (.fork 178 (.fork 140 (.one 140
    OutputStarts.chunk00140) (.one 178 OutputStarts.chunk00178)) (.one 179 OutputStarts.chunk00179)))
  out := ChunkTree.get (.fork 13453 (.fork 13399 (.fork 13374 (.fork 13363 (.fork 13357 (.fork 13354 (.fork 13353
    (.fork 13352 (.one 13352 Outputs.chunk13352) (.one 13353 Outputs.chunk13353)) (.one 13354 Outputs.chunk13354))
    (.fork 13356 (.fork 13355 (.one 13355 Outputs.chunk13355) (.one 13356 Outputs.chunk13356)) (.one 13357
    Outputs.chunk13357))) (.fork 13360 (.fork 13359 (.fork 13358 (.one 13358 Outputs.chunk13358) (.one 13359
    Outputs.chunk13359)) (.one 13360 Outputs.chunk13360)) (.fork 13362 (.fork 13361 (.one 13361 Outputs.chunk13361)
    (.one 13362 Outputs.chunk13362)) (.one 13363 Outputs.chunk13363)))) (.fork 13369 (.fork 13366 (.fork 13365
    (.fork 13364 (.one 13364 Outputs.chunk13364) (.one 13365 Outputs.chunk13365)) (.one 13366 Outputs.chunk13366))
    (.fork 13368 (.fork 13367 (.one 13367 Outputs.chunk13367) (.one 13368 Outputs.chunk13368)) (.one 13369
    Outputs.chunk13369))) (.fork 13372 (.fork 13371 (.fork 13370 (.one 13370 Outputs.chunk13370) (.one 13371
    Outputs.chunk13371)) (.one 13372 Outputs.chunk13372)) (.fork 13373 (.one 13373 Outputs.chunk13373) (.one 13374
    Outputs.chunk13374))))) (.fork 13387 (.fork 13381 (.fork 13377 (.fork 13376 (.fork 13375 (.one 13375
    Outputs.chunk13375) (.one 13376 Outputs.chunk13376)) (.one 13377 Outputs.chunk13377)) (.fork 13380 (.fork 13378
    (.one 13378 Outputs.chunk13378) (.one 13380 Outputs.chunk13380)) (.one 13381 Outputs.chunk13381))) (.fork 13384
    (.fork 13383 (.fork 13382 (.one 13382 Outputs.chunk13382) (.one 13383 Outputs.chunk13383)) (.one 13384
    Outputs.chunk13384)) (.fork 13386 (.fork 13385 (.one 13385 Outputs.chunk13385) (.one 13386 Outputs.chunk13386))
    (.one 13387 Outputs.chunk13387)))) (.fork 13393 (.fork 13390 (.fork 13389 (.fork 13388 (.one 13388
    Outputs.chunk13388) (.one 13389 Outputs.chunk13389)) (.one 13390 Outputs.chunk13390)) (.fork 13392 (.fork 13391
    (.one 13391 Outputs.chunk13391) (.one 13392 Outputs.chunk13392)) (.one 13393 Outputs.chunk13393))) (.fork 13397
    (.fork 13396 (.fork 13395 (.one 13395 Outputs.chunk13395) (.one 13396 Outputs.chunk13396)) (.one 13397
    Outputs.chunk13397)) (.fork 13398 (.one 13398 Outputs.chunk13398) (.one 13399 Outputs.chunk13399))))))
    (.fork 13430 (.fork 13415 (.fork 13406 (.fork 13403 (.fork 13401 (.fork 13400 (.one 13400 Outputs.chunk13400)
    (.one 13401 Outputs.chunk13401)) (.one 13403 Outputs.chunk13403)) (.fork 13405 (.fork 13404 (.one 13404
    Outputs.chunk13404) (.one 13405 Outputs.chunk13405)) (.one 13406 Outputs.chunk13406))) (.fork 13411 (.fork 13410
    (.fork 13408 (.one 13408 Outputs.chunk13408) (.one 13410 Outputs.chunk13410)) (.one 13411 Outputs.chunk13411))
    (.fork 13414 (.fork 13412 (.one 13412 Outputs.chunk13412) (.one 13414 Outputs.chunk13414)) (.one 13415
    Outputs.chunk13415)))) (.fork 13422 (.fork 13418 (.fork 13417 (.fork 13416 (.one 13416 Outputs.chunk13416)
    (.one 13417 Outputs.chunk13417)) (.one 13418 Outputs.chunk13418)) (.fork 13421 (.fork 13419 (.one 13419
    Outputs.chunk13419) (.one 13421 Outputs.chunk13421)) (.one 13422 Outputs.chunk13422))) (.fork 13428 (.fork 13427
    (.fork 13423 (.one 13423 Outputs.chunk13423) (.one 13427 Outputs.chunk13427)) (.one 13428 Outputs.chunk13428))
    (.fork 13429 (.one 13429 Outputs.chunk13429) (.one 13430 Outputs.chunk13430))))) (.fork 13442 (.fork 13437
    (.fork 13433 (.fork 13432 (.fork 13431 (.one 13431 Outputs.chunk13431) (.one 13432 Outputs.chunk13432))
    (.one 13433 Outputs.chunk13433)) (.fork 13436 (.fork 13435 (.one 13435 Outputs.chunk13435) (.one 13436
    Outputs.chunk13436)) (.one 13437 Outputs.chunk13437))) (.fork 13440 (.fork 13439 (.fork 13438 (.one 13438
    Outputs.chunk13438) (.one 13439 Outputs.chunk13439)) (.one 13440 Outputs.chunk13440)) (.fork 13441 (.one 13441
    Outputs.chunk13441) (.one 13442 Outputs.chunk13442)))) (.fork 13448 (.fork 13445 (.fork 13444 (.fork 13443
    (.one 13443 Outputs.chunk13443) (.one 13444 Outputs.chunk13444)) (.one 13445 Outputs.chunk13445)) (.fork 13447
    (.fork 13446 (.one 13446 Outputs.chunk13446) (.one 13447 Outputs.chunk13447)) (.one 13448 Outputs.chunk13448)))
    (.fork 13451 (.fork 13450 (.fork 13449 (.one 13449 Outputs.chunk13449) (.one 13450 Outputs.chunk13450))
    (.one 13451 Outputs.chunk13451)) (.fork 13452 (.one 13452 Outputs.chunk13452) (.one 13453
    Outputs.chunk13453))))))) (.fork 13500 (.fork 13477 (.fork 13465 (.fork 13459 (.fork 13456 (.fork 13455
    (.fork 13454 (.one 13454 Outputs.chunk13454) (.one 13455 Outputs.chunk13455)) (.one 13456 Outputs.chunk13456))
    (.fork 13458 (.fork 13457 (.one 13457 Outputs.chunk13457) (.one 13458 Outputs.chunk13458)) (.one 13459
    Outputs.chunk13459))) (.fork 13462 (.fork 13461 (.fork 13460 (.one 13460 Outputs.chunk13460) (.one 13461
    Outputs.chunk13461)) (.one 13462 Outputs.chunk13462)) (.fork 13464 (.fork 13463 (.one 13463 Outputs.chunk13463)
    (.one 13464 Outputs.chunk13464)) (.one 13465 Outputs.chunk13465)))) (.fork 13471 (.fork 13468 (.fork 13467
    (.fork 13466 (.one 13466 Outputs.chunk13466) (.one 13467 Outputs.chunk13467)) (.one 13468 Outputs.chunk13468))
    (.fork 13470 (.fork 13469 (.one 13469 Outputs.chunk13469) (.one 13470 Outputs.chunk13470)) (.one 13471
    Outputs.chunk13471))) (.fork 13475 (.fork 13474 (.fork 13473 (.one 13473 Outputs.chunk13473) (.one 13474
    Outputs.chunk13474)) (.one 13475 Outputs.chunk13475)) (.fork 13476 (.one 13476 Outputs.chunk13476) (.one 13477
    Outputs.chunk13477))))) (.fork 13488 (.fork 13483 (.fork 13480 (.fork 13479 (.fork 13478 (.one 13478
    Outputs.chunk13478) (.one 13479 Outputs.chunk13479)) (.one 13480 Outputs.chunk13480)) (.fork 13482 (.fork 13481
    (.one 13481 Outputs.chunk13481) (.one 13482 Outputs.chunk13482)) (.one 13483 Outputs.chunk13483))) (.fork 13486
    (.fork 13485 (.fork 13484 (.one 13484 Outputs.chunk13484) (.one 13485 Outputs.chunk13485)) (.one 13486
    Outputs.chunk13486)) (.fork 13487 (.one 13487 Outputs.chunk13487) (.one 13488 Outputs.chunk13488)))) (.fork 13494
    (.fork 13491 (.fork 13490 (.fork 13489 (.one 13489 Outputs.chunk13489) (.one 13490 Outputs.chunk13490))
    (.one 13491 Outputs.chunk13491)) (.fork 13493 (.fork 13492 (.one 13492 Outputs.chunk13492) (.one 13493
    Outputs.chunk13493)) (.one 13494 Outputs.chunk13494))) (.fork 13497 (.fork 13496 (.fork 13495 (.one 13495
    Outputs.chunk13495) (.one 13496 Outputs.chunk13496)) (.one 13497 Outputs.chunk13497)) (.fork 13498 (.one 13498
    Outputs.chunk13498) (.one 13500 Outputs.chunk13500)))))) (.fork 15598 (.fork 13513 (.fork 13507 (.fork 13504
    (.fork 13502 (.fork 13501 (.one 13501 Outputs.chunk13501) (.one 13502 Outputs.chunk13502)) (.one 13504
    Outputs.chunk13504)) (.fork 13506 (.fork 13505 (.one 13505 Outputs.chunk13505) (.one 13506 Outputs.chunk13506))
    (.one 13507 Outputs.chunk13507))) (.fork 13510 (.fork 13509 (.fork 13508 (.one 13508 Outputs.chunk13508)
    (.one 13509 Outputs.chunk13509)) (.one 13510 Outputs.chunk13510)) (.fork 13512 (.fork 13511 (.one 13511
    Outputs.chunk13511) (.one 13512 Outputs.chunk13512)) (.one 13513 Outputs.chunk13513)))) (.fork 13519 (.fork 13516
    (.fork 13515 (.fork 13514 (.one 13514 Outputs.chunk13514) (.one 13515 Outputs.chunk13515)) (.one 13516
    Outputs.chunk13516)) (.fork 13518 (.fork 13517 (.one 13517 Outputs.chunk13517) (.one 13518 Outputs.chunk13518))
    (.one 13519 Outputs.chunk13519))) (.fork 15596 (.fork 13527 (.fork 13520 (.one 13520 Outputs.chunk13520)
    (.one 13527 Outputs.chunk13527)) (.one 15596 Outputs.chunk15596)) (.fork 15597 (.one 15597 Outputs.chunk15597)
    (.one 15598 Outputs.chunk15598))))) (.fork 15609 (.fork 15604 (.fork 15601 (.fork 15600 (.fork 15599 (.one 15599
    Outputs.chunk15599) (.one 15600 Outputs.chunk15600)) (.one 15601 Outputs.chunk15601)) (.fork 15603 (.fork 15602
    (.one 15602 Outputs.chunk15602) (.one 15603 Outputs.chunk15603)) (.one 15604 Outputs.chunk15604))) (.fork 15607
    (.fork 15606 (.fork 15605 (.one 15605 Outputs.chunk15605) (.one 15606 Outputs.chunk15606)) (.one 15607
    Outputs.chunk15607)) (.fork 15608 (.one 15608 Outputs.chunk15608) (.one 15609 Outputs.chunk15609)))) (.fork 15615
    (.fork 15612 (.fork 15611 (.fork 15610 (.one 15610 Outputs.chunk15610) (.one 15611 Outputs.chunk15611))
    (.one 15612 Outputs.chunk15612)) (.fork 15614 (.fork 15613 (.one 15613 Outputs.chunk15613) (.one 15614
    Outputs.chunk15614)) (.one 15615 Outputs.chunk15615))) (.fork 15618 (.fork 15617 (.fork 15616 (.one 15616
    Outputs.chunk15616) (.one 15617 Outputs.chunk15617)) (.one 15618 Outputs.chunk15618)) (.fork 15619 (.one 15619
    Outputs.chunk15619) (.one 15620 Outputs.chunk15620))))))))
  cstart := ChunkTree.get (.fork 139 (.fork 138 (.fork 137 (.one 137 CopyStarts.chunk00137) (.one 138
    CopyStarts.chunk00138)) (.one 139 CopyStarts.chunk00139)) (.fork 178 (.fork 140 (.one 140 CopyStarts.chunk00140)
    (.one 178 CopyStarts.chunk00178)) (.one 179 CopyStarts.chunk00179)))
  copy := ChunkTree.get (.fork 915 (.fork 911 (.fork 909 (.fork 908 (.fork 907 (.one 907 Copies.chunk00907) (.one 908
    Copies.chunk00908)) (.one 909 Copies.chunk00909)) (.fork 910 (.one 910 Copies.chunk00910) (.one 911
    Copies.chunk00911))) (.fork 913 (.fork 912 (.one 912 Copies.chunk00912) (.one 913 Copies.chunk00913)) (.fork 914
    (.one 914 Copies.chunk00914) (.one 915 Copies.chunk00915)))) (.fork 920 (.fork 918 (.fork 917 (.fork 916
    (.one 916 Copies.chunk00916) (.one 917 Copies.chunk00917)) (.one 918 Copies.chunk00918)) (.fork 919 (.one 919
    Copies.chunk00919) (.one 920 Copies.chunk00920))) (.fork 922 (.fork 921 (.one 921 Copies.chunk00921) (.one 922
    Copies.chunk00922)) (.fork 923 (.one 923 Copies.chunk00923) (.one 924 Copies.chunk00924)))))
  label := ChunkTree.get (.fork 102 (.fork 101 (.one 101 Labels.chunk00101) (.one 102 Labels.chunk00102)) (.fork 103
    (.one 103 Labels.chunk00103) (.one 104 Labels.chunk00104)))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 365568 to 365575. -/
theorem rows000 : run test 365568 8 = true := by decide +kernel
/-- Rows 365576 to 365583. -/
theorem rows001 : run test 365576 8 = true := by decide +kernel
/-- Rows 365584 to 365591. -/
theorem rows002 : run test 365584 8 = true := by decide +kernel
/-- Rows 365592 to 365599. -/
theorem rows003 : run test 365592 8 = true := by decide +kernel
/-- Rows 365600 to 365607. -/
theorem rows004 : run test 365600 8 = true := by decide +kernel
/-- Rows 365608 to 365615. -/
theorem rows005 : run test 365608 8 = true := by decide +kernel
/-- Rows 365616 to 365623. -/
theorem rows006 : run test 365616 8 = true := by decide +kernel
/-- Rows 365624 to 365631. -/
theorem rows007 : run test 365624 8 = true := by decide +kernel
/-- Rows 365632 to 365639. -/
theorem rows008 : run test 365632 8 = true := by decide +kernel
/-- Rows 365640 to 365647. -/
theorem rows009 : run test 365640 8 = true := by decide +kernel
/-- Rows 365648 to 365655. -/
theorem rows010 : run test 365648 8 = true := by decide +kernel
/-- Rows 365656 to 365663. -/
theorem rows011 : run test 365656 8 = true := by decide +kernel
/-- Rows 365664 to 365671. -/
theorem rows012 : run test 365664 8 = true := by decide +kernel
/-- Rows 365672 to 365679. -/
theorem rows013 : run test 365672 8 = true := by decide +kernel
/-- Rows 365680 to 365687. -/
theorem rows014 : run test 365680 8 = true := by decide +kernel
/-- Rows 365688 to 365695. -/
theorem rows015 : run test 365688 8 = true := by decide +kernel
/-- Rows 365696 to 365703. -/
theorem rows016 : run test 365696 8 = true := by decide +kernel
/-- Rows 365704 to 365711. -/
theorem rows017 : run test 365704 8 = true := by decide +kernel
/-- Rows 365712 to 365719. -/
theorem rows018 : run test 365712 8 = true := by decide +kernel
/-- Rows 365720 to 365727. -/
theorem rows019 : run test 365720 8 = true := by decide +kernel
/-- Rows 365728 to 365735. -/
theorem rows020 : run test 365728 8 = true := by decide +kernel
/-- Rows 365736 to 365743. -/
theorem rows021 : run test 365736 8 = true := by decide +kernel
/-- Rows 365744 to 365751. -/
theorem rows022 : run test 365744 8 = true := by decide +kernel
/-- Rows 365752 to 365759. -/
theorem rows023 : run test 365752 8 = true := by decide +kernel
/-- Rows 365760 to 365767. -/
theorem rows024 : run test 365760 8 = true := by decide +kernel
/-- Rows 365768 to 365775. -/
theorem rows025 : run test 365768 8 = true := by decide +kernel
/-- Rows 365776 to 365783. -/
theorem rows026 : run test 365776 8 = true := by decide +kernel
/-- Rows 365784 to 365791. -/
theorem rows027 : run test 365784 8 = true := by decide +kernel
/-- Rows 365792 to 365799. -/
theorem rows028 : run test 365792 8 = true := by decide +kernel
/-- Rows 365800 to 365807. -/
theorem rows029 : run test 365800 8 = true := by decide +kernel
/-- Rows 365808 to 365815. -/
theorem rows030 : run test 365808 8 = true := by decide +kernel
/-- Rows 365816 to 365823. -/
theorem rows031 : run test 365816 8 = true := by decide +kernel
/-- Rows 365824 to 365831. -/
theorem rows032 : run test 365824 8 = true := by decide +kernel
/-- Rows 365832 to 365839. -/
theorem rows033 : run test 365832 8 = true := by decide +kernel
/-- Rows 365840 to 365847. -/
theorem rows034 : run test 365840 8 = true := by decide +kernel
/-- Rows 365848 to 365855. -/
theorem rows035 : run test 365848 8 = true := by decide +kernel
/-- Rows 365856 to 365863. -/
theorem rows036 : run test 365856 8 = true := by decide +kernel
/-- Rows 365864 to 365871. -/
theorem rows037 : run test 365864 8 = true := by decide +kernel
/-- Rows 365872 to 365879. -/
theorem rows038 : run test 365872 8 = true := by decide +kernel
/-- Rows 365880 to 365887. -/
theorem rows039 : run test 365880 8 = true := by decide +kernel
/-- Rows 365888 to 365895. -/
theorem rows040 : run test 365888 8 = true := by decide +kernel
/-- Rows 365896 to 365903. -/
theorem rows041 : run test 365896 8 = true := by decide +kernel
/-- Rows 365904 to 365911. -/
theorem rows042 : run test 365904 8 = true := by decide +kernel
/-- Rows 365912 to 365919. -/
theorem rows043 : run test 365912 8 = true := by decide +kernel
/-- Rows 365920 to 365927. -/
theorem rows044 : run test 365920 8 = true := by decide +kernel
/-- Rows 365928 to 365935. -/
theorem rows045 : run test 365928 8 = true := by decide +kernel
/-- Rows 365936 to 365943. -/
theorem rows046 : run test 365936 8 = true := by decide +kernel
/-- Rows 365944 to 365951. -/
theorem rows047 : run test 365944 8 = true := by decide +kernel
/-- Rows 365952 to 365959. -/
theorem rows048 : run test 365952 8 = true := by decide +kernel
/-- Rows 365960 to 365967. -/
theorem rows049 : run test 365960 8 = true := by decide +kernel
/-- Rows 365968 to 365975. -/
theorem rows050 : run test 365968 8 = true := by decide +kernel
/-- Rows 365976 to 365983. -/
theorem rows051 : run test 365976 8 = true := by decide +kernel
/-- Rows 365984 to 365991. -/
theorem rows052 : run test 365984 8 = true := by decide +kernel
/-- Rows 365992 to 365999. -/
theorem rows053 : run test 365992 8 = true := by decide +kernel
/-- Rows 366000 to 366007. -/
theorem rows054 : run test 366000 8 = true := by decide +kernel
/-- Rows 366008 to 366015. -/
theorem rows055 : run test 366008 8 = true := by decide +kernel
/-- Rows 366016 to 366023. -/
theorem rows056 : run test 366016 8 = true := by decide +kernel
/-- Rows 366024 to 366031. -/
theorem rows057 : run test 366024 8 = true := by decide +kernel
/-- Rows 366032 to 366039. -/
theorem rows058 : run test 366032 8 = true := by decide +kernel
/-- Rows 366040 to 366047. -/
theorem rows059 : run test 366040 8 = true := by decide +kernel
/-- Rows 366048 to 366055. -/
theorem rows060 : run test 366048 8 = true := by decide +kernel
/-- Rows 366056 to 366063. -/
theorem rows061 : run test 366056 8 = true := by decide +kernel
/-- Rows 366064 to 366071. -/
theorem rows062 : run test 366064 8 = true := by decide +kernel
/-- Rows 366072 to 366079. -/
theorem rows063 : run test 366072 8 = true := by decide +kernel
/-- Rows 366080 to 366087. -/
theorem rows064 : run test 366080 8 = true := by decide +kernel
/-- Rows 366088 to 366095. -/
theorem rows065 : run test 366088 8 = true := by decide +kernel
/-- Rows 366096 to 366103. -/
theorem rows066 : run test 366096 8 = true := by decide +kernel
/-- Rows 366104 to 366111. -/
theorem rows067 : run test 366104 8 = true := by decide +kernel
/-- Rows 366112 to 366119. -/
theorem rows068 : run test 366112 8 = true := by decide +kernel
/-- Rows 366120 to 366127. -/
theorem rows069 : run test 366120 8 = true := by decide +kernel
/-- Rows 366128 to 366135. -/
theorem rows070 : run test 366128 8 = true := by decide +kernel
/-- Rows 366136 to 366143. -/
theorem rows071 : run test 366136 8 = true := by decide +kernel
/-- Rows 366144 to 366151. -/
theorem rows072 : run test 366144 8 = true := by decide +kernel
/-- Rows 366152 to 366159. -/
theorem rows073 : run test 366152 8 = true := by decide +kernel
/-- Rows 366160 to 366167. -/
theorem rows074 : run test 366160 8 = true := by decide +kernel
/-- Rows 366168 to 366175. -/
theorem rows075 : run test 366168 8 = true := by decide +kernel
/-- Rows 366176 to 366183. -/
theorem rows076 : run test 366176 8 = true := by decide +kernel
/-- Rows 366184 to 366191. -/
theorem rows077 : run test 366184 8 = true := by decide +kernel
/-- Rows 366192 to 366199. -/
theorem rows078 : run test 366192 8 = true := by decide +kernel
/-- Rows 366200 to 366207. -/
theorem rows079 : run test 366200 8 = true := by decide +kernel
/-- Rows 366208 to 366215. -/
theorem rows080 : run test 366208 8 = true := by decide +kernel
/-- Rows 366216 to 366223. -/
theorem rows081 : run test 366216 8 = true := by decide +kernel
/-- Rows 366224 to 366231. -/
theorem rows082 : run test 366224 8 = true := by decide +kernel
/-- Rows 366232 to 366239. -/
theorem rows083 : run test 366232 8 = true := by decide +kernel
/-- Rows 366240 to 366247. -/
theorem rows084 : run test 366240 8 = true := by decide +kernel
/-- Rows 366248 to 366255. -/
theorem rows085 : run test 366248 8 = true := by decide +kernel
/-- Rows 366256 to 366263. -/
theorem rows086 : run test 366256 8 = true := by decide +kernel
/-- Rows 366264 to 366271. -/
theorem rows087 : run test 366264 8 = true := by decide +kernel
/-- Rows 366272 to 366279. -/
theorem rows088 : run test 366272 8 = true := by decide +kernel
/-- Rows 366280 to 366287. -/
theorem rows089 : run test 366280 8 = true := by decide +kernel
/-- Rows 366288 to 366295. -/
theorem rows090 : run test 366288 8 = true := by decide +kernel
/-- Rows 366296 to 366303. -/
theorem rows091 : run test 366296 8 = true := by decide +kernel
/-- Rows 366304 to 366311. -/
theorem rows092 : run test 366304 8 = true := by decide +kernel
/-- Rows 366312 to 366319. -/
theorem rows093 : run test 366312 8 = true := by decide +kernel
/-- Rows 366320 to 366327. -/
theorem rows094 : run test 366320 8 = true := by decide +kernel
/-- Rows 366328 to 366335. -/
theorem rows095 : run test 366328 8 = true := by decide +kernel
/-- Rows 366336 to 366343. -/
theorem rows096 : run test 366336 8 = true := by decide +kernel
/-- Rows 366344 to 366351. -/
theorem rows097 : run test 366344 8 = true := by decide +kernel
/-- Rows 366352 to 366359. -/
theorem rows098 : run test 366352 8 = true := by decide +kernel
/-- Rows 366360 to 366367. -/
theorem rows099 : run test 366360 8 = true := by decide +kernel
/-- Rows 366368 to 366375. -/
theorem rows100 : run test 366368 8 = true := by decide +kernel
/-- Rows 366376 to 366383. -/
theorem rows101 : run test 366376 8 = true := by decide +kernel
/-- Rows 366384 to 366391. -/
theorem rows102 : run test 366384 8 = true := by decide +kernel
/-- Rows 366392 to 366399. -/
theorem rows103 : run test 366392 8 = true := by decide +kernel
/-- Rows 366400 to 366407. -/
theorem rows104 : run test 366400 8 = true := by decide +kernel
/-- Rows 366408 to 366415. -/
theorem rows105 : run test 366408 8 = true := by decide +kernel
/-- Rows 366416 to 366423. -/
theorem rows106 : run test 366416 8 = true := by decide +kernel
/-- Rows 366424 to 366431. -/
theorem rows107 : run test 366424 8 = true := by decide +kernel
/-- Rows 366432 to 366439. -/
theorem rows108 : run test 366432 8 = true := by decide +kernel
/-- Rows 366440 to 366447. -/
theorem rows109 : run test 366440 8 = true := by decide +kernel
/-- Rows 366448 to 366455. -/
theorem rows110 : run test 366448 8 = true := by decide +kernel
/-- Rows 366456 to 366463. -/
theorem rows111 : run test 366456 8 = true := by decide +kernel
/-- Rows 366464 to 366471. -/
theorem rows112 : run test 366464 8 = true := by decide +kernel
/-- Rows 366472 to 366479. -/
theorem rows113 : run test 366472 8 = true := by decide +kernel
/-- Rows 366480 to 366487. -/
theorem rows114 : run test 366480 8 = true := by decide +kernel
/-- Rows 366488 to 366495. -/
theorem rows115 : run test 366488 8 = true := by decide +kernel
/-- Rows 366496 to 366503. -/
theorem rows116 : run test 366496 8 = true := by decide +kernel
/-- Rows 366504 to 366511. -/
theorem rows117 : run test 366504 8 = true := by decide +kernel
/-- Rows 366512 to 366519. -/
theorem rows118 : run test 366512 8 = true := by decide +kernel
/-- Rows 366520 to 366527. -/
theorem rows119 : run test 366520 8 = true := by decide +kernel
/-- Rows 366528 to 366535. -/
theorem rows120 : run test 366528 8 = true := by decide +kernel
/-- Rows 366536 to 366543. -/
theorem rows121 : run test 366536 8 = true := by decide +kernel
/-- Rows 366544 to 366551. -/
theorem rows122 : run test 366544 8 = true := by decide +kernel
/-- Rows 366552 to 366559. -/
theorem rows123 : run test 366552 8 = true := by decide +kernel
/-- Rows 366560 to 366567. -/
theorem rows124 : run test 366560 8 = true := by decide +kernel
/-- Rows 366568 to 366575. -/
theorem rows125 : run test 366568 8 = true := by decide +kernel
/-- Rows 366576 to 366583. -/
theorem rows126 : run test 366576 8 = true := by decide +kernel
/-- Rows 366584 to 366591. -/
theorem rows127 : run test 366584 8 = true := by decide +kernel

/-- Rows 365568 to 365695 pass. -/
theorem upto0016 : Upto test 365568 128 :=
  Upto.nil (p := test) (a := 365568) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 365568 to 365823 pass. -/
theorem upto0032 : Upto test 365568 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 365568 to 365951 pass. -/
theorem upto0048 : Upto test 365568 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 365568 to 366079 pass. -/
theorem upto0064 : Upto test 365568 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 365568 to 366207 pass. -/
theorem upto0080 : Upto test 365568 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 365568 to 366335 pass. -/
theorem upto0096 : Upto test 365568 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 365568 to 366463 pass. -/
theorem upto0112 : Upto test 365568 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 365568 to 366591 pass. -/
theorem rows : Upto test 365568 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part357

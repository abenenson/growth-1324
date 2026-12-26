import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096

/-! Rows 130048 to 131071 of the row test, window 127 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part127` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part127
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[318,418,502,503,507,508,509,510,511],[127],[39,52,62,63,64],[3716,
    3717,3718,3719,3720,3723,3724,3725,3726,3727,3728,3729,3730,3731,3732,3733,3734,3735,3736,5777,5778,5779,5780,
    5781,5783,5784,5785,5786,5787,5788,5789,5790,5791,5792,5793,5794,5795,5796,7258,7259,7260,7261,7263,7267,7268,
    7270,7271,7272,7273,7274,7275,7395,7402,7409,7410,7411,7412,7413,7414,7415,7416,7417,7418,7419,7420,7421,7422,
    7423,7424,7425,7426,7427,7428,7429,7430,7431,7432,7433,7434,7435,7436,7437,7438,7439,7440,7441,7442,7443,7444,
    7445,7446,7447,7448,7449,7450,7451,7452,7453,7454,7455,7456,7457,7458,7459,7460,7461,7462,7463,7464,7465,7466,
    7467,7468,7469,7470,7471,7472,7473,7474,7475,7476,7477,7478,7479,7480,7481,7482,7483,7484,7485,7486,7487,7488,
    7489,7490,7491,7492,7493,7494,7495,7496,7497,7498,7499,7500,7501],[39,52,62,63,64],[364,365,497,567,568,569],[17],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 507 (.fork 502 (.fork 418 (.fork 318 (.one 318 Edges.chunk00318) (.one 418
    Edges.chunk00418)) (.one 502 Edges.chunk00502)) (.fork 503 (.one 503 Edges.chunk00503) (.one 507
    Edges.chunk00507))) (.fork 509 (.fork 508 (.one 508 Edges.chunk00508) (.one 509 Edges.chunk00509)) (.fork 510
    (.one 510 Edges.chunk00510) (.one 511 Edges.chunk00511))))
  gauge := ChunkTree.get (.one 127 Gauges.chunk00127)
  start := ChunkTree.get (.fork 62 (.fork 52 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 52
    OutputStarts.chunk00052)) (.one 62 OutputStarts.chunk00062)) (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 64
    OutputStarts.chunk00064)))
  out := ChunkTree.get (.fork 7428 (.fork 5795 (.fork 3736 (.fork 3727 (.fork 3720 (.fork 3718 (.fork 3717
    (.fork 3716 (.one 3716 Outputs.chunk03716) (.one 3717 Outputs.chunk03717)) (.one 3718 Outputs.chunk03718))
    (.fork 3719 (.one 3719 Outputs.chunk03719) (.one 3720 Outputs.chunk03720))) (.fork 3725 (.fork 3724 (.fork 3723
    (.one 3723 Outputs.chunk03723) (.one 3724 Outputs.chunk03724)) (.one 3725 Outputs.chunk03725)) (.fork 3726
    (.one 3726 Outputs.chunk03726) (.one 3727 Outputs.chunk03727)))) (.fork 3732 (.fork 3730 (.fork 3729 (.fork 3728
    (.one 3728 Outputs.chunk03728) (.one 3729 Outputs.chunk03729)) (.one 3730 Outputs.chunk03730)) (.fork 3731
    (.one 3731 Outputs.chunk03731) (.one 3732 Outputs.chunk03732))) (.fork 3734 (.fork 3733 (.one 3733
    Outputs.chunk03733) (.one 3734 Outputs.chunk03734)) (.fork 3735 (.one 3735 Outputs.chunk03735) (.one 3736
    Outputs.chunk03736))))) (.fork 5786 (.fork 5781 (.fork 5779 (.fork 5778 (.fork 5777 (.one 5777
    Outputs.chunk05777) (.one 5778 Outputs.chunk05778)) (.one 5779 Outputs.chunk05779)) (.fork 5780 (.one 5780
    Outputs.chunk05780) (.one 5781 Outputs.chunk05781))) (.fork 5784 (.fork 5783 (.one 5783 Outputs.chunk05783)
    (.one 5784 Outputs.chunk05784)) (.fork 5785 (.one 5785 Outputs.chunk05785) (.one 5786 Outputs.chunk05786))))
    (.fork 5791 (.fork 5789 (.fork 5788 (.fork 5787 (.one 5787 Outputs.chunk05787) (.one 5788 Outputs.chunk05788))
    (.one 5789 Outputs.chunk05789)) (.fork 5790 (.one 5790 Outputs.chunk05790) (.one 5791 Outputs.chunk05791)))
    (.fork 5793 (.fork 5792 (.one 5792 Outputs.chunk05792) (.one 5793 Outputs.chunk05793)) (.fork 5794 (.one 5794
    Outputs.chunk05794) (.one 5795 Outputs.chunk05795)))))) (.fork 7410 (.fork 7270 (.fork 7261 (.fork 7259
    (.fork 7258 (.fork 5796 (.one 5796 Outputs.chunk05796) (.one 7258 Outputs.chunk07258)) (.one 7259
    Outputs.chunk07259)) (.fork 7260 (.one 7260 Outputs.chunk07260) (.one 7261 Outputs.chunk07261))) (.fork 7267
    (.fork 7263 (.one 7263 Outputs.chunk07263) (.one 7267 Outputs.chunk07267)) (.fork 7268 (.one 7268
    Outputs.chunk07268) (.one 7270 Outputs.chunk07270)))) (.fork 7275 (.fork 7273 (.fork 7272 (.fork 7271 (.one 7271
    Outputs.chunk07271) (.one 7272 Outputs.chunk07272)) (.one 7273 Outputs.chunk07273)) (.fork 7274 (.one 7274
    Outputs.chunk07274) (.one 7275 Outputs.chunk07275))) (.fork 7402 (.fork 7395 (.one 7395 Outputs.chunk07395)
    (.one 7402 Outputs.chunk07402)) (.fork 7409 (.one 7409 Outputs.chunk07409) (.one 7410 Outputs.chunk07410)))))
    (.fork 7419 (.fork 7415 (.fork 7413 (.fork 7412 (.fork 7411 (.one 7411 Outputs.chunk07411) (.one 7412
    Outputs.chunk07412)) (.one 7413 Outputs.chunk07413)) (.fork 7414 (.one 7414 Outputs.chunk07414) (.one 7415
    Outputs.chunk07415))) (.fork 7417 (.fork 7416 (.one 7416 Outputs.chunk07416) (.one 7417 Outputs.chunk07417))
    (.fork 7418 (.one 7418 Outputs.chunk07418) (.one 7419 Outputs.chunk07419)))) (.fork 7424 (.fork 7422 (.fork 7421
    (.fork 7420 (.one 7420 Outputs.chunk07420) (.one 7421 Outputs.chunk07421)) (.one 7422 Outputs.chunk07422))
    (.fork 7423 (.one 7423 Outputs.chunk07423) (.one 7424 Outputs.chunk07424))) (.fork 7426 (.fork 7425 (.one 7425
    Outputs.chunk07425) (.one 7426 Outputs.chunk07426)) (.fork 7427 (.one 7427 Outputs.chunk07427) (.one 7428
    Outputs.chunk07428))))))) (.fork 7465 (.fork 7447 (.fork 7438 (.fork 7433 (.fork 7431 (.fork 7430 (.fork 7429
    (.one 7429 Outputs.chunk07429) (.one 7430 Outputs.chunk07430)) (.one 7431 Outputs.chunk07431)) (.fork 7432
    (.one 7432 Outputs.chunk07432) (.one 7433 Outputs.chunk07433))) (.fork 7436 (.fork 7435 (.fork 7434 (.one 7434
    Outputs.chunk07434) (.one 7435 Outputs.chunk07435)) (.one 7436 Outputs.chunk07436)) (.fork 7437 (.one 7437
    Outputs.chunk07437) (.one 7438 Outputs.chunk07438)))) (.fork 7443 (.fork 7441 (.fork 7440 (.fork 7439 (.one 7439
    Outputs.chunk07439) (.one 7440 Outputs.chunk07440)) (.one 7441 Outputs.chunk07441)) (.fork 7442 (.one 7442
    Outputs.chunk07442) (.one 7443 Outputs.chunk07443))) (.fork 7445 (.fork 7444 (.one 7444 Outputs.chunk07444)
    (.one 7445 Outputs.chunk07445)) (.fork 7446 (.one 7446 Outputs.chunk07446) (.one 7447 Outputs.chunk07447)))))
    (.fork 7456 (.fork 7452 (.fork 7450 (.fork 7449 (.fork 7448 (.one 7448 Outputs.chunk07448) (.one 7449
    Outputs.chunk07449)) (.one 7450 Outputs.chunk07450)) (.fork 7451 (.one 7451 Outputs.chunk07451) (.one 7452
    Outputs.chunk07452))) (.fork 7454 (.fork 7453 (.one 7453 Outputs.chunk07453) (.one 7454 Outputs.chunk07454))
    (.fork 7455 (.one 7455 Outputs.chunk07455) (.one 7456 Outputs.chunk07456)))) (.fork 7461 (.fork 7459 (.fork 7458
    (.fork 7457 (.one 7457 Outputs.chunk07457) (.one 7458 Outputs.chunk07458)) (.one 7459 Outputs.chunk07459))
    (.fork 7460 (.one 7460 Outputs.chunk07460) (.one 7461 Outputs.chunk07461))) (.fork 7463 (.fork 7462 (.one 7462
    Outputs.chunk07462) (.one 7463 Outputs.chunk07463)) (.fork 7464 (.one 7464 Outputs.chunk07464) (.one 7465
    Outputs.chunk07465)))))) (.fork 7483 (.fork 7474 (.fork 7470 (.fork 7468 (.fork 7467 (.fork 7466 (.one 7466
    Outputs.chunk07466) (.one 7467 Outputs.chunk07467)) (.one 7468 Outputs.chunk07468)) (.fork 7469 (.one 7469
    Outputs.chunk07469) (.one 7470 Outputs.chunk07470))) (.fork 7472 (.fork 7471 (.one 7471 Outputs.chunk07471)
    (.one 7472 Outputs.chunk07472)) (.fork 7473 (.one 7473 Outputs.chunk07473) (.one 7474 Outputs.chunk07474))))
    (.fork 7479 (.fork 7477 (.fork 7476 (.fork 7475 (.one 7475 Outputs.chunk07475) (.one 7476 Outputs.chunk07476))
    (.one 7477 Outputs.chunk07477)) (.fork 7478 (.one 7478 Outputs.chunk07478) (.one 7479 Outputs.chunk07479)))
    (.fork 7481 (.fork 7480 (.one 7480 Outputs.chunk07480) (.one 7481 Outputs.chunk07481)) (.fork 7482 (.one 7482
    Outputs.chunk07482) (.one 7483 Outputs.chunk07483))))) (.fork 7492 (.fork 7488 (.fork 7486 (.fork 7485
    (.fork 7484 (.one 7484 Outputs.chunk07484) (.one 7485 Outputs.chunk07485)) (.one 7486 Outputs.chunk07486))
    (.fork 7487 (.one 7487 Outputs.chunk07487) (.one 7488 Outputs.chunk07488))) (.fork 7490 (.fork 7489 (.one 7489
    Outputs.chunk07489) (.one 7490 Outputs.chunk07490)) (.fork 7491 (.one 7491 Outputs.chunk07491) (.one 7492
    Outputs.chunk07492)))) (.fork 7497 (.fork 7495 (.fork 7494 (.fork 7493 (.one 7493 Outputs.chunk07493) (.one 7494
    Outputs.chunk07494)) (.one 7495 Outputs.chunk07495)) (.fork 7496 (.one 7496 Outputs.chunk07496) (.one 7497
    Outputs.chunk07497))) (.fork 7499 (.fork 7498 (.one 7498 Outputs.chunk07498) (.one 7499 Outputs.chunk07499))
    (.fork 7500 (.one 7500 Outputs.chunk07500) (.one 7501 Outputs.chunk07501))))))))
  cstart := ChunkTree.get (.fork 62 (.fork 52 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 52
    CopyStarts.chunk00052)) (.one 62 CopyStarts.chunk00062)) (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 64
    CopyStarts.chunk00064)))
  copy := ChunkTree.get (.fork 497 (.fork 365 (.fork 364 (.one 364 Copies.chunk00364) (.one 365 Copies.chunk00365))
    (.one 497 Copies.chunk00497)) (.fork 568 (.fork 567 (.one 567 Copies.chunk00567) (.one 568 Copies.chunk00568))
    (.one 569 Copies.chunk00569)))
  label := ChunkTree.get (.one 17 Labels.chunk00017)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 130048 to 130055. -/
theorem rows000 : run test 130048 8 = true := by decide +kernel
/-- Rows 130056 to 130063. -/
theorem rows001 : run test 130056 8 = true := by decide +kernel
/-- Rows 130064 to 130071. -/
theorem rows002 : run test 130064 8 = true := by decide +kernel
/-- Rows 130072 to 130079. -/
theorem rows003 : run test 130072 8 = true := by decide +kernel
/-- Rows 130080 to 130087. -/
theorem rows004 : run test 130080 8 = true := by decide +kernel
/-- Rows 130088 to 130095. -/
theorem rows005 : run test 130088 8 = true := by decide +kernel
/-- Rows 130096 to 130103. -/
theorem rows006 : run test 130096 8 = true := by decide +kernel
/-- Rows 130104 to 130111. -/
theorem rows007 : run test 130104 8 = true := by decide +kernel
/-- Rows 130112 to 130119. -/
theorem rows008 : run test 130112 8 = true := by decide +kernel
/-- Rows 130120 to 130127. -/
theorem rows009 : run test 130120 8 = true := by decide +kernel
/-- Rows 130128 to 130135. -/
theorem rows010 : run test 130128 8 = true := by decide +kernel
/-- Rows 130136 to 130143. -/
theorem rows011 : run test 130136 8 = true := by decide +kernel
/-- Rows 130144 to 130151. -/
theorem rows012 : run test 130144 8 = true := by decide +kernel
/-- Rows 130152 to 130159. -/
theorem rows013 : run test 130152 8 = true := by decide +kernel
/-- Rows 130160 to 130167. -/
theorem rows014 : run test 130160 8 = true := by decide +kernel
/-- Rows 130168 to 130175. -/
theorem rows015 : run test 130168 8 = true := by decide +kernel
/-- Rows 130176 to 130183. -/
theorem rows016 : run test 130176 8 = true := by decide +kernel
/-- Rows 130184 to 130191. -/
theorem rows017 : run test 130184 8 = true := by decide +kernel
/-- Rows 130192 to 130199. -/
theorem rows018 : run test 130192 8 = true := by decide +kernel
/-- Rows 130200 to 130207. -/
theorem rows019 : run test 130200 8 = true := by decide +kernel
/-- Rows 130208 to 130215. -/
theorem rows020 : run test 130208 8 = true := by decide +kernel
/-- Rows 130216 to 130223. -/
theorem rows021 : run test 130216 8 = true := by decide +kernel
/-- Rows 130224 to 130231. -/
theorem rows022 : run test 130224 8 = true := by decide +kernel
/-- Rows 130232 to 130239. -/
theorem rows023 : run test 130232 8 = true := by decide +kernel
/-- Rows 130240 to 130247. -/
theorem rows024 : run test 130240 8 = true := by decide +kernel
/-- Rows 130248 to 130255. -/
theorem rows025 : run test 130248 8 = true := by decide +kernel
/-- Rows 130256 to 130263. -/
theorem rows026 : run test 130256 8 = true := by decide +kernel
/-- Rows 130264 to 130271. -/
theorem rows027 : run test 130264 8 = true := by decide +kernel
/-- Rows 130272 to 130279. -/
theorem rows028 : run test 130272 8 = true := by decide +kernel
/-- Rows 130280 to 130287. -/
theorem rows029 : run test 130280 8 = true := by decide +kernel
/-- Rows 130288 to 130295. -/
theorem rows030 : run test 130288 8 = true := by decide +kernel
/-- Rows 130296 to 130303. -/
theorem rows031 : run test 130296 8 = true := by decide +kernel
/-- Rows 130304 to 130311. -/
theorem rows032 : run test 130304 8 = true := by decide +kernel
/-- Rows 130312 to 130319. -/
theorem rows033 : run test 130312 8 = true := by decide +kernel
/-- Rows 130320 to 130327. -/
theorem rows034 : run test 130320 8 = true := by decide +kernel
/-- Rows 130328 to 130335. -/
theorem rows035 : run test 130328 8 = true := by decide +kernel
/-- Rows 130336 to 130343. -/
theorem rows036 : run test 130336 8 = true := by decide +kernel
/-- Rows 130344 to 130351. -/
theorem rows037 : run test 130344 8 = true := by decide +kernel
/-- Rows 130352 to 130359. -/
theorem rows038 : run test 130352 8 = true := by decide +kernel
/-- Rows 130360 to 130367. -/
theorem rows039 : run test 130360 8 = true := by decide +kernel
/-- Rows 130368 to 130375. -/
theorem rows040 : run test 130368 8 = true := by decide +kernel
/-- Rows 130376 to 130383. -/
theorem rows041 : run test 130376 8 = true := by decide +kernel
/-- Rows 130384 to 130391. -/
theorem rows042 : run test 130384 8 = true := by decide +kernel
/-- Rows 130392 to 130399. -/
theorem rows043 : run test 130392 8 = true := by decide +kernel
/-- Rows 130400 to 130407. -/
theorem rows044 : run test 130400 8 = true := by decide +kernel
/-- Rows 130408 to 130415. -/
theorem rows045 : run test 130408 8 = true := by decide +kernel
/-- Rows 130416 to 130423. -/
theorem rows046 : run test 130416 8 = true := by decide +kernel
/-- Rows 130424 to 130431. -/
theorem rows047 : run test 130424 8 = true := by decide +kernel
/-- Rows 130432 to 130439. -/
theorem rows048 : run test 130432 8 = true := by decide +kernel
/-- Rows 130440 to 130447. -/
theorem rows049 : run test 130440 8 = true := by decide +kernel
/-- Rows 130448 to 130455. -/
theorem rows050 : run test 130448 8 = true := by decide +kernel
/-- Rows 130456 to 130463. -/
theorem rows051 : run test 130456 8 = true := by decide +kernel
/-- Rows 130464 to 130471. -/
theorem rows052 : run test 130464 8 = true := by decide +kernel
/-- Rows 130472 to 130479. -/
theorem rows053 : run test 130472 8 = true := by decide +kernel
/-- Rows 130480 to 130487. -/
theorem rows054 : run test 130480 8 = true := by decide +kernel
/-- Rows 130488 to 130495. -/
theorem rows055 : run test 130488 8 = true := by decide +kernel
/-- Rows 130496 to 130503. -/
theorem rows056 : run test 130496 8 = true := by decide +kernel
/-- Rows 130504 to 130511. -/
theorem rows057 : run test 130504 8 = true := by decide +kernel
/-- Rows 130512 to 130519. -/
theorem rows058 : run test 130512 8 = true := by decide +kernel
/-- Rows 130520 to 130527. -/
theorem rows059 : run test 130520 8 = true := by decide +kernel
/-- Rows 130528 to 130535. -/
theorem rows060 : run test 130528 8 = true := by decide +kernel
/-- Rows 130536 to 130543. -/
theorem rows061 : run test 130536 8 = true := by decide +kernel
/-- Rows 130544 to 130551. -/
theorem rows062 : run test 130544 8 = true := by decide +kernel
/-- Rows 130552 to 130559. -/
theorem rows063 : run test 130552 8 = true := by decide +kernel
/-- Rows 130560 to 130567. -/
theorem rows064 : run test 130560 8 = true := by decide +kernel
/-- Rows 130568 to 130575. -/
theorem rows065 : run test 130568 8 = true := by decide +kernel
/-- Rows 130576 to 130583. -/
theorem rows066 : run test 130576 8 = true := by decide +kernel
/-- Rows 130584 to 130591. -/
theorem rows067 : run test 130584 8 = true := by decide +kernel
/-- Rows 130592 to 130599. -/
theorem rows068 : run test 130592 8 = true := by decide +kernel
/-- Rows 130600 to 130607. -/
theorem rows069 : run test 130600 8 = true := by decide +kernel
/-- Rows 130608 to 130615. -/
theorem rows070 : run test 130608 8 = true := by decide +kernel
/-- Rows 130616 to 130623. -/
theorem rows071 : run test 130616 8 = true := by decide +kernel
/-- Rows 130624 to 130631. -/
theorem rows072 : run test 130624 8 = true := by decide +kernel
/-- Rows 130632 to 130639. -/
theorem rows073 : run test 130632 8 = true := by decide +kernel
/-- Rows 130640 to 130647. -/
theorem rows074 : run test 130640 8 = true := by decide +kernel
/-- Rows 130648 to 130655. -/
theorem rows075 : run test 130648 8 = true := by decide +kernel
/-- Rows 130656 to 130663. -/
theorem rows076 : run test 130656 8 = true := by decide +kernel
/-- Rows 130664 to 130671. -/
theorem rows077 : run test 130664 8 = true := by decide +kernel
/-- Rows 130672 to 130679. -/
theorem rows078 : run test 130672 8 = true := by decide +kernel
/-- Rows 130680 to 130687. -/
theorem rows079 : run test 130680 8 = true := by decide +kernel
/-- Rows 130688 to 130695. -/
theorem rows080 : run test 130688 8 = true := by decide +kernel
/-- Rows 130696 to 130703. -/
theorem rows081 : run test 130696 8 = true := by decide +kernel
/-- Rows 130704 to 130711. -/
theorem rows082 : run test 130704 8 = true := by decide +kernel
/-- Rows 130712 to 130719. -/
theorem rows083 : run test 130712 8 = true := by decide +kernel
/-- Rows 130720 to 130727. -/
theorem rows084 : run test 130720 8 = true := by decide +kernel
/-- Rows 130728 to 130735. -/
theorem rows085 : run test 130728 8 = true := by decide +kernel
/-- Rows 130736 to 130743. -/
theorem rows086 : run test 130736 8 = true := by decide +kernel
/-- Rows 130744 to 130751. -/
theorem rows087 : run test 130744 8 = true := by decide +kernel
/-- Rows 130752 to 130759. -/
theorem rows088 : run test 130752 8 = true := by decide +kernel
/-- Rows 130760 to 130767. -/
theorem rows089 : run test 130760 8 = true := by decide +kernel
/-- Rows 130768 to 130775. -/
theorem rows090 : run test 130768 8 = true := by decide +kernel
/-- Rows 130776 to 130783. -/
theorem rows091 : run test 130776 8 = true := by decide +kernel
/-- Rows 130784 to 130791. -/
theorem rows092 : run test 130784 8 = true := by decide +kernel
/-- Rows 130792 to 130799. -/
theorem rows093 : run test 130792 8 = true := by decide +kernel
/-- Rows 130800 to 130807. -/
theorem rows094 : run test 130800 8 = true := by decide +kernel
/-- Rows 130808 to 130815. -/
theorem rows095 : run test 130808 8 = true := by decide +kernel
/-- Rows 130816 to 130823. -/
theorem rows096 : run test 130816 8 = true := by decide +kernel
/-- Rows 130824 to 130831. -/
theorem rows097 : run test 130824 8 = true := by decide +kernel
/-- Rows 130832 to 130839. -/
theorem rows098 : run test 130832 8 = true := by decide +kernel
/-- Rows 130840 to 130847. -/
theorem rows099 : run test 130840 8 = true := by decide +kernel
/-- Rows 130848 to 130855. -/
theorem rows100 : run test 130848 8 = true := by decide +kernel
/-- Rows 130856 to 130863. -/
theorem rows101 : run test 130856 8 = true := by decide +kernel
/-- Rows 130864 to 130871. -/
theorem rows102 : run test 130864 8 = true := by decide +kernel
/-- Rows 130872 to 130879. -/
theorem rows103 : run test 130872 8 = true := by decide +kernel
/-- Rows 130880 to 130887. -/
theorem rows104 : run test 130880 8 = true := by decide +kernel
/-- Rows 130888 to 130895. -/
theorem rows105 : run test 130888 8 = true := by decide +kernel
/-- Rows 130896 to 130903. -/
theorem rows106 : run test 130896 8 = true := by decide +kernel
/-- Rows 130904 to 130911. -/
theorem rows107 : run test 130904 8 = true := by decide +kernel
/-- Rows 130912 to 130919. -/
theorem rows108 : run test 130912 8 = true := by decide +kernel
/-- Rows 130920 to 130927. -/
theorem rows109 : run test 130920 8 = true := by decide +kernel
/-- Rows 130928 to 130935. -/
theorem rows110 : run test 130928 8 = true := by decide +kernel
/-- Rows 130936 to 130943. -/
theorem rows111 : run test 130936 8 = true := by decide +kernel
/-- Rows 130944 to 130951. -/
theorem rows112 : run test 130944 8 = true := by decide +kernel
/-- Rows 130952 to 130959. -/
theorem rows113 : run test 130952 8 = true := by decide +kernel
/-- Rows 130960 to 130967. -/
theorem rows114 : run test 130960 8 = true := by decide +kernel
/-- Rows 130968 to 130975. -/
theorem rows115 : run test 130968 8 = true := by decide +kernel
/-- Rows 130976 to 130983. -/
theorem rows116 : run test 130976 8 = true := by decide +kernel
/-- Rows 130984 to 130991. -/
theorem rows117 : run test 130984 8 = true := by decide +kernel
/-- Rows 130992 to 130999. -/
theorem rows118 : run test 130992 8 = true := by decide +kernel
/-- Rows 131000 to 131007. -/
theorem rows119 : run test 131000 8 = true := by decide +kernel
/-- Rows 131008 to 131015. -/
theorem rows120 : run test 131008 8 = true := by decide +kernel
/-- Rows 131016 to 131023. -/
theorem rows121 : run test 131016 8 = true := by decide +kernel
/-- Rows 131024 to 131031. -/
theorem rows122 : run test 131024 8 = true := by decide +kernel
/-- Rows 131032 to 131039. -/
theorem rows123 : run test 131032 8 = true := by decide +kernel
/-- Rows 131040 to 131047. -/
theorem rows124 : run test 131040 8 = true := by decide +kernel
/-- Rows 131048 to 131055. -/
theorem rows125 : run test 131048 8 = true := by decide +kernel
/-- Rows 131056 to 131063. -/
theorem rows126 : run test 131056 8 = true := by decide +kernel
/-- Rows 131064 to 131071. -/
theorem rows127 : run test 131064 8 = true := by decide +kernel

/-- Rows 130048 to 130175 pass. -/
theorem upto0016 : Upto test 130048 128 :=
  Upto.nil (p := test) (a := 130048) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 130048 to 130303 pass. -/
theorem upto0032 : Upto test 130048 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 130048 to 130431 pass. -/
theorem upto0048 : Upto test 130048 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 130048 to 130559 pass. -/
theorem upto0064 : Upto test 130048 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 130048 to 130687 pass. -/
theorem upto0080 : Upto test 130048 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 130048 to 130815 pass. -/
theorem upto0096 : Upto test 130048 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 130048 to 130943 pass. -/
theorem upto0112 : Upto test 130048 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 130048 to 131071 pass. -/
theorem rows : Upto test 130048 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part127

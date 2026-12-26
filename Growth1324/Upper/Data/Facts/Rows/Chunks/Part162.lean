import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part098
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116

/-! Rows 165888 to 166911 of the row test, window 162 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part162` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part162
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[509,510,523,524,525,526,637,640,641,642,643,644,646,647,648,649,650,
    651],[162],[63,65,79,80,81],[7445,7446,7447,7448,7449,7450,7451,7452,7453,7454,7455,7456,7457,7458,7459,7460,7461,
    7462,7463,7464,7465,7466,7467,7468,7469,7470,7471,7472,7473,7474,7475,7476,7477,7478,7479,7480,7481,7482,7483,
    7484,7485,7486,7487,7488,7489,7490,7491,7492,7493,7494,7495,7587,7588,7589,7590,7591,7592,7593,7594,7595,7596,
    7603,7604,7605,7606,7607,7608,7609,7610,7611,7612,7613,7614,7615,7616,7617,7618,7619,7620,7622,7623,7624,7625,
    7626,7627,7628,7629,7630,7631,7632,7633,7634,7635,7636,7637,7638,7639,7640,7641,7642,7643,7644,7645,7646,7647,
    7648,7649,7650,7651,7652,7653,7654,7655,7656,7657,7658,7659,7660,7661,7662,7663,7664,7665,7666,7667,7668,7669,
    8924,8925,8926,8927,8928,8929,8990,8991,8992,8993,8994,9007,9008,9010,9011,9012,9013,9014,9015,9016,9026,9027,
    9028,9029,9038,9039,9040,9041,9042,9043,9044,9045,9046,9047,9048,9049,9050,9051,9052,9053,9054,9055,9056,9057,
    9058,9059,9060,9061,9062,9063,9064,9065,9066,9067,9068,9069,9070,9071,9072,9073,9074,9075,9076,9077,9078,9079,
    9080,9081,9082,9083,9084],[65,80,81],[575,576,577,578,611,612,613,614,615],[20],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 641 (.fork 525 (.fork 523 (.fork 510 (.fork 509 (.one 509 Edges.chunk00509) (.one 510
    Edges.chunk00510)) (.one 523 Edges.chunk00523)) (.fork 524 (.one 524 Edges.chunk00524) (.one 525
    Edges.chunk00525))) (.fork 637 (.fork 526 (.one 526 Edges.chunk00526) (.one 637 Edges.chunk00637)) (.fork 640
    (.one 640 Edges.chunk00640) (.one 641 Edges.chunk00641)))) (.fork 647 (.fork 644 (.fork 643 (.fork 642 (.one 642
    Edges.chunk00642) (.one 643 Edges.chunk00643)) (.one 644 Edges.chunk00644)) (.fork 646 (.one 646
    Edges.chunk00646) (.one 647 Edges.chunk00647))) (.fork 649 (.fork 648 (.one 648 Edges.chunk00648) (.one 649
    Edges.chunk00649)) (.fork 650 (.one 650 Edges.chunk00650) (.one 651 Edges.chunk00651)))))
  gauge := ChunkTree.get (.one 162 Gauges.chunk00162)
  start := ChunkTree.get (.fork 79 (.fork 65 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 65
    OutputStarts.chunk00065)) (.one 79 OutputStarts.chunk00079)) (.fork 80 (.one 80 OutputStarts.chunk00080) (.one 81
    OutputStarts.chunk00081)))
  out := ChunkTree.get (.fork 7641 (.fork 7494 (.fork 7469 (.fork 7457 (.fork 7451 (.fork 7448 (.fork 7446
    (.fork 7445 (.one 7445 Outputs.chunk07445) (.one 7446 Outputs.chunk07446)) (.fork 7447 (.one 7447
    Outputs.chunk07447) (.one 7448 Outputs.chunk07448))) (.fork 7450 (.fork 7449 (.one 7449 Outputs.chunk07449)
    (.one 7450 Outputs.chunk07450)) (.one 7451 Outputs.chunk07451))) (.fork 7454 (.fork 7453 (.fork 7452 (.one 7452
    Outputs.chunk07452) (.one 7453 Outputs.chunk07453)) (.one 7454 Outputs.chunk07454)) (.fork 7456 (.fork 7455
    (.one 7455 Outputs.chunk07455) (.one 7456 Outputs.chunk07456)) (.one 7457 Outputs.chunk07457)))) (.fork 7463
    (.fork 7460 (.fork 7459 (.fork 7458 (.one 7458 Outputs.chunk07458) (.one 7459 Outputs.chunk07459)) (.one 7460
    Outputs.chunk07460)) (.fork 7462 (.fork 7461 (.one 7461 Outputs.chunk07461) (.one 7462 Outputs.chunk07462))
    (.one 7463 Outputs.chunk07463))) (.fork 7466 (.fork 7465 (.fork 7464 (.one 7464 Outputs.chunk07464) (.one 7465
    Outputs.chunk07465)) (.one 7466 Outputs.chunk07466)) (.fork 7468 (.fork 7467 (.one 7467 Outputs.chunk07467)
    (.one 7468 Outputs.chunk07468)) (.one 7469 Outputs.chunk07469))))) (.fork 7482 (.fork 7476 (.fork 7473
    (.fork 7471 (.fork 7470 (.one 7470 Outputs.chunk07470) (.one 7471 Outputs.chunk07471)) (.fork 7472 (.one 7472
    Outputs.chunk07472) (.one 7473 Outputs.chunk07473))) (.fork 7475 (.fork 7474 (.one 7474 Outputs.chunk07474)
    (.one 7475 Outputs.chunk07475)) (.one 7476 Outputs.chunk07476))) (.fork 7479 (.fork 7478 (.fork 7477 (.one 7477
    Outputs.chunk07477) (.one 7478 Outputs.chunk07478)) (.one 7479 Outputs.chunk07479)) (.fork 7481 (.fork 7480
    (.one 7480 Outputs.chunk07480) (.one 7481 Outputs.chunk07481)) (.one 7482 Outputs.chunk07482)))) (.fork 7488
    (.fork 7485 (.fork 7484 (.fork 7483 (.one 7483 Outputs.chunk07483) (.one 7484 Outputs.chunk07484)) (.one 7485
    Outputs.chunk07485)) (.fork 7487 (.fork 7486 (.one 7486 Outputs.chunk07486) (.one 7487 Outputs.chunk07487))
    (.one 7488 Outputs.chunk07488))) (.fork 7491 (.fork 7490 (.fork 7489 (.one 7489 Outputs.chunk07489) (.one 7490
    Outputs.chunk07490)) (.one 7491 Outputs.chunk07491)) (.fork 7493 (.fork 7492 (.one 7492 Outputs.chunk07492)
    (.one 7493 Outputs.chunk07493)) (.one 7494 Outputs.chunk07494)))))) (.fork 7616 (.fork 7604 (.fork 7592
    (.fork 7589 (.fork 7587 (.fork 7495 (.one 7495 Outputs.chunk07495) (.one 7587 Outputs.chunk07587)) (.fork 7588
    (.one 7588 Outputs.chunk07588) (.one 7589 Outputs.chunk07589))) (.fork 7591 (.fork 7590 (.one 7590
    Outputs.chunk07590) (.one 7591 Outputs.chunk07591)) (.one 7592 Outputs.chunk07592))) (.fork 7595 (.fork 7594
    (.fork 7593 (.one 7593 Outputs.chunk07593) (.one 7594 Outputs.chunk07594)) (.one 7595 Outputs.chunk07595))
    (.fork 7603 (.fork 7596 (.one 7596 Outputs.chunk07596) (.one 7603 Outputs.chunk07603)) (.one 7604
    Outputs.chunk07604)))) (.fork 7610 (.fork 7607 (.fork 7606 (.fork 7605 (.one 7605 Outputs.chunk07605) (.one 7606
    Outputs.chunk07606)) (.one 7607 Outputs.chunk07607)) (.fork 7609 (.fork 7608 (.one 7608 Outputs.chunk07608)
    (.one 7609 Outputs.chunk07609)) (.one 7610 Outputs.chunk07610))) (.fork 7613 (.fork 7612 (.fork 7611 (.one 7611
    Outputs.chunk07611) (.one 7612 Outputs.chunk07612)) (.one 7613 Outputs.chunk07613)) (.fork 7615 (.fork 7614
    (.one 7614 Outputs.chunk07614) (.one 7615 Outputs.chunk07615)) (.one 7616 Outputs.chunk07616))))) (.fork 7629
    (.fork 7623 (.fork 7619 (.fork 7618 (.fork 7617 (.one 7617 Outputs.chunk07617) (.one 7618 Outputs.chunk07618))
    (.one 7619 Outputs.chunk07619)) (.fork 7622 (.fork 7620 (.one 7620 Outputs.chunk07620) (.one 7622
    Outputs.chunk07622)) (.one 7623 Outputs.chunk07623))) (.fork 7626 (.fork 7625 (.fork 7624 (.one 7624
    Outputs.chunk07624) (.one 7625 Outputs.chunk07625)) (.one 7626 Outputs.chunk07626)) (.fork 7628 (.fork 7627
    (.one 7627 Outputs.chunk07627) (.one 7628 Outputs.chunk07628)) (.one 7629 Outputs.chunk07629)))) (.fork 7635
    (.fork 7632 (.fork 7631 (.fork 7630 (.one 7630 Outputs.chunk07630) (.one 7631 Outputs.chunk07631)) (.one 7632
    Outputs.chunk07632)) (.fork 7634 (.fork 7633 (.one 7633 Outputs.chunk07633) (.one 7634 Outputs.chunk07634))
    (.one 7635 Outputs.chunk07635))) (.fork 7638 (.fork 7637 (.fork 7636 (.one 7636 Outputs.chunk07636) (.one 7637
    Outputs.chunk07637)) (.one 7638 Outputs.chunk07638)) (.fork 7640 (.fork 7639 (.one 7639 Outputs.chunk07639)
    (.one 7640 Outputs.chunk07640)) (.one 7641 Outputs.chunk07641))))))) (.fork 9027 (.fork 7666 (.fork 7654
    (.fork 7648 (.fork 7645 (.fork 7643 (.fork 7642 (.one 7642 Outputs.chunk07642) (.one 7643 Outputs.chunk07643))
    (.fork 7644 (.one 7644 Outputs.chunk07644) (.one 7645 Outputs.chunk07645))) (.fork 7647 (.fork 7646 (.one 7646
    Outputs.chunk07646) (.one 7647 Outputs.chunk07647)) (.one 7648 Outputs.chunk07648))) (.fork 7651 (.fork 7650
    (.fork 7649 (.one 7649 Outputs.chunk07649) (.one 7650 Outputs.chunk07650)) (.one 7651 Outputs.chunk07651))
    (.fork 7653 (.fork 7652 (.one 7652 Outputs.chunk07652) (.one 7653 Outputs.chunk07653)) (.one 7654
    Outputs.chunk07654)))) (.fork 7660 (.fork 7657 (.fork 7656 (.fork 7655 (.one 7655 Outputs.chunk07655) (.one 7656
    Outputs.chunk07656)) (.one 7657 Outputs.chunk07657)) (.fork 7659 (.fork 7658 (.one 7658 Outputs.chunk07658)
    (.one 7659 Outputs.chunk07659)) (.one 7660 Outputs.chunk07660))) (.fork 7663 (.fork 7662 (.fork 7661 (.one 7661
    Outputs.chunk07661) (.one 7662 Outputs.chunk07662)) (.one 7663 Outputs.chunk07663)) (.fork 7665 (.fork 7664
    (.one 7664 Outputs.chunk07664) (.one 7665 Outputs.chunk07665)) (.one 7666 Outputs.chunk07666))))) (.fork 8993
    (.fork 8927 (.fork 8924 (.fork 7668 (.fork 7667 (.one 7667 Outputs.chunk07667) (.one 7668 Outputs.chunk07668))
    (.fork 7669 (.one 7669 Outputs.chunk07669) (.one 8924 Outputs.chunk08924))) (.fork 8926 (.fork 8925 (.one 8925
    Outputs.chunk08925) (.one 8926 Outputs.chunk08926)) (.one 8927 Outputs.chunk08927))) (.fork 8990 (.fork 8929
    (.fork 8928 (.one 8928 Outputs.chunk08928) (.one 8929 Outputs.chunk08929)) (.one 8990 Outputs.chunk08990))
    (.fork 8992 (.fork 8991 (.one 8991 Outputs.chunk08991) (.one 8992 Outputs.chunk08992)) (.one 8993
    Outputs.chunk08993)))) (.fork 9012 (.fork 9008 (.fork 9007 (.fork 8994 (.one 8994 Outputs.chunk08994) (.one 9007
    Outputs.chunk09007)) (.one 9008 Outputs.chunk09008)) (.fork 9011 (.fork 9010 (.one 9010 Outputs.chunk09010)
    (.one 9011 Outputs.chunk09011)) (.one 9012 Outputs.chunk09012))) (.fork 9015 (.fork 9014 (.fork 9013 (.one 9013
    Outputs.chunk09013) (.one 9014 Outputs.chunk09014)) (.one 9015 Outputs.chunk09015)) (.fork 9026 (.fork 9016
    (.one 9016 Outputs.chunk09016) (.one 9026 Outputs.chunk09026)) (.one 9027 Outputs.chunk09027)))))) (.fork 9060
    (.fork 9048 (.fork 9042 (.fork 9039 (.fork 9029 (.fork 9028 (.one 9028 Outputs.chunk09028) (.one 9029
    Outputs.chunk09029)) (.fork 9038 (.one 9038 Outputs.chunk09038) (.one 9039 Outputs.chunk09039))) (.fork 9041
    (.fork 9040 (.one 9040 Outputs.chunk09040) (.one 9041 Outputs.chunk09041)) (.one 9042 Outputs.chunk09042)))
    (.fork 9045 (.fork 9044 (.fork 9043 (.one 9043 Outputs.chunk09043) (.one 9044 Outputs.chunk09044)) (.one 9045
    Outputs.chunk09045)) (.fork 9047 (.fork 9046 (.one 9046 Outputs.chunk09046) (.one 9047 Outputs.chunk09047))
    (.one 9048 Outputs.chunk09048)))) (.fork 9054 (.fork 9051 (.fork 9050 (.fork 9049 (.one 9049 Outputs.chunk09049)
    (.one 9050 Outputs.chunk09050)) (.one 9051 Outputs.chunk09051)) (.fork 9053 (.fork 9052 (.one 9052
    Outputs.chunk09052) (.one 9053 Outputs.chunk09053)) (.one 9054 Outputs.chunk09054))) (.fork 9057 (.fork 9056
    (.fork 9055 (.one 9055 Outputs.chunk09055) (.one 9056 Outputs.chunk09056)) (.one 9057 Outputs.chunk09057))
    (.fork 9059 (.fork 9058 (.one 9058 Outputs.chunk09058) (.one 9059 Outputs.chunk09059)) (.one 9060
    Outputs.chunk09060))))) (.fork 9072 (.fork 9066 (.fork 9063 (.fork 9062 (.fork 9061 (.one 9061
    Outputs.chunk09061) (.one 9062 Outputs.chunk09062)) (.one 9063 Outputs.chunk09063)) (.fork 9065 (.fork 9064
    (.one 9064 Outputs.chunk09064) (.one 9065 Outputs.chunk09065)) (.one 9066 Outputs.chunk09066))) (.fork 9069
    (.fork 9068 (.fork 9067 (.one 9067 Outputs.chunk09067) (.one 9068 Outputs.chunk09068)) (.one 9069
    Outputs.chunk09069)) (.fork 9071 (.fork 9070 (.one 9070 Outputs.chunk09070) (.one 9071 Outputs.chunk09071))
    (.one 9072 Outputs.chunk09072)))) (.fork 9078 (.fork 9075 (.fork 9074 (.fork 9073 (.one 9073 Outputs.chunk09073)
    (.one 9074 Outputs.chunk09074)) (.one 9075 Outputs.chunk09075)) (.fork 9077 (.fork 9076 (.one 9076
    Outputs.chunk09076) (.one 9077 Outputs.chunk09077)) (.one 9078 Outputs.chunk09078))) (.fork 9081 (.fork 9080
    (.fork 9079 (.one 9079 Outputs.chunk09079) (.one 9080 Outputs.chunk09080)) (.one 9081 Outputs.chunk09081))
    (.fork 9083 (.fork 9082 (.one 9082 Outputs.chunk09082) (.one 9083 Outputs.chunk09083)) (.one 9084
    Outputs.chunk09084))))))))
  cstart := ChunkTree.get (.fork 80 (.fork 65 (.one 65 CopyStarts.chunk00065) (.one 80 CopyStarts.chunk00080))
    (.one 81 CopyStarts.chunk00081))
  copy := ChunkTree.get (.fork 611 (.fork 577 (.fork 576 (.fork 575 (.one 575 Copies.chunk00575) (.one 576
    Copies.chunk00576)) (.one 577 Copies.chunk00577)) (.fork 578 (.one 578 Copies.chunk00578) (.one 611
    Copies.chunk00611))) (.fork 613 (.fork 612 (.one 612 Copies.chunk00612) (.one 613 Copies.chunk00613)) (.fork 614
    (.one 614 Copies.chunk00614) (.one 615 Copies.chunk00615))))
  label := ChunkTree.get (.one 20 Labels.chunk00020)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 165888 to 165895. -/
theorem rows000 : run test 165888 8 = true := by decide +kernel
/-- Rows 165896 to 165903. -/
theorem rows001 : run test 165896 8 = true := by decide +kernel
/-- Rows 165904 to 165911. -/
theorem rows002 : run test 165904 8 = true := by decide +kernel
/-- Rows 165912 to 165919. -/
theorem rows003 : run test 165912 8 = true := by decide +kernel
/-- Rows 165920 to 165927. -/
theorem rows004 : run test 165920 8 = true := by decide +kernel
/-- Rows 165928 to 165935. -/
theorem rows005 : run test 165928 8 = true := by decide +kernel
/-- Rows 165936 to 165943. -/
theorem rows006 : run test 165936 8 = true := by decide +kernel
/-- Rows 165944 to 165951. -/
theorem rows007 : run test 165944 8 = true := by decide +kernel
/-- Rows 165952 to 165959. -/
theorem rows008 : run test 165952 8 = true := by decide +kernel
/-- Rows 165960 to 165967. -/
theorem rows009 : run test 165960 8 = true := by decide +kernel
/-- Rows 165968 to 165975. -/
theorem rows010 : run test 165968 8 = true := by decide +kernel
/-- Rows 165976 to 165983. -/
theorem rows011 : run test 165976 8 = true := by decide +kernel
/-- Rows 165984 to 165991. -/
theorem rows012 : run test 165984 8 = true := by decide +kernel
/-- Rows 165992 to 165999. -/
theorem rows013 : run test 165992 8 = true := by decide +kernel
/-- Rows 166000 to 166007. -/
theorem rows014 : run test 166000 8 = true := by decide +kernel
/-- Rows 166008 to 166015. -/
theorem rows015 : run test 166008 8 = true := by decide +kernel
/-- Rows 166016 to 166023. -/
theorem rows016 : run test 166016 8 = true := by decide +kernel
/-- Rows 166024 to 166031. -/
theorem rows017 : run test 166024 8 = true := by decide +kernel
/-- Rows 166032 to 166039. -/
theorem rows018 : run test 166032 8 = true := by decide +kernel
/-- Rows 166040 to 166047. -/
theorem rows019 : run test 166040 8 = true := by decide +kernel
/-- Rows 166048 to 166055. -/
theorem rows020 : run test 166048 8 = true := by decide +kernel
/-- Rows 166056 to 166063. -/
theorem rows021 : run test 166056 8 = true := by decide +kernel
/-- Rows 166064 to 166071. -/
theorem rows022 : run test 166064 8 = true := by decide +kernel
/-- Rows 166072 to 166079. -/
theorem rows023 : run test 166072 8 = true := by decide +kernel
/-- Rows 166080 to 166087. -/
theorem rows024 : run test 166080 8 = true := by decide +kernel
/-- Rows 166088 to 166095. -/
theorem rows025 : run test 166088 8 = true := by decide +kernel
/-- Rows 166096 to 166103. -/
theorem rows026 : run test 166096 8 = true := by decide +kernel
/-- Rows 166104 to 166111. -/
theorem rows027 : run test 166104 8 = true := by decide +kernel
/-- Rows 166112 to 166119. -/
theorem rows028 : run test 166112 8 = true := by decide +kernel
/-- Rows 166120 to 166127. -/
theorem rows029 : run test 166120 8 = true := by decide +kernel
/-- Rows 166128 to 166135. -/
theorem rows030 : run test 166128 8 = true := by decide +kernel
/-- Rows 166136 to 166143. -/
theorem rows031 : run test 166136 8 = true := by decide +kernel
/-- Rows 166144 to 166151. -/
theorem rows032 : run test 166144 8 = true := by decide +kernel
/-- Rows 166152 to 166159. -/
theorem rows033 : run test 166152 8 = true := by decide +kernel
/-- Rows 166160 to 166167. -/
theorem rows034 : run test 166160 8 = true := by decide +kernel
/-- Rows 166168 to 166175. -/
theorem rows035 : run test 166168 8 = true := by decide +kernel
/-- Rows 166176 to 166183. -/
theorem rows036 : run test 166176 8 = true := by decide +kernel
/-- Rows 166184 to 166191. -/
theorem rows037 : run test 166184 8 = true := by decide +kernel
/-- Rows 166192 to 166199. -/
theorem rows038 : run test 166192 8 = true := by decide +kernel
/-- Rows 166200 to 166207. -/
theorem rows039 : run test 166200 8 = true := by decide +kernel
/-- Rows 166208 to 166215. -/
theorem rows040 : run test 166208 8 = true := by decide +kernel
/-- Rows 166216 to 166223. -/
theorem rows041 : run test 166216 8 = true := by decide +kernel
/-- Rows 166224 to 166231. -/
theorem rows042 : run test 166224 8 = true := by decide +kernel
/-- Rows 166232 to 166239. -/
theorem rows043 : run test 166232 8 = true := by decide +kernel
/-- Rows 166240 to 166247. -/
theorem rows044 : run test 166240 8 = true := by decide +kernel
/-- Rows 166248 to 166255. -/
theorem rows045 : run test 166248 8 = true := by decide +kernel
/-- Rows 166256 to 166263. -/
theorem rows046 : run test 166256 8 = true := by decide +kernel
/-- Rows 166264 to 166271. -/
theorem rows047 : run test 166264 8 = true := by decide +kernel
/-- Rows 166272 to 166279. -/
theorem rows048 : run test 166272 8 = true := by decide +kernel
/-- Rows 166280 to 166287. -/
theorem rows049 : run test 166280 8 = true := by decide +kernel
/-- Rows 166288 to 166295. -/
theorem rows050 : run test 166288 8 = true := by decide +kernel
/-- Rows 166296 to 166303. -/
theorem rows051 : run test 166296 8 = true := by decide +kernel
/-- Rows 166304 to 166311. -/
theorem rows052 : run test 166304 8 = true := by decide +kernel
/-- Rows 166312 to 166319. -/
theorem rows053 : run test 166312 8 = true := by decide +kernel
/-- Rows 166320 to 166327. -/
theorem rows054 : run test 166320 8 = true := by decide +kernel
/-- Rows 166328 to 166335. -/
theorem rows055 : run test 166328 8 = true := by decide +kernel
/-- Rows 166336 to 166343. -/
theorem rows056 : run test 166336 8 = true := by decide +kernel
/-- Rows 166344 to 166351. -/
theorem rows057 : run test 166344 8 = true := by decide +kernel
/-- Rows 166352 to 166359. -/
theorem rows058 : run test 166352 8 = true := by decide +kernel
/-- Rows 166360 to 166367. -/
theorem rows059 : run test 166360 8 = true := by decide +kernel
/-- Rows 166368 to 166375. -/
theorem rows060 : run test 166368 8 = true := by decide +kernel
/-- Rows 166376 to 166383. -/
theorem rows061 : run test 166376 8 = true := by decide +kernel
/-- Rows 166384 to 166391. -/
theorem rows062 : run test 166384 8 = true := by decide +kernel
/-- Rows 166392 to 166399. -/
theorem rows063 : run test 166392 8 = true := by decide +kernel
/-- Rows 166400 to 166407. -/
theorem rows064 : run test 166400 8 = true := by decide +kernel
/-- Rows 166408 to 166415. -/
theorem rows065 : run test 166408 8 = true := by decide +kernel
/-- Rows 166416 to 166423. -/
theorem rows066 : run test 166416 8 = true := by decide +kernel
/-- Rows 166424 to 166431. -/
theorem rows067 : run test 166424 8 = true := by decide +kernel
/-- Rows 166432 to 166439. -/
theorem rows068 : run test 166432 8 = true := by decide +kernel
/-- Rows 166440 to 166447. -/
theorem rows069 : run test 166440 8 = true := by decide +kernel
/-- Rows 166448 to 166455. -/
theorem rows070 : run test 166448 8 = true := by decide +kernel
/-- Rows 166456 to 166463. -/
theorem rows071 : run test 166456 8 = true := by decide +kernel
/-- Rows 166464 to 166471. -/
theorem rows072 : run test 166464 8 = true := by decide +kernel
/-- Rows 166472 to 166479. -/
theorem rows073 : run test 166472 8 = true := by decide +kernel
/-- Rows 166480 to 166487. -/
theorem rows074 : run test 166480 8 = true := by decide +kernel
/-- Rows 166488 to 166495. -/
theorem rows075 : run test 166488 8 = true := by decide +kernel
/-- Rows 166496 to 166503. -/
theorem rows076 : run test 166496 8 = true := by decide +kernel
/-- Rows 166504 to 166511. -/
theorem rows077 : run test 166504 8 = true := by decide +kernel
/-- Rows 166512 to 166519. -/
theorem rows078 : run test 166512 8 = true := by decide +kernel
/-- Rows 166520 to 166527. -/
theorem rows079 : run test 166520 8 = true := by decide +kernel
/-- Rows 166528 to 166535. -/
theorem rows080 : run test 166528 8 = true := by decide +kernel
/-- Rows 166536 to 166543. -/
theorem rows081 : run test 166536 8 = true := by decide +kernel
/-- Rows 166544 to 166551. -/
theorem rows082 : run test 166544 8 = true := by decide +kernel
/-- Rows 166552 to 166559. -/
theorem rows083 : run test 166552 8 = true := by decide +kernel
/-- Rows 166560 to 166567. -/
theorem rows084 : run test 166560 8 = true := by decide +kernel
/-- Rows 166568 to 166575. -/
theorem rows085 : run test 166568 8 = true := by decide +kernel
/-- Rows 166576 to 166583. -/
theorem rows086 : run test 166576 8 = true := by decide +kernel
/-- Rows 166584 to 166591. -/
theorem rows087 : run test 166584 8 = true := by decide +kernel
/-- Rows 166592 to 166599. -/
theorem rows088 : run test 166592 8 = true := by decide +kernel
/-- Rows 166600 to 166607. -/
theorem rows089 : run test 166600 8 = true := by decide +kernel
/-- Rows 166608 to 166615. -/
theorem rows090 : run test 166608 8 = true := by decide +kernel
/-- Rows 166616 to 166623. -/
theorem rows091 : run test 166616 8 = true := by decide +kernel
/-- Rows 166624 to 166631. -/
theorem rows092 : run test 166624 8 = true := by decide +kernel
/-- Rows 166632 to 166639. -/
theorem rows093 : run test 166632 8 = true := by decide +kernel
/-- Rows 166640 to 166647. -/
theorem rows094 : run test 166640 8 = true := by decide +kernel
/-- Rows 166648 to 166655. -/
theorem rows095 : run test 166648 8 = true := by decide +kernel
/-- Rows 166656 to 166663. -/
theorem rows096 : run test 166656 8 = true := by decide +kernel
/-- Rows 166664 to 166671. -/
theorem rows097 : run test 166664 8 = true := by decide +kernel
/-- Rows 166672 to 166679. -/
theorem rows098 : run test 166672 8 = true := by decide +kernel
/-- Rows 166680 to 166687. -/
theorem rows099 : run test 166680 8 = true := by decide +kernel
/-- Rows 166688 to 166695. -/
theorem rows100 : run test 166688 8 = true := by decide +kernel
/-- Rows 166696 to 166703. -/
theorem rows101 : run test 166696 8 = true := by decide +kernel
/-- Rows 166704 to 166711. -/
theorem rows102 : run test 166704 8 = true := by decide +kernel
/-- Rows 166712 to 166719. -/
theorem rows103 : run test 166712 8 = true := by decide +kernel
/-- Rows 166720 to 166727. -/
theorem rows104 : run test 166720 8 = true := by decide +kernel
/-- Rows 166728 to 166735. -/
theorem rows105 : run test 166728 8 = true := by decide +kernel
/-- Rows 166736 to 166743. -/
theorem rows106 : run test 166736 8 = true := by decide +kernel
/-- Rows 166744 to 166751. -/
theorem rows107 : run test 166744 8 = true := by decide +kernel
/-- Rows 166752 to 166759. -/
theorem rows108 : run test 166752 8 = true := by decide +kernel
/-- Rows 166760 to 166767. -/
theorem rows109 : run test 166760 8 = true := by decide +kernel
/-- Rows 166768 to 166775. -/
theorem rows110 : run test 166768 8 = true := by decide +kernel
/-- Rows 166776 to 166783. -/
theorem rows111 : run test 166776 8 = true := by decide +kernel
/-- Rows 166784 to 166791. -/
theorem rows112 : run test 166784 8 = true := by decide +kernel
/-- Rows 166792 to 166799. -/
theorem rows113 : run test 166792 8 = true := by decide +kernel
/-- Rows 166800 to 166807. -/
theorem rows114 : run test 166800 8 = true := by decide +kernel
/-- Rows 166808 to 166815. -/
theorem rows115 : run test 166808 8 = true := by decide +kernel
/-- Rows 166816 to 166823. -/
theorem rows116 : run test 166816 8 = true := by decide +kernel
/-- Rows 166824 to 166831. -/
theorem rows117 : run test 166824 8 = true := by decide +kernel
/-- Rows 166832 to 166839. -/
theorem rows118 : run test 166832 8 = true := by decide +kernel
/-- Rows 166840 to 166847. -/
theorem rows119 : run test 166840 8 = true := by decide +kernel
/-- Rows 166848 to 166855. -/
theorem rows120 : run test 166848 8 = true := by decide +kernel
/-- Rows 166856 to 166863. -/
theorem rows121 : run test 166856 8 = true := by decide +kernel
/-- Rows 166864 to 166871. -/
theorem rows122 : run test 166864 8 = true := by decide +kernel
/-- Rows 166872 to 166879. -/
theorem rows123 : run test 166872 8 = true := by decide +kernel
/-- Rows 166880 to 166887. -/
theorem rows124 : run test 166880 8 = true := by decide +kernel
/-- Rows 166888 to 166895. -/
theorem rows125 : run test 166888 8 = true := by decide +kernel
/-- Rows 166896 to 166903. -/
theorem rows126 : run test 166896 8 = true := by decide +kernel
/-- Rows 166904 to 166911. -/
theorem rows127 : run test 166904 8 = true := by decide +kernel

/-- Rows 165888 to 166015 pass. -/
theorem upto0016 : Upto test 165888 128 :=
  Upto.nil (p := test) (a := 165888) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 165888 to 166143 pass. -/
theorem upto0032 : Upto test 165888 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 165888 to 166271 pass. -/
theorem upto0048 : Upto test 165888 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 165888 to 166399 pass. -/
theorem upto0064 : Upto test 165888 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 165888 to 166527 pass. -/
theorem upto0080 : Upto test 165888 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 165888 to 166655 pass. -/
theorem upto0096 : Upto test 165888 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 165888 to 166783 pass. -/
theorem upto0112 : Upto test 165888 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 165888 to 166911 pass. -/
theorem rows : Upto test 165888 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part162

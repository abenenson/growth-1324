import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part198
import Growth1324.Upper.Data.Rows.Outputs.Part204

/-! Rows 379904 to 380927 of the row test, window 371 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part371` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part371
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[700,701,702,704,705,706,707,708,710,711,712,714,715,717,724,725,728,
    729,730,731,732,733,735,736,1406,1407,1408,1409,1410,1483,1484,1485,1486,1487],[371],[89,91,175,176,185,186],
    [9772,9773,9967,15476,15477,15478,15479,15480,15481,15482,15483,15484,15485,15486,15487,15488,15489,15491,15492,
    15493,15494,15495,15496,15497,15942,15943,15944,15945,15946,15947,15948,15949,15950,15951,15952,15953,15954,15955,
    15956,15957,15958,15959,15960,15961,15962,15963,15964,15965,15966,15967,15968,15969,15970],[87,88,89,90,91,92,185,
    186],[665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,690,691,692,
    693,694,695,696,697,698,699,700,701,702,703,704,705,706,1160,1161,1162,1163,1164,1165],[94,95,96,97,98,99,100,101,
    102,103,104,105,106],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 728 (.fork 710 (.fork 705 (.fork 702 (.fork 701 (.fork 700 (.one 700 Edges.chunk00700)
    (.one 701 Edges.chunk00701)) (.one 702 Edges.chunk00702)) (.fork 704 (.one 704 Edges.chunk00704) (.one 705
    Edges.chunk00705))) (.fork 707 (.fork 706 (.one 706 Edges.chunk00706) (.one 707 Edges.chunk00707)) (.fork 708
    (.one 708 Edges.chunk00708) (.one 710 Edges.chunk00710)))) (.fork 715 (.fork 712 (.fork 711 (.one 711
    Edges.chunk00711) (.one 712 Edges.chunk00712)) (.fork 714 (.one 714 Edges.chunk00714) (.one 715
    Edges.chunk00715))) (.fork 724 (.fork 717 (.one 717 Edges.chunk00717) (.one 724 Edges.chunk00724)) (.fork 725
    (.one 725 Edges.chunk00725) (.one 728 Edges.chunk00728))))) (.fork 1407 (.fork 733 (.fork 731 (.fork 730
    (.fork 729 (.one 729 Edges.chunk00729) (.one 730 Edges.chunk00730)) (.one 731 Edges.chunk00731)) (.fork 732
    (.one 732 Edges.chunk00732) (.one 733 Edges.chunk00733))) (.fork 736 (.fork 735 (.one 735 Edges.chunk00735)
    (.one 736 Edges.chunk00736)) (.fork 1406 (.one 1406 Edges.chunk01406) (.one 1407 Edges.chunk01407)))) (.fork 1483
    (.fork 1409 (.fork 1408 (.one 1408 Edges.chunk01408) (.one 1409 Edges.chunk01409)) (.fork 1410 (.one 1410
    Edges.chunk01410) (.one 1483 Edges.chunk01483))) (.fork 1485 (.fork 1484 (.one 1484 Edges.chunk01484) (.one 1485
    Edges.chunk01485)) (.fork 1486 (.one 1486 Edges.chunk01486) (.one 1487 Edges.chunk01487))))))
  gauge := ChunkTree.get (.one 371 Gauges.chunk00371)
  start := ChunkTree.get (.fork 175 (.fork 91 (.fork 89 (.one 89 OutputStarts.chunk00089) (.one 91
    OutputStarts.chunk00091)) (.one 175 OutputStarts.chunk00175)) (.fork 185 (.fork 176 (.one 176
    OutputStarts.chunk00176) (.one 185 OutputStarts.chunk00185)) (.one 186 OutputStarts.chunk00186)))
  out := ChunkTree.get (.fork 15944 (.fork 15486 (.fork 15479 (.fork 15476 (.fork 9773 (.fork 9772 (.one 9772
    Outputs.chunk09772) (.one 9773 Outputs.chunk09773)) (.fork 9967 (.one 9967 Outputs.chunk09967) (.one 15476
    Outputs.chunk15476))) (.fork 15478 (.fork 15477 (.one 15477 Outputs.chunk15477) (.one 15478 Outputs.chunk15478))
    (.one 15479 Outputs.chunk15479))) (.fork 15483 (.fork 15481 (.fork 15480 (.one 15480 Outputs.chunk15480)
    (.one 15481 Outputs.chunk15481)) (.fork 15482 (.one 15482 Outputs.chunk15482) (.one 15483 Outputs.chunk15483)))
    (.fork 15485 (.fork 15484 (.one 15484 Outputs.chunk15484) (.one 15485 Outputs.chunk15485)) (.one 15486
    Outputs.chunk15486)))) (.fork 15494 (.fork 15491 (.fork 15488 (.fork 15487 (.one 15487 Outputs.chunk15487)
    (.one 15488 Outputs.chunk15488)) (.fork 15489 (.one 15489 Outputs.chunk15489) (.one 15491 Outputs.chunk15491)))
    (.fork 15493 (.fork 15492 (.one 15492 Outputs.chunk15492) (.one 15493 Outputs.chunk15493)) (.one 15494
    Outputs.chunk15494))) (.fork 15497 (.fork 15496 (.fork 15495 (.one 15495 Outputs.chunk15495) (.one 15496
    Outputs.chunk15496)) (.one 15497 Outputs.chunk15497)) (.fork 15943 (.fork 15942 (.one 15942 Outputs.chunk15942)
    (.one 15943 Outputs.chunk15943)) (.one 15944 Outputs.chunk15944))))) (.fork 15957 (.fork 15951 (.fork 15948
    (.fork 15946 (.fork 15945 (.one 15945 Outputs.chunk15945) (.one 15946 Outputs.chunk15946)) (.fork 15947
    (.one 15947 Outputs.chunk15947) (.one 15948 Outputs.chunk15948))) (.fork 15950 (.fork 15949 (.one 15949
    Outputs.chunk15949) (.one 15950 Outputs.chunk15950)) (.one 15951 Outputs.chunk15951))) (.fork 15954 (.fork 15953
    (.fork 15952 (.one 15952 Outputs.chunk15952) (.one 15953 Outputs.chunk15953)) (.one 15954 Outputs.chunk15954))
    (.fork 15956 (.fork 15955 (.one 15955 Outputs.chunk15955) (.one 15956 Outputs.chunk15956)) (.one 15957
    Outputs.chunk15957)))) (.fork 15964 (.fork 15961 (.fork 15959 (.fork 15958 (.one 15958 Outputs.chunk15958)
    (.one 15959 Outputs.chunk15959)) (.fork 15960 (.one 15960 Outputs.chunk15960) (.one 15961 Outputs.chunk15961)))
    (.fork 15963 (.fork 15962 (.one 15962 Outputs.chunk15962) (.one 15963 Outputs.chunk15963)) (.one 15964
    Outputs.chunk15964))) (.fork 15967 (.fork 15966 (.fork 15965 (.one 15965 Outputs.chunk15965) (.one 15966
    Outputs.chunk15966)) (.one 15967 Outputs.chunk15967)) (.fork 15969 (.fork 15968 (.one 15968 Outputs.chunk15968)
    (.one 15969 Outputs.chunk15969)) (.one 15970 Outputs.chunk15970))))))
  cstart := ChunkTree.get (.fork 90 (.fork 88 (.fork 87 (.one 87 CopyStarts.chunk00087) (.one 88
    CopyStarts.chunk00088)) (.fork 89 (.one 89 CopyStarts.chunk00089) (.one 90 CopyStarts.chunk00090))) (.fork 92
    (.fork 91 (.one 91 CopyStarts.chunk00091) (.one 92 CopyStarts.chunk00092)) (.fork 185 (.one 185
    CopyStarts.chunk00185) (.one 186 CopyStarts.chunk00186))))
  copy := ChunkTree.get (.fork 688 (.fork 676 (.fork 670 (.fork 667 (.fork 666 (.fork 665 (.one 665
    Copies.chunk00665) (.one 666 Copies.chunk00666)) (.one 667 Copies.chunk00667)) (.fork 669 (.fork 668 (.one 668
    Copies.chunk00668) (.one 669 Copies.chunk00669)) (.one 670 Copies.chunk00670))) (.fork 673 (.fork 672 (.fork 671
    (.one 671 Copies.chunk00671) (.one 672 Copies.chunk00672)) (.one 673 Copies.chunk00673)) (.fork 675 (.fork 674
    (.one 674 Copies.chunk00674) (.one 675 Copies.chunk00675)) (.one 676 Copies.chunk00676)))) (.fork 682 (.fork 679
    (.fork 678 (.fork 677 (.one 677 Copies.chunk00677) (.one 678 Copies.chunk00678)) (.one 679 Copies.chunk00679))
    (.fork 681 (.fork 680 (.one 680 Copies.chunk00680) (.one 681 Copies.chunk00681)) (.one 682 Copies.chunk00682)))
    (.fork 685 (.fork 684 (.fork 683 (.one 683 Copies.chunk00683) (.one 684 Copies.chunk00684)) (.one 685
    Copies.chunk00685)) (.fork 687 (.fork 686 (.one 686 Copies.chunk00686) (.one 687 Copies.chunk00687)) (.one 688
    Copies.chunk00688))))) (.fork 701 (.fork 695 (.fork 692 (.fork 691 (.fork 690 (.one 690 Copies.chunk00690)
    (.one 691 Copies.chunk00691)) (.one 692 Copies.chunk00692)) (.fork 694 (.fork 693 (.one 693 Copies.chunk00693)
    (.one 694 Copies.chunk00694)) (.one 695 Copies.chunk00695))) (.fork 698 (.fork 697 (.fork 696 (.one 696
    Copies.chunk00696) (.one 697 Copies.chunk00697)) (.one 698 Copies.chunk00698)) (.fork 700 (.fork 699 (.one 699
    Copies.chunk00699) (.one 700 Copies.chunk00700)) (.one 701 Copies.chunk00701)))) (.fork 1160 (.fork 704
    (.fork 703 (.fork 702 (.one 702 Copies.chunk00702) (.one 703 Copies.chunk00703)) (.one 704 Copies.chunk00704))
    (.fork 706 (.fork 705 (.one 705 Copies.chunk00705) (.one 706 Copies.chunk00706)) (.one 1160 Copies.chunk01160)))
    (.fork 1163 (.fork 1162 (.fork 1161 (.one 1161 Copies.chunk01161) (.one 1162 Copies.chunk01162)) (.one 1163
    Copies.chunk01163)) (.fork 1164 (.one 1164 Copies.chunk01164) (.one 1165 Copies.chunk01165))))))
  label := ChunkTree.get (.fork 100 (.fork 97 (.fork 95 (.fork 94 (.one 94 Labels.chunk00094) (.one 95
    Labels.chunk00095)) (.fork 96 (.one 96 Labels.chunk00096) (.one 97 Labels.chunk00097))) (.fork 99 (.fork 98
    (.one 98 Labels.chunk00098) (.one 99 Labels.chunk00099)) (.one 100 Labels.chunk00100))) (.fork 103 (.fork 102
    (.fork 101 (.one 101 Labels.chunk00101) (.one 102 Labels.chunk00102)) (.one 103 Labels.chunk00103)) (.fork 105
    (.fork 104 (.one 104 Labels.chunk00104) (.one 105 Labels.chunk00105)) (.one 106 Labels.chunk00106))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 379904 to 379911. -/
theorem rows000 : run test 379904 8 = true := by decide +kernel
/-- Rows 379912 to 379919. -/
theorem rows001 : run test 379912 8 = true := by decide +kernel
/-- Rows 379920 to 379927. -/
theorem rows002 : run test 379920 8 = true := by decide +kernel
/-- Rows 379928 to 379935. -/
theorem rows003 : run test 379928 8 = true := by decide +kernel
/-- Rows 379936 to 379943. -/
theorem rows004 : run test 379936 8 = true := by decide +kernel
/-- Rows 379944 to 379951. -/
theorem rows005 : run test 379944 8 = true := by decide +kernel
/-- Rows 379952 to 379959. -/
theorem rows006 : run test 379952 8 = true := by decide +kernel
/-- Rows 379960 to 379967. -/
theorem rows007 : run test 379960 8 = true := by decide +kernel
/-- Rows 379968 to 379975. -/
theorem rows008 : run test 379968 8 = true := by decide +kernel
/-- Rows 379976 to 379983. -/
theorem rows009 : run test 379976 8 = true := by decide +kernel
/-- Rows 379984 to 379991. -/
theorem rows010 : run test 379984 8 = true := by decide +kernel
/-- Rows 379992 to 379999. -/
theorem rows011 : run test 379992 8 = true := by decide +kernel
/-- Rows 380000 to 380007. -/
theorem rows012 : run test 380000 8 = true := by decide +kernel
/-- Rows 380008 to 380015. -/
theorem rows013 : run test 380008 8 = true := by decide +kernel
/-- Rows 380016 to 380023. -/
theorem rows014 : run test 380016 8 = true := by decide +kernel
/-- Rows 380024 to 380031. -/
theorem rows015 : run test 380024 8 = true := by decide +kernel
/-- Rows 380032 to 380039. -/
theorem rows016 : run test 380032 8 = true := by decide +kernel
/-- Rows 380040 to 380047. -/
theorem rows017 : run test 380040 8 = true := by decide +kernel
/-- Rows 380048 to 380055. -/
theorem rows018 : run test 380048 8 = true := by decide +kernel
/-- Rows 380056 to 380063. -/
theorem rows019 : run test 380056 8 = true := by decide +kernel
/-- Rows 380064 to 380071. -/
theorem rows020 : run test 380064 8 = true := by decide +kernel
/-- Rows 380072 to 380079. -/
theorem rows021 : run test 380072 8 = true := by decide +kernel
/-- Rows 380080 to 380087. -/
theorem rows022 : run test 380080 8 = true := by decide +kernel
/-- Rows 380088 to 380095. -/
theorem rows023 : run test 380088 8 = true := by decide +kernel
/-- Rows 380096 to 380103. -/
theorem rows024 : run test 380096 8 = true := by decide +kernel
/-- Rows 380104 to 380111. -/
theorem rows025 : run test 380104 8 = true := by decide +kernel
/-- Rows 380112 to 380119. -/
theorem rows026 : run test 380112 8 = true := by decide +kernel
/-- Rows 380120 to 380127. -/
theorem rows027 : run test 380120 8 = true := by decide +kernel
/-- Rows 380128 to 380135. -/
theorem rows028 : run test 380128 8 = true := by decide +kernel
/-- Rows 380136 to 380143. -/
theorem rows029 : run test 380136 8 = true := by decide +kernel
/-- Rows 380144 to 380151. -/
theorem rows030 : run test 380144 8 = true := by decide +kernel
/-- Rows 380152 to 380159. -/
theorem rows031 : run test 380152 8 = true := by decide +kernel
/-- Rows 380160 to 380167. -/
theorem rows032 : run test 380160 8 = true := by decide +kernel
/-- Rows 380168 to 380175. -/
theorem rows033 : run test 380168 8 = true := by decide +kernel
/-- Rows 380176 to 380183. -/
theorem rows034 : run test 380176 8 = true := by decide +kernel
/-- Rows 380184 to 380191. -/
theorem rows035 : run test 380184 8 = true := by decide +kernel
/-- Rows 380192 to 380199. -/
theorem rows036 : run test 380192 8 = true := by decide +kernel
/-- Rows 380200 to 380207. -/
theorem rows037 : run test 380200 8 = true := by decide +kernel
/-- Rows 380208 to 380215. -/
theorem rows038 : run test 380208 8 = true := by decide +kernel
/-- Rows 380216 to 380223. -/
theorem rows039 : run test 380216 8 = true := by decide +kernel
/-- Rows 380224 to 380231. -/
theorem rows040 : run test 380224 8 = true := by decide +kernel
/-- Rows 380232 to 380239. -/
theorem rows041 : run test 380232 8 = true := by decide +kernel
/-- Rows 380240 to 380247. -/
theorem rows042 : run test 380240 8 = true := by decide +kernel
/-- Rows 380248 to 380255. -/
theorem rows043 : run test 380248 8 = true := by decide +kernel
/-- Rows 380256 to 380263. -/
theorem rows044 : run test 380256 8 = true := by decide +kernel
/-- Rows 380264 to 380271. -/
theorem rows045 : run test 380264 8 = true := by decide +kernel
/-- Rows 380272 to 380279. -/
theorem rows046 : run test 380272 8 = true := by decide +kernel
/-- Rows 380280 to 380287. -/
theorem rows047 : run test 380280 8 = true := by decide +kernel
/-- Rows 380288 to 380295. -/
theorem rows048 : run test 380288 8 = true := by decide +kernel
/-- Rows 380296 to 380303. -/
theorem rows049 : run test 380296 8 = true := by decide +kernel
/-- Rows 380304 to 380311. -/
theorem rows050 : run test 380304 8 = true := by decide +kernel
/-- Rows 380312 to 380319. -/
theorem rows051 : run test 380312 8 = true := by decide +kernel
/-- Rows 380320 to 380327. -/
theorem rows052 : run test 380320 8 = true := by decide +kernel
/-- Rows 380328 to 380335. -/
theorem rows053 : run test 380328 8 = true := by decide +kernel
/-- Rows 380336 to 380343. -/
theorem rows054 : run test 380336 8 = true := by decide +kernel
/-- Rows 380344 to 380351. -/
theorem rows055 : run test 380344 8 = true := by decide +kernel
/-- Rows 380352 to 380359. -/
theorem rows056 : run test 380352 8 = true := by decide +kernel
/-- Rows 380360 to 380367. -/
theorem rows057 : run test 380360 8 = true := by decide +kernel
/-- Rows 380368 to 380375. -/
theorem rows058 : run test 380368 8 = true := by decide +kernel
/-- Rows 380376 to 380383. -/
theorem rows059 : run test 380376 8 = true := by decide +kernel
/-- Rows 380384 to 380391. -/
theorem rows060 : run test 380384 8 = true := by decide +kernel
/-- Rows 380392 to 380399. -/
theorem rows061 : run test 380392 8 = true := by decide +kernel
/-- Rows 380400 to 380407. -/
theorem rows062 : run test 380400 8 = true := by decide +kernel
/-- Rows 380408 to 380415. -/
theorem rows063 : run test 380408 8 = true := by decide +kernel
/-- Rows 380416 to 380423. -/
theorem rows064 : run test 380416 8 = true := by decide +kernel
/-- Rows 380424 to 380431. -/
theorem rows065 : run test 380424 8 = true := by decide +kernel
/-- Rows 380432 to 380439. -/
theorem rows066 : run test 380432 8 = true := by decide +kernel
/-- Rows 380440 to 380447. -/
theorem rows067 : run test 380440 8 = true := by decide +kernel
/-- Rows 380448 to 380455. -/
theorem rows068 : run test 380448 8 = true := by decide +kernel
/-- Rows 380456 to 380463. -/
theorem rows069 : run test 380456 8 = true := by decide +kernel
/-- Rows 380464 to 380471. -/
theorem rows070 : run test 380464 8 = true := by decide +kernel
/-- Rows 380472 to 380479. -/
theorem rows071 : run test 380472 8 = true := by decide +kernel
/-- Rows 380480 to 380487. -/
theorem rows072 : run test 380480 8 = true := by decide +kernel
/-- Rows 380488 to 380495. -/
theorem rows073 : run test 380488 8 = true := by decide +kernel
/-- Rows 380496 to 380503. -/
theorem rows074 : run test 380496 8 = true := by decide +kernel
/-- Rows 380504 to 380511. -/
theorem rows075 : run test 380504 8 = true := by decide +kernel
/-- Rows 380512 to 380519. -/
theorem rows076 : run test 380512 8 = true := by decide +kernel
/-- Rows 380520 to 380527. -/
theorem rows077 : run test 380520 8 = true := by decide +kernel
/-- Rows 380528 to 380535. -/
theorem rows078 : run test 380528 8 = true := by decide +kernel
/-- Rows 380536 to 380543. -/
theorem rows079 : run test 380536 8 = true := by decide +kernel
/-- Rows 380544 to 380551. -/
theorem rows080 : run test 380544 8 = true := by decide +kernel
/-- Rows 380552 to 380559. -/
theorem rows081 : run test 380552 8 = true := by decide +kernel
/-- Rows 380560 to 380567. -/
theorem rows082 : run test 380560 8 = true := by decide +kernel
/-- Rows 380568 to 380575. -/
theorem rows083 : run test 380568 8 = true := by decide +kernel
/-- Rows 380576 to 380583. -/
theorem rows084 : run test 380576 8 = true := by decide +kernel
/-- Rows 380584 to 380591. -/
theorem rows085 : run test 380584 8 = true := by decide +kernel
/-- Rows 380592 to 380599. -/
theorem rows086 : run test 380592 8 = true := by decide +kernel
/-- Rows 380600 to 380607. -/
theorem rows087 : run test 380600 8 = true := by decide +kernel
/-- Rows 380608 to 380615. -/
theorem rows088 : run test 380608 8 = true := by decide +kernel
/-- Rows 380616 to 380623. -/
theorem rows089 : run test 380616 8 = true := by decide +kernel
/-- Rows 380624 to 380631. -/
theorem rows090 : run test 380624 8 = true := by decide +kernel
/-- Rows 380632 to 380639. -/
theorem rows091 : run test 380632 8 = true := by decide +kernel
/-- Rows 380640 to 380647. -/
theorem rows092 : run test 380640 8 = true := by decide +kernel
/-- Rows 380648 to 380655. -/
theorem rows093 : run test 380648 8 = true := by decide +kernel
/-- Rows 380656 to 380663. -/
theorem rows094 : run test 380656 8 = true := by decide +kernel
/-- Rows 380664 to 380671. -/
theorem rows095 : run test 380664 8 = true := by decide +kernel
/-- Rows 380672 to 380679. -/
theorem rows096 : run test 380672 8 = true := by decide +kernel
/-- Rows 380680 to 380687. -/
theorem rows097 : run test 380680 8 = true := by decide +kernel
/-- Rows 380688 to 380695. -/
theorem rows098 : run test 380688 8 = true := by decide +kernel
/-- Rows 380696 to 380703. -/
theorem rows099 : run test 380696 8 = true := by decide +kernel
/-- Rows 380704 to 380711. -/
theorem rows100 : run test 380704 8 = true := by decide +kernel
/-- Rows 380712 to 380719. -/
theorem rows101 : run test 380712 8 = true := by decide +kernel
/-- Rows 380720 to 380727. -/
theorem rows102 : run test 380720 8 = true := by decide +kernel
/-- Rows 380728 to 380735. -/
theorem rows103 : run test 380728 8 = true := by decide +kernel
/-- Rows 380736 to 380743. -/
theorem rows104 : run test 380736 8 = true := by decide +kernel
/-- Rows 380744 to 380751. -/
theorem rows105 : run test 380744 8 = true := by decide +kernel
/-- Rows 380752 to 380759. -/
theorem rows106 : run test 380752 8 = true := by decide +kernel
/-- Rows 380760 to 380767. -/
theorem rows107 : run test 380760 8 = true := by decide +kernel
/-- Rows 380768 to 380775. -/
theorem rows108 : run test 380768 8 = true := by decide +kernel
/-- Rows 380776 to 380783. -/
theorem rows109 : run test 380776 8 = true := by decide +kernel
/-- Rows 380784 to 380791. -/
theorem rows110 : run test 380784 8 = true := by decide +kernel
/-- Rows 380792 to 380799. -/
theorem rows111 : run test 380792 8 = true := by decide +kernel
/-- Rows 380800 to 380807. -/
theorem rows112 : run test 380800 8 = true := by decide +kernel
/-- Rows 380808 to 380815. -/
theorem rows113 : run test 380808 8 = true := by decide +kernel
/-- Rows 380816 to 380823. -/
theorem rows114 : run test 380816 8 = true := by decide +kernel
/-- Rows 380824 to 380831. -/
theorem rows115 : run test 380824 8 = true := by decide +kernel
/-- Rows 380832 to 380839. -/
theorem rows116 : run test 380832 8 = true := by decide +kernel
/-- Rows 380840 to 380847. -/
theorem rows117 : run test 380840 8 = true := by decide +kernel
/-- Rows 380848 to 380855. -/
theorem rows118 : run test 380848 8 = true := by decide +kernel
/-- Rows 380856 to 380863. -/
theorem rows119 : run test 380856 8 = true := by decide +kernel
/-- Rows 380864 to 380871. -/
theorem rows120 : run test 380864 8 = true := by decide +kernel
/-- Rows 380872 to 380879. -/
theorem rows121 : run test 380872 8 = true := by decide +kernel
/-- Rows 380880 to 380887. -/
theorem rows122 : run test 380880 8 = true := by decide +kernel
/-- Rows 380888 to 380895. -/
theorem rows123 : run test 380888 8 = true := by decide +kernel
/-- Rows 380896 to 380903. -/
theorem rows124 : run test 380896 8 = true := by decide +kernel
/-- Rows 380904 to 380911. -/
theorem rows125 : run test 380904 8 = true := by decide +kernel
/-- Rows 380912 to 380919. -/
theorem rows126 : run test 380912 8 = true := by decide +kernel
/-- Rows 380920 to 380927. -/
theorem rows127 : run test 380920 8 = true := by decide +kernel

/-- Rows 379904 to 380031 pass. -/
theorem upto0016 : Upto test 379904 128 :=
  Upto.nil (p := test) (a := 379904) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 379904 to 380159 pass. -/
theorem upto0032 : Upto test 379904 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 379904 to 380287 pass. -/
theorem upto0048 : Upto test 379904 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 379904 to 380415 pass. -/
theorem upto0064 : Upto test 379904 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 379904 to 380543 pass. -/
theorem upto0080 : Upto test 379904 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 379904 to 380671 pass. -/
theorem upto0096 : Upto test 379904 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 379904 to 380799 pass. -/
theorem upto0112 : Upto test 379904 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 379904 to 380927 pass. -/
theorem rows : Upto test 379904 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part371

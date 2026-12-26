import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part132

/-! Rows 194560 to 195583 of the row test, window 190 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part190` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part190
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[468,469,470,471,472,473,729,730,756,757,758,759,760,761,762,763],
    [190],[58,59,91,94,95],[6566,6567,6568,6569,6570,6571,6572,6573,6574,6575,6576,6577,6578,6579,6580,6581,6582,6583,
    6585,6586,6587,6588,6589,6590,6591,6592,6594,6595,6596,6597,6598,6599,6600,6601,6602,6603,6604,6605,6606,6607,
    6608,6609,6610,6611,6612,6613,6614,6615,6616,6617,6618,6619,6620,6621,6622,6623,6624,6625,6626,6627,6628,6629,
    6630,6631,6632,6633,6634,6635,6636,6637,6638,6639,6640,6641,6642,6643,6644,6645,6646,6647,6648,6649,6650,6651,
    6652,6653,6654,6655,6656,6657,6658,6659,6660,6662,6663,6664,6665,6666,6667,6668,6669,6670,6672,6673,6674,6675,
    6676,6677,6678,6679,6680,6681,6682,6683,6684,9899,9900,9901,9902,9904,9905,9906,9907,9908,9909,9910,9911,9912,
    9913,9914,9915,9916,9919,9921,9922,9923,10245,10246,10247,10248,10249,10250,10252,10253,10254,10256,10258,10259,
    10260,10261,10276,10277,10278,10279,10280,10281,10282,10283,10284,10285,10286,10287,10288,10289,10290,10291,10292,
    10293,10294,10295,10296,10297,10298,10299,10300,10301,10302,10303,10304,10305,10306,10307,10308,10309,10310,10311,
    10312,10313,10314,10315,10316,10317,10318,10319,10320,10321,10322,10323,10324,10325,10326,10327,10328,10329,10330,
    10331,10332,10333,10334,10335,10336,10337,10338,10339,10340,10341,10342,10343,10344],[58,59,91,94,95],[538,539,
    540,541,542,543,544,545,546,693,694,695,696,697,724,725,726,732],[31],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 730 (.fork 471 (.fork 469 (.fork 468 (.one 468 Edges.chunk00468) (.one 469
    Edges.chunk00469)) (.fork 470 (.one 470 Edges.chunk00470) (.one 471 Edges.chunk00471))) (.fork 473 (.fork 472
    (.one 472 Edges.chunk00472) (.one 473 Edges.chunk00473)) (.fork 729 (.one 729 Edges.chunk00729) (.one 730
    Edges.chunk00730)))) (.fork 759 (.fork 757 (.fork 756 (.one 756 Edges.chunk00756) (.one 757 Edges.chunk00757))
    (.fork 758 (.one 758 Edges.chunk00758) (.one 759 Edges.chunk00759))) (.fork 761 (.fork 760 (.one 760
    Edges.chunk00760) (.one 761 Edges.chunk00761)) (.fork 762 (.one 762 Edges.chunk00762) (.one 763
    Edges.chunk00763)))))
  gauge := ChunkTree.get (.one 190 Gauges.chunk00190)
  start := ChunkTree.get (.fork 91 (.fork 59 (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 59
    OutputStarts.chunk00059)) (.one 91 OutputStarts.chunk00091)) (.fork 94 (.one 94 OutputStarts.chunk00094) (.one 95
    OutputStarts.chunk00095)))
  out := ChunkTree.get (.fork 6679 (.fork 6622 (.fork 6595 (.fork 6579 (.fork 6572 (.fork 6569 (.fork 6567
    (.fork 6566 (.one 6566 Outputs.chunk06566) (.one 6567 Outputs.chunk06567)) (.fork 6568 (.one 6568
    Outputs.chunk06568) (.one 6569 Outputs.chunk06569))) (.fork 6571 (.fork 6570 (.one 6570 Outputs.chunk06570)
    (.one 6571 Outputs.chunk06571)) (.one 6572 Outputs.chunk06572))) (.fork 6576 (.fork 6574 (.fork 6573 (.one 6573
    Outputs.chunk06573) (.one 6574 Outputs.chunk06574)) (.fork 6575 (.one 6575 Outputs.chunk06575) (.one 6576
    Outputs.chunk06576))) (.fork 6578 (.fork 6577 (.one 6577 Outputs.chunk06577) (.one 6578 Outputs.chunk06578))
    (.one 6579 Outputs.chunk06579)))) (.fork 6587 (.fork 6583 (.fork 6581 (.fork 6580 (.one 6580 Outputs.chunk06580)
    (.one 6581 Outputs.chunk06581)) (.fork 6582 (.one 6582 Outputs.chunk06582) (.one 6583 Outputs.chunk06583)))
    (.fork 6586 (.fork 6585 (.one 6585 Outputs.chunk06585) (.one 6586 Outputs.chunk06586)) (.one 6587
    Outputs.chunk06587))) (.fork 6591 (.fork 6589 (.fork 6588 (.one 6588 Outputs.chunk06588) (.one 6589
    Outputs.chunk06589)) (.fork 6590 (.one 6590 Outputs.chunk06590) (.one 6591 Outputs.chunk06591))) (.fork 6594
    (.fork 6592 (.one 6592 Outputs.chunk06592) (.one 6594 Outputs.chunk06594)) (.one 6595 Outputs.chunk06595)))))
    (.fork 6609 (.fork 6602 (.fork 6599 (.fork 6597 (.fork 6596 (.one 6596 Outputs.chunk06596) (.one 6597
    Outputs.chunk06597)) (.fork 6598 (.one 6598 Outputs.chunk06598) (.one 6599 Outputs.chunk06599))) (.fork 6601
    (.fork 6600 (.one 6600 Outputs.chunk06600) (.one 6601 Outputs.chunk06601)) (.one 6602 Outputs.chunk06602)))
    (.fork 6606 (.fork 6604 (.fork 6603 (.one 6603 Outputs.chunk06603) (.one 6604 Outputs.chunk06604)) (.fork 6605
    (.one 6605 Outputs.chunk06605) (.one 6606 Outputs.chunk06606))) (.fork 6608 (.fork 6607 (.one 6607
    Outputs.chunk06607) (.one 6608 Outputs.chunk06608)) (.one 6609 Outputs.chunk06609)))) (.fork 6616 (.fork 6613
    (.fork 6611 (.fork 6610 (.one 6610 Outputs.chunk06610) (.one 6611 Outputs.chunk06611)) (.fork 6612 (.one 6612
    Outputs.chunk06612) (.one 6613 Outputs.chunk06613))) (.fork 6615 (.fork 6614 (.one 6614 Outputs.chunk06614)
    (.one 6615 Outputs.chunk06615)) (.one 6616 Outputs.chunk06616))) (.fork 6619 (.fork 6618 (.fork 6617 (.one 6617
    Outputs.chunk06617) (.one 6618 Outputs.chunk06618)) (.one 6619 Outputs.chunk06619)) (.fork 6621 (.fork 6620
    (.one 6620 Outputs.chunk06620) (.one 6621 Outputs.chunk06621)) (.one 6622 Outputs.chunk06622)))))) (.fork 6650
    (.fork 6636 (.fork 6629 (.fork 6626 (.fork 6624 (.fork 6623 (.one 6623 Outputs.chunk06623) (.one 6624
    Outputs.chunk06624)) (.fork 6625 (.one 6625 Outputs.chunk06625) (.one 6626 Outputs.chunk06626))) (.fork 6628
    (.fork 6627 (.one 6627 Outputs.chunk06627) (.one 6628 Outputs.chunk06628)) (.one 6629 Outputs.chunk06629)))
    (.fork 6633 (.fork 6631 (.fork 6630 (.one 6630 Outputs.chunk06630) (.one 6631 Outputs.chunk06631)) (.fork 6632
    (.one 6632 Outputs.chunk06632) (.one 6633 Outputs.chunk06633))) (.fork 6635 (.fork 6634 (.one 6634
    Outputs.chunk06634) (.one 6635 Outputs.chunk06635)) (.one 6636 Outputs.chunk06636)))) (.fork 6643 (.fork 6640
    (.fork 6638 (.fork 6637 (.one 6637 Outputs.chunk06637) (.one 6638 Outputs.chunk06638)) (.fork 6639 (.one 6639
    Outputs.chunk06639) (.one 6640 Outputs.chunk06640))) (.fork 6642 (.fork 6641 (.one 6641 Outputs.chunk06641)
    (.one 6642 Outputs.chunk06642)) (.one 6643 Outputs.chunk06643))) (.fork 6647 (.fork 6645 (.fork 6644 (.one 6644
    Outputs.chunk06644) (.one 6645 Outputs.chunk06645)) (.fork 6646 (.one 6646 Outputs.chunk06646) (.one 6647
    Outputs.chunk06647))) (.fork 6649 (.fork 6648 (.one 6648 Outputs.chunk06648) (.one 6649 Outputs.chunk06649))
    (.one 6650 Outputs.chunk06650))))) (.fork 6665 (.fork 6657 (.fork 6654 (.fork 6652 (.fork 6651 (.one 6651
    Outputs.chunk06651) (.one 6652 Outputs.chunk06652)) (.fork 6653 (.one 6653 Outputs.chunk06653) (.one 6654
    Outputs.chunk06654))) (.fork 6656 (.fork 6655 (.one 6655 Outputs.chunk06655) (.one 6656 Outputs.chunk06656))
    (.one 6657 Outputs.chunk06657))) (.fork 6662 (.fork 6659 (.fork 6658 (.one 6658 Outputs.chunk06658) (.one 6659
    Outputs.chunk06659)) (.fork 6660 (.one 6660 Outputs.chunk06660) (.one 6662 Outputs.chunk06662))) (.fork 6664
    (.fork 6663 (.one 6663 Outputs.chunk06663) (.one 6664 Outputs.chunk06664)) (.one 6665 Outputs.chunk06665))))
    (.fork 6673 (.fork 6669 (.fork 6667 (.fork 6666 (.one 6666 Outputs.chunk06666) (.one 6667 Outputs.chunk06667))
    (.fork 6668 (.one 6668 Outputs.chunk06668) (.one 6669 Outputs.chunk06669))) (.fork 6672 (.fork 6670 (.one 6670
    Outputs.chunk06670) (.one 6672 Outputs.chunk06672)) (.one 6673 Outputs.chunk06673))) (.fork 6676 (.fork 6675
    (.fork 6674 (.one 6674 Outputs.chunk06674) (.one 6675 Outputs.chunk06675)) (.one 6676 Outputs.chunk06676))
    (.fork 6678 (.fork 6677 (.one 6677 Outputs.chunk06677) (.one 6678 Outputs.chunk06678)) (.one 6679
    Outputs.chunk06679))))))) (.fork 10290 (.fork 10246 (.fork 9908 (.fork 9900 (.fork 6683 (.fork 6681 (.fork 6680
    (.one 6680 Outputs.chunk06680) (.one 6681 Outputs.chunk06681)) (.fork 6682 (.one 6682 Outputs.chunk06682)
    (.one 6683 Outputs.chunk06683))) (.fork 9899 (.fork 6684 (.one 6684 Outputs.chunk06684) (.one 9899
    Outputs.chunk09899)) (.one 9900 Outputs.chunk09900))) (.fork 9905 (.fork 9902 (.fork 9901 (.one 9901
    Outputs.chunk09901) (.one 9902 Outputs.chunk09902)) (.fork 9904 (.one 9904 Outputs.chunk09904) (.one 9905
    Outputs.chunk09905))) (.fork 9907 (.fork 9906 (.one 9906 Outputs.chunk09906) (.one 9907 Outputs.chunk09907))
    (.one 9908 Outputs.chunk09908)))) (.fork 9915 (.fork 9912 (.fork 9910 (.fork 9909 (.one 9909 Outputs.chunk09909)
    (.one 9910 Outputs.chunk09910)) (.fork 9911 (.one 9911 Outputs.chunk09911) (.one 9912 Outputs.chunk09912)))
    (.fork 9914 (.fork 9913 (.one 9913 Outputs.chunk09913) (.one 9914 Outputs.chunk09914)) (.one 9915
    Outputs.chunk09915))) (.fork 9922 (.fork 9919 (.fork 9916 (.one 9916 Outputs.chunk09916) (.one 9919
    Outputs.chunk09919)) (.fork 9921 (.one 9921 Outputs.chunk09921) (.one 9922 Outputs.chunk09922))) (.fork 10245
    (.fork 9923 (.one 9923 Outputs.chunk09923) (.one 10245 Outputs.chunk10245)) (.one 10246 Outputs.chunk10246)))))
    (.fork 10277 (.fork 10254 (.fork 10250 (.fork 10248 (.fork 10247 (.one 10247 Outputs.chunk10247) (.one 10248
    Outputs.chunk10248)) (.fork 10249 (.one 10249 Outputs.chunk10249) (.one 10250 Outputs.chunk10250))) (.fork 10253
    (.fork 10252 (.one 10252 Outputs.chunk10252) (.one 10253 Outputs.chunk10253)) (.one 10254 Outputs.chunk10254)))
    (.fork 10260 (.fork 10258 (.fork 10256 (.one 10256 Outputs.chunk10256) (.one 10258 Outputs.chunk10258))
    (.fork 10259 (.one 10259 Outputs.chunk10259) (.one 10260 Outputs.chunk10260))) (.fork 10276 (.fork 10261
    (.one 10261 Outputs.chunk10261) (.one 10276 Outputs.chunk10276)) (.one 10277 Outputs.chunk10277)))) (.fork 10284
    (.fork 10281 (.fork 10279 (.fork 10278 (.one 10278 Outputs.chunk10278) (.one 10279 Outputs.chunk10279))
    (.fork 10280 (.one 10280 Outputs.chunk10280) (.one 10281 Outputs.chunk10281))) (.fork 10283 (.fork 10282
    (.one 10282 Outputs.chunk10282) (.one 10283 Outputs.chunk10283)) (.one 10284 Outputs.chunk10284))) (.fork 10287
    (.fork 10286 (.fork 10285 (.one 10285 Outputs.chunk10285) (.one 10286 Outputs.chunk10286)) (.one 10287
    Outputs.chunk10287)) (.fork 10289 (.fork 10288 (.one 10288 Outputs.chunk10288) (.one 10289 Outputs.chunk10289))
    (.one 10290 Outputs.chunk10290)))))) (.fork 10317 (.fork 10304 (.fork 10297 (.fork 10294 (.fork 10292
    (.fork 10291 (.one 10291 Outputs.chunk10291) (.one 10292 Outputs.chunk10292)) (.fork 10293 (.one 10293
    Outputs.chunk10293) (.one 10294 Outputs.chunk10294))) (.fork 10296 (.fork 10295 (.one 10295 Outputs.chunk10295)
    (.one 10296 Outputs.chunk10296)) (.one 10297 Outputs.chunk10297))) (.fork 10301 (.fork 10299 (.fork 10298
    (.one 10298 Outputs.chunk10298) (.one 10299 Outputs.chunk10299)) (.fork 10300 (.one 10300 Outputs.chunk10300)
    (.one 10301 Outputs.chunk10301))) (.fork 10303 (.fork 10302 (.one 10302 Outputs.chunk10302) (.one 10303
    Outputs.chunk10303)) (.one 10304 Outputs.chunk10304)))) (.fork 10311 (.fork 10308 (.fork 10306 (.fork 10305
    (.one 10305 Outputs.chunk10305) (.one 10306 Outputs.chunk10306)) (.fork 10307 (.one 10307 Outputs.chunk10307)
    (.one 10308 Outputs.chunk10308))) (.fork 10310 (.fork 10309 (.one 10309 Outputs.chunk10309) (.one 10310
    Outputs.chunk10310)) (.one 10311 Outputs.chunk10311))) (.fork 10314 (.fork 10313 (.fork 10312 (.one 10312
    Outputs.chunk10312) (.one 10313 Outputs.chunk10313)) (.one 10314 Outputs.chunk10314)) (.fork 10316 (.fork 10315
    (.one 10315 Outputs.chunk10315) (.one 10316 Outputs.chunk10316)) (.one 10317 Outputs.chunk10317))))) (.fork 10331
    (.fork 10324 (.fork 10321 (.fork 10319 (.fork 10318 (.one 10318 Outputs.chunk10318) (.one 10319
    Outputs.chunk10319)) (.fork 10320 (.one 10320 Outputs.chunk10320) (.one 10321 Outputs.chunk10321))) (.fork 10323
    (.fork 10322 (.one 10322 Outputs.chunk10322) (.one 10323 Outputs.chunk10323)) (.one 10324 Outputs.chunk10324)))
    (.fork 10328 (.fork 10326 (.fork 10325 (.one 10325 Outputs.chunk10325) (.one 10326 Outputs.chunk10326))
    (.fork 10327 (.one 10327 Outputs.chunk10327) (.one 10328 Outputs.chunk10328))) (.fork 10330 (.fork 10329
    (.one 10329 Outputs.chunk10329) (.one 10330 Outputs.chunk10330)) (.one 10331 Outputs.chunk10331)))) (.fork 10338
    (.fork 10335 (.fork 10333 (.fork 10332 (.one 10332 Outputs.chunk10332) (.one 10333 Outputs.chunk10333))
    (.fork 10334 (.one 10334 Outputs.chunk10334) (.one 10335 Outputs.chunk10335))) (.fork 10337 (.fork 10336
    (.one 10336 Outputs.chunk10336) (.one 10337 Outputs.chunk10337)) (.one 10338 Outputs.chunk10338))) (.fork 10341
    (.fork 10340 (.fork 10339 (.one 10339 Outputs.chunk10339) (.one 10340 Outputs.chunk10340)) (.one 10341
    Outputs.chunk10341)) (.fork 10343 (.fork 10342 (.one 10342 Outputs.chunk10342) (.one 10343 Outputs.chunk10343))
    (.one 10344 Outputs.chunk10344))))))))
  cstart := ChunkTree.get (.fork 91 (.fork 59 (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 59
    CopyStarts.chunk00059)) (.one 91 CopyStarts.chunk00091)) (.fork 94 (.one 94 CopyStarts.chunk00094) (.one 95
    CopyStarts.chunk00095)))
  copy := ChunkTree.get (.fork 546 (.fork 542 (.fork 540 (.fork 539 (.fork 538 (.one 538 Copies.chunk00538) (.one 539
    Copies.chunk00539)) (.one 540 Copies.chunk00540)) (.fork 541 (.one 541 Copies.chunk00541) (.one 542
    Copies.chunk00542))) (.fork 544 (.fork 543 (.one 543 Copies.chunk00543) (.one 544 Copies.chunk00544)) (.fork 545
    (.one 545 Copies.chunk00545) (.one 546 Copies.chunk00546)))) (.fork 697 (.fork 695 (.fork 694 (.fork 693
    (.one 693 Copies.chunk00693) (.one 694 Copies.chunk00694)) (.one 695 Copies.chunk00695)) (.fork 696 (.one 696
    Copies.chunk00696) (.one 697 Copies.chunk00697))) (.fork 725 (.fork 724 (.one 724 Copies.chunk00724) (.one 725
    Copies.chunk00725)) (.fork 726 (.one 726 Copies.chunk00726) (.one 732 Copies.chunk00732)))))
  label := ChunkTree.get (.one 31 Labels.chunk00031)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 194560 to 194567. -/
theorem rows000 : run test 194560 8 = true := by decide +kernel
/-- Rows 194568 to 194575. -/
theorem rows001 : run test 194568 8 = true := by decide +kernel
/-- Rows 194576 to 194583. -/
theorem rows002 : run test 194576 8 = true := by decide +kernel
/-- Rows 194584 to 194591. -/
theorem rows003 : run test 194584 8 = true := by decide +kernel
/-- Rows 194592 to 194599. -/
theorem rows004 : run test 194592 8 = true := by decide +kernel
/-- Rows 194600 to 194607. -/
theorem rows005 : run test 194600 8 = true := by decide +kernel
/-- Rows 194608 to 194615. -/
theorem rows006 : run test 194608 8 = true := by decide +kernel
/-- Rows 194616 to 194623. -/
theorem rows007 : run test 194616 8 = true := by decide +kernel
/-- Rows 194624 to 194631. -/
theorem rows008 : run test 194624 8 = true := by decide +kernel
/-- Rows 194632 to 194639. -/
theorem rows009 : run test 194632 8 = true := by decide +kernel
/-- Rows 194640 to 194647. -/
theorem rows010 : run test 194640 8 = true := by decide +kernel
/-- Rows 194648 to 194655. -/
theorem rows011 : run test 194648 8 = true := by decide +kernel
/-- Rows 194656 to 194663. -/
theorem rows012 : run test 194656 8 = true := by decide +kernel
/-- Rows 194664 to 194671. -/
theorem rows013 : run test 194664 8 = true := by decide +kernel
/-- Rows 194672 to 194679. -/
theorem rows014 : run test 194672 8 = true := by decide +kernel
/-- Rows 194680 to 194687. -/
theorem rows015 : run test 194680 8 = true := by decide +kernel
/-- Rows 194688 to 194695. -/
theorem rows016 : run test 194688 8 = true := by decide +kernel
/-- Rows 194696 to 194703. -/
theorem rows017 : run test 194696 8 = true := by decide +kernel
/-- Rows 194704 to 194711. -/
theorem rows018 : run test 194704 8 = true := by decide +kernel
/-- Rows 194712 to 194719. -/
theorem rows019 : run test 194712 8 = true := by decide +kernel
/-- Rows 194720 to 194727. -/
theorem rows020 : run test 194720 8 = true := by decide +kernel
/-- Rows 194728 to 194735. -/
theorem rows021 : run test 194728 8 = true := by decide +kernel
/-- Rows 194736 to 194743. -/
theorem rows022 : run test 194736 8 = true := by decide +kernel
/-- Rows 194744 to 194751. -/
theorem rows023 : run test 194744 8 = true := by decide +kernel
/-- Rows 194752 to 194759. -/
theorem rows024 : run test 194752 8 = true := by decide +kernel
/-- Rows 194760 to 194767. -/
theorem rows025 : run test 194760 8 = true := by decide +kernel
/-- Rows 194768 to 194775. -/
theorem rows026 : run test 194768 8 = true := by decide +kernel
/-- Rows 194776 to 194783. -/
theorem rows027 : run test 194776 8 = true := by decide +kernel
/-- Rows 194784 to 194791. -/
theorem rows028 : run test 194784 8 = true := by decide +kernel
/-- Rows 194792 to 194799. -/
theorem rows029 : run test 194792 8 = true := by decide +kernel
/-- Rows 194800 to 194807. -/
theorem rows030 : run test 194800 8 = true := by decide +kernel
/-- Rows 194808 to 194815. -/
theorem rows031 : run test 194808 8 = true := by decide +kernel
/-- Rows 194816 to 194823. -/
theorem rows032 : run test 194816 8 = true := by decide +kernel
/-- Rows 194824 to 194831. -/
theorem rows033 : run test 194824 8 = true := by decide +kernel
/-- Rows 194832 to 194839. -/
theorem rows034 : run test 194832 8 = true := by decide +kernel
/-- Rows 194840 to 194847. -/
theorem rows035 : run test 194840 8 = true := by decide +kernel
/-- Rows 194848 to 194855. -/
theorem rows036 : run test 194848 8 = true := by decide +kernel
/-- Rows 194856 to 194863. -/
theorem rows037 : run test 194856 8 = true := by decide +kernel
/-- Rows 194864 to 194871. -/
theorem rows038 : run test 194864 8 = true := by decide +kernel
/-- Rows 194872 to 194879. -/
theorem rows039 : run test 194872 8 = true := by decide +kernel
/-- Rows 194880 to 194887. -/
theorem rows040 : run test 194880 8 = true := by decide +kernel
/-- Rows 194888 to 194895. -/
theorem rows041 : run test 194888 8 = true := by decide +kernel
/-- Rows 194896 to 194903. -/
theorem rows042 : run test 194896 8 = true := by decide +kernel
/-- Rows 194904 to 194911. -/
theorem rows043 : run test 194904 8 = true := by decide +kernel
/-- Rows 194912 to 194919. -/
theorem rows044 : run test 194912 8 = true := by decide +kernel
/-- Rows 194920 to 194927. -/
theorem rows045 : run test 194920 8 = true := by decide +kernel
/-- Rows 194928 to 194935. -/
theorem rows046 : run test 194928 8 = true := by decide +kernel
/-- Rows 194936 to 194943. -/
theorem rows047 : run test 194936 8 = true := by decide +kernel
/-- Rows 194944 to 194951. -/
theorem rows048 : run test 194944 8 = true := by decide +kernel
/-- Rows 194952 to 194959. -/
theorem rows049 : run test 194952 8 = true := by decide +kernel
/-- Rows 194960 to 194967. -/
theorem rows050 : run test 194960 8 = true := by decide +kernel
/-- Rows 194968 to 194975. -/
theorem rows051 : run test 194968 8 = true := by decide +kernel
/-- Rows 194976 to 194983. -/
theorem rows052 : run test 194976 8 = true := by decide +kernel
/-- Rows 194984 to 194991. -/
theorem rows053 : run test 194984 8 = true := by decide +kernel
/-- Rows 194992 to 194999. -/
theorem rows054 : run test 194992 8 = true := by decide +kernel
/-- Rows 195000 to 195007. -/
theorem rows055 : run test 195000 8 = true := by decide +kernel
/-- Rows 195008 to 195015. -/
theorem rows056 : run test 195008 8 = true := by decide +kernel
/-- Rows 195016 to 195023. -/
theorem rows057 : run test 195016 8 = true := by decide +kernel
/-- Rows 195024 to 195031. -/
theorem rows058 : run test 195024 8 = true := by decide +kernel
/-- Rows 195032 to 195039. -/
theorem rows059 : run test 195032 8 = true := by decide +kernel
/-- Rows 195040 to 195047. -/
theorem rows060 : run test 195040 8 = true := by decide +kernel
/-- Rows 195048 to 195055. -/
theorem rows061 : run test 195048 8 = true := by decide +kernel
/-- Rows 195056 to 195063. -/
theorem rows062 : run test 195056 8 = true := by decide +kernel
/-- Rows 195064 to 195071. -/
theorem rows063 : run test 195064 8 = true := by decide +kernel
/-- Rows 195072 to 195079. -/
theorem rows064 : run test 195072 8 = true := by decide +kernel
/-- Rows 195080 to 195087. -/
theorem rows065 : run test 195080 8 = true := by decide +kernel
/-- Rows 195088 to 195095. -/
theorem rows066 : run test 195088 8 = true := by decide +kernel
/-- Rows 195096 to 195103. -/
theorem rows067 : run test 195096 8 = true := by decide +kernel
/-- Rows 195104 to 195111. -/
theorem rows068 : run test 195104 8 = true := by decide +kernel
/-- Rows 195112 to 195119. -/
theorem rows069 : run test 195112 8 = true := by decide +kernel
/-- Rows 195120 to 195127. -/
theorem rows070 : run test 195120 8 = true := by decide +kernel
/-- Rows 195128 to 195135. -/
theorem rows071 : run test 195128 8 = true := by decide +kernel
/-- Rows 195136 to 195143. -/
theorem rows072 : run test 195136 8 = true := by decide +kernel
/-- Rows 195144 to 195151. -/
theorem rows073 : run test 195144 8 = true := by decide +kernel
/-- Rows 195152 to 195159. -/
theorem rows074 : run test 195152 8 = true := by decide +kernel
/-- Rows 195160 to 195167. -/
theorem rows075 : run test 195160 8 = true := by decide +kernel
/-- Rows 195168 to 195175. -/
theorem rows076 : run test 195168 8 = true := by decide +kernel
/-- Rows 195176 to 195183. -/
theorem rows077 : run test 195176 8 = true := by decide +kernel
/-- Rows 195184 to 195191. -/
theorem rows078 : run test 195184 8 = true := by decide +kernel
/-- Rows 195192 to 195199. -/
theorem rows079 : run test 195192 8 = true := by decide +kernel
/-- Rows 195200 to 195207. -/
theorem rows080 : run test 195200 8 = true := by decide +kernel
/-- Rows 195208 to 195215. -/
theorem rows081 : run test 195208 8 = true := by decide +kernel
/-- Rows 195216 to 195223. -/
theorem rows082 : run test 195216 8 = true := by decide +kernel
/-- Rows 195224 to 195231. -/
theorem rows083 : run test 195224 8 = true := by decide +kernel
/-- Rows 195232 to 195239. -/
theorem rows084 : run test 195232 8 = true := by decide +kernel
/-- Rows 195240 to 195247. -/
theorem rows085 : run test 195240 8 = true := by decide +kernel
/-- Rows 195248 to 195255. -/
theorem rows086 : run test 195248 8 = true := by decide +kernel
/-- Rows 195256 to 195263. -/
theorem rows087 : run test 195256 8 = true := by decide +kernel
/-- Rows 195264 to 195271. -/
theorem rows088 : run test 195264 8 = true := by decide +kernel
/-- Rows 195272 to 195279. -/
theorem rows089 : run test 195272 8 = true := by decide +kernel
/-- Rows 195280 to 195287. -/
theorem rows090 : run test 195280 8 = true := by decide +kernel
/-- Rows 195288 to 195295. -/
theorem rows091 : run test 195288 8 = true := by decide +kernel
/-- Rows 195296 to 195303. -/
theorem rows092 : run test 195296 8 = true := by decide +kernel
/-- Rows 195304 to 195311. -/
theorem rows093 : run test 195304 8 = true := by decide +kernel
/-- Rows 195312 to 195319. -/
theorem rows094 : run test 195312 8 = true := by decide +kernel
/-- Rows 195320 to 195327. -/
theorem rows095 : run test 195320 8 = true := by decide +kernel
/-- Rows 195328 to 195335. -/
theorem rows096 : run test 195328 8 = true := by decide +kernel
/-- Rows 195336 to 195343. -/
theorem rows097 : run test 195336 8 = true := by decide +kernel
/-- Rows 195344 to 195351. -/
theorem rows098 : run test 195344 8 = true := by decide +kernel
/-- Rows 195352 to 195359. -/
theorem rows099 : run test 195352 8 = true := by decide +kernel
/-- Rows 195360 to 195367. -/
theorem rows100 : run test 195360 8 = true := by decide +kernel
/-- Rows 195368 to 195375. -/
theorem rows101 : run test 195368 8 = true := by decide +kernel
/-- Rows 195376 to 195383. -/
theorem rows102 : run test 195376 8 = true := by decide +kernel
/-- Rows 195384 to 195391. -/
theorem rows103 : run test 195384 8 = true := by decide +kernel
/-- Rows 195392 to 195399. -/
theorem rows104 : run test 195392 8 = true := by decide +kernel
/-- Rows 195400 to 195407. -/
theorem rows105 : run test 195400 8 = true := by decide +kernel
/-- Rows 195408 to 195415. -/
theorem rows106 : run test 195408 8 = true := by decide +kernel
/-- Rows 195416 to 195423. -/
theorem rows107 : run test 195416 8 = true := by decide +kernel
/-- Rows 195424 to 195431. -/
theorem rows108 : run test 195424 8 = true := by decide +kernel
/-- Rows 195432 to 195439. -/
theorem rows109 : run test 195432 8 = true := by decide +kernel
/-- Rows 195440 to 195447. -/
theorem rows110 : run test 195440 8 = true := by decide +kernel
/-- Rows 195448 to 195455. -/
theorem rows111 : run test 195448 8 = true := by decide +kernel
/-- Rows 195456 to 195463. -/
theorem rows112 : run test 195456 8 = true := by decide +kernel
/-- Rows 195464 to 195471. -/
theorem rows113 : run test 195464 8 = true := by decide +kernel
/-- Rows 195472 to 195479. -/
theorem rows114 : run test 195472 8 = true := by decide +kernel
/-- Rows 195480 to 195487. -/
theorem rows115 : run test 195480 8 = true := by decide +kernel
/-- Rows 195488 to 195495. -/
theorem rows116 : run test 195488 8 = true := by decide +kernel
/-- Rows 195496 to 195503. -/
theorem rows117 : run test 195496 8 = true := by decide +kernel
/-- Rows 195504 to 195511. -/
theorem rows118 : run test 195504 8 = true := by decide +kernel
/-- Rows 195512 to 195519. -/
theorem rows119 : run test 195512 8 = true := by decide +kernel
/-- Rows 195520 to 195527. -/
theorem rows120 : run test 195520 8 = true := by decide +kernel
/-- Rows 195528 to 195535. -/
theorem rows121 : run test 195528 8 = true := by decide +kernel
/-- Rows 195536 to 195543. -/
theorem rows122 : run test 195536 8 = true := by decide +kernel
/-- Rows 195544 to 195551. -/
theorem rows123 : run test 195544 8 = true := by decide +kernel
/-- Rows 195552 to 195559. -/
theorem rows124 : run test 195552 8 = true := by decide +kernel
/-- Rows 195560 to 195567. -/
theorem rows125 : run test 195560 8 = true := by decide +kernel
/-- Rows 195568 to 195575. -/
theorem rows126 : run test 195568 8 = true := by decide +kernel
/-- Rows 195576 to 195583. -/
theorem rows127 : run test 195576 8 = true := by decide +kernel

/-- Rows 194560 to 194687 pass. -/
theorem upto0016 : Upto test 194560 128 :=
  Upto.nil (p := test) (a := 194560) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 194560 to 194815 pass. -/
theorem upto0032 : Upto test 194560 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 194560 to 194943 pass. -/
theorem upto0048 : Upto test 194560 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 194560 to 195071 pass. -/
theorem upto0064 : Upto test 194560 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 194560 to 195199 pass. -/
theorem upto0080 : Upto test 194560 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 194560 to 195327 pass. -/
theorem upto0096 : Upto test 194560 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 194560 to 195455 pass. -/
theorem upto0112 : Upto test 194560 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 194560 to 195583 pass. -/
theorem rows : Upto test 194560 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part190

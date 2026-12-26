import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part148
import Growth1324.Upper.Data.Rows.Outputs.Part149
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part151

/-! Rows 231424 to 232447 of the row test, window 226 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part226` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part226
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[401,402,403,728,729,730,880,881,882,883,885,888,889,890,892,895,897,
    903,904,905,906,907],[226],[50,91,110,111,112,113],[5442,5446,5447,5450,5451,5455,5456,5459,5460,5464,5467,5468,
    5470,5471,5474,5475,5478,5479,5480,5481,5482,9887,9888,9889,9890,9891,9892,9894,9896,9897,9899,9900,9901,9902,
    9904,9905,9906,9907,9908,9909,9910,9911,9912,9913,11550,11551,11552,11553,11554,11555,11564,11565,11566,11567,
    11568,11569,11578,11579,11580,11581,11582,11590,11591,11592,11593,11594,11595,11596,11611,11612,11613,11614,11615,
    11623,11624,11625,11626,11627,11628,11629,11638,11639,11640,11641,11642,11657,11658,11659,11660,11661,11662,11671,
    11672,11673,11674,11675,11700,11701,11702,11703,11704,11705,11706,11707,11708,11709,11710,11711,11712,11713,11714,
    11715,11716,11717,11718,11719,11720,11721,11722,11723,11724,11725,11726,11727,11728,11729,11730,11731,11732,11733,
    11734,11735,11736,11737,11738,11739,11740,11741,11742,11743,11744,11745,11746,11747,11748,11749,11750,11751,11752,
    11753,11754,11755,11756,11757,11758,11759,11760,11761,11762,11763,11764,11765,11766,11767,11768,11769,11770,11771,
    11772,11773,11774,11775,11776,11777,11778,11779,11780,11781,11782,11783,11784,11785,11786],[50,91,110,111,112,
    113],[444,445,447,449,450,451,452,453,454,455,456,457,458,459,460,690,691,692,693,694,695,799,800,801,802,803,804,
    805],[37,38],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 885 (.fork 730 (.fork 403 (.fork 402 (.fork 401 (.one 401 Edges.chunk00401) (.one 402
    Edges.chunk00402)) (.one 403 Edges.chunk00403)) (.fork 729 (.fork 728 (.one 728 Edges.chunk00728) (.one 729
    Edges.chunk00729)) (.one 730 Edges.chunk00730))) (.fork 882 (.fork 881 (.fork 880 (.one 880 Edges.chunk00880)
    (.one 881 Edges.chunk00881)) (.one 882 Edges.chunk00882)) (.fork 883 (.one 883 Edges.chunk00883) (.one 885
    Edges.chunk00885)))) (.fork 897 (.fork 890 (.fork 889 (.fork 888 (.one 888 Edges.chunk00888) (.one 889
    Edges.chunk00889)) (.one 890 Edges.chunk00890)) (.fork 895 (.fork 892 (.one 892 Edges.chunk00892) (.one 895
    Edges.chunk00895)) (.one 897 Edges.chunk00897))) (.fork 905 (.fork 904 (.fork 903 (.one 903 Edges.chunk00903)
    (.one 904 Edges.chunk00904)) (.one 905 Edges.chunk00905)) (.fork 906 (.one 906 Edges.chunk00906) (.one 907
    Edges.chunk00907)))))
  gauge := ChunkTree.get (.one 226 Gauges.chunk00226)
  start := ChunkTree.get (.fork 110 (.fork 91 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 91
    OutputStarts.chunk00091)) (.one 110 OutputStarts.chunk00110)) (.fork 112 (.fork 111 (.one 111
    OutputStarts.chunk00111) (.one 112 OutputStarts.chunk00112)) (.one 113 OutputStarts.chunk00113)))
  out := ChunkTree.get (.fork 11671 (.fork 11551 (.fork 9888 (.fork 5468 (.fork 5455 (.fork 5447 (.fork 5446
    (.fork 5442 (.one 5442 Outputs.chunk05442) (.one 5446 Outputs.chunk05446)) (.one 5447 Outputs.chunk05447))
    (.fork 5451 (.fork 5450 (.one 5450 Outputs.chunk05450) (.one 5451 Outputs.chunk05451)) (.one 5455
    Outputs.chunk05455))) (.fork 5460 (.fork 5459 (.fork 5456 (.one 5456 Outputs.chunk05456) (.one 5459
    Outputs.chunk05459)) (.one 5460 Outputs.chunk05460)) (.fork 5467 (.fork 5464 (.one 5464 Outputs.chunk05464)
    (.one 5467 Outputs.chunk05467)) (.one 5468 Outputs.chunk05468)))) (.fork 5479 (.fork 5474 (.fork 5471 (.fork 5470
    (.one 5470 Outputs.chunk05470) (.one 5471 Outputs.chunk05471)) (.one 5474 Outputs.chunk05474)) (.fork 5478
    (.fork 5475 (.one 5475 Outputs.chunk05475) (.one 5478 Outputs.chunk05478)) (.one 5479 Outputs.chunk05479)))
    (.fork 5482 (.fork 5481 (.fork 5480 (.one 5480 Outputs.chunk05480) (.one 5481 Outputs.chunk05481)) (.one 5482
    Outputs.chunk05482)) (.fork 9887 (.one 9887 Outputs.chunk09887) (.one 9888 Outputs.chunk09888))))) (.fork 9904
    (.fork 9896 (.fork 9891 (.fork 9890 (.fork 9889 (.one 9889 Outputs.chunk09889) (.one 9890 Outputs.chunk09890))
    (.one 9891 Outputs.chunk09891)) (.fork 9894 (.fork 9892 (.one 9892 Outputs.chunk09892) (.one 9894
    Outputs.chunk09894)) (.one 9896 Outputs.chunk09896))) (.fork 9900 (.fork 9899 (.fork 9897 (.one 9897
    Outputs.chunk09897) (.one 9899 Outputs.chunk09899)) (.one 9900 Outputs.chunk09900)) (.fork 9902 (.fork 9901
    (.one 9901 Outputs.chunk09901) (.one 9902 Outputs.chunk09902)) (.one 9904 Outputs.chunk09904)))) (.fork 9910
    (.fork 9907 (.fork 9906 (.fork 9905 (.one 9905 Outputs.chunk09905) (.one 9906 Outputs.chunk09906)) (.one 9907
    Outputs.chunk09907)) (.fork 9909 (.fork 9908 (.one 9908 Outputs.chunk09908) (.one 9909 Outputs.chunk09909))
    (.one 9910 Outputs.chunk09910))) (.fork 9913 (.fork 9912 (.fork 9911 (.one 9911 Outputs.chunk09911) (.one 9912
    Outputs.chunk09912)) (.one 9913 Outputs.chunk09913)) (.fork 11550 (.one 11550 Outputs.chunk11550) (.one 11551
    Outputs.chunk11551)))))) (.fork 11611 (.fork 11579 (.fork 11565 (.fork 11554 (.fork 11553 (.fork 11552
    (.one 11552 Outputs.chunk11552) (.one 11553 Outputs.chunk11553)) (.one 11554 Outputs.chunk11554)) (.fork 11564
    (.fork 11555 (.one 11555 Outputs.chunk11555) (.one 11564 Outputs.chunk11564)) (.one 11565 Outputs.chunk11565)))
    (.fork 11568 (.fork 11567 (.fork 11566 (.one 11566 Outputs.chunk11566) (.one 11567 Outputs.chunk11567))
    (.one 11568 Outputs.chunk11568)) (.fork 11578 (.fork 11569 (.one 11569 Outputs.chunk11569) (.one 11578
    Outputs.chunk11578)) (.one 11579 Outputs.chunk11579)))) (.fork 11592 (.fork 11582 (.fork 11581 (.fork 11580
    (.one 11580 Outputs.chunk11580) (.one 11581 Outputs.chunk11581)) (.one 11582 Outputs.chunk11582)) (.fork 11591
    (.fork 11590 (.one 11590 Outputs.chunk11590) (.one 11591 Outputs.chunk11591)) (.one 11592 Outputs.chunk11592)))
    (.fork 11595 (.fork 11594 (.fork 11593 (.one 11593 Outputs.chunk11593) (.one 11594 Outputs.chunk11594))
    (.one 11595 Outputs.chunk11595)) (.fork 11596 (.one 11596 Outputs.chunk11596) (.one 11611 Outputs.chunk11611)))))
    (.fork 11638 (.fork 11624 (.fork 11614 (.fork 11613 (.fork 11612 (.one 11612 Outputs.chunk11612) (.one 11613
    Outputs.chunk11613)) (.one 11614 Outputs.chunk11614)) (.fork 11623 (.fork 11615 (.one 11615 Outputs.chunk11615)
    (.one 11623 Outputs.chunk11623)) (.one 11624 Outputs.chunk11624))) (.fork 11627 (.fork 11626 (.fork 11625
    (.one 11625 Outputs.chunk11625) (.one 11626 Outputs.chunk11626)) (.one 11627 Outputs.chunk11627)) (.fork 11629
    (.fork 11628 (.one 11628 Outputs.chunk11628) (.one 11629 Outputs.chunk11629)) (.one 11638 Outputs.chunk11638))))
    (.fork 11658 (.fork 11641 (.fork 11640 (.fork 11639 (.one 11639 Outputs.chunk11639) (.one 11640
    Outputs.chunk11640)) (.one 11641 Outputs.chunk11641)) (.fork 11657 (.fork 11642 (.one 11642 Outputs.chunk11642)
    (.one 11657 Outputs.chunk11657)) (.one 11658 Outputs.chunk11658))) (.fork 11661 (.fork 11660 (.fork 11659
    (.one 11659 Outputs.chunk11659) (.one 11660 Outputs.chunk11660)) (.one 11661 Outputs.chunk11661)) (.fork 11662
    (.one 11662 Outputs.chunk11662) (.one 11671 Outputs.chunk11671))))))) (.fork 11741 (.fork 11718 (.fork 11707
    (.fork 11701 (.fork 11674 (.fork 11673 (.fork 11672 (.one 11672 Outputs.chunk11672) (.one 11673
    Outputs.chunk11673)) (.one 11674 Outputs.chunk11674)) (.fork 11700 (.fork 11675 (.one 11675 Outputs.chunk11675)
    (.one 11700 Outputs.chunk11700)) (.one 11701 Outputs.chunk11701))) (.fork 11704 (.fork 11703 (.fork 11702
    (.one 11702 Outputs.chunk11702) (.one 11703 Outputs.chunk11703)) (.one 11704 Outputs.chunk11704)) (.fork 11706
    (.fork 11705 (.one 11705 Outputs.chunk11705) (.one 11706 Outputs.chunk11706)) (.one 11707 Outputs.chunk11707))))
    (.fork 11713 (.fork 11710 (.fork 11709 (.fork 11708 (.one 11708 Outputs.chunk11708) (.one 11709
    Outputs.chunk11709)) (.one 11710 Outputs.chunk11710)) (.fork 11712 (.fork 11711 (.one 11711 Outputs.chunk11711)
    (.one 11712 Outputs.chunk11712)) (.one 11713 Outputs.chunk11713))) (.fork 11716 (.fork 11715 (.fork 11714
    (.one 11714 Outputs.chunk11714) (.one 11715 Outputs.chunk11715)) (.one 11716 Outputs.chunk11716)) (.fork 11717
    (.one 11717 Outputs.chunk11717) (.one 11718 Outputs.chunk11718))))) (.fork 11730 (.fork 11724 (.fork 11721
    (.fork 11720 (.fork 11719 (.one 11719 Outputs.chunk11719) (.one 11720 Outputs.chunk11720)) (.one 11721
    Outputs.chunk11721)) (.fork 11723 (.fork 11722 (.one 11722 Outputs.chunk11722) (.one 11723 Outputs.chunk11723))
    (.one 11724 Outputs.chunk11724))) (.fork 11727 (.fork 11726 (.fork 11725 (.one 11725 Outputs.chunk11725)
    (.one 11726 Outputs.chunk11726)) (.one 11727 Outputs.chunk11727)) (.fork 11729 (.fork 11728 (.one 11728
    Outputs.chunk11728) (.one 11729 Outputs.chunk11729)) (.one 11730 Outputs.chunk11730)))) (.fork 11736 (.fork 11733
    (.fork 11732 (.fork 11731 (.one 11731 Outputs.chunk11731) (.one 11732 Outputs.chunk11732)) (.one 11733
    Outputs.chunk11733)) (.fork 11735 (.fork 11734 (.one 11734 Outputs.chunk11734) (.one 11735 Outputs.chunk11735))
    (.one 11736 Outputs.chunk11736))) (.fork 11739 (.fork 11738 (.fork 11737 (.one 11737 Outputs.chunk11737)
    (.one 11738 Outputs.chunk11738)) (.one 11739 Outputs.chunk11739)) (.fork 11740 (.one 11740 Outputs.chunk11740)
    (.one 11741 Outputs.chunk11741)))))) (.fork 11764 (.fork 11753 (.fork 11747 (.fork 11744 (.fork 11743
    (.fork 11742 (.one 11742 Outputs.chunk11742) (.one 11743 Outputs.chunk11743)) (.one 11744 Outputs.chunk11744))
    (.fork 11746 (.fork 11745 (.one 11745 Outputs.chunk11745) (.one 11746 Outputs.chunk11746)) (.one 11747
    Outputs.chunk11747))) (.fork 11750 (.fork 11749 (.fork 11748 (.one 11748 Outputs.chunk11748) (.one 11749
    Outputs.chunk11749)) (.one 11750 Outputs.chunk11750)) (.fork 11752 (.fork 11751 (.one 11751 Outputs.chunk11751)
    (.one 11752 Outputs.chunk11752)) (.one 11753 Outputs.chunk11753)))) (.fork 11759 (.fork 11756 (.fork 11755
    (.fork 11754 (.one 11754 Outputs.chunk11754) (.one 11755 Outputs.chunk11755)) (.one 11756 Outputs.chunk11756))
    (.fork 11758 (.fork 11757 (.one 11757 Outputs.chunk11757) (.one 11758 Outputs.chunk11758)) (.one 11759
    Outputs.chunk11759))) (.fork 11762 (.fork 11761 (.fork 11760 (.one 11760 Outputs.chunk11760) (.one 11761
    Outputs.chunk11761)) (.one 11762 Outputs.chunk11762)) (.fork 11763 (.one 11763 Outputs.chunk11763) (.one 11764
    Outputs.chunk11764))))) (.fork 11775 (.fork 11770 (.fork 11767 (.fork 11766 (.fork 11765 (.one 11765
    Outputs.chunk11765) (.one 11766 Outputs.chunk11766)) (.one 11767 Outputs.chunk11767)) (.fork 11769 (.fork 11768
    (.one 11768 Outputs.chunk11768) (.one 11769 Outputs.chunk11769)) (.one 11770 Outputs.chunk11770))) (.fork 11773
    (.fork 11772 (.fork 11771 (.one 11771 Outputs.chunk11771) (.one 11772 Outputs.chunk11772)) (.one 11773
    Outputs.chunk11773)) (.fork 11774 (.one 11774 Outputs.chunk11774) (.one 11775 Outputs.chunk11775)))) (.fork 11781
    (.fork 11778 (.fork 11777 (.fork 11776 (.one 11776 Outputs.chunk11776) (.one 11777 Outputs.chunk11777))
    (.one 11778 Outputs.chunk11778)) (.fork 11780 (.fork 11779 (.one 11779 Outputs.chunk11779) (.one 11780
    Outputs.chunk11780)) (.one 11781 Outputs.chunk11781))) (.fork 11784 (.fork 11783 (.fork 11782 (.one 11782
    Outputs.chunk11782) (.one 11783 Outputs.chunk11783)) (.one 11784 Outputs.chunk11784)) (.fork 11785 (.one 11785
    Outputs.chunk11785) (.one 11786 Outputs.chunk11786))))))))
  cstart := ChunkTree.get (.fork 110 (.fork 91 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 91
    CopyStarts.chunk00091)) (.one 110 CopyStarts.chunk00110)) (.fork 112 (.fork 111 (.one 111 CopyStarts.chunk00111)
    (.one 112 CopyStarts.chunk00112)) (.one 113 CopyStarts.chunk00113)))
  copy := ChunkTree.get (.fork 459 (.fork 452 (.fork 449 (.fork 445 (.fork 444 (.one 444 Copies.chunk00444) (.one 445
    Copies.chunk00445)) (.fork 447 (.one 447 Copies.chunk00447) (.one 449 Copies.chunk00449))) (.fork 451 (.fork 450
    (.one 450 Copies.chunk00450) (.one 451 Copies.chunk00451)) (.one 452 Copies.chunk00452))) (.fork 456 (.fork 454
    (.fork 453 (.one 453 Copies.chunk00453) (.one 454 Copies.chunk00454)) (.fork 455 (.one 455 Copies.chunk00455)
    (.one 456 Copies.chunk00456))) (.fork 458 (.fork 457 (.one 457 Copies.chunk00457) (.one 458 Copies.chunk00458))
    (.one 459 Copies.chunk00459)))) (.fork 695 (.fork 692 (.fork 690 (.fork 460 (.one 460 Copies.chunk00460)
    (.one 690 Copies.chunk00690)) (.fork 691 (.one 691 Copies.chunk00691) (.one 692 Copies.chunk00692))) (.fork 694
    (.fork 693 (.one 693 Copies.chunk00693) (.one 694 Copies.chunk00694)) (.one 695 Copies.chunk00695))) (.fork 802
    (.fork 800 (.fork 799 (.one 799 Copies.chunk00799) (.one 800 Copies.chunk00800)) (.fork 801 (.one 801
    Copies.chunk00801) (.one 802 Copies.chunk00802))) (.fork 804 (.fork 803 (.one 803 Copies.chunk00803) (.one 804
    Copies.chunk00804)) (.one 805 Copies.chunk00805)))))
  label := ChunkTree.get (.fork 37 (.one 37 Labels.chunk00037) (.one 38 Labels.chunk00038))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 231424 to 231431. -/
theorem rows000 : run test 231424 8 = true := by decide +kernel
/-- Rows 231432 to 231439. -/
theorem rows001 : run test 231432 8 = true := by decide +kernel
/-- Rows 231440 to 231447. -/
theorem rows002 : run test 231440 8 = true := by decide +kernel
/-- Rows 231448 to 231455. -/
theorem rows003 : run test 231448 8 = true := by decide +kernel
/-- Rows 231456 to 231463. -/
theorem rows004 : run test 231456 8 = true := by decide +kernel
/-- Rows 231464 to 231471. -/
theorem rows005 : run test 231464 8 = true := by decide +kernel
/-- Rows 231472 to 231479. -/
theorem rows006 : run test 231472 8 = true := by decide +kernel
/-- Rows 231480 to 231487. -/
theorem rows007 : run test 231480 8 = true := by decide +kernel
/-- Rows 231488 to 231495. -/
theorem rows008 : run test 231488 8 = true := by decide +kernel
/-- Rows 231496 to 231503. -/
theorem rows009 : run test 231496 8 = true := by decide +kernel
/-- Rows 231504 to 231511. -/
theorem rows010 : run test 231504 8 = true := by decide +kernel
/-- Rows 231512 to 231519. -/
theorem rows011 : run test 231512 8 = true := by decide +kernel
/-- Rows 231520 to 231527. -/
theorem rows012 : run test 231520 8 = true := by decide +kernel
/-- Rows 231528 to 231535. -/
theorem rows013 : run test 231528 8 = true := by decide +kernel
/-- Rows 231536 to 231543. -/
theorem rows014 : run test 231536 8 = true := by decide +kernel
/-- Rows 231544 to 231551. -/
theorem rows015 : run test 231544 8 = true := by decide +kernel
/-- Rows 231552 to 231559. -/
theorem rows016 : run test 231552 8 = true := by decide +kernel
/-- Rows 231560 to 231567. -/
theorem rows017 : run test 231560 8 = true := by decide +kernel
/-- Rows 231568 to 231575. -/
theorem rows018 : run test 231568 8 = true := by decide +kernel
/-- Rows 231576 to 231583. -/
theorem rows019 : run test 231576 8 = true := by decide +kernel
/-- Rows 231584 to 231591. -/
theorem rows020 : run test 231584 8 = true := by decide +kernel
/-- Rows 231592 to 231599. -/
theorem rows021 : run test 231592 8 = true := by decide +kernel
/-- Rows 231600 to 231607. -/
theorem rows022 : run test 231600 8 = true := by decide +kernel
/-- Rows 231608 to 231615. -/
theorem rows023 : run test 231608 8 = true := by decide +kernel
/-- Rows 231616 to 231623. -/
theorem rows024 : run test 231616 8 = true := by decide +kernel
/-- Rows 231624 to 231631. -/
theorem rows025 : run test 231624 8 = true := by decide +kernel
/-- Rows 231632 to 231639. -/
theorem rows026 : run test 231632 8 = true := by decide +kernel
/-- Rows 231640 to 231647. -/
theorem rows027 : run test 231640 8 = true := by decide +kernel
/-- Rows 231648 to 231655. -/
theorem rows028 : run test 231648 8 = true := by decide +kernel
/-- Rows 231656 to 231663. -/
theorem rows029 : run test 231656 8 = true := by decide +kernel
/-- Rows 231664 to 231671. -/
theorem rows030 : run test 231664 8 = true := by decide +kernel
/-- Rows 231672 to 231679. -/
theorem rows031 : run test 231672 8 = true := by decide +kernel
/-- Rows 231680 to 231687. -/
theorem rows032 : run test 231680 8 = true := by decide +kernel
/-- Rows 231688 to 231695. -/
theorem rows033 : run test 231688 8 = true := by decide +kernel
/-- Rows 231696 to 231703. -/
theorem rows034 : run test 231696 8 = true := by decide +kernel
/-- Rows 231704 to 231711. -/
theorem rows035 : run test 231704 8 = true := by decide +kernel
/-- Rows 231712 to 231719. -/
theorem rows036 : run test 231712 8 = true := by decide +kernel
/-- Rows 231720 to 231727. -/
theorem rows037 : run test 231720 8 = true := by decide +kernel
/-- Rows 231728 to 231735. -/
theorem rows038 : run test 231728 8 = true := by decide +kernel
/-- Rows 231736 to 231743. -/
theorem rows039 : run test 231736 8 = true := by decide +kernel
/-- Rows 231744 to 231751. -/
theorem rows040 : run test 231744 8 = true := by decide +kernel
/-- Rows 231752 to 231759. -/
theorem rows041 : run test 231752 8 = true := by decide +kernel
/-- Rows 231760 to 231767. -/
theorem rows042 : run test 231760 8 = true := by decide +kernel
/-- Rows 231768 to 231775. -/
theorem rows043 : run test 231768 8 = true := by decide +kernel
/-- Rows 231776 to 231783. -/
theorem rows044 : run test 231776 8 = true := by decide +kernel
/-- Rows 231784 to 231791. -/
theorem rows045 : run test 231784 8 = true := by decide +kernel
/-- Rows 231792 to 231799. -/
theorem rows046 : run test 231792 8 = true := by decide +kernel
/-- Rows 231800 to 231807. -/
theorem rows047 : run test 231800 8 = true := by decide +kernel
/-- Rows 231808 to 231815. -/
theorem rows048 : run test 231808 8 = true := by decide +kernel
/-- Rows 231816 to 231823. -/
theorem rows049 : run test 231816 8 = true := by decide +kernel
/-- Rows 231824 to 231831. -/
theorem rows050 : run test 231824 8 = true := by decide +kernel
/-- Rows 231832 to 231839. -/
theorem rows051 : run test 231832 8 = true := by decide +kernel
/-- Rows 231840 to 231847. -/
theorem rows052 : run test 231840 8 = true := by decide +kernel
/-- Rows 231848 to 231855. -/
theorem rows053 : run test 231848 8 = true := by decide +kernel
/-- Rows 231856 to 231863. -/
theorem rows054 : run test 231856 8 = true := by decide +kernel
/-- Rows 231864 to 231871. -/
theorem rows055 : run test 231864 8 = true := by decide +kernel
/-- Rows 231872 to 231879. -/
theorem rows056 : run test 231872 8 = true := by decide +kernel
/-- Rows 231880 to 231887. -/
theorem rows057 : run test 231880 8 = true := by decide +kernel
/-- Rows 231888 to 231895. -/
theorem rows058 : run test 231888 8 = true := by decide +kernel
/-- Rows 231896 to 231903. -/
theorem rows059 : run test 231896 8 = true := by decide +kernel
/-- Rows 231904 to 231911. -/
theorem rows060 : run test 231904 8 = true := by decide +kernel
/-- Rows 231912 to 231919. -/
theorem rows061 : run test 231912 8 = true := by decide +kernel
/-- Rows 231920 to 231927. -/
theorem rows062 : run test 231920 8 = true := by decide +kernel
/-- Rows 231928 to 231935. -/
theorem rows063 : run test 231928 8 = true := by decide +kernel
/-- Rows 231936 to 231943. -/
theorem rows064 : run test 231936 8 = true := by decide +kernel
/-- Rows 231944 to 231951. -/
theorem rows065 : run test 231944 8 = true := by decide +kernel
/-- Rows 231952 to 231959. -/
theorem rows066 : run test 231952 8 = true := by decide +kernel
/-- Rows 231960 to 231967. -/
theorem rows067 : run test 231960 8 = true := by decide +kernel
/-- Rows 231968 to 231975. -/
theorem rows068 : run test 231968 8 = true := by decide +kernel
/-- Rows 231976 to 231983. -/
theorem rows069 : run test 231976 8 = true := by decide +kernel
/-- Rows 231984 to 231991. -/
theorem rows070 : run test 231984 8 = true := by decide +kernel
/-- Rows 231992 to 231999. -/
theorem rows071 : run test 231992 8 = true := by decide +kernel
/-- Rows 232000 to 232007. -/
theorem rows072 : run test 232000 8 = true := by decide +kernel
/-- Rows 232008 to 232015. -/
theorem rows073 : run test 232008 8 = true := by decide +kernel
/-- Rows 232016 to 232023. -/
theorem rows074 : run test 232016 8 = true := by decide +kernel
/-- Rows 232024 to 232031. -/
theorem rows075 : run test 232024 8 = true := by decide +kernel
/-- Rows 232032 to 232039. -/
theorem rows076 : run test 232032 8 = true := by decide +kernel
/-- Rows 232040 to 232047. -/
theorem rows077 : run test 232040 8 = true := by decide +kernel
/-- Rows 232048 to 232055. -/
theorem rows078 : run test 232048 8 = true := by decide +kernel
/-- Rows 232056 to 232063. -/
theorem rows079 : run test 232056 8 = true := by decide +kernel
/-- Rows 232064 to 232071. -/
theorem rows080 : run test 232064 8 = true := by decide +kernel
/-- Rows 232072 to 232079. -/
theorem rows081 : run test 232072 8 = true := by decide +kernel
/-- Rows 232080 to 232087. -/
theorem rows082 : run test 232080 8 = true := by decide +kernel
/-- Rows 232088 to 232095. -/
theorem rows083 : run test 232088 8 = true := by decide +kernel
/-- Rows 232096 to 232103. -/
theorem rows084 : run test 232096 8 = true := by decide +kernel
/-- Rows 232104 to 232111. -/
theorem rows085 : run test 232104 8 = true := by decide +kernel
/-- Rows 232112 to 232119. -/
theorem rows086 : run test 232112 8 = true := by decide +kernel
/-- Rows 232120 to 232127. -/
theorem rows087 : run test 232120 8 = true := by decide +kernel
/-- Rows 232128 to 232135. -/
theorem rows088 : run test 232128 8 = true := by decide +kernel
/-- Rows 232136 to 232143. -/
theorem rows089 : run test 232136 8 = true := by decide +kernel
/-- Rows 232144 to 232151. -/
theorem rows090 : run test 232144 8 = true := by decide +kernel
/-- Rows 232152 to 232159. -/
theorem rows091 : run test 232152 8 = true := by decide +kernel
/-- Rows 232160 to 232167. -/
theorem rows092 : run test 232160 8 = true := by decide +kernel
/-- Rows 232168 to 232175. -/
theorem rows093 : run test 232168 8 = true := by decide +kernel
/-- Rows 232176 to 232183. -/
theorem rows094 : run test 232176 8 = true := by decide +kernel
/-- Rows 232184 to 232191. -/
theorem rows095 : run test 232184 8 = true := by decide +kernel
/-- Rows 232192 to 232199. -/
theorem rows096 : run test 232192 8 = true := by decide +kernel
/-- Rows 232200 to 232207. -/
theorem rows097 : run test 232200 8 = true := by decide +kernel
/-- Rows 232208 to 232215. -/
theorem rows098 : run test 232208 8 = true := by decide +kernel
/-- Rows 232216 to 232223. -/
theorem rows099 : run test 232216 8 = true := by decide +kernel
/-- Rows 232224 to 232231. -/
theorem rows100 : run test 232224 8 = true := by decide +kernel
/-- Rows 232232 to 232239. -/
theorem rows101 : run test 232232 8 = true := by decide +kernel
/-- Rows 232240 to 232247. -/
theorem rows102 : run test 232240 8 = true := by decide +kernel
/-- Rows 232248 to 232255. -/
theorem rows103 : run test 232248 8 = true := by decide +kernel
/-- Rows 232256 to 232263. -/
theorem rows104 : run test 232256 8 = true := by decide +kernel
/-- Rows 232264 to 232271. -/
theorem rows105 : run test 232264 8 = true := by decide +kernel
/-- Rows 232272 to 232279. -/
theorem rows106 : run test 232272 8 = true := by decide +kernel
/-- Rows 232280 to 232287. -/
theorem rows107 : run test 232280 8 = true := by decide +kernel
/-- Rows 232288 to 232295. -/
theorem rows108 : run test 232288 8 = true := by decide +kernel
/-- Rows 232296 to 232303. -/
theorem rows109 : run test 232296 8 = true := by decide +kernel
/-- Rows 232304 to 232311. -/
theorem rows110 : run test 232304 8 = true := by decide +kernel
/-- Rows 232312 to 232319. -/
theorem rows111 : run test 232312 8 = true := by decide +kernel
/-- Rows 232320 to 232327. -/
theorem rows112 : run test 232320 8 = true := by decide +kernel
/-- Rows 232328 to 232335. -/
theorem rows113 : run test 232328 8 = true := by decide +kernel
/-- Rows 232336 to 232343. -/
theorem rows114 : run test 232336 8 = true := by decide +kernel
/-- Rows 232344 to 232351. -/
theorem rows115 : run test 232344 8 = true := by decide +kernel
/-- Rows 232352 to 232359. -/
theorem rows116 : run test 232352 8 = true := by decide +kernel
/-- Rows 232360 to 232367. -/
theorem rows117 : run test 232360 8 = true := by decide +kernel
/-- Rows 232368 to 232375. -/
theorem rows118 : run test 232368 8 = true := by decide +kernel
/-- Rows 232376 to 232383. -/
theorem rows119 : run test 232376 8 = true := by decide +kernel
/-- Rows 232384 to 232391. -/
theorem rows120 : run test 232384 8 = true := by decide +kernel
/-- Rows 232392 to 232399. -/
theorem rows121 : run test 232392 8 = true := by decide +kernel
/-- Rows 232400 to 232407. -/
theorem rows122 : run test 232400 8 = true := by decide +kernel
/-- Rows 232408 to 232415. -/
theorem rows123 : run test 232408 8 = true := by decide +kernel
/-- Rows 232416 to 232423. -/
theorem rows124 : run test 232416 8 = true := by decide +kernel
/-- Rows 232424 to 232431. -/
theorem rows125 : run test 232424 8 = true := by decide +kernel
/-- Rows 232432 to 232439. -/
theorem rows126 : run test 232432 8 = true := by decide +kernel
/-- Rows 232440 to 232447. -/
theorem rows127 : run test 232440 8 = true := by decide +kernel

/-- Rows 231424 to 231551 pass. -/
theorem upto0016 : Upto test 231424 128 :=
  Upto.nil (p := test) (a := 231424) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 231424 to 231679 pass. -/
theorem upto0032 : Upto test 231424 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 231424 to 231807 pass. -/
theorem upto0048 : Upto test 231424 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 231424 to 231935 pass. -/
theorem upto0064 : Upto test 231424 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 231424 to 232063 pass. -/
theorem upto0080 : Upto test 231424 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 231424 to 232191 pass. -/
theorem upto0096 : Upto test 231424 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 231424 to 232319 pass. -/
theorem upto0112 : Upto test 231424 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 231424 to 232447 pass. -/
theorem rows : Upto test 231424 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part226

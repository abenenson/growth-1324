import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part148
import Growth1324.Upper.Data.Rows.Outputs.Part149
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part166
import Growth1324.Upper.Data.Rows.Outputs.Part167

/-! Rows 272384 to 273407 of the row test, window 266 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part266` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part266
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[881,882,883,885,888,889,890,892,895,897,905,906,907,908,909,1059,
    1060,1061,1063,1064,1065,1066,1067],[266],[110,111,112,113,132,133],[11562,11563,11564,11565,11566,11567,11568,
    11569,11575,11576,11577,11578,11579,11580,11581,11582,11589,11590,11591,11592,11593,11594,11595,11608,11609,11610,
    11611,11612,11613,11614,11615,11622,11623,11624,11625,11626,11627,11628,11635,11636,11637,11638,11639,11640,11641,
    11642,11655,11656,11657,11658,11659,11660,11661,11662,11668,11669,11670,11671,11672,11673,11674,11675,11730,11731,
    11732,11733,11734,11735,11736,11737,11738,11739,11740,11741,11743,11744,11745,11746,11747,11748,11749,11750,11751,
    11752,11753,11754,11755,11756,11757,11758,11759,11760,11761,11762,11763,11764,11765,11766,11767,11768,11769,11770,
    11771,11772,11773,11774,11775,11776,11777,11778,11779,11780,11781,11782,11783,11789,11790,11791,11792,11793,11794,
    11795,11796,11797,11798,11799,11800,11801,11802,11803,11804,11805,11806,11807,11808,12988,12990,12992,12994,12996,
    12998,13001,13003,13014,13015,13016,13017,13018,13019,13020,13021,13022,13023,13024,13025,13026,13027,13028,13029,
    13030,13031,13032,13033,13034,13035,13036,13037,13038],[110,111,112,113,133],[799,800,801,804,805,806,807,808,
    809],[42,43],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 906 (.fork 889 (.fork 883 (.fork 882 (.fork 881 (.one 881 Edges.chunk00881) (.one 882
    Edges.chunk00882)) (.one 883 Edges.chunk00883)) (.fork 888 (.fork 885 (.one 885 Edges.chunk00885) (.one 888
    Edges.chunk00888)) (.one 889 Edges.chunk00889))) (.fork 895 (.fork 892 (.fork 890 (.one 890 Edges.chunk00890)
    (.one 892 Edges.chunk00892)) (.one 895 Edges.chunk00895)) (.fork 905 (.fork 897 (.one 897 Edges.chunk00897)
    (.one 905 Edges.chunk00905)) (.one 906 Edges.chunk00906)))) (.fork 1061 (.fork 909 (.fork 908 (.fork 907
    (.one 907 Edges.chunk00907) (.one 908 Edges.chunk00908)) (.one 909 Edges.chunk00909)) (.fork 1060 (.fork 1059
    (.one 1059 Edges.chunk01059) (.one 1060 Edges.chunk01060)) (.one 1061 Edges.chunk01061))) (.fork 1065 (.fork 1064
    (.fork 1063 (.one 1063 Edges.chunk01063) (.one 1064 Edges.chunk01064)) (.one 1065 Edges.chunk01065)) (.fork 1066
    (.one 1066 Edges.chunk01066) (.one 1067 Edges.chunk01067)))))
  gauge := ChunkTree.get (.one 266 Gauges.chunk00266)
  start := ChunkTree.get (.fork 112 (.fork 111 (.fork 110 (.one 110 OutputStarts.chunk00110) (.one 111
    OutputStarts.chunk00111)) (.one 112 OutputStarts.chunk00112)) (.fork 132 (.fork 113 (.one 113
    OutputStarts.chunk00113) (.one 132 OutputStarts.chunk00132)) (.one 133 OutputStarts.chunk00133)))
  out := ChunkTree.get (.fork 11752 (.fork 11638 (.fork 11593 (.fork 11577 (.fork 11567 (.fork 11564 (.fork 11563
    (.fork 11562 (.one 11562 Outputs.chunk11562) (.one 11563 Outputs.chunk11563)) (.one 11564 Outputs.chunk11564))
    (.fork 11566 (.fork 11565 (.one 11565 Outputs.chunk11565) (.one 11566 Outputs.chunk11566)) (.one 11567
    Outputs.chunk11567))) (.fork 11575 (.fork 11569 (.fork 11568 (.one 11568 Outputs.chunk11568) (.one 11569
    Outputs.chunk11569)) (.one 11575 Outputs.chunk11575)) (.fork 11576 (.one 11576 Outputs.chunk11576) (.one 11577
    Outputs.chunk11577)))) (.fork 11582 (.fork 11580 (.fork 11579 (.fork 11578 (.one 11578 Outputs.chunk11578)
    (.one 11579 Outputs.chunk11579)) (.one 11580 Outputs.chunk11580)) (.fork 11581 (.one 11581 Outputs.chunk11581)
    (.one 11582 Outputs.chunk11582))) (.fork 11591 (.fork 11590 (.fork 11589 (.one 11589 Outputs.chunk11589)
    (.one 11590 Outputs.chunk11590)) (.one 11591 Outputs.chunk11591)) (.fork 11592 (.one 11592 Outputs.chunk11592)
    (.one 11593 Outputs.chunk11593))))) (.fork 11622 (.fork 11611 (.fork 11608 (.fork 11595 (.fork 11594 (.one 11594
    Outputs.chunk11594) (.one 11595 Outputs.chunk11595)) (.one 11608 Outputs.chunk11608)) (.fork 11610 (.fork 11609
    (.one 11609 Outputs.chunk11609) (.one 11610 Outputs.chunk11610)) (.one 11611 Outputs.chunk11611))) (.fork 11614
    (.fork 11613 (.fork 11612 (.one 11612 Outputs.chunk11612) (.one 11613 Outputs.chunk11613)) (.one 11614
    Outputs.chunk11614)) (.fork 11615 (.one 11615 Outputs.chunk11615) (.one 11622 Outputs.chunk11622)))) (.fork 11627
    (.fork 11625 (.fork 11624 (.fork 11623 (.one 11623 Outputs.chunk11623) (.one 11624 Outputs.chunk11624))
    (.one 11625 Outputs.chunk11625)) (.fork 11626 (.one 11626 Outputs.chunk11626) (.one 11627 Outputs.chunk11627)))
    (.fork 11636 (.fork 11635 (.fork 11628 (.one 11628 Outputs.chunk11628) (.one 11635 Outputs.chunk11635))
    (.one 11636 Outputs.chunk11636)) (.fork 11637 (.one 11637 Outputs.chunk11637) (.one 11638
    Outputs.chunk11638)))))) (.fork 11730 (.fork 11661 (.fork 11656 (.fork 11641 (.fork 11640 (.fork 11639
    (.one 11639 Outputs.chunk11639) (.one 11640 Outputs.chunk11640)) (.one 11641 Outputs.chunk11641)) (.fork 11655
    (.fork 11642 (.one 11642 Outputs.chunk11642) (.one 11655 Outputs.chunk11655)) (.one 11656 Outputs.chunk11656)))
    (.fork 11659 (.fork 11658 (.fork 11657 (.one 11657 Outputs.chunk11657) (.one 11658 Outputs.chunk11658))
    (.one 11659 Outputs.chunk11659)) (.fork 11660 (.one 11660 Outputs.chunk11660) (.one 11661 Outputs.chunk11661))))
    (.fork 11671 (.fork 11669 (.fork 11668 (.fork 11662 (.one 11662 Outputs.chunk11662) (.one 11668
    Outputs.chunk11668)) (.one 11669 Outputs.chunk11669)) (.fork 11670 (.one 11670 Outputs.chunk11670) (.one 11671
    Outputs.chunk11671))) (.fork 11674 (.fork 11673 (.fork 11672 (.one 11672 Outputs.chunk11672) (.one 11673
    Outputs.chunk11673)) (.one 11674 Outputs.chunk11674)) (.fork 11675 (.one 11675 Outputs.chunk11675) (.one 11730
    Outputs.chunk11730))))) (.fork 11741 (.fork 11736 (.fork 11733 (.fork 11732 (.fork 11731 (.one 11731
    Outputs.chunk11731) (.one 11732 Outputs.chunk11732)) (.one 11733 Outputs.chunk11733)) (.fork 11735 (.fork 11734
    (.one 11734 Outputs.chunk11734) (.one 11735 Outputs.chunk11735)) (.one 11736 Outputs.chunk11736))) (.fork 11739
    (.fork 11738 (.fork 11737 (.one 11737 Outputs.chunk11737) (.one 11738 Outputs.chunk11738)) (.one 11739
    Outputs.chunk11739)) (.fork 11740 (.one 11740 Outputs.chunk11740) (.one 11741 Outputs.chunk11741)))) (.fork 11747
    (.fork 11745 (.fork 11744 (.fork 11743 (.one 11743 Outputs.chunk11743) (.one 11744 Outputs.chunk11744))
    (.one 11745 Outputs.chunk11745)) (.fork 11746 (.one 11746 Outputs.chunk11746) (.one 11747 Outputs.chunk11747)))
    (.fork 11750 (.fork 11749 (.fork 11748 (.one 11748 Outputs.chunk11748) (.one 11749 Outputs.chunk11749))
    (.one 11750 Outputs.chunk11750)) (.fork 11751 (.one 11751 Outputs.chunk11751) (.one 11752
    Outputs.chunk11752))))))) (.fork 11799 (.fork 11773 (.fork 11763 (.fork 11758 (.fork 11755 (.fork 11754
    (.fork 11753 (.one 11753 Outputs.chunk11753) (.one 11754 Outputs.chunk11754)) (.one 11755 Outputs.chunk11755))
    (.fork 11757 (.fork 11756 (.one 11756 Outputs.chunk11756) (.one 11757 Outputs.chunk11757)) (.one 11758
    Outputs.chunk11758))) (.fork 11761 (.fork 11760 (.fork 11759 (.one 11759 Outputs.chunk11759) (.one 11760
    Outputs.chunk11760)) (.one 11761 Outputs.chunk11761)) (.fork 11762 (.one 11762 Outputs.chunk11762) (.one 11763
    Outputs.chunk11763)))) (.fork 11768 (.fork 11766 (.fork 11765 (.fork 11764 (.one 11764 Outputs.chunk11764)
    (.one 11765 Outputs.chunk11765)) (.one 11766 Outputs.chunk11766)) (.fork 11767 (.one 11767 Outputs.chunk11767)
    (.one 11768 Outputs.chunk11768))) (.fork 11771 (.fork 11770 (.fork 11769 (.one 11769 Outputs.chunk11769)
    (.one 11770 Outputs.chunk11770)) (.one 11771 Outputs.chunk11771)) (.fork 11772 (.one 11772 Outputs.chunk11772)
    (.one 11773 Outputs.chunk11773))))) (.fork 11789 (.fork 11779 (.fork 11776 (.fork 11775 (.fork 11774 (.one 11774
    Outputs.chunk11774) (.one 11775 Outputs.chunk11775)) (.one 11776 Outputs.chunk11776)) (.fork 11778 (.fork 11777
    (.one 11777 Outputs.chunk11777) (.one 11778 Outputs.chunk11778)) (.one 11779 Outputs.chunk11779))) (.fork 11782
    (.fork 11781 (.fork 11780 (.one 11780 Outputs.chunk11780) (.one 11781 Outputs.chunk11781)) (.one 11782
    Outputs.chunk11782)) (.fork 11783 (.one 11783 Outputs.chunk11783) (.one 11789 Outputs.chunk11789)))) (.fork 11794
    (.fork 11792 (.fork 11791 (.fork 11790 (.one 11790 Outputs.chunk11790) (.one 11791 Outputs.chunk11791))
    (.one 11792 Outputs.chunk11792)) (.fork 11793 (.one 11793 Outputs.chunk11793) (.one 11794 Outputs.chunk11794)))
    (.fork 11797 (.fork 11796 (.fork 11795 (.one 11795 Outputs.chunk11795) (.one 11796 Outputs.chunk11796))
    (.one 11797 Outputs.chunk11797)) (.fork 11798 (.one 11798 Outputs.chunk11798) (.one 11799
    Outputs.chunk11799)))))) (.fork 13017 (.fork 12990 (.fork 11805 (.fork 11802 (.fork 11801 (.fork 11800
    (.one 11800 Outputs.chunk11800) (.one 11801 Outputs.chunk11801)) (.one 11802 Outputs.chunk11802)) (.fork 11804
    (.fork 11803 (.one 11803 Outputs.chunk11803) (.one 11804 Outputs.chunk11804)) (.one 11805 Outputs.chunk11805)))
    (.fork 11808 (.fork 11807 (.fork 11806 (.one 11806 Outputs.chunk11806) (.one 11807 Outputs.chunk11807))
    (.one 11808 Outputs.chunk11808)) (.fork 12988 (.one 12988 Outputs.chunk12988) (.one 12990 Outputs.chunk12990))))
    (.fork 13001 (.fork 12996 (.fork 12994 (.fork 12992 (.one 12992 Outputs.chunk12992) (.one 12994
    Outputs.chunk12994)) (.one 12996 Outputs.chunk12996)) (.fork 12998 (.one 12998 Outputs.chunk12998) (.one 13001
    Outputs.chunk13001))) (.fork 13015 (.fork 13014 (.fork 13003 (.one 13003 Outputs.chunk13003) (.one 13014
    Outputs.chunk13014)) (.one 13015 Outputs.chunk13015)) (.fork 13016 (.one 13016 Outputs.chunk13016) (.one 13017
    Outputs.chunk13017))))) (.fork 13028 (.fork 13023 (.fork 13020 (.fork 13019 (.fork 13018 (.one 13018
    Outputs.chunk13018) (.one 13019 Outputs.chunk13019)) (.one 13020 Outputs.chunk13020)) (.fork 13022 (.fork 13021
    (.one 13021 Outputs.chunk13021) (.one 13022 Outputs.chunk13022)) (.one 13023 Outputs.chunk13023))) (.fork 13026
    (.fork 13025 (.fork 13024 (.one 13024 Outputs.chunk13024) (.one 13025 Outputs.chunk13025)) (.one 13026
    Outputs.chunk13026)) (.fork 13027 (.one 13027 Outputs.chunk13027) (.one 13028 Outputs.chunk13028)))) (.fork 13033
    (.fork 13031 (.fork 13030 (.fork 13029 (.one 13029 Outputs.chunk13029) (.one 13030 Outputs.chunk13030))
    (.one 13031 Outputs.chunk13031)) (.fork 13032 (.one 13032 Outputs.chunk13032) (.one 13033 Outputs.chunk13033)))
    (.fork 13036 (.fork 13035 (.fork 13034 (.one 13034 Outputs.chunk13034) (.one 13035 Outputs.chunk13035))
    (.one 13036 Outputs.chunk13036)) (.fork 13037 (.one 13037 Outputs.chunk13037) (.one 13038
    Outputs.chunk13038))))))))
  cstart := ChunkTree.get (.fork 112 (.fork 111 (.fork 110 (.one 110 CopyStarts.chunk00110) (.one 111
    CopyStarts.chunk00111)) (.one 112 CopyStarts.chunk00112)) (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 133
    CopyStarts.chunk00133)))
  copy := ChunkTree.get (.fork 805 (.fork 801 (.fork 800 (.fork 799 (.one 799 Copies.chunk00799) (.one 800
    Copies.chunk00800)) (.one 801 Copies.chunk00801)) (.fork 804 (.one 804 Copies.chunk00804) (.one 805
    Copies.chunk00805))) (.fork 807 (.fork 806 (.one 806 Copies.chunk00806) (.one 807 Copies.chunk00807)) (.fork 808
    (.one 808 Copies.chunk00808) (.one 809 Copies.chunk00809))))
  label := ChunkTree.get (.fork 42 (.one 42 Labels.chunk00042) (.one 43 Labels.chunk00043))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 272384 to 272391. -/
theorem rows000 : run test 272384 8 = true := by decide +kernel
/-- Rows 272392 to 272399. -/
theorem rows001 : run test 272392 8 = true := by decide +kernel
/-- Rows 272400 to 272407. -/
theorem rows002 : run test 272400 8 = true := by decide +kernel
/-- Rows 272408 to 272415. -/
theorem rows003 : run test 272408 8 = true := by decide +kernel
/-- Rows 272416 to 272423. -/
theorem rows004 : run test 272416 8 = true := by decide +kernel
/-- Rows 272424 to 272431. -/
theorem rows005 : run test 272424 8 = true := by decide +kernel
/-- Rows 272432 to 272439. -/
theorem rows006 : run test 272432 8 = true := by decide +kernel
/-- Rows 272440 to 272447. -/
theorem rows007 : run test 272440 8 = true := by decide +kernel
/-- Rows 272448 to 272455. -/
theorem rows008 : run test 272448 8 = true := by decide +kernel
/-- Rows 272456 to 272463. -/
theorem rows009 : run test 272456 8 = true := by decide +kernel
/-- Rows 272464 to 272471. -/
theorem rows010 : run test 272464 8 = true := by decide +kernel
/-- Rows 272472 to 272479. -/
theorem rows011 : run test 272472 8 = true := by decide +kernel
/-- Rows 272480 to 272487. -/
theorem rows012 : run test 272480 8 = true := by decide +kernel
/-- Rows 272488 to 272495. -/
theorem rows013 : run test 272488 8 = true := by decide +kernel
/-- Rows 272496 to 272503. -/
theorem rows014 : run test 272496 8 = true := by decide +kernel
/-- Rows 272504 to 272511. -/
theorem rows015 : run test 272504 8 = true := by decide +kernel
/-- Rows 272512 to 272519. -/
theorem rows016 : run test 272512 8 = true := by decide +kernel
/-- Rows 272520 to 272527. -/
theorem rows017 : run test 272520 8 = true := by decide +kernel
/-- Rows 272528 to 272535. -/
theorem rows018 : run test 272528 8 = true := by decide +kernel
/-- Rows 272536 to 272543. -/
theorem rows019 : run test 272536 8 = true := by decide +kernel
/-- Rows 272544 to 272551. -/
theorem rows020 : run test 272544 8 = true := by decide +kernel
/-- Rows 272552 to 272559. -/
theorem rows021 : run test 272552 8 = true := by decide +kernel
/-- Rows 272560 to 272567. -/
theorem rows022 : run test 272560 8 = true := by decide +kernel
/-- Rows 272568 to 272575. -/
theorem rows023 : run test 272568 8 = true := by decide +kernel
/-- Rows 272576 to 272583. -/
theorem rows024 : run test 272576 8 = true := by decide +kernel
/-- Rows 272584 to 272591. -/
theorem rows025 : run test 272584 8 = true := by decide +kernel
/-- Rows 272592 to 272599. -/
theorem rows026 : run test 272592 8 = true := by decide +kernel
/-- Rows 272600 to 272607. -/
theorem rows027 : run test 272600 8 = true := by decide +kernel
/-- Rows 272608 to 272615. -/
theorem rows028 : run test 272608 8 = true := by decide +kernel
/-- Rows 272616 to 272623. -/
theorem rows029 : run test 272616 8 = true := by decide +kernel
/-- Rows 272624 to 272631. -/
theorem rows030 : run test 272624 8 = true := by decide +kernel
/-- Rows 272632 to 272639. -/
theorem rows031 : run test 272632 8 = true := by decide +kernel
/-- Rows 272640 to 272647. -/
theorem rows032 : run test 272640 8 = true := by decide +kernel
/-- Rows 272648 to 272655. -/
theorem rows033 : run test 272648 8 = true := by decide +kernel
/-- Rows 272656 to 272663. -/
theorem rows034 : run test 272656 8 = true := by decide +kernel
/-- Rows 272664 to 272671. -/
theorem rows035 : run test 272664 8 = true := by decide +kernel
/-- Rows 272672 to 272679. -/
theorem rows036 : run test 272672 8 = true := by decide +kernel
/-- Rows 272680 to 272687. -/
theorem rows037 : run test 272680 8 = true := by decide +kernel
/-- Rows 272688 to 272695. -/
theorem rows038 : run test 272688 8 = true := by decide +kernel
/-- Rows 272696 to 272703. -/
theorem rows039 : run test 272696 8 = true := by decide +kernel
/-- Rows 272704 to 272711. -/
theorem rows040 : run test 272704 8 = true := by decide +kernel
/-- Rows 272712 to 272719. -/
theorem rows041 : run test 272712 8 = true := by decide +kernel
/-- Rows 272720 to 272727. -/
theorem rows042 : run test 272720 8 = true := by decide +kernel
/-- Rows 272728 to 272735. -/
theorem rows043 : run test 272728 8 = true := by decide +kernel
/-- Rows 272736 to 272743. -/
theorem rows044 : run test 272736 8 = true := by decide +kernel
/-- Rows 272744 to 272751. -/
theorem rows045 : run test 272744 8 = true := by decide +kernel
/-- Rows 272752 to 272759. -/
theorem rows046 : run test 272752 8 = true := by decide +kernel
/-- Rows 272760 to 272767. -/
theorem rows047 : run test 272760 8 = true := by decide +kernel
/-- Rows 272768 to 272775. -/
theorem rows048 : run test 272768 8 = true := by decide +kernel
/-- Rows 272776 to 272783. -/
theorem rows049 : run test 272776 8 = true := by decide +kernel
/-- Rows 272784 to 272791. -/
theorem rows050 : run test 272784 8 = true := by decide +kernel
/-- Rows 272792 to 272799. -/
theorem rows051 : run test 272792 8 = true := by decide +kernel
/-- Rows 272800 to 272807. -/
theorem rows052 : run test 272800 8 = true := by decide +kernel
/-- Rows 272808 to 272815. -/
theorem rows053 : run test 272808 8 = true := by decide +kernel
/-- Rows 272816 to 272823. -/
theorem rows054 : run test 272816 8 = true := by decide +kernel
/-- Rows 272824 to 272831. -/
theorem rows055 : run test 272824 8 = true := by decide +kernel
/-- Rows 272832 to 272839. -/
theorem rows056 : run test 272832 8 = true := by decide +kernel
/-- Rows 272840 to 272847. -/
theorem rows057 : run test 272840 8 = true := by decide +kernel
/-- Rows 272848 to 272855. -/
theorem rows058 : run test 272848 8 = true := by decide +kernel
/-- Rows 272856 to 272863. -/
theorem rows059 : run test 272856 8 = true := by decide +kernel
/-- Rows 272864 to 272871. -/
theorem rows060 : run test 272864 8 = true := by decide +kernel
/-- Rows 272872 to 272879. -/
theorem rows061 : run test 272872 8 = true := by decide +kernel
/-- Rows 272880 to 272887. -/
theorem rows062 : run test 272880 8 = true := by decide +kernel
/-- Rows 272888 to 272895. -/
theorem rows063 : run test 272888 8 = true := by decide +kernel
/-- Rows 272896 to 272903. -/
theorem rows064 : run test 272896 8 = true := by decide +kernel
/-- Rows 272904 to 272911. -/
theorem rows065 : run test 272904 8 = true := by decide +kernel
/-- Rows 272912 to 272919. -/
theorem rows066 : run test 272912 8 = true := by decide +kernel
/-- Rows 272920 to 272927. -/
theorem rows067 : run test 272920 8 = true := by decide +kernel
/-- Rows 272928 to 272935. -/
theorem rows068 : run test 272928 8 = true := by decide +kernel
/-- Rows 272936 to 272943. -/
theorem rows069 : run test 272936 8 = true := by decide +kernel
/-- Rows 272944 to 272951. -/
theorem rows070 : run test 272944 8 = true := by decide +kernel
/-- Rows 272952 to 272959. -/
theorem rows071 : run test 272952 8 = true := by decide +kernel
/-- Rows 272960 to 272967. -/
theorem rows072 : run test 272960 8 = true := by decide +kernel
/-- Rows 272968 to 272975. -/
theorem rows073 : run test 272968 8 = true := by decide +kernel
/-- Rows 272976 to 272983. -/
theorem rows074 : run test 272976 8 = true := by decide +kernel
/-- Rows 272984 to 272991. -/
theorem rows075 : run test 272984 8 = true := by decide +kernel
/-- Rows 272992 to 272999. -/
theorem rows076 : run test 272992 8 = true := by decide +kernel
/-- Rows 273000 to 273007. -/
theorem rows077 : run test 273000 8 = true := by decide +kernel
/-- Rows 273008 to 273015. -/
theorem rows078 : run test 273008 8 = true := by decide +kernel
/-- Rows 273016 to 273023. -/
theorem rows079 : run test 273016 8 = true := by decide +kernel
/-- Rows 273024 to 273031. -/
theorem rows080 : run test 273024 8 = true := by decide +kernel
/-- Rows 273032 to 273039. -/
theorem rows081 : run test 273032 8 = true := by decide +kernel
/-- Rows 273040 to 273047. -/
theorem rows082 : run test 273040 8 = true := by decide +kernel
/-- Rows 273048 to 273055. -/
theorem rows083 : run test 273048 8 = true := by decide +kernel
/-- Rows 273056 to 273063. -/
theorem rows084 : run test 273056 8 = true := by decide +kernel
/-- Rows 273064 to 273071. -/
theorem rows085 : run test 273064 8 = true := by decide +kernel
/-- Rows 273072 to 273079. -/
theorem rows086 : run test 273072 8 = true := by decide +kernel
/-- Rows 273080 to 273087. -/
theorem rows087 : run test 273080 8 = true := by decide +kernel
/-- Rows 273088 to 273095. -/
theorem rows088 : run test 273088 8 = true := by decide +kernel
/-- Rows 273096 to 273103. -/
theorem rows089 : run test 273096 8 = true := by decide +kernel
/-- Rows 273104 to 273111. -/
theorem rows090 : run test 273104 8 = true := by decide +kernel
/-- Rows 273112 to 273119. -/
theorem rows091 : run test 273112 8 = true := by decide +kernel
/-- Rows 273120 to 273127. -/
theorem rows092 : run test 273120 8 = true := by decide +kernel
/-- Rows 273128 to 273135. -/
theorem rows093 : run test 273128 8 = true := by decide +kernel
/-- Rows 273136 to 273143. -/
theorem rows094 : run test 273136 8 = true := by decide +kernel
/-- Rows 273144 to 273151. -/
theorem rows095 : run test 273144 8 = true := by decide +kernel
/-- Rows 273152 to 273159. -/
theorem rows096 : run test 273152 8 = true := by decide +kernel
/-- Rows 273160 to 273167. -/
theorem rows097 : run test 273160 8 = true := by decide +kernel
/-- Rows 273168 to 273175. -/
theorem rows098 : run test 273168 8 = true := by decide +kernel
/-- Rows 273176 to 273183. -/
theorem rows099 : run test 273176 8 = true := by decide +kernel
/-- Rows 273184 to 273191. -/
theorem rows100 : run test 273184 8 = true := by decide +kernel
/-- Rows 273192 to 273199. -/
theorem rows101 : run test 273192 8 = true := by decide +kernel
/-- Rows 273200 to 273207. -/
theorem rows102 : run test 273200 8 = true := by decide +kernel
/-- Rows 273208 to 273215. -/
theorem rows103 : run test 273208 8 = true := by decide +kernel
/-- Rows 273216 to 273223. -/
theorem rows104 : run test 273216 8 = true := by decide +kernel
/-- Rows 273224 to 273231. -/
theorem rows105 : run test 273224 8 = true := by decide +kernel
/-- Rows 273232 to 273239. -/
theorem rows106 : run test 273232 8 = true := by decide +kernel
/-- Rows 273240 to 273247. -/
theorem rows107 : run test 273240 8 = true := by decide +kernel
/-- Rows 273248 to 273255. -/
theorem rows108 : run test 273248 8 = true := by decide +kernel
/-- Rows 273256 to 273263. -/
theorem rows109 : run test 273256 8 = true := by decide +kernel
/-- Rows 273264 to 273271. -/
theorem rows110 : run test 273264 8 = true := by decide +kernel
/-- Rows 273272 to 273279. -/
theorem rows111 : run test 273272 8 = true := by decide +kernel
/-- Rows 273280 to 273287. -/
theorem rows112 : run test 273280 8 = true := by decide +kernel
/-- Rows 273288 to 273295. -/
theorem rows113 : run test 273288 8 = true := by decide +kernel
/-- Rows 273296 to 273303. -/
theorem rows114 : run test 273296 8 = true := by decide +kernel
/-- Rows 273304 to 273311. -/
theorem rows115 : run test 273304 8 = true := by decide +kernel
/-- Rows 273312 to 273319. -/
theorem rows116 : run test 273312 8 = true := by decide +kernel
/-- Rows 273320 to 273327. -/
theorem rows117 : run test 273320 8 = true := by decide +kernel
/-- Rows 273328 to 273335. -/
theorem rows118 : run test 273328 8 = true := by decide +kernel
/-- Rows 273336 to 273343. -/
theorem rows119 : run test 273336 8 = true := by decide +kernel
/-- Rows 273344 to 273351. -/
theorem rows120 : run test 273344 8 = true := by decide +kernel
/-- Rows 273352 to 273359. -/
theorem rows121 : run test 273352 8 = true := by decide +kernel
/-- Rows 273360 to 273367. -/
theorem rows122 : run test 273360 8 = true := by decide +kernel
/-- Rows 273368 to 273375. -/
theorem rows123 : run test 273368 8 = true := by decide +kernel
/-- Rows 273376 to 273383. -/
theorem rows124 : run test 273376 8 = true := by decide +kernel
/-- Rows 273384 to 273391. -/
theorem rows125 : run test 273384 8 = true := by decide +kernel
/-- Rows 273392 to 273399. -/
theorem rows126 : run test 273392 8 = true := by decide +kernel
/-- Rows 273400 to 273407. -/
theorem rows127 : run test 273400 8 = true := by decide +kernel

/-- Rows 272384 to 272511 pass. -/
theorem upto0016 : Upto test 272384 128 :=
  Upto.nil (p := test) (a := 272384) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 272384 to 272639 pass. -/
theorem upto0032 : Upto test 272384 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 272384 to 272767 pass. -/
theorem upto0048 : Upto test 272384 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 272384 to 272895 pass. -/
theorem upto0064 : Upto test 272384 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 272384 to 273023 pass. -/
theorem upto0080 : Upto test 272384 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 272384 to 273151 pass. -/
theorem upto0096 : Upto test 272384 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 272384 to 273279 pass. -/
theorem upto0112 : Upto test 272384 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 272384 to 273407 pass. -/
theorem rows : Upto test 272384 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part266

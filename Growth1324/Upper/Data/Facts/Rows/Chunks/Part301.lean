import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part181

/-! Rows 308224 to 309247 of the row test, window 301 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part301` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part301
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[905,906,907,908,909,910,911,912,914,921,1162,1163,1164,1165,1203,
    1204,1205,1206,1207],[301],[113,114,115,145,150,151],[11744,11745,11746,11747,11748,11749,11750,11751,11752,11753,
    11754,11755,11756,11757,11758,11759,11760,11761,11762,11763,11764,11765,11766,11767,11768,11769,11770,11771,11772,
    11773,11774,11775,11776,11777,11778,11779,11780,11781,11782,11783,11789,11790,11791,11792,11793,11794,11795,11796,
    11797,11798,11799,11800,11801,11802,11803,11804,11805,11806,11807,11808,11809,11810,11811,11812,11813,11814,11815,
    11816,11817,11818,11819,11820,11821,11822,11823,11824,11825,11826,11827,11828,11829,11836,11837,11838,11839,11840,
    11841,11842,11843,11844,11845,11846,11847,11848,11849,11850,11851,11852,11853,11854,11855,11856,11857,11858,11859,
    11860,11861,11862,11863,11864,11865,11866,11867,11868,11874,11875,11876,11877,11878,11879,11880,11881,11882,11929,
    11930,11931,11932,11933,11934,11935,11936,11937,13858,13859,13860,13861,13862,13863,13864,13865,13866,13867,13868,
    13869,13870,13871,13873,13874,13875,13876,13877,13878,13879,13886,13887,14151,14152,14153,14154,14155,14156,14157,
    14158,14159,14160,14161,14162,14163,14164,14165,14166,14167,14168,14169,14170,14171,14172,14173,14174,14175,14176,
    14177],[113,114,115,145,150,151],[806,807,808,809,810,811,812,813,814,815,816,961,962,963,964],[65],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 921 (.fork 909 (.fork 907 (.fork 906 (.fork 905 (.one 905 Edges.chunk00905) (.one 906
    Edges.chunk00906)) (.one 907 Edges.chunk00907)) (.fork 908 (.one 908 Edges.chunk00908) (.one 909
    Edges.chunk00909))) (.fork 912 (.fork 911 (.fork 910 (.one 910 Edges.chunk00910) (.one 911 Edges.chunk00911))
    (.one 912 Edges.chunk00912)) (.fork 914 (.one 914 Edges.chunk00914) (.one 921 Edges.chunk00921)))) (.fork 1203
    (.fork 1164 (.fork 1163 (.fork 1162 (.one 1162 Edges.chunk01162) (.one 1163 Edges.chunk01163)) (.one 1164
    Edges.chunk01164)) (.fork 1165 (.one 1165 Edges.chunk01165) (.one 1203 Edges.chunk01203))) (.fork 1205
    (.fork 1204 (.one 1204 Edges.chunk01204) (.one 1205 Edges.chunk01205)) (.fork 1206 (.one 1206 Edges.chunk01206)
    (.one 1207 Edges.chunk01207)))))
  gauge := ChunkTree.get (.one 301 Gauges.chunk00301)
  start := ChunkTree.get (.fork 115 (.fork 114 (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 114
    OutputStarts.chunk00114)) (.one 115 OutputStarts.chunk00115)) (.fork 150 (.fork 145 (.one 145
    OutputStarts.chunk00145) (.one 150 OutputStarts.chunk00150)) (.one 151 OutputStarts.chunk00151)))
  out := ChunkTree.get (.fork 11845 (.fork 11794 (.fork 11766 (.fork 11755 (.fork 11749 (.fork 11746 (.fork 11745
    (.fork 11744 (.one 11744 Outputs.chunk11744) (.one 11745 Outputs.chunk11745)) (.one 11746 Outputs.chunk11746))
    (.fork 11748 (.fork 11747 (.one 11747 Outputs.chunk11747) (.one 11748 Outputs.chunk11748)) (.one 11749
    Outputs.chunk11749))) (.fork 11752 (.fork 11751 (.fork 11750 (.one 11750 Outputs.chunk11750) (.one 11751
    Outputs.chunk11751)) (.one 11752 Outputs.chunk11752)) (.fork 11754 (.fork 11753 (.one 11753 Outputs.chunk11753)
    (.one 11754 Outputs.chunk11754)) (.one 11755 Outputs.chunk11755)))) (.fork 11761 (.fork 11758 (.fork 11757
    (.fork 11756 (.one 11756 Outputs.chunk11756) (.one 11757 Outputs.chunk11757)) (.one 11758 Outputs.chunk11758))
    (.fork 11760 (.fork 11759 (.one 11759 Outputs.chunk11759) (.one 11760 Outputs.chunk11760)) (.one 11761
    Outputs.chunk11761))) (.fork 11764 (.fork 11763 (.fork 11762 (.one 11762 Outputs.chunk11762) (.one 11763
    Outputs.chunk11763)) (.one 11764 Outputs.chunk11764)) (.fork 11765 (.one 11765 Outputs.chunk11765) (.one 11766
    Outputs.chunk11766))))) (.fork 11778 (.fork 11772 (.fork 11769 (.fork 11768 (.fork 11767 (.one 11767
    Outputs.chunk11767) (.one 11768 Outputs.chunk11768)) (.one 11769 Outputs.chunk11769)) (.fork 11771 (.fork 11770
    (.one 11770 Outputs.chunk11770) (.one 11771 Outputs.chunk11771)) (.one 11772 Outputs.chunk11772))) (.fork 11775
    (.fork 11774 (.fork 11773 (.one 11773 Outputs.chunk11773) (.one 11774 Outputs.chunk11774)) (.one 11775
    Outputs.chunk11775)) (.fork 11777 (.fork 11776 (.one 11776 Outputs.chunk11776) (.one 11777 Outputs.chunk11777))
    (.one 11778 Outputs.chunk11778)))) (.fork 11789 (.fork 11781 (.fork 11780 (.fork 11779 (.one 11779
    Outputs.chunk11779) (.one 11780 Outputs.chunk11780)) (.one 11781 Outputs.chunk11781)) (.fork 11783 (.fork 11782
    (.one 11782 Outputs.chunk11782) (.one 11783 Outputs.chunk11783)) (.one 11789 Outputs.chunk11789))) (.fork 11792
    (.fork 11791 (.fork 11790 (.one 11790 Outputs.chunk11790) (.one 11791 Outputs.chunk11791)) (.one 11792
    Outputs.chunk11792)) (.fork 11793 (.one 11793 Outputs.chunk11793) (.one 11794 Outputs.chunk11794))))))
    (.fork 11817 (.fork 11806 (.fork 11800 (.fork 11797 (.fork 11796 (.fork 11795 (.one 11795 Outputs.chunk11795)
    (.one 11796 Outputs.chunk11796)) (.one 11797 Outputs.chunk11797)) (.fork 11799 (.fork 11798 (.one 11798
    Outputs.chunk11798) (.one 11799 Outputs.chunk11799)) (.one 11800 Outputs.chunk11800))) (.fork 11803 (.fork 11802
    (.fork 11801 (.one 11801 Outputs.chunk11801) (.one 11802 Outputs.chunk11802)) (.one 11803 Outputs.chunk11803))
    (.fork 11805 (.fork 11804 (.one 11804 Outputs.chunk11804) (.one 11805 Outputs.chunk11805)) (.one 11806
    Outputs.chunk11806)))) (.fork 11812 (.fork 11809 (.fork 11808 (.fork 11807 (.one 11807 Outputs.chunk11807)
    (.one 11808 Outputs.chunk11808)) (.one 11809 Outputs.chunk11809)) (.fork 11811 (.fork 11810 (.one 11810
    Outputs.chunk11810) (.one 11811 Outputs.chunk11811)) (.one 11812 Outputs.chunk11812))) (.fork 11815 (.fork 11814
    (.fork 11813 (.one 11813 Outputs.chunk11813) (.one 11814 Outputs.chunk11814)) (.one 11815 Outputs.chunk11815))
    (.fork 11816 (.one 11816 Outputs.chunk11816) (.one 11817 Outputs.chunk11817))))) (.fork 11828 (.fork 11823
    (.fork 11820 (.fork 11819 (.fork 11818 (.one 11818 Outputs.chunk11818) (.one 11819 Outputs.chunk11819))
    (.one 11820 Outputs.chunk11820)) (.fork 11822 (.fork 11821 (.one 11821 Outputs.chunk11821) (.one 11822
    Outputs.chunk11822)) (.one 11823 Outputs.chunk11823))) (.fork 11826 (.fork 11825 (.fork 11824 (.one 11824
    Outputs.chunk11824) (.one 11825 Outputs.chunk11825)) (.one 11826 Outputs.chunk11826)) (.fork 11827 (.one 11827
    Outputs.chunk11827) (.one 11828 Outputs.chunk11828)))) (.fork 11840 (.fork 11837 (.fork 11836 (.fork 11829
    (.one 11829 Outputs.chunk11829) (.one 11836 Outputs.chunk11836)) (.one 11837 Outputs.chunk11837)) (.fork 11839
    (.fork 11838 (.one 11838 Outputs.chunk11838) (.one 11839 Outputs.chunk11839)) (.one 11840 Outputs.chunk11840)))
    (.fork 11843 (.fork 11842 (.fork 11841 (.one 11841 Outputs.chunk11841) (.one 11842 Outputs.chunk11842))
    (.one 11843 Outputs.chunk11843)) (.fork 11844 (.one 11844 Outputs.chunk11844) (.one 11845
    Outputs.chunk11845))))))) (.fork 13862 (.fork 11868 (.fork 11857 (.fork 11851 (.fork 11848 (.fork 11847
    (.fork 11846 (.one 11846 Outputs.chunk11846) (.one 11847 Outputs.chunk11847)) (.one 11848 Outputs.chunk11848))
    (.fork 11850 (.fork 11849 (.one 11849 Outputs.chunk11849) (.one 11850 Outputs.chunk11850)) (.one 11851
    Outputs.chunk11851))) (.fork 11854 (.fork 11853 (.fork 11852 (.one 11852 Outputs.chunk11852) (.one 11853
    Outputs.chunk11853)) (.one 11854 Outputs.chunk11854)) (.fork 11856 (.fork 11855 (.one 11855 Outputs.chunk11855)
    (.one 11856 Outputs.chunk11856)) (.one 11857 Outputs.chunk11857)))) (.fork 11863 (.fork 11860 (.fork 11859
    (.fork 11858 (.one 11858 Outputs.chunk11858) (.one 11859 Outputs.chunk11859)) (.one 11860 Outputs.chunk11860))
    (.fork 11862 (.fork 11861 (.one 11861 Outputs.chunk11861) (.one 11862 Outputs.chunk11862)) (.one 11863
    Outputs.chunk11863))) (.fork 11866 (.fork 11865 (.fork 11864 (.one 11864 Outputs.chunk11864) (.one 11865
    Outputs.chunk11865)) (.one 11866 Outputs.chunk11866)) (.fork 11867 (.one 11867 Outputs.chunk11867) (.one 11868
    Outputs.chunk11868))))) (.fork 11931 (.fork 11879 (.fork 11876 (.fork 11875 (.fork 11874 (.one 11874
    Outputs.chunk11874) (.one 11875 Outputs.chunk11875)) (.one 11876 Outputs.chunk11876)) (.fork 11878 (.fork 11877
    (.one 11877 Outputs.chunk11877) (.one 11878 Outputs.chunk11878)) (.one 11879 Outputs.chunk11879))) (.fork 11882
    (.fork 11881 (.fork 11880 (.one 11880 Outputs.chunk11880) (.one 11881 Outputs.chunk11881)) (.one 11882
    Outputs.chunk11882)) (.fork 11930 (.fork 11929 (.one 11929 Outputs.chunk11929) (.one 11930 Outputs.chunk11930))
    (.one 11931 Outputs.chunk11931)))) (.fork 11937 (.fork 11934 (.fork 11933 (.fork 11932 (.one 11932
    Outputs.chunk11932) (.one 11933 Outputs.chunk11933)) (.one 11934 Outputs.chunk11934)) (.fork 11936 (.fork 11935
    (.one 11935 Outputs.chunk11935) (.one 11936 Outputs.chunk11936)) (.one 11937 Outputs.chunk11937))) (.fork 13860
    (.fork 13859 (.fork 13858 (.one 13858 Outputs.chunk13858) (.one 13859 Outputs.chunk13859)) (.one 13860
    Outputs.chunk13860)) (.fork 13861 (.one 13861 Outputs.chunk13861) (.one 13862 Outputs.chunk13862))))))
    (.fork 14155 (.fork 13875 (.fork 13868 (.fork 13865 (.fork 13864 (.fork 13863 (.one 13863 Outputs.chunk13863)
    (.one 13864 Outputs.chunk13864)) (.one 13865 Outputs.chunk13865)) (.fork 13867 (.fork 13866 (.one 13866
    Outputs.chunk13866) (.one 13867 Outputs.chunk13867)) (.one 13868 Outputs.chunk13868))) (.fork 13871 (.fork 13870
    (.fork 13869 (.one 13869 Outputs.chunk13869) (.one 13870 Outputs.chunk13870)) (.one 13871 Outputs.chunk13871))
    (.fork 13874 (.fork 13873 (.one 13873 Outputs.chunk13873) (.one 13874 Outputs.chunk13874)) (.one 13875
    Outputs.chunk13875)))) (.fork 13887 (.fork 13878 (.fork 13877 (.fork 13876 (.one 13876 Outputs.chunk13876)
    (.one 13877 Outputs.chunk13877)) (.one 13878 Outputs.chunk13878)) (.fork 13886 (.fork 13879 (.one 13879
    Outputs.chunk13879) (.one 13886 Outputs.chunk13886)) (.one 13887 Outputs.chunk13887))) (.fork 14153 (.fork 14152
    (.fork 14151 (.one 14151 Outputs.chunk14151) (.one 14152 Outputs.chunk14152)) (.one 14153 Outputs.chunk14153))
    (.fork 14154 (.one 14154 Outputs.chunk14154) (.one 14155 Outputs.chunk14155))))) (.fork 14166 (.fork 14161
    (.fork 14158 (.fork 14157 (.fork 14156 (.one 14156 Outputs.chunk14156) (.one 14157 Outputs.chunk14157))
    (.one 14158 Outputs.chunk14158)) (.fork 14160 (.fork 14159 (.one 14159 Outputs.chunk14159) (.one 14160
    Outputs.chunk14160)) (.one 14161 Outputs.chunk14161))) (.fork 14164 (.fork 14163 (.fork 14162 (.one 14162
    Outputs.chunk14162) (.one 14163 Outputs.chunk14163)) (.one 14164 Outputs.chunk14164)) (.fork 14165 (.one 14165
    Outputs.chunk14165) (.one 14166 Outputs.chunk14166)))) (.fork 14172 (.fork 14169 (.fork 14168 (.fork 14167
    (.one 14167 Outputs.chunk14167) (.one 14168 Outputs.chunk14168)) (.one 14169 Outputs.chunk14169)) (.fork 14171
    (.fork 14170 (.one 14170 Outputs.chunk14170) (.one 14171 Outputs.chunk14171)) (.one 14172 Outputs.chunk14172)))
    (.fork 14175 (.fork 14174 (.fork 14173 (.one 14173 Outputs.chunk14173) (.one 14174 Outputs.chunk14174))
    (.one 14175 Outputs.chunk14175)) (.fork 14176 (.one 14176 Outputs.chunk14176) (.one 14177
    Outputs.chunk14177))))))))
  cstart := ChunkTree.get (.fork 115 (.fork 114 (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 114
    CopyStarts.chunk00114)) (.one 115 CopyStarts.chunk00115)) (.fork 150 (.fork 145 (.one 145 CopyStarts.chunk00145)
    (.one 150 CopyStarts.chunk00150)) (.one 151 CopyStarts.chunk00151)))
  copy := ChunkTree.get (.fork 813 (.fork 809 (.fork 807 (.fork 806 (.one 806 Copies.chunk00806) (.one 807
    Copies.chunk00807)) (.fork 808 (.one 808 Copies.chunk00808) (.one 809 Copies.chunk00809))) (.fork 811 (.fork 810
    (.one 810 Copies.chunk00810) (.one 811 Copies.chunk00811)) (.fork 812 (.one 812 Copies.chunk00812) (.one 813
    Copies.chunk00813)))) (.fork 961 (.fork 815 (.fork 814 (.one 814 Copies.chunk00814) (.one 815 Copies.chunk00815))
    (.fork 816 (.one 816 Copies.chunk00816) (.one 961 Copies.chunk00961))) (.fork 963 (.fork 962 (.one 962
    Copies.chunk00962) (.one 963 Copies.chunk00963)) (.one 964 Copies.chunk00964))))
  label := ChunkTree.get (.one 65 Labels.chunk00065)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 308224 to 308231. -/
theorem rows000 : run test 308224 8 = true := by decide +kernel
/-- Rows 308232 to 308239. -/
theorem rows001 : run test 308232 8 = true := by decide +kernel
/-- Rows 308240 to 308247. -/
theorem rows002 : run test 308240 8 = true := by decide +kernel
/-- Rows 308248 to 308255. -/
theorem rows003 : run test 308248 8 = true := by decide +kernel
/-- Rows 308256 to 308263. -/
theorem rows004 : run test 308256 8 = true := by decide +kernel
/-- Rows 308264 to 308271. -/
theorem rows005 : run test 308264 8 = true := by decide +kernel
/-- Rows 308272 to 308279. -/
theorem rows006 : run test 308272 8 = true := by decide +kernel
/-- Rows 308280 to 308287. -/
theorem rows007 : run test 308280 8 = true := by decide +kernel
/-- Rows 308288 to 308295. -/
theorem rows008 : run test 308288 8 = true := by decide +kernel
/-- Rows 308296 to 308303. -/
theorem rows009 : run test 308296 8 = true := by decide +kernel
/-- Rows 308304 to 308311. -/
theorem rows010 : run test 308304 8 = true := by decide +kernel
/-- Rows 308312 to 308319. -/
theorem rows011 : run test 308312 8 = true := by decide +kernel
/-- Rows 308320 to 308327. -/
theorem rows012 : run test 308320 8 = true := by decide +kernel
/-- Rows 308328 to 308335. -/
theorem rows013 : run test 308328 8 = true := by decide +kernel
/-- Rows 308336 to 308343. -/
theorem rows014 : run test 308336 8 = true := by decide +kernel
/-- Rows 308344 to 308351. -/
theorem rows015 : run test 308344 8 = true := by decide +kernel
/-- Rows 308352 to 308359. -/
theorem rows016 : run test 308352 8 = true := by decide +kernel
/-- Rows 308360 to 308367. -/
theorem rows017 : run test 308360 8 = true := by decide +kernel
/-- Rows 308368 to 308375. -/
theorem rows018 : run test 308368 8 = true := by decide +kernel
/-- Rows 308376 to 308383. -/
theorem rows019 : run test 308376 8 = true := by decide +kernel
/-- Rows 308384 to 308391. -/
theorem rows020 : run test 308384 8 = true := by decide +kernel
/-- Rows 308392 to 308399. -/
theorem rows021 : run test 308392 8 = true := by decide +kernel
/-- Rows 308400 to 308407. -/
theorem rows022 : run test 308400 8 = true := by decide +kernel
/-- Rows 308408 to 308415. -/
theorem rows023 : run test 308408 8 = true := by decide +kernel
/-- Rows 308416 to 308423. -/
theorem rows024 : run test 308416 8 = true := by decide +kernel
/-- Rows 308424 to 308431. -/
theorem rows025 : run test 308424 8 = true := by decide +kernel
/-- Rows 308432 to 308439. -/
theorem rows026 : run test 308432 8 = true := by decide +kernel
/-- Rows 308440 to 308447. -/
theorem rows027 : run test 308440 8 = true := by decide +kernel
/-- Rows 308448 to 308455. -/
theorem rows028 : run test 308448 8 = true := by decide +kernel
/-- Rows 308456 to 308463. -/
theorem rows029 : run test 308456 8 = true := by decide +kernel
/-- Rows 308464 to 308471. -/
theorem rows030 : run test 308464 8 = true := by decide +kernel
/-- Rows 308472 to 308479. -/
theorem rows031 : run test 308472 8 = true := by decide +kernel
/-- Rows 308480 to 308487. -/
theorem rows032 : run test 308480 8 = true := by decide +kernel
/-- Rows 308488 to 308495. -/
theorem rows033 : run test 308488 8 = true := by decide +kernel
/-- Rows 308496 to 308503. -/
theorem rows034 : run test 308496 8 = true := by decide +kernel
/-- Rows 308504 to 308511. -/
theorem rows035 : run test 308504 8 = true := by decide +kernel
/-- Rows 308512 to 308519. -/
theorem rows036 : run test 308512 8 = true := by decide +kernel
/-- Rows 308520 to 308527. -/
theorem rows037 : run test 308520 8 = true := by decide +kernel
/-- Rows 308528 to 308535. -/
theorem rows038 : run test 308528 8 = true := by decide +kernel
/-- Rows 308536 to 308543. -/
theorem rows039 : run test 308536 8 = true := by decide +kernel
/-- Rows 308544 to 308551. -/
theorem rows040 : run test 308544 8 = true := by decide +kernel
/-- Rows 308552 to 308559. -/
theorem rows041 : run test 308552 8 = true := by decide +kernel
/-- Rows 308560 to 308567. -/
theorem rows042 : run test 308560 8 = true := by decide +kernel
/-- Rows 308568 to 308575. -/
theorem rows043 : run test 308568 8 = true := by decide +kernel
/-- Rows 308576 to 308583. -/
theorem rows044 : run test 308576 8 = true := by decide +kernel
/-- Rows 308584 to 308591. -/
theorem rows045 : run test 308584 8 = true := by decide +kernel
/-- Rows 308592 to 308599. -/
theorem rows046 : run test 308592 8 = true := by decide +kernel
/-- Rows 308600 to 308607. -/
theorem rows047 : run test 308600 8 = true := by decide +kernel
/-- Rows 308608 to 308615. -/
theorem rows048 : run test 308608 8 = true := by decide +kernel
/-- Rows 308616 to 308623. -/
theorem rows049 : run test 308616 8 = true := by decide +kernel
/-- Rows 308624 to 308631. -/
theorem rows050 : run test 308624 8 = true := by decide +kernel
/-- Rows 308632 to 308639. -/
theorem rows051 : run test 308632 8 = true := by decide +kernel
/-- Rows 308640 to 308647. -/
theorem rows052 : run test 308640 8 = true := by decide +kernel
/-- Rows 308648 to 308655. -/
theorem rows053 : run test 308648 8 = true := by decide +kernel
/-- Rows 308656 to 308663. -/
theorem rows054 : run test 308656 8 = true := by decide +kernel
/-- Rows 308664 to 308671. -/
theorem rows055 : run test 308664 8 = true := by decide +kernel
/-- Rows 308672 to 308679. -/
theorem rows056 : run test 308672 8 = true := by decide +kernel
/-- Rows 308680 to 308687. -/
theorem rows057 : run test 308680 8 = true := by decide +kernel
/-- Rows 308688 to 308695. -/
theorem rows058 : run test 308688 8 = true := by decide +kernel
/-- Rows 308696 to 308703. -/
theorem rows059 : run test 308696 8 = true := by decide +kernel
/-- Rows 308704 to 308711. -/
theorem rows060 : run test 308704 8 = true := by decide +kernel
/-- Rows 308712 to 308719. -/
theorem rows061 : run test 308712 8 = true := by decide +kernel
/-- Rows 308720 to 308727. -/
theorem rows062 : run test 308720 8 = true := by decide +kernel
/-- Rows 308728 to 308735. -/
theorem rows063 : run test 308728 8 = true := by decide +kernel
/-- Rows 308736 to 308743. -/
theorem rows064 : run test 308736 8 = true := by decide +kernel
/-- Rows 308744 to 308751. -/
theorem rows065 : run test 308744 8 = true := by decide +kernel
/-- Rows 308752 to 308759. -/
theorem rows066 : run test 308752 8 = true := by decide +kernel
/-- Rows 308760 to 308767. -/
theorem rows067 : run test 308760 8 = true := by decide +kernel
/-- Rows 308768 to 308775. -/
theorem rows068 : run test 308768 8 = true := by decide +kernel
/-- Rows 308776 to 308783. -/
theorem rows069 : run test 308776 8 = true := by decide +kernel
/-- Rows 308784 to 308791. -/
theorem rows070 : run test 308784 8 = true := by decide +kernel
/-- Rows 308792 to 308799. -/
theorem rows071 : run test 308792 8 = true := by decide +kernel
/-- Rows 308800 to 308807. -/
theorem rows072 : run test 308800 8 = true := by decide +kernel
/-- Rows 308808 to 308815. -/
theorem rows073 : run test 308808 8 = true := by decide +kernel
/-- Rows 308816 to 308823. -/
theorem rows074 : run test 308816 8 = true := by decide +kernel
/-- Rows 308824 to 308831. -/
theorem rows075 : run test 308824 8 = true := by decide +kernel
/-- Rows 308832 to 308839. -/
theorem rows076 : run test 308832 8 = true := by decide +kernel
/-- Rows 308840 to 308847. -/
theorem rows077 : run test 308840 8 = true := by decide +kernel
/-- Rows 308848 to 308855. -/
theorem rows078 : run test 308848 8 = true := by decide +kernel
/-- Rows 308856 to 308863. -/
theorem rows079 : run test 308856 8 = true := by decide +kernel
/-- Rows 308864 to 308871. -/
theorem rows080 : run test 308864 8 = true := by decide +kernel
/-- Rows 308872 to 308879. -/
theorem rows081 : run test 308872 8 = true := by decide +kernel
/-- Rows 308880 to 308887. -/
theorem rows082 : run test 308880 8 = true := by decide +kernel
/-- Rows 308888 to 308895. -/
theorem rows083 : run test 308888 8 = true := by decide +kernel
/-- Rows 308896 to 308903. -/
theorem rows084 : run test 308896 8 = true := by decide +kernel
/-- Rows 308904 to 308911. -/
theorem rows085 : run test 308904 8 = true := by decide +kernel
/-- Rows 308912 to 308919. -/
theorem rows086 : run test 308912 8 = true := by decide +kernel
/-- Rows 308920 to 308927. -/
theorem rows087 : run test 308920 8 = true := by decide +kernel
/-- Rows 308928 to 308935. -/
theorem rows088 : run test 308928 8 = true := by decide +kernel
/-- Rows 308936 to 308943. -/
theorem rows089 : run test 308936 8 = true := by decide +kernel
/-- Rows 308944 to 308951. -/
theorem rows090 : run test 308944 8 = true := by decide +kernel
/-- Rows 308952 to 308959. -/
theorem rows091 : run test 308952 8 = true := by decide +kernel
/-- Rows 308960 to 308967. -/
theorem rows092 : run test 308960 8 = true := by decide +kernel
/-- Rows 308968 to 308975. -/
theorem rows093 : run test 308968 8 = true := by decide +kernel
/-- Rows 308976 to 308983. -/
theorem rows094 : run test 308976 8 = true := by decide +kernel
/-- Rows 308984 to 308991. -/
theorem rows095 : run test 308984 8 = true := by decide +kernel
/-- Rows 308992 to 308999. -/
theorem rows096 : run test 308992 8 = true := by decide +kernel
/-- Rows 309000 to 309007. -/
theorem rows097 : run test 309000 8 = true := by decide +kernel
/-- Rows 309008 to 309015. -/
theorem rows098 : run test 309008 8 = true := by decide +kernel
/-- Rows 309016 to 309023. -/
theorem rows099 : run test 309016 8 = true := by decide +kernel
/-- Rows 309024 to 309031. -/
theorem rows100 : run test 309024 8 = true := by decide +kernel
/-- Rows 309032 to 309039. -/
theorem rows101 : run test 309032 8 = true := by decide +kernel
/-- Rows 309040 to 309047. -/
theorem rows102 : run test 309040 8 = true := by decide +kernel
/-- Rows 309048 to 309055. -/
theorem rows103 : run test 309048 8 = true := by decide +kernel
/-- Rows 309056 to 309063. -/
theorem rows104 : run test 309056 8 = true := by decide +kernel
/-- Rows 309064 to 309071. -/
theorem rows105 : run test 309064 8 = true := by decide +kernel
/-- Rows 309072 to 309079. -/
theorem rows106 : run test 309072 8 = true := by decide +kernel
/-- Rows 309080 to 309087. -/
theorem rows107 : run test 309080 8 = true := by decide +kernel
/-- Rows 309088 to 309095. -/
theorem rows108 : run test 309088 8 = true := by decide +kernel
/-- Rows 309096 to 309103. -/
theorem rows109 : run test 309096 8 = true := by decide +kernel
/-- Rows 309104 to 309111. -/
theorem rows110 : run test 309104 8 = true := by decide +kernel
/-- Rows 309112 to 309119. -/
theorem rows111 : run test 309112 8 = true := by decide +kernel
/-- Rows 309120 to 309127. -/
theorem rows112 : run test 309120 8 = true := by decide +kernel
/-- Rows 309128 to 309135. -/
theorem rows113 : run test 309128 8 = true := by decide +kernel
/-- Rows 309136 to 309143. -/
theorem rows114 : run test 309136 8 = true := by decide +kernel
/-- Rows 309144 to 309151. -/
theorem rows115 : run test 309144 8 = true := by decide +kernel
/-- Rows 309152 to 309159. -/
theorem rows116 : run test 309152 8 = true := by decide +kernel
/-- Rows 309160 to 309167. -/
theorem rows117 : run test 309160 8 = true := by decide +kernel
/-- Rows 309168 to 309175. -/
theorem rows118 : run test 309168 8 = true := by decide +kernel
/-- Rows 309176 to 309183. -/
theorem rows119 : run test 309176 8 = true := by decide +kernel
/-- Rows 309184 to 309191. -/
theorem rows120 : run test 309184 8 = true := by decide +kernel
/-- Rows 309192 to 309199. -/
theorem rows121 : run test 309192 8 = true := by decide +kernel
/-- Rows 309200 to 309207. -/
theorem rows122 : run test 309200 8 = true := by decide +kernel
/-- Rows 309208 to 309215. -/
theorem rows123 : run test 309208 8 = true := by decide +kernel
/-- Rows 309216 to 309223. -/
theorem rows124 : run test 309216 8 = true := by decide +kernel
/-- Rows 309224 to 309231. -/
theorem rows125 : run test 309224 8 = true := by decide +kernel
/-- Rows 309232 to 309239. -/
theorem rows126 : run test 309232 8 = true := by decide +kernel
/-- Rows 309240 to 309247. -/
theorem rows127 : run test 309240 8 = true := by decide +kernel

/-- Rows 308224 to 308351 pass. -/
theorem upto0016 : Upto test 308224 128 :=
  Upto.nil (p := test) (a := 308224) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 308224 to 308479 pass. -/
theorem upto0032 : Upto test 308224 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 308224 to 308607 pass. -/
theorem upto0048 : Upto test 308224 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 308224 to 308735 pass. -/
theorem upto0064 : Upto test 308224 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 308224 to 308863 pass. -/
theorem upto0080 : Upto test 308224 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 308224 to 308991 pass. -/
theorem upto0096 : Upto test 308224 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 308224 to 309119 pass. -/
theorem upto0112 : Upto test 308224 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 308224 to 309247 pass. -/
theorem rows : Upto test 308224 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part301

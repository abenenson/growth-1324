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
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part167

/-! Rows 273408 to 274431 of the row test, window 267 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part267` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part267
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[909,910,911,912,914,916,918,921,922,923,925,1067,1068,1069,1070,
    1071],[267],[113,114,115,133,134],[11808,11809,11810,11811,11812,11813,11814,11815,11816,11817,11818,11819,11820,
    11821,11822,11823,11824,11825,11826,11827,11828,11829,11836,11837,11838,11839,11840,11841,11842,11843,11844,11845,
    11846,11847,11848,11849,11850,11851,11852,11853,11854,11855,11856,11857,11858,11859,11860,11861,11862,11863,11864,
    11865,11866,11867,11868,11874,11875,11876,11877,11878,11879,11880,11881,11882,11883,11884,11885,11886,11887,11888,
    11889,11890,11896,11897,11898,11899,11900,11901,11902,11903,11910,11911,11912,11913,11914,11915,11916,11929,11930,
    11931,11932,11933,11934,11935,11936,11937,11938,11939,11940,11941,11942,11943,11944,11945,11946,11947,11948,11949,
    11950,11951,11952,11953,11954,11955,11956,11957,11958,11959,11960,11961,11962,11963,11964,11965,11966,11967,11968,
    11969,11970,11971,11984,11985,11986,11987,13037,13038,13039,13040,13041,13042,13043,13044,13045,13046,13047,13048,
    13049,13050,13051,13052,13053,13054,13055,13056,13057,13058,13059,13060,13061,13062,13063],[113,114,115,133,134],
    [810,811,812,813,814,815,816,817,818,819,820],[43],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 921 (.fork 912 (.fork 910 (.fork 909 (.one 909 Edges.chunk00909) (.one 910
    Edges.chunk00910)) (.fork 911 (.one 911 Edges.chunk00911) (.one 912 Edges.chunk00912))) (.fork 916 (.fork 914
    (.one 914 Edges.chunk00914) (.one 916 Edges.chunk00916)) (.fork 918 (.one 918 Edges.chunk00918) (.one 921
    Edges.chunk00921)))) (.fork 1067 (.fork 923 (.fork 922 (.one 922 Edges.chunk00922) (.one 923 Edges.chunk00923))
    (.fork 925 (.one 925 Edges.chunk00925) (.one 1067 Edges.chunk01067))) (.fork 1069 (.fork 1068 (.one 1068
    Edges.chunk01068) (.one 1069 Edges.chunk01069)) (.fork 1070 (.one 1070 Edges.chunk01070) (.one 1071
    Edges.chunk01071)))))
  gauge := ChunkTree.get (.one 267 Gauges.chunk00267)
  start := ChunkTree.get (.fork 115 (.fork 114 (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 114
    OutputStarts.chunk00114)) (.one 115 OutputStarts.chunk00115)) (.fork 133 (.one 133 OutputStarts.chunk00133)
    (.one 134 OutputStarts.chunk00134)))
  out := ChunkTree.get (.fork 11910 (.fork 11854 (.fork 11828 (.fork 11818 (.fork 11813 (.fork 11810 (.fork 11809
    (.fork 11808 (.one 11808 Outputs.chunk11808) (.one 11809 Outputs.chunk11809)) (.one 11810 Outputs.chunk11810))
    (.fork 11812 (.fork 11811 (.one 11811 Outputs.chunk11811) (.one 11812 Outputs.chunk11812)) (.one 11813
    Outputs.chunk11813))) (.fork 11816 (.fork 11815 (.fork 11814 (.one 11814 Outputs.chunk11814) (.one 11815
    Outputs.chunk11815)) (.one 11816 Outputs.chunk11816)) (.fork 11817 (.one 11817 Outputs.chunk11817) (.one 11818
    Outputs.chunk11818)))) (.fork 11823 (.fork 11821 (.fork 11820 (.fork 11819 (.one 11819 Outputs.chunk11819)
    (.one 11820 Outputs.chunk11820)) (.one 11821 Outputs.chunk11821)) (.fork 11822 (.one 11822 Outputs.chunk11822)
    (.one 11823 Outputs.chunk11823))) (.fork 11826 (.fork 11825 (.fork 11824 (.one 11824 Outputs.chunk11824)
    (.one 11825 Outputs.chunk11825)) (.one 11826 Outputs.chunk11826)) (.fork 11827 (.one 11827 Outputs.chunk11827)
    (.one 11828 Outputs.chunk11828))))) (.fork 11844 (.fork 11839 (.fork 11837 (.fork 11836 (.fork 11829 (.one 11829
    Outputs.chunk11829) (.one 11836 Outputs.chunk11836)) (.one 11837 Outputs.chunk11837)) (.fork 11838 (.one 11838
    Outputs.chunk11838) (.one 11839 Outputs.chunk11839))) (.fork 11842 (.fork 11841 (.fork 11840 (.one 11840
    Outputs.chunk11840) (.one 11841 Outputs.chunk11841)) (.one 11842 Outputs.chunk11842)) (.fork 11843 (.one 11843
    Outputs.chunk11843) (.one 11844 Outputs.chunk11844)))) (.fork 11849 (.fork 11847 (.fork 11846 (.fork 11845
    (.one 11845 Outputs.chunk11845) (.one 11846 Outputs.chunk11846)) (.one 11847 Outputs.chunk11847)) (.fork 11848
    (.one 11848 Outputs.chunk11848) (.one 11849 Outputs.chunk11849))) (.fork 11852 (.fork 11851 (.fork 11850
    (.one 11850 Outputs.chunk11850) (.one 11851 Outputs.chunk11851)) (.one 11852 Outputs.chunk11852)) (.fork 11853
    (.one 11853 Outputs.chunk11853) (.one 11854 Outputs.chunk11854)))))) (.fork 11879 (.fork 11864 (.fork 11859
    (.fork 11857 (.fork 11856 (.fork 11855 (.one 11855 Outputs.chunk11855) (.one 11856 Outputs.chunk11856))
    (.one 11857 Outputs.chunk11857)) (.fork 11858 (.one 11858 Outputs.chunk11858) (.one 11859 Outputs.chunk11859)))
    (.fork 11862 (.fork 11861 (.fork 11860 (.one 11860 Outputs.chunk11860) (.one 11861 Outputs.chunk11861))
    (.one 11862 Outputs.chunk11862)) (.fork 11863 (.one 11863 Outputs.chunk11863) (.one 11864 Outputs.chunk11864))))
    (.fork 11874 (.fork 11867 (.fork 11866 (.fork 11865 (.one 11865 Outputs.chunk11865) (.one 11866
    Outputs.chunk11866)) (.one 11867 Outputs.chunk11867)) (.fork 11868 (.one 11868 Outputs.chunk11868) (.one 11874
    Outputs.chunk11874))) (.fork 11877 (.fork 11876 (.fork 11875 (.one 11875 Outputs.chunk11875) (.one 11876
    Outputs.chunk11876)) (.one 11877 Outputs.chunk11877)) (.fork 11878 (.one 11878 Outputs.chunk11878) (.one 11879
    Outputs.chunk11879))))) (.fork 11889 (.fork 11884 (.fork 11882 (.fork 11881 (.fork 11880 (.one 11880
    Outputs.chunk11880) (.one 11881 Outputs.chunk11881)) (.one 11882 Outputs.chunk11882)) (.fork 11883 (.one 11883
    Outputs.chunk11883) (.one 11884 Outputs.chunk11884))) (.fork 11887 (.fork 11886 (.fork 11885 (.one 11885
    Outputs.chunk11885) (.one 11886 Outputs.chunk11886)) (.one 11887 Outputs.chunk11887)) (.fork 11888 (.one 11888
    Outputs.chunk11888) (.one 11889 Outputs.chunk11889)))) (.fork 11899 (.fork 11897 (.fork 11896 (.fork 11890
    (.one 11890 Outputs.chunk11890) (.one 11896 Outputs.chunk11896)) (.one 11897 Outputs.chunk11897)) (.fork 11898
    (.one 11898 Outputs.chunk11898) (.one 11899 Outputs.chunk11899))) (.fork 11902 (.fork 11901 (.fork 11900
    (.one 11900 Outputs.chunk11900) (.one 11901 Outputs.chunk11901)) (.one 11902 Outputs.chunk11902)) (.fork 11903
    (.one 11903 Outputs.chunk11903) (.one 11910 Outputs.chunk11910))))))) (.fork 11962 (.fork 11942 (.fork 11932
    (.fork 11915 (.fork 11913 (.fork 11912 (.fork 11911 (.one 11911 Outputs.chunk11911) (.one 11912
    Outputs.chunk11912)) (.one 11913 Outputs.chunk11913)) (.fork 11914 (.one 11914 Outputs.chunk11914) (.one 11915
    Outputs.chunk11915))) (.fork 11930 (.fork 11929 (.fork 11916 (.one 11916 Outputs.chunk11916) (.one 11929
    Outputs.chunk11929)) (.one 11930 Outputs.chunk11930)) (.fork 11931 (.one 11931 Outputs.chunk11931) (.one 11932
    Outputs.chunk11932)))) (.fork 11937 (.fork 11935 (.fork 11934 (.fork 11933 (.one 11933 Outputs.chunk11933)
    (.one 11934 Outputs.chunk11934)) (.one 11935 Outputs.chunk11935)) (.fork 11936 (.one 11936 Outputs.chunk11936)
    (.one 11937 Outputs.chunk11937))) (.fork 11940 (.fork 11939 (.fork 11938 (.one 11938 Outputs.chunk11938)
    (.one 11939 Outputs.chunk11939)) (.one 11940 Outputs.chunk11940)) (.fork 11941 (.one 11941 Outputs.chunk11941)
    (.one 11942 Outputs.chunk11942))))) (.fork 11952 (.fork 11947 (.fork 11945 (.fork 11944 (.fork 11943 (.one 11943
    Outputs.chunk11943) (.one 11944 Outputs.chunk11944)) (.one 11945 Outputs.chunk11945)) (.fork 11946 (.one 11946
    Outputs.chunk11946) (.one 11947 Outputs.chunk11947))) (.fork 11950 (.fork 11949 (.fork 11948 (.one 11948
    Outputs.chunk11948) (.one 11949 Outputs.chunk11949)) (.one 11950 Outputs.chunk11950)) (.fork 11951 (.one 11951
    Outputs.chunk11951) (.one 11952 Outputs.chunk11952)))) (.fork 11957 (.fork 11955 (.fork 11954 (.fork 11953
    (.one 11953 Outputs.chunk11953) (.one 11954 Outputs.chunk11954)) (.one 11955 Outputs.chunk11955)) (.fork 11956
    (.one 11956 Outputs.chunk11956) (.one 11957 Outputs.chunk11957))) (.fork 11960 (.fork 11959 (.fork 11958
    (.one 11958 Outputs.chunk11958) (.one 11959 Outputs.chunk11959)) (.one 11960 Outputs.chunk11960)) (.fork 11961
    (.one 11961 Outputs.chunk11961) (.one 11962 Outputs.chunk11962)))))) (.fork 13043 (.fork 11984 (.fork 11967
    (.fork 11965 (.fork 11964 (.fork 11963 (.one 11963 Outputs.chunk11963) (.one 11964 Outputs.chunk11964))
    (.one 11965 Outputs.chunk11965)) (.fork 11966 (.one 11966 Outputs.chunk11966) (.one 11967 Outputs.chunk11967)))
    (.fork 11970 (.fork 11969 (.fork 11968 (.one 11968 Outputs.chunk11968) (.one 11969 Outputs.chunk11969))
    (.one 11970 Outputs.chunk11970)) (.fork 11971 (.one 11971 Outputs.chunk11971) (.one 11984 Outputs.chunk11984))))
    (.fork 13038 (.fork 11987 (.fork 11986 (.fork 11985 (.one 11985 Outputs.chunk11985) (.one 11986
    Outputs.chunk11986)) (.one 11987 Outputs.chunk11987)) (.fork 13037 (.one 13037 Outputs.chunk13037) (.one 13038
    Outputs.chunk13038))) (.fork 13041 (.fork 13040 (.fork 13039 (.one 13039 Outputs.chunk13039) (.one 13040
    Outputs.chunk13040)) (.one 13041 Outputs.chunk13041)) (.fork 13042 (.one 13042 Outputs.chunk13042) (.one 13043
    Outputs.chunk13043))))) (.fork 13053 (.fork 13048 (.fork 13046 (.fork 13045 (.fork 13044 (.one 13044
    Outputs.chunk13044) (.one 13045 Outputs.chunk13045)) (.one 13046 Outputs.chunk13046)) (.fork 13047 (.one 13047
    Outputs.chunk13047) (.one 13048 Outputs.chunk13048))) (.fork 13051 (.fork 13050 (.fork 13049 (.one 13049
    Outputs.chunk13049) (.one 13050 Outputs.chunk13050)) (.one 13051 Outputs.chunk13051)) (.fork 13052 (.one 13052
    Outputs.chunk13052) (.one 13053 Outputs.chunk13053)))) (.fork 13058 (.fork 13056 (.fork 13055 (.fork 13054
    (.one 13054 Outputs.chunk13054) (.one 13055 Outputs.chunk13055)) (.one 13056 Outputs.chunk13056)) (.fork 13057
    (.one 13057 Outputs.chunk13057) (.one 13058 Outputs.chunk13058))) (.fork 13061 (.fork 13060 (.fork 13059
    (.one 13059 Outputs.chunk13059) (.one 13060 Outputs.chunk13060)) (.one 13061 Outputs.chunk13061)) (.fork 13062
    (.one 13062 Outputs.chunk13062) (.one 13063 Outputs.chunk13063))))))))
  cstart := ChunkTree.get (.fork 115 (.fork 114 (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 114
    CopyStarts.chunk00114)) (.one 115 CopyStarts.chunk00115)) (.fork 133 (.one 133 CopyStarts.chunk00133) (.one 134
    CopyStarts.chunk00134)))
  copy := ChunkTree.get (.fork 815 (.fork 812 (.fork 811 (.fork 810 (.one 810 Copies.chunk00810) (.one 811
    Copies.chunk00811)) (.one 812 Copies.chunk00812)) (.fork 814 (.fork 813 (.one 813 Copies.chunk00813) (.one 814
    Copies.chunk00814)) (.one 815 Copies.chunk00815))) (.fork 818 (.fork 817 (.fork 816 (.one 816 Copies.chunk00816)
    (.one 817 Copies.chunk00817)) (.one 818 Copies.chunk00818)) (.fork 819 (.one 819 Copies.chunk00819) (.one 820
    Copies.chunk00820))))
  label := ChunkTree.get (.one 43 Labels.chunk00043)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 273408 to 273415. -/
theorem rows000 : run test 273408 8 = true := by decide +kernel
/-- Rows 273416 to 273423. -/
theorem rows001 : run test 273416 8 = true := by decide +kernel
/-- Rows 273424 to 273431. -/
theorem rows002 : run test 273424 8 = true := by decide +kernel
/-- Rows 273432 to 273439. -/
theorem rows003 : run test 273432 8 = true := by decide +kernel
/-- Rows 273440 to 273447. -/
theorem rows004 : run test 273440 8 = true := by decide +kernel
/-- Rows 273448 to 273455. -/
theorem rows005 : run test 273448 8 = true := by decide +kernel
/-- Rows 273456 to 273463. -/
theorem rows006 : run test 273456 8 = true := by decide +kernel
/-- Rows 273464 to 273471. -/
theorem rows007 : run test 273464 8 = true := by decide +kernel
/-- Rows 273472 to 273479. -/
theorem rows008 : run test 273472 8 = true := by decide +kernel
/-- Rows 273480 to 273487. -/
theorem rows009 : run test 273480 8 = true := by decide +kernel
/-- Rows 273488 to 273495. -/
theorem rows010 : run test 273488 8 = true := by decide +kernel
/-- Rows 273496 to 273503. -/
theorem rows011 : run test 273496 8 = true := by decide +kernel
/-- Rows 273504 to 273511. -/
theorem rows012 : run test 273504 8 = true := by decide +kernel
/-- Rows 273512 to 273519. -/
theorem rows013 : run test 273512 8 = true := by decide +kernel
/-- Rows 273520 to 273527. -/
theorem rows014 : run test 273520 8 = true := by decide +kernel
/-- Rows 273528 to 273535. -/
theorem rows015 : run test 273528 8 = true := by decide +kernel
/-- Rows 273536 to 273543. -/
theorem rows016 : run test 273536 8 = true := by decide +kernel
/-- Rows 273544 to 273551. -/
theorem rows017 : run test 273544 8 = true := by decide +kernel
/-- Rows 273552 to 273559. -/
theorem rows018 : run test 273552 8 = true := by decide +kernel
/-- Rows 273560 to 273567. -/
theorem rows019 : run test 273560 8 = true := by decide +kernel
/-- Rows 273568 to 273575. -/
theorem rows020 : run test 273568 8 = true := by decide +kernel
/-- Rows 273576 to 273583. -/
theorem rows021 : run test 273576 8 = true := by decide +kernel
/-- Rows 273584 to 273591. -/
theorem rows022 : run test 273584 8 = true := by decide +kernel
/-- Rows 273592 to 273599. -/
theorem rows023 : run test 273592 8 = true := by decide +kernel
/-- Rows 273600 to 273607. -/
theorem rows024 : run test 273600 8 = true := by decide +kernel
/-- Rows 273608 to 273615. -/
theorem rows025 : run test 273608 8 = true := by decide +kernel
/-- Rows 273616 to 273623. -/
theorem rows026 : run test 273616 8 = true := by decide +kernel
/-- Rows 273624 to 273631. -/
theorem rows027 : run test 273624 8 = true := by decide +kernel
/-- Rows 273632 to 273639. -/
theorem rows028 : run test 273632 8 = true := by decide +kernel
/-- Rows 273640 to 273647. -/
theorem rows029 : run test 273640 8 = true := by decide +kernel
/-- Rows 273648 to 273655. -/
theorem rows030 : run test 273648 8 = true := by decide +kernel
/-- Rows 273656 to 273663. -/
theorem rows031 : run test 273656 8 = true := by decide +kernel
/-- Rows 273664 to 273671. -/
theorem rows032 : run test 273664 8 = true := by decide +kernel
/-- Rows 273672 to 273679. -/
theorem rows033 : run test 273672 8 = true := by decide +kernel
/-- Rows 273680 to 273687. -/
theorem rows034 : run test 273680 8 = true := by decide +kernel
/-- Rows 273688 to 273695. -/
theorem rows035 : run test 273688 8 = true := by decide +kernel
/-- Rows 273696 to 273703. -/
theorem rows036 : run test 273696 8 = true := by decide +kernel
/-- Rows 273704 to 273711. -/
theorem rows037 : run test 273704 8 = true := by decide +kernel
/-- Rows 273712 to 273719. -/
theorem rows038 : run test 273712 8 = true := by decide +kernel
/-- Rows 273720 to 273727. -/
theorem rows039 : run test 273720 8 = true := by decide +kernel
/-- Rows 273728 to 273735. -/
theorem rows040 : run test 273728 8 = true := by decide +kernel
/-- Rows 273736 to 273743. -/
theorem rows041 : run test 273736 8 = true := by decide +kernel
/-- Rows 273744 to 273751. -/
theorem rows042 : run test 273744 8 = true := by decide +kernel
/-- Rows 273752 to 273759. -/
theorem rows043 : run test 273752 8 = true := by decide +kernel
/-- Rows 273760 to 273767. -/
theorem rows044 : run test 273760 8 = true := by decide +kernel
/-- Rows 273768 to 273775. -/
theorem rows045 : run test 273768 8 = true := by decide +kernel
/-- Rows 273776 to 273783. -/
theorem rows046 : run test 273776 8 = true := by decide +kernel
/-- Rows 273784 to 273791. -/
theorem rows047 : run test 273784 8 = true := by decide +kernel
/-- Rows 273792 to 273799. -/
theorem rows048 : run test 273792 8 = true := by decide +kernel
/-- Rows 273800 to 273807. -/
theorem rows049 : run test 273800 8 = true := by decide +kernel
/-- Rows 273808 to 273815. -/
theorem rows050 : run test 273808 8 = true := by decide +kernel
/-- Rows 273816 to 273823. -/
theorem rows051 : run test 273816 8 = true := by decide +kernel
/-- Rows 273824 to 273831. -/
theorem rows052 : run test 273824 8 = true := by decide +kernel
/-- Rows 273832 to 273839. -/
theorem rows053 : run test 273832 8 = true := by decide +kernel
/-- Rows 273840 to 273847. -/
theorem rows054 : run test 273840 8 = true := by decide +kernel
/-- Rows 273848 to 273855. -/
theorem rows055 : run test 273848 8 = true := by decide +kernel
/-- Rows 273856 to 273863. -/
theorem rows056 : run test 273856 8 = true := by decide +kernel
/-- Rows 273864 to 273871. -/
theorem rows057 : run test 273864 8 = true := by decide +kernel
/-- Rows 273872 to 273879. -/
theorem rows058 : run test 273872 8 = true := by decide +kernel
/-- Rows 273880 to 273887. -/
theorem rows059 : run test 273880 8 = true := by decide +kernel
/-- Rows 273888 to 273895. -/
theorem rows060 : run test 273888 8 = true := by decide +kernel
/-- Rows 273896 to 273903. -/
theorem rows061 : run test 273896 8 = true := by decide +kernel
/-- Rows 273904 to 273911. -/
theorem rows062 : run test 273904 8 = true := by decide +kernel
/-- Rows 273912 to 273919. -/
theorem rows063 : run test 273912 8 = true := by decide +kernel
/-- Rows 273920 to 273927. -/
theorem rows064 : run test 273920 8 = true := by decide +kernel
/-- Rows 273928 to 273935. -/
theorem rows065 : run test 273928 8 = true := by decide +kernel
/-- Rows 273936 to 273943. -/
theorem rows066 : run test 273936 8 = true := by decide +kernel
/-- Rows 273944 to 273951. -/
theorem rows067 : run test 273944 8 = true := by decide +kernel
/-- Rows 273952 to 273959. -/
theorem rows068 : run test 273952 8 = true := by decide +kernel
/-- Rows 273960 to 273967. -/
theorem rows069 : run test 273960 8 = true := by decide +kernel
/-- Rows 273968 to 273975. -/
theorem rows070 : run test 273968 8 = true := by decide +kernel
/-- Rows 273976 to 273983. -/
theorem rows071 : run test 273976 8 = true := by decide +kernel
/-- Rows 273984 to 273991. -/
theorem rows072 : run test 273984 8 = true := by decide +kernel
/-- Rows 273992 to 273999. -/
theorem rows073 : run test 273992 8 = true := by decide +kernel
/-- Rows 274000 to 274007. -/
theorem rows074 : run test 274000 8 = true := by decide +kernel
/-- Rows 274008 to 274015. -/
theorem rows075 : run test 274008 8 = true := by decide +kernel
/-- Rows 274016 to 274023. -/
theorem rows076 : run test 274016 8 = true := by decide +kernel
/-- Rows 274024 to 274031. -/
theorem rows077 : run test 274024 8 = true := by decide +kernel
/-- Rows 274032 to 274039. -/
theorem rows078 : run test 274032 8 = true := by decide +kernel
/-- Rows 274040 to 274047. -/
theorem rows079 : run test 274040 8 = true := by decide +kernel
/-- Rows 274048 to 274055. -/
theorem rows080 : run test 274048 8 = true := by decide +kernel
/-- Rows 274056 to 274063. -/
theorem rows081 : run test 274056 8 = true := by decide +kernel
/-- Rows 274064 to 274071. -/
theorem rows082 : run test 274064 8 = true := by decide +kernel
/-- Rows 274072 to 274079. -/
theorem rows083 : run test 274072 8 = true := by decide +kernel
/-- Rows 274080 to 274087. -/
theorem rows084 : run test 274080 8 = true := by decide +kernel
/-- Rows 274088 to 274095. -/
theorem rows085 : run test 274088 8 = true := by decide +kernel
/-- Rows 274096 to 274103. -/
theorem rows086 : run test 274096 8 = true := by decide +kernel
/-- Rows 274104 to 274111. -/
theorem rows087 : run test 274104 8 = true := by decide +kernel
/-- Rows 274112 to 274119. -/
theorem rows088 : run test 274112 8 = true := by decide +kernel
/-- Rows 274120 to 274127. -/
theorem rows089 : run test 274120 8 = true := by decide +kernel
/-- Rows 274128 to 274135. -/
theorem rows090 : run test 274128 8 = true := by decide +kernel
/-- Rows 274136 to 274143. -/
theorem rows091 : run test 274136 8 = true := by decide +kernel
/-- Rows 274144 to 274151. -/
theorem rows092 : run test 274144 8 = true := by decide +kernel
/-- Rows 274152 to 274159. -/
theorem rows093 : run test 274152 8 = true := by decide +kernel
/-- Rows 274160 to 274167. -/
theorem rows094 : run test 274160 8 = true := by decide +kernel
/-- Rows 274168 to 274175. -/
theorem rows095 : run test 274168 8 = true := by decide +kernel
/-- Rows 274176 to 274183. -/
theorem rows096 : run test 274176 8 = true := by decide +kernel
/-- Rows 274184 to 274191. -/
theorem rows097 : run test 274184 8 = true := by decide +kernel
/-- Rows 274192 to 274199. -/
theorem rows098 : run test 274192 8 = true := by decide +kernel
/-- Rows 274200 to 274207. -/
theorem rows099 : run test 274200 8 = true := by decide +kernel
/-- Rows 274208 to 274215. -/
theorem rows100 : run test 274208 8 = true := by decide +kernel
/-- Rows 274216 to 274223. -/
theorem rows101 : run test 274216 8 = true := by decide +kernel
/-- Rows 274224 to 274231. -/
theorem rows102 : run test 274224 8 = true := by decide +kernel
/-- Rows 274232 to 274239. -/
theorem rows103 : run test 274232 8 = true := by decide +kernel
/-- Rows 274240 to 274247. -/
theorem rows104 : run test 274240 8 = true := by decide +kernel
/-- Rows 274248 to 274255. -/
theorem rows105 : run test 274248 8 = true := by decide +kernel
/-- Rows 274256 to 274263. -/
theorem rows106 : run test 274256 8 = true := by decide +kernel
/-- Rows 274264 to 274271. -/
theorem rows107 : run test 274264 8 = true := by decide +kernel
/-- Rows 274272 to 274279. -/
theorem rows108 : run test 274272 8 = true := by decide +kernel
/-- Rows 274280 to 274287. -/
theorem rows109 : run test 274280 8 = true := by decide +kernel
/-- Rows 274288 to 274295. -/
theorem rows110 : run test 274288 8 = true := by decide +kernel
/-- Rows 274296 to 274303. -/
theorem rows111 : run test 274296 8 = true := by decide +kernel
/-- Rows 274304 to 274311. -/
theorem rows112 : run test 274304 8 = true := by decide +kernel
/-- Rows 274312 to 274319. -/
theorem rows113 : run test 274312 8 = true := by decide +kernel
/-- Rows 274320 to 274327. -/
theorem rows114 : run test 274320 8 = true := by decide +kernel
/-- Rows 274328 to 274335. -/
theorem rows115 : run test 274328 8 = true := by decide +kernel
/-- Rows 274336 to 274343. -/
theorem rows116 : run test 274336 8 = true := by decide +kernel
/-- Rows 274344 to 274351. -/
theorem rows117 : run test 274344 8 = true := by decide +kernel
/-- Rows 274352 to 274359. -/
theorem rows118 : run test 274352 8 = true := by decide +kernel
/-- Rows 274360 to 274367. -/
theorem rows119 : run test 274360 8 = true := by decide +kernel
/-- Rows 274368 to 274375. -/
theorem rows120 : run test 274368 8 = true := by decide +kernel
/-- Rows 274376 to 274383. -/
theorem rows121 : run test 274376 8 = true := by decide +kernel
/-- Rows 274384 to 274391. -/
theorem rows122 : run test 274384 8 = true := by decide +kernel
/-- Rows 274392 to 274399. -/
theorem rows123 : run test 274392 8 = true := by decide +kernel
/-- Rows 274400 to 274407. -/
theorem rows124 : run test 274400 8 = true := by decide +kernel
/-- Rows 274408 to 274415. -/
theorem rows125 : run test 274408 8 = true := by decide +kernel
/-- Rows 274416 to 274423. -/
theorem rows126 : run test 274416 8 = true := by decide +kernel
/-- Rows 274424 to 274431. -/
theorem rows127 : run test 274424 8 = true := by decide +kernel

/-- Rows 273408 to 273535 pass. -/
theorem upto0016 : Upto test 273408 128 :=
  Upto.nil (p := test) (a := 273408) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 273408 to 273663 pass. -/
theorem upto0032 : Upto test 273408 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 273408 to 273791 pass. -/
theorem upto0048 : Upto test 273408 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 273408 to 273919 pass. -/
theorem upto0064 : Upto test 273408 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 273408 to 274047 pass. -/
theorem upto0080 : Upto test 273408 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 273408 to 274175 pass. -/
theorem upto0096 : Upto test 273408 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 273408 to 274303 pass. -/
theorem upto0112 : Upto test 273408 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 273408 to 274431 pass. -/
theorem rows : Upto test 273408 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part267

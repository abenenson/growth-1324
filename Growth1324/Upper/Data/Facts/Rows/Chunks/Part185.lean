import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129

/-! Rows 189440 to 190463 of the row test, window 185 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part185` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part185
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[418,419,420,424,425,426,736,737,738,739,740,741,742,743],[185],[52,
    53,92,93],[5804,5805,5806,5807,5808,5809,5810,5811,5812,5813,5814,5815,5816,5817,5818,5819,5820,5821,5822,5823,
    5824,5825,5826,5827,5828,5829,5830,5831,5832,5833,5834,5835,5836,5837,5838,5839,5842,5843,5844,5845,5846,5847,
    5848,5849,5850,5896,5897,5900,5903,5904,5905,5906,5907,5908,5909,5910,5911,5913,5914,5915,5916,5917,5918,5919,
    5920,5922,5923,5924,5925,5926,5927,5928,5929,5930,5931,5932,5933,5934,5935,5936,5937,5938,5939,5940,5941,5942,
    5943,10008,10009,10010,10011,10012,10013,10015,10016,10035,10036,10037,10038,10039,10040,10042,10043,10045,10046,
    10047,10048,10049,10050,10051,10052,10053,10054,10055,10056,10057,10058,10059,10060,10061,10062,10063,10064,10065,
    10066,10067,10068,10069,10070,10071,10072,10073,10074,10075,10076,10077,10078,10079,10080,10081,10082,10083,10084,
    10085,10086,10087,10088,10089,10090,10091,10092,10093,10094,10095,10096,10097,10098,10099,10100,10101,10102,10103,
    10104,10105,10106,10107,10108,10109,10110,10111,10112,10113,10114,10115,10116,10117,10118,10119,10120,10121,10122,
    10123,10124,10125,10126,10127],[52,53,92,93],[499,503,504,506,507,508,509,705,706,707,710,711,712,713,714,715,
    716],[30],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 736 (.fork 424 (.fork 419 (.fork 418 (.one 418 Edges.chunk00418) (.one 419
    Edges.chunk00419)) (.fork 420 (.one 420 Edges.chunk00420) (.one 424 Edges.chunk00424))) (.fork 426 (.fork 425
    (.one 425 Edges.chunk00425) (.one 426 Edges.chunk00426)) (.one 736 Edges.chunk00736))) (.fork 740 (.fork 738
    (.fork 737 (.one 737 Edges.chunk00737) (.one 738 Edges.chunk00738)) (.fork 739 (.one 739 Edges.chunk00739)
    (.one 740 Edges.chunk00740))) (.fork 742 (.fork 741 (.one 741 Edges.chunk00741) (.one 742 Edges.chunk00742))
    (.one 743 Edges.chunk00743))))
  gauge := ChunkTree.get (.one 185 Gauges.chunk00185)
  start := ChunkTree.get (.fork 53 (.fork 52 (.one 52 OutputStarts.chunk00052) (.one 53 OutputStarts.chunk00053))
    (.fork 92 (.one 92 OutputStarts.chunk00092) (.one 93 OutputStarts.chunk00093)))
  out := ChunkTree.get (.fork 10013 (.fork 5897 (.fork 5827 (.fork 5815 (.fork 5809 (.fork 5806 (.fork 5805
    (.fork 5804 (.one 5804 Outputs.chunk05804) (.one 5805 Outputs.chunk05805)) (.one 5806 Outputs.chunk05806))
    (.fork 5808 (.fork 5807 (.one 5807 Outputs.chunk05807) (.one 5808 Outputs.chunk05808)) (.one 5809
    Outputs.chunk05809))) (.fork 5812 (.fork 5811 (.fork 5810 (.one 5810 Outputs.chunk05810) (.one 5811
    Outputs.chunk05811)) (.one 5812 Outputs.chunk05812)) (.fork 5814 (.fork 5813 (.one 5813 Outputs.chunk05813)
    (.one 5814 Outputs.chunk05814)) (.one 5815 Outputs.chunk05815)))) (.fork 5821 (.fork 5818 (.fork 5817 (.fork 5816
    (.one 5816 Outputs.chunk05816) (.one 5817 Outputs.chunk05817)) (.one 5818 Outputs.chunk05818)) (.fork 5820
    (.fork 5819 (.one 5819 Outputs.chunk05819) (.one 5820 Outputs.chunk05820)) (.one 5821 Outputs.chunk05821)))
    (.fork 5824 (.fork 5823 (.fork 5822 (.one 5822 Outputs.chunk05822) (.one 5823 Outputs.chunk05823)) (.one 5824
    Outputs.chunk05824)) (.fork 5826 (.fork 5825 (.one 5825 Outputs.chunk05825) (.one 5826 Outputs.chunk05826))
    (.one 5827 Outputs.chunk05827))))) (.fork 5839 (.fork 5833 (.fork 5830 (.fork 5829 (.fork 5828 (.one 5828
    Outputs.chunk05828) (.one 5829 Outputs.chunk05829)) (.one 5830 Outputs.chunk05830)) (.fork 5832 (.fork 5831
    (.one 5831 Outputs.chunk05831) (.one 5832 Outputs.chunk05832)) (.one 5833 Outputs.chunk05833))) (.fork 5836
    (.fork 5835 (.fork 5834 (.one 5834 Outputs.chunk05834) (.one 5835 Outputs.chunk05835)) (.one 5836
    Outputs.chunk05836)) (.fork 5838 (.fork 5837 (.one 5837 Outputs.chunk05837) (.one 5838 Outputs.chunk05838))
    (.one 5839 Outputs.chunk05839)))) (.fork 5847 (.fork 5844 (.fork 5843 (.fork 5842 (.one 5842 Outputs.chunk05842)
    (.one 5843 Outputs.chunk05843)) (.one 5844 Outputs.chunk05844)) (.fork 5846 (.fork 5845 (.one 5845
    Outputs.chunk05845) (.one 5846 Outputs.chunk05846)) (.one 5847 Outputs.chunk05847))) (.fork 5850 (.fork 5849
    (.fork 5848 (.one 5848 Outputs.chunk05848) (.one 5849 Outputs.chunk05849)) (.one 5850 Outputs.chunk05850))
    (.fork 5896 (.one 5896 Outputs.chunk05896) (.one 5897 Outputs.chunk05897)))))) (.fork 5926 (.fork 5914
    (.fork 5907 (.fork 5904 (.fork 5903 (.fork 5900 (.one 5900 Outputs.chunk05900) (.one 5903 Outputs.chunk05903))
    (.one 5904 Outputs.chunk05904)) (.fork 5906 (.fork 5905 (.one 5905 Outputs.chunk05905) (.one 5906
    Outputs.chunk05906)) (.one 5907 Outputs.chunk05907))) (.fork 5910 (.fork 5909 (.fork 5908 (.one 5908
    Outputs.chunk05908) (.one 5909 Outputs.chunk05909)) (.one 5910 Outputs.chunk05910)) (.fork 5913 (.fork 5911
    (.one 5911 Outputs.chunk05911) (.one 5913 Outputs.chunk05913)) (.one 5914 Outputs.chunk05914)))) (.fork 5920
    (.fork 5917 (.fork 5916 (.fork 5915 (.one 5915 Outputs.chunk05915) (.one 5916 Outputs.chunk05916)) (.one 5917
    Outputs.chunk05917)) (.fork 5919 (.fork 5918 (.one 5918 Outputs.chunk05918) (.one 5919 Outputs.chunk05919))
    (.one 5920 Outputs.chunk05920))) (.fork 5924 (.fork 5923 (.fork 5922 (.one 5922 Outputs.chunk05922) (.one 5923
    Outputs.chunk05923)) (.one 5924 Outputs.chunk05924)) (.fork 5925 (.one 5925 Outputs.chunk05925) (.one 5926
    Outputs.chunk05926))))) (.fork 5938 (.fork 5932 (.fork 5929 (.fork 5928 (.fork 5927 (.one 5927
    Outputs.chunk05927) (.one 5928 Outputs.chunk05928)) (.one 5929 Outputs.chunk05929)) (.fork 5931 (.fork 5930
    (.one 5930 Outputs.chunk05930) (.one 5931 Outputs.chunk05931)) (.one 5932 Outputs.chunk05932))) (.fork 5935
    (.fork 5934 (.fork 5933 (.one 5933 Outputs.chunk05933) (.one 5934 Outputs.chunk05934)) (.one 5935
    Outputs.chunk05935)) (.fork 5937 (.fork 5936 (.one 5936 Outputs.chunk05936) (.one 5937 Outputs.chunk05937))
    (.one 5938 Outputs.chunk05938)))) (.fork 10008 (.fork 5941 (.fork 5940 (.fork 5939 (.one 5939 Outputs.chunk05939)
    (.one 5940 Outputs.chunk05940)) (.one 5941 Outputs.chunk05941)) (.fork 5943 (.fork 5942 (.one 5942
    Outputs.chunk05942) (.one 5943 Outputs.chunk05943)) (.one 10008 Outputs.chunk10008))) (.fork 10011 (.fork 10010
    (.fork 10009 (.one 10009 Outputs.chunk10009) (.one 10010 Outputs.chunk10010)) (.one 10011 Outputs.chunk10011))
    (.fork 10012 (.one 10012 Outputs.chunk10012) (.one 10013 Outputs.chunk10013))))))) (.fork 10081 (.fork 10058
    (.fork 10046 (.fork 10038 (.fork 10035 (.fork 10016 (.fork 10015 (.one 10015 Outputs.chunk10015) (.one 10016
    Outputs.chunk10016)) (.one 10035 Outputs.chunk10035)) (.fork 10037 (.fork 10036 (.one 10036 Outputs.chunk10036)
    (.one 10037 Outputs.chunk10037)) (.one 10038 Outputs.chunk10038))) (.fork 10042 (.fork 10040 (.fork 10039
    (.one 10039 Outputs.chunk10039) (.one 10040 Outputs.chunk10040)) (.one 10042 Outputs.chunk10042)) (.fork 10045
    (.fork 10043 (.one 10043 Outputs.chunk10043) (.one 10045 Outputs.chunk10045)) (.one 10046 Outputs.chunk10046))))
    (.fork 10052 (.fork 10049 (.fork 10048 (.fork 10047 (.one 10047 Outputs.chunk10047) (.one 10048
    Outputs.chunk10048)) (.one 10049 Outputs.chunk10049)) (.fork 10051 (.fork 10050 (.one 10050 Outputs.chunk10050)
    (.one 10051 Outputs.chunk10051)) (.one 10052 Outputs.chunk10052))) (.fork 10055 (.fork 10054 (.fork 10053
    (.one 10053 Outputs.chunk10053) (.one 10054 Outputs.chunk10054)) (.one 10055 Outputs.chunk10055)) (.fork 10057
    (.fork 10056 (.one 10056 Outputs.chunk10056) (.one 10057 Outputs.chunk10057)) (.one 10058 Outputs.chunk10058)))))
    (.fork 10070 (.fork 10064 (.fork 10061 (.fork 10060 (.fork 10059 (.one 10059 Outputs.chunk10059) (.one 10060
    Outputs.chunk10060)) (.one 10061 Outputs.chunk10061)) (.fork 10063 (.fork 10062 (.one 10062 Outputs.chunk10062)
    (.one 10063 Outputs.chunk10063)) (.one 10064 Outputs.chunk10064))) (.fork 10067 (.fork 10066 (.fork 10065
    (.one 10065 Outputs.chunk10065) (.one 10066 Outputs.chunk10066)) (.one 10067 Outputs.chunk10067)) (.fork 10069
    (.fork 10068 (.one 10068 Outputs.chunk10068) (.one 10069 Outputs.chunk10069)) (.one 10070 Outputs.chunk10070))))
    (.fork 10076 (.fork 10073 (.fork 10072 (.fork 10071 (.one 10071 Outputs.chunk10071) (.one 10072
    Outputs.chunk10072)) (.one 10073 Outputs.chunk10073)) (.fork 10075 (.fork 10074 (.one 10074 Outputs.chunk10074)
    (.one 10075 Outputs.chunk10075)) (.one 10076 Outputs.chunk10076))) (.fork 10079 (.fork 10078 (.fork 10077
    (.one 10077 Outputs.chunk10077) (.one 10078 Outputs.chunk10078)) (.one 10079 Outputs.chunk10079)) (.fork 10080
    (.one 10080 Outputs.chunk10080) (.one 10081 Outputs.chunk10081)))))) (.fork 10104 (.fork 10093 (.fork 10087
    (.fork 10084 (.fork 10083 (.fork 10082 (.one 10082 Outputs.chunk10082) (.one 10083 Outputs.chunk10083))
    (.one 10084 Outputs.chunk10084)) (.fork 10086 (.fork 10085 (.one 10085 Outputs.chunk10085) (.one 10086
    Outputs.chunk10086)) (.one 10087 Outputs.chunk10087))) (.fork 10090 (.fork 10089 (.fork 10088 (.one 10088
    Outputs.chunk10088) (.one 10089 Outputs.chunk10089)) (.one 10090 Outputs.chunk10090)) (.fork 10092 (.fork 10091
    (.one 10091 Outputs.chunk10091) (.one 10092 Outputs.chunk10092)) (.one 10093 Outputs.chunk10093)))) (.fork 10099
    (.fork 10096 (.fork 10095 (.fork 10094 (.one 10094 Outputs.chunk10094) (.one 10095 Outputs.chunk10095))
    (.one 10096 Outputs.chunk10096)) (.fork 10098 (.fork 10097 (.one 10097 Outputs.chunk10097) (.one 10098
    Outputs.chunk10098)) (.one 10099 Outputs.chunk10099))) (.fork 10102 (.fork 10101 (.fork 10100 (.one 10100
    Outputs.chunk10100) (.one 10101 Outputs.chunk10101)) (.one 10102 Outputs.chunk10102)) (.fork 10103 (.one 10103
    Outputs.chunk10103) (.one 10104 Outputs.chunk10104))))) (.fork 10116 (.fork 10110 (.fork 10107 (.fork 10106
    (.fork 10105 (.one 10105 Outputs.chunk10105) (.one 10106 Outputs.chunk10106)) (.one 10107 Outputs.chunk10107))
    (.fork 10109 (.fork 10108 (.one 10108 Outputs.chunk10108) (.one 10109 Outputs.chunk10109)) (.one 10110
    Outputs.chunk10110))) (.fork 10113 (.fork 10112 (.fork 10111 (.one 10111 Outputs.chunk10111) (.one 10112
    Outputs.chunk10112)) (.one 10113 Outputs.chunk10113)) (.fork 10115 (.fork 10114 (.one 10114 Outputs.chunk10114)
    (.one 10115 Outputs.chunk10115)) (.one 10116 Outputs.chunk10116)))) (.fork 10122 (.fork 10119 (.fork 10118
    (.fork 10117 (.one 10117 Outputs.chunk10117) (.one 10118 Outputs.chunk10118)) (.one 10119 Outputs.chunk10119))
    (.fork 10121 (.fork 10120 (.one 10120 Outputs.chunk10120) (.one 10121 Outputs.chunk10121)) (.one 10122
    Outputs.chunk10122))) (.fork 10125 (.fork 10124 (.fork 10123 (.one 10123 Outputs.chunk10123) (.one 10124
    Outputs.chunk10124)) (.one 10125 Outputs.chunk10125)) (.fork 10126 (.one 10126 Outputs.chunk10126) (.one 10127
    Outputs.chunk10127))))))))
  cstart := ChunkTree.get (.fork 53 (.fork 52 (.one 52 CopyStarts.chunk00052) (.one 53 CopyStarts.chunk00053))
    (.fork 92 (.one 92 CopyStarts.chunk00092) (.one 93 CopyStarts.chunk00093)))
  copy := ChunkTree.get (.fork 706 (.fork 507 (.fork 504 (.fork 503 (.fork 499 (.one 499 Copies.chunk00499) (.one 503
    Copies.chunk00503)) (.one 504 Copies.chunk00504)) (.fork 506 (.one 506 Copies.chunk00506) (.one 507
    Copies.chunk00507))) (.fork 509 (.fork 508 (.one 508 Copies.chunk00508) (.one 509 Copies.chunk00509)) (.fork 705
    (.one 705 Copies.chunk00705) (.one 706 Copies.chunk00706)))) (.fork 712 (.fork 710 (.fork 707 (.one 707
    Copies.chunk00707) (.one 710 Copies.chunk00710)) (.fork 711 (.one 711 Copies.chunk00711) (.one 712
    Copies.chunk00712))) (.fork 714 (.fork 713 (.one 713 Copies.chunk00713) (.one 714 Copies.chunk00714)) (.fork 715
    (.one 715 Copies.chunk00715) (.one 716 Copies.chunk00716)))))
  label := ChunkTree.get (.one 30 Labels.chunk00030)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 189440 to 189447. -/
theorem rows000 : run test 189440 8 = true := by decide +kernel
/-- Rows 189448 to 189455. -/
theorem rows001 : run test 189448 8 = true := by decide +kernel
/-- Rows 189456 to 189463. -/
theorem rows002 : run test 189456 8 = true := by decide +kernel
/-- Rows 189464 to 189471. -/
theorem rows003 : run test 189464 8 = true := by decide +kernel
/-- Rows 189472 to 189479. -/
theorem rows004 : run test 189472 8 = true := by decide +kernel
/-- Rows 189480 to 189487. -/
theorem rows005 : run test 189480 8 = true := by decide +kernel
/-- Rows 189488 to 189495. -/
theorem rows006 : run test 189488 8 = true := by decide +kernel
/-- Rows 189496 to 189503. -/
theorem rows007 : run test 189496 8 = true := by decide +kernel
/-- Rows 189504 to 189511. -/
theorem rows008 : run test 189504 8 = true := by decide +kernel
/-- Rows 189512 to 189519. -/
theorem rows009 : run test 189512 8 = true := by decide +kernel
/-- Rows 189520 to 189527. -/
theorem rows010 : run test 189520 8 = true := by decide +kernel
/-- Rows 189528 to 189535. -/
theorem rows011 : run test 189528 8 = true := by decide +kernel
/-- Rows 189536 to 189543. -/
theorem rows012 : run test 189536 8 = true := by decide +kernel
/-- Rows 189544 to 189551. -/
theorem rows013 : run test 189544 8 = true := by decide +kernel
/-- Rows 189552 to 189559. -/
theorem rows014 : run test 189552 8 = true := by decide +kernel
/-- Rows 189560 to 189567. -/
theorem rows015 : run test 189560 8 = true := by decide +kernel
/-- Rows 189568 to 189575. -/
theorem rows016 : run test 189568 8 = true := by decide +kernel
/-- Rows 189576 to 189583. -/
theorem rows017 : run test 189576 8 = true := by decide +kernel
/-- Rows 189584 to 189591. -/
theorem rows018 : run test 189584 8 = true := by decide +kernel
/-- Rows 189592 to 189599. -/
theorem rows019 : run test 189592 8 = true := by decide +kernel
/-- Rows 189600 to 189607. -/
theorem rows020 : run test 189600 8 = true := by decide +kernel
/-- Rows 189608 to 189615. -/
theorem rows021 : run test 189608 8 = true := by decide +kernel
/-- Rows 189616 to 189623. -/
theorem rows022 : run test 189616 8 = true := by decide +kernel
/-- Rows 189624 to 189631. -/
theorem rows023 : run test 189624 8 = true := by decide +kernel
/-- Rows 189632 to 189639. -/
theorem rows024 : run test 189632 8 = true := by decide +kernel
/-- Rows 189640 to 189647. -/
theorem rows025 : run test 189640 8 = true := by decide +kernel
/-- Rows 189648 to 189655. -/
theorem rows026 : run test 189648 8 = true := by decide +kernel
/-- Rows 189656 to 189663. -/
theorem rows027 : run test 189656 8 = true := by decide +kernel
/-- Rows 189664 to 189671. -/
theorem rows028 : run test 189664 8 = true := by decide +kernel
/-- Rows 189672 to 189679. -/
theorem rows029 : run test 189672 8 = true := by decide +kernel
/-- Rows 189680 to 189687. -/
theorem rows030 : run test 189680 8 = true := by decide +kernel
/-- Rows 189688 to 189695. -/
theorem rows031 : run test 189688 8 = true := by decide +kernel
/-- Rows 189696 to 189703. -/
theorem rows032 : run test 189696 8 = true := by decide +kernel
/-- Rows 189704 to 189711. -/
theorem rows033 : run test 189704 8 = true := by decide +kernel
/-- Rows 189712 to 189719. -/
theorem rows034 : run test 189712 8 = true := by decide +kernel
/-- Rows 189720 to 189727. -/
theorem rows035 : run test 189720 8 = true := by decide +kernel
/-- Rows 189728 to 189735. -/
theorem rows036 : run test 189728 8 = true := by decide +kernel
/-- Rows 189736 to 189743. -/
theorem rows037 : run test 189736 8 = true := by decide +kernel
/-- Rows 189744 to 189751. -/
theorem rows038 : run test 189744 8 = true := by decide +kernel
/-- Rows 189752 to 189759. -/
theorem rows039 : run test 189752 8 = true := by decide +kernel
/-- Rows 189760 to 189767. -/
theorem rows040 : run test 189760 8 = true := by decide +kernel
/-- Rows 189768 to 189775. -/
theorem rows041 : run test 189768 8 = true := by decide +kernel
/-- Rows 189776 to 189783. -/
theorem rows042 : run test 189776 8 = true := by decide +kernel
/-- Rows 189784 to 189791. -/
theorem rows043 : run test 189784 8 = true := by decide +kernel
/-- Rows 189792 to 189799. -/
theorem rows044 : run test 189792 8 = true := by decide +kernel
/-- Rows 189800 to 189807. -/
theorem rows045 : run test 189800 8 = true := by decide +kernel
/-- Rows 189808 to 189815. -/
theorem rows046 : run test 189808 8 = true := by decide +kernel
/-- Rows 189816 to 189823. -/
theorem rows047 : run test 189816 8 = true := by decide +kernel
/-- Rows 189824 to 189831. -/
theorem rows048 : run test 189824 8 = true := by decide +kernel
/-- Rows 189832 to 189839. -/
theorem rows049 : run test 189832 8 = true := by decide +kernel
/-- Rows 189840 to 189847. -/
theorem rows050 : run test 189840 8 = true := by decide +kernel
/-- Rows 189848 to 189855. -/
theorem rows051 : run test 189848 8 = true := by decide +kernel
/-- Rows 189856 to 189863. -/
theorem rows052 : run test 189856 8 = true := by decide +kernel
/-- Rows 189864 to 189871. -/
theorem rows053 : run test 189864 8 = true := by decide +kernel
/-- Rows 189872 to 189879. -/
theorem rows054 : run test 189872 8 = true := by decide +kernel
/-- Rows 189880 to 189887. -/
theorem rows055 : run test 189880 8 = true := by decide +kernel
/-- Rows 189888 to 189895. -/
theorem rows056 : run test 189888 8 = true := by decide +kernel
/-- Rows 189896 to 189903. -/
theorem rows057 : run test 189896 8 = true := by decide +kernel
/-- Rows 189904 to 189911. -/
theorem rows058 : run test 189904 8 = true := by decide +kernel
/-- Rows 189912 to 189919. -/
theorem rows059 : run test 189912 8 = true := by decide +kernel
/-- Rows 189920 to 189927. -/
theorem rows060 : run test 189920 8 = true := by decide +kernel
/-- Rows 189928 to 189935. -/
theorem rows061 : run test 189928 8 = true := by decide +kernel
/-- Rows 189936 to 189943. -/
theorem rows062 : run test 189936 8 = true := by decide +kernel
/-- Rows 189944 to 189951. -/
theorem rows063 : run test 189944 8 = true := by decide +kernel
/-- Rows 189952 to 189959. -/
theorem rows064 : run test 189952 8 = true := by decide +kernel
/-- Rows 189960 to 189967. -/
theorem rows065 : run test 189960 8 = true := by decide +kernel
/-- Rows 189968 to 189975. -/
theorem rows066 : run test 189968 8 = true := by decide +kernel
/-- Rows 189976 to 189983. -/
theorem rows067 : run test 189976 8 = true := by decide +kernel
/-- Rows 189984 to 189991. -/
theorem rows068 : run test 189984 8 = true := by decide +kernel
/-- Rows 189992 to 189999. -/
theorem rows069 : run test 189992 8 = true := by decide +kernel
/-- Rows 190000 to 190007. -/
theorem rows070 : run test 190000 8 = true := by decide +kernel
/-- Rows 190008 to 190015. -/
theorem rows071 : run test 190008 8 = true := by decide +kernel
/-- Rows 190016 to 190023. -/
theorem rows072 : run test 190016 8 = true := by decide +kernel
/-- Rows 190024 to 190031. -/
theorem rows073 : run test 190024 8 = true := by decide +kernel
/-- Rows 190032 to 190039. -/
theorem rows074 : run test 190032 8 = true := by decide +kernel
/-- Rows 190040 to 190047. -/
theorem rows075 : run test 190040 8 = true := by decide +kernel
/-- Rows 190048 to 190055. -/
theorem rows076 : run test 190048 8 = true := by decide +kernel
/-- Rows 190056 to 190063. -/
theorem rows077 : run test 190056 8 = true := by decide +kernel
/-- Rows 190064 to 190071. -/
theorem rows078 : run test 190064 8 = true := by decide +kernel
/-- Rows 190072 to 190079. -/
theorem rows079 : run test 190072 8 = true := by decide +kernel
/-- Rows 190080 to 190087. -/
theorem rows080 : run test 190080 8 = true := by decide +kernel
/-- Rows 190088 to 190095. -/
theorem rows081 : run test 190088 8 = true := by decide +kernel
/-- Rows 190096 to 190103. -/
theorem rows082 : run test 190096 8 = true := by decide +kernel
/-- Rows 190104 to 190111. -/
theorem rows083 : run test 190104 8 = true := by decide +kernel
/-- Rows 190112 to 190119. -/
theorem rows084 : run test 190112 8 = true := by decide +kernel
/-- Rows 190120 to 190127. -/
theorem rows085 : run test 190120 8 = true := by decide +kernel
/-- Rows 190128 to 190135. -/
theorem rows086 : run test 190128 8 = true := by decide +kernel
/-- Rows 190136 to 190143. -/
theorem rows087 : run test 190136 8 = true := by decide +kernel
/-- Rows 190144 to 190151. -/
theorem rows088 : run test 190144 8 = true := by decide +kernel
/-- Rows 190152 to 190159. -/
theorem rows089 : run test 190152 8 = true := by decide +kernel
/-- Rows 190160 to 190167. -/
theorem rows090 : run test 190160 8 = true := by decide +kernel
/-- Rows 190168 to 190175. -/
theorem rows091 : run test 190168 8 = true := by decide +kernel
/-- Rows 190176 to 190183. -/
theorem rows092 : run test 190176 8 = true := by decide +kernel
/-- Rows 190184 to 190191. -/
theorem rows093 : run test 190184 8 = true := by decide +kernel
/-- Rows 190192 to 190199. -/
theorem rows094 : run test 190192 8 = true := by decide +kernel
/-- Rows 190200 to 190207. -/
theorem rows095 : run test 190200 8 = true := by decide +kernel
/-- Rows 190208 to 190215. -/
theorem rows096 : run test 190208 8 = true := by decide +kernel
/-- Rows 190216 to 190223. -/
theorem rows097 : run test 190216 8 = true := by decide +kernel
/-- Rows 190224 to 190231. -/
theorem rows098 : run test 190224 8 = true := by decide +kernel
/-- Rows 190232 to 190239. -/
theorem rows099 : run test 190232 8 = true := by decide +kernel
/-- Rows 190240 to 190247. -/
theorem rows100 : run test 190240 8 = true := by decide +kernel
/-- Rows 190248 to 190255. -/
theorem rows101 : run test 190248 8 = true := by decide +kernel
/-- Rows 190256 to 190263. -/
theorem rows102 : run test 190256 8 = true := by decide +kernel
/-- Rows 190264 to 190271. -/
theorem rows103 : run test 190264 8 = true := by decide +kernel
/-- Rows 190272 to 190279. -/
theorem rows104 : run test 190272 8 = true := by decide +kernel
/-- Rows 190280 to 190287. -/
theorem rows105 : run test 190280 8 = true := by decide +kernel
/-- Rows 190288 to 190295. -/
theorem rows106 : run test 190288 8 = true := by decide +kernel
/-- Rows 190296 to 190303. -/
theorem rows107 : run test 190296 8 = true := by decide +kernel
/-- Rows 190304 to 190311. -/
theorem rows108 : run test 190304 8 = true := by decide +kernel
/-- Rows 190312 to 190319. -/
theorem rows109 : run test 190312 8 = true := by decide +kernel
/-- Rows 190320 to 190327. -/
theorem rows110 : run test 190320 8 = true := by decide +kernel
/-- Rows 190328 to 190335. -/
theorem rows111 : run test 190328 8 = true := by decide +kernel
/-- Rows 190336 to 190343. -/
theorem rows112 : run test 190336 8 = true := by decide +kernel
/-- Rows 190344 to 190351. -/
theorem rows113 : run test 190344 8 = true := by decide +kernel
/-- Rows 190352 to 190359. -/
theorem rows114 : run test 190352 8 = true := by decide +kernel
/-- Rows 190360 to 190367. -/
theorem rows115 : run test 190360 8 = true := by decide +kernel
/-- Rows 190368 to 190375. -/
theorem rows116 : run test 190368 8 = true := by decide +kernel
/-- Rows 190376 to 190383. -/
theorem rows117 : run test 190376 8 = true := by decide +kernel
/-- Rows 190384 to 190391. -/
theorem rows118 : run test 190384 8 = true := by decide +kernel
/-- Rows 190392 to 190399. -/
theorem rows119 : run test 190392 8 = true := by decide +kernel
/-- Rows 190400 to 190407. -/
theorem rows120 : run test 190400 8 = true := by decide +kernel
/-- Rows 190408 to 190415. -/
theorem rows121 : run test 190408 8 = true := by decide +kernel
/-- Rows 190416 to 190423. -/
theorem rows122 : run test 190416 8 = true := by decide +kernel
/-- Rows 190424 to 190431. -/
theorem rows123 : run test 190424 8 = true := by decide +kernel
/-- Rows 190432 to 190439. -/
theorem rows124 : run test 190432 8 = true := by decide +kernel
/-- Rows 190440 to 190447. -/
theorem rows125 : run test 190440 8 = true := by decide +kernel
/-- Rows 190448 to 190455. -/
theorem rows126 : run test 190448 8 = true := by decide +kernel
/-- Rows 190456 to 190463. -/
theorem rows127 : run test 190456 8 = true := by decide +kernel

/-- Rows 189440 to 189567 pass. -/
theorem upto0016 : Upto test 189440 128 :=
  Upto.nil (p := test) (a := 189440) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 189440 to 189695 pass. -/
theorem upto0032 : Upto test 189440 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 189440 to 189823 pass. -/
theorem upto0048 : Upto test 189440 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 189440 to 189951 pass. -/
theorem upto0064 : Upto test 189440 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 189440 to 190079 pass. -/
theorem upto0080 : Upto test 189440 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 189440 to 190207 pass. -/
theorem upto0096 : Upto test 189440 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 189440 to 190335 pass. -/
theorem upto0112 : Upto test 189440 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 189440 to 190463 pass. -/
theorem rows : Upto test 189440 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part185

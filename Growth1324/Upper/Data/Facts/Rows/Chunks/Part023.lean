import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part029

/-! Rows 23552 to 24575 of the row test, window 23 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part023` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part023
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[24,25,26,27,28,35,36,37,91,92,93,94,95],[23],[3,4,11,12],[792,793,
    794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,
    822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,847,848,849,850,851,852,853,854,
    855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,
    883,884,885,886,887,888,889,890,891,892,893,894,895,896,899,900,901,902,903,904,905,906,907,908,909,910,911,912,
    913,914,915,916,917,918,919,920,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,
    1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1158,1159,
    1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1177,1184,1191,2317,2318,2319,2320,2321,2322,2323,2324,
    2325,2326,2327,2328,2329,2330,2331,2332,2333],[4,11,12],[180,181],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 36 (.fork 27 (.fork 25 (.fork 24 (.one 24 Edges.chunk00024) (.one 25
    Edges.chunk00025)) (.fork 26 (.one 26 Edges.chunk00026) (.one 27 Edges.chunk00027))) (.fork 35 (.fork 28 (.one 28
    Edges.chunk00028) (.one 35 Edges.chunk00035)) (.one 36 Edges.chunk00036))) (.fork 92 (.fork 91 (.fork 37 (.one 37
    Edges.chunk00037) (.one 91 Edges.chunk00091)) (.one 92 Edges.chunk00092)) (.fork 94 (.fork 93 (.one 93
    Edges.chunk00093) (.one 94 Edges.chunk00094)) (.one 95 Edges.chunk00095))))
  gauge := ChunkTree.get (.one 23 Gauges.chunk00023)
  start := ChunkTree.get (.fork 4 (.fork 3 (.one 3 OutputStarts.chunk00003) (.one 4 OutputStarts.chunk00004))
    (.fork 11 (.one 11 OutputStarts.chunk00011) (.one 12 OutputStarts.chunk00012)))
  out := ChunkTree.get (.fork 892 (.fork 839 (.fork 815 (.fork 803 (.fork 797 (.fork 794 (.fork 793 (.fork 792
    (.one 792 Outputs.chunk00792) (.one 793 Outputs.chunk00793)) (.one 794 Outputs.chunk00794)) (.fork 796 (.fork 795
    (.one 795 Outputs.chunk00795) (.one 796 Outputs.chunk00796)) (.one 797 Outputs.chunk00797))) (.fork 800
    (.fork 799 (.fork 798 (.one 798 Outputs.chunk00798) (.one 799 Outputs.chunk00799)) (.one 800 Outputs.chunk00800))
    (.fork 802 (.fork 801 (.one 801 Outputs.chunk00801) (.one 802 Outputs.chunk00802)) (.one 803
    Outputs.chunk00803)))) (.fork 809 (.fork 806 (.fork 805 (.fork 804 (.one 804 Outputs.chunk00804) (.one 805
    Outputs.chunk00805)) (.one 806 Outputs.chunk00806)) (.fork 808 (.fork 807 (.one 807 Outputs.chunk00807) (.one 808
    Outputs.chunk00808)) (.one 809 Outputs.chunk00809))) (.fork 812 (.fork 811 (.fork 810 (.one 810
    Outputs.chunk00810) (.one 811 Outputs.chunk00811)) (.one 812 Outputs.chunk00812)) (.fork 814 (.fork 813 (.one 813
    Outputs.chunk00813) (.one 814 Outputs.chunk00814)) (.one 815 Outputs.chunk00815))))) (.fork 827 (.fork 821
    (.fork 818 (.fork 817 (.fork 816 (.one 816 Outputs.chunk00816) (.one 817 Outputs.chunk00817)) (.one 818
    Outputs.chunk00818)) (.fork 820 (.fork 819 (.one 819 Outputs.chunk00819) (.one 820 Outputs.chunk00820)) (.one 821
    Outputs.chunk00821))) (.fork 824 (.fork 823 (.fork 822 (.one 822 Outputs.chunk00822) (.one 823
    Outputs.chunk00823)) (.one 824 Outputs.chunk00824)) (.fork 826 (.fork 825 (.one 825 Outputs.chunk00825) (.one 826
    Outputs.chunk00826)) (.one 827 Outputs.chunk00827)))) (.fork 833 (.fork 830 (.fork 829 (.fork 828 (.one 828
    Outputs.chunk00828) (.one 829 Outputs.chunk00829)) (.one 830 Outputs.chunk00830)) (.fork 832 (.fork 831 (.one 831
    Outputs.chunk00831) (.one 832 Outputs.chunk00832)) (.one 833 Outputs.chunk00833))) (.fork 836 (.fork 835
    (.fork 834 (.one 834 Outputs.chunk00834) (.one 835 Outputs.chunk00835)) (.one 836 Outputs.chunk00836)) (.fork 838
    (.fork 837 (.one 837 Outputs.chunk00837) (.one 838 Outputs.chunk00838)) (.one 839 Outputs.chunk00839))))))
    (.fork 868 (.fork 856 (.fork 850 (.fork 847 (.fork 841 (.fork 840 (.one 840 Outputs.chunk00840) (.one 841
    Outputs.chunk00841)) (.one 847 Outputs.chunk00847)) (.fork 849 (.fork 848 (.one 848 Outputs.chunk00848) (.one 849
    Outputs.chunk00849)) (.one 850 Outputs.chunk00850))) (.fork 853 (.fork 852 (.fork 851 (.one 851
    Outputs.chunk00851) (.one 852 Outputs.chunk00852)) (.one 853 Outputs.chunk00853)) (.fork 855 (.fork 854 (.one 854
    Outputs.chunk00854) (.one 855 Outputs.chunk00855)) (.one 856 Outputs.chunk00856)))) (.fork 862 (.fork 859
    (.fork 858 (.fork 857 (.one 857 Outputs.chunk00857) (.one 858 Outputs.chunk00858)) (.one 859 Outputs.chunk00859))
    (.fork 861 (.fork 860 (.one 860 Outputs.chunk00860) (.one 861 Outputs.chunk00861)) (.one 862
    Outputs.chunk00862))) (.fork 865 (.fork 864 (.fork 863 (.one 863 Outputs.chunk00863) (.one 864
    Outputs.chunk00864)) (.one 865 Outputs.chunk00865)) (.fork 867 (.fork 866 (.one 866 Outputs.chunk00866) (.one 867
    Outputs.chunk00867)) (.one 868 Outputs.chunk00868))))) (.fork 880 (.fork 874 (.fork 871 (.fork 870 (.fork 869
    (.one 869 Outputs.chunk00869) (.one 870 Outputs.chunk00870)) (.one 871 Outputs.chunk00871)) (.fork 873 (.fork 872
    (.one 872 Outputs.chunk00872) (.one 873 Outputs.chunk00873)) (.one 874 Outputs.chunk00874))) (.fork 877
    (.fork 876 (.fork 875 (.one 875 Outputs.chunk00875) (.one 876 Outputs.chunk00876)) (.one 877 Outputs.chunk00877))
    (.fork 879 (.fork 878 (.one 878 Outputs.chunk00878) (.one 879 Outputs.chunk00879)) (.one 880
    Outputs.chunk00880)))) (.fork 886 (.fork 883 (.fork 882 (.fork 881 (.one 881 Outputs.chunk00881) (.one 882
    Outputs.chunk00882)) (.one 883 Outputs.chunk00883)) (.fork 885 (.fork 884 (.one 884 Outputs.chunk00884) (.one 885
    Outputs.chunk00885)) (.one 886 Outputs.chunk00886))) (.fork 889 (.fork 888 (.fork 887 (.one 887
    Outputs.chunk00887) (.one 888 Outputs.chunk00888)) (.one 889 Outputs.chunk00889)) (.fork 891 (.fork 890 (.one 890
    Outputs.chunk00890) (.one 891 Outputs.chunk00891)) (.one 892 Outputs.chunk00892))))))) (.fork 1142 (.fork 918
    (.fork 906 (.fork 900 (.fork 895 (.fork 894 (.fork 893 (.one 893 Outputs.chunk00893) (.one 894
    Outputs.chunk00894)) (.one 895 Outputs.chunk00895)) (.fork 899 (.fork 896 (.one 896 Outputs.chunk00896) (.one 899
    Outputs.chunk00899)) (.one 900 Outputs.chunk00900))) (.fork 903 (.fork 902 (.fork 901 (.one 901
    Outputs.chunk00901) (.one 902 Outputs.chunk00902)) (.one 903 Outputs.chunk00903)) (.fork 905 (.fork 904 (.one 904
    Outputs.chunk00904) (.one 905 Outputs.chunk00905)) (.one 906 Outputs.chunk00906)))) (.fork 912 (.fork 909
    (.fork 908 (.fork 907 (.one 907 Outputs.chunk00907) (.one 908 Outputs.chunk00908)) (.one 909 Outputs.chunk00909))
    (.fork 911 (.fork 910 (.one 910 Outputs.chunk00910) (.one 911 Outputs.chunk00911)) (.one 912
    Outputs.chunk00912))) (.fork 915 (.fork 914 (.fork 913 (.one 913 Outputs.chunk00913) (.one 914
    Outputs.chunk00914)) (.one 915 Outputs.chunk00915)) (.fork 917 (.fork 916 (.one 916 Outputs.chunk00916) (.one 917
    Outputs.chunk00917)) (.one 918 Outputs.chunk00918))))) (.fork 1130 (.fork 1124 (.fork 1121 (.fork 920 (.fork 919
    (.one 919 Outputs.chunk00919) (.one 920 Outputs.chunk00920)) (.one 1121 Outputs.chunk01121)) (.fork 1123
    (.fork 1122 (.one 1122 Outputs.chunk01122) (.one 1123 Outputs.chunk01123)) (.one 1124 Outputs.chunk01124)))
    (.fork 1127 (.fork 1126 (.fork 1125 (.one 1125 Outputs.chunk01125) (.one 1126 Outputs.chunk01126)) (.one 1127
    Outputs.chunk01127)) (.fork 1129 (.fork 1128 (.one 1128 Outputs.chunk01128) (.one 1129 Outputs.chunk01129))
    (.one 1130 Outputs.chunk01130)))) (.fork 1136 (.fork 1133 (.fork 1132 (.fork 1131 (.one 1131 Outputs.chunk01131)
    (.one 1132 Outputs.chunk01132)) (.one 1133 Outputs.chunk01133)) (.fork 1135 (.fork 1134 (.one 1134
    Outputs.chunk01134) (.one 1135 Outputs.chunk01135)) (.one 1136 Outputs.chunk01136))) (.fork 1139 (.fork 1138
    (.fork 1137 (.one 1137 Outputs.chunk01137) (.one 1138 Outputs.chunk01138)) (.one 1139 Outputs.chunk01139))
    (.fork 1141 (.fork 1140 (.one 1140 Outputs.chunk01140) (.one 1141 Outputs.chunk01141)) (.one 1142
    Outputs.chunk01142)))))) (.fork 1167 (.fork 1154 (.fork 1148 (.fork 1145 (.fork 1144 (.fork 1143 (.one 1143
    Outputs.chunk01143) (.one 1144 Outputs.chunk01144)) (.one 1145 Outputs.chunk01145)) (.fork 1147 (.fork 1146
    (.one 1146 Outputs.chunk01146) (.one 1147 Outputs.chunk01147)) (.one 1148 Outputs.chunk01148))) (.fork 1151
    (.fork 1150 (.fork 1149 (.one 1149 Outputs.chunk01149) (.one 1150 Outputs.chunk01150)) (.one 1151
    Outputs.chunk01151)) (.fork 1153 (.fork 1152 (.one 1152 Outputs.chunk01152) (.one 1153 Outputs.chunk01153))
    (.one 1154 Outputs.chunk01154)))) (.fork 1161 (.fork 1158 (.fork 1156 (.fork 1155 (.one 1155 Outputs.chunk01155)
    (.one 1156 Outputs.chunk01156)) (.one 1158 Outputs.chunk01158)) (.fork 1160 (.fork 1159 (.one 1159
    Outputs.chunk01159) (.one 1160 Outputs.chunk01160)) (.one 1161 Outputs.chunk01161))) (.fork 1164 (.fork 1163
    (.fork 1162 (.one 1162 Outputs.chunk01162) (.one 1163 Outputs.chunk01163)) (.one 1164 Outputs.chunk01164))
    (.fork 1166 (.fork 1165 (.one 1165 Outputs.chunk01165) (.one 1166 Outputs.chunk01166)) (.one 1167
    Outputs.chunk01167))))) (.fork 2322 (.fork 1191 (.fork 1170 (.fork 1169 (.fork 1168 (.one 1168
    Outputs.chunk01168) (.one 1169 Outputs.chunk01169)) (.one 1170 Outputs.chunk01170)) (.fork 1184 (.fork 1177
    (.one 1177 Outputs.chunk01177) (.one 1184 Outputs.chunk01184)) (.one 1191 Outputs.chunk01191))) (.fork 2319
    (.fork 2318 (.fork 2317 (.one 2317 Outputs.chunk02317) (.one 2318 Outputs.chunk02318)) (.one 2319
    Outputs.chunk02319)) (.fork 2321 (.fork 2320 (.one 2320 Outputs.chunk02320) (.one 2321 Outputs.chunk02321))
    (.one 2322 Outputs.chunk02322)))) (.fork 2328 (.fork 2325 (.fork 2324 (.fork 2323 (.one 2323 Outputs.chunk02323)
    (.one 2324 Outputs.chunk02324)) (.one 2325 Outputs.chunk02325)) (.fork 2327 (.fork 2326 (.one 2326
    Outputs.chunk02326) (.one 2327 Outputs.chunk02327)) (.one 2328 Outputs.chunk02328))) (.fork 2331 (.fork 2330
    (.fork 2329 (.one 2329 Outputs.chunk02329) (.one 2330 Outputs.chunk02330)) (.one 2331 Outputs.chunk02331))
    (.fork 2332 (.one 2332 Outputs.chunk02332) (.one 2333 Outputs.chunk02333))))))))
  cstart := ChunkTree.get (.fork 11 (.fork 4 (.one 4 CopyStarts.chunk00004) (.one 11 CopyStarts.chunk00011)) (.one 12
    CopyStarts.chunk00012))
  copy := ChunkTree.get (.fork 180 (.one 180 Copies.chunk00180) (.one 181 Copies.chunk00181))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 23552 to 23559. -/
theorem rows000 : run test 23552 8 = true := by decide +kernel
/-- Rows 23560 to 23567. -/
theorem rows001 : run test 23560 8 = true := by decide +kernel
/-- Rows 23568 to 23575. -/
theorem rows002 : run test 23568 8 = true := by decide +kernel
/-- Rows 23576 to 23583. -/
theorem rows003 : run test 23576 8 = true := by decide +kernel
/-- Rows 23584 to 23591. -/
theorem rows004 : run test 23584 8 = true := by decide +kernel
/-- Rows 23592 to 23599. -/
theorem rows005 : run test 23592 8 = true := by decide +kernel
/-- Rows 23600 to 23607. -/
theorem rows006 : run test 23600 8 = true := by decide +kernel
/-- Rows 23608 to 23615. -/
theorem rows007 : run test 23608 8 = true := by decide +kernel
/-- Rows 23616 to 23623. -/
theorem rows008 : run test 23616 8 = true := by decide +kernel
/-- Rows 23624 to 23631. -/
theorem rows009 : run test 23624 8 = true := by decide +kernel
/-- Rows 23632 to 23639. -/
theorem rows010 : run test 23632 8 = true := by decide +kernel
/-- Rows 23640 to 23647. -/
theorem rows011 : run test 23640 8 = true := by decide +kernel
/-- Rows 23648 to 23655. -/
theorem rows012 : run test 23648 8 = true := by decide +kernel
/-- Rows 23656 to 23663. -/
theorem rows013 : run test 23656 8 = true := by decide +kernel
/-- Rows 23664 to 23671. -/
theorem rows014 : run test 23664 8 = true := by decide +kernel
/-- Rows 23672 to 23679. -/
theorem rows015 : run test 23672 8 = true := by decide +kernel
/-- Rows 23680 to 23687. -/
theorem rows016 : run test 23680 8 = true := by decide +kernel
/-- Rows 23688 to 23695. -/
theorem rows017 : run test 23688 8 = true := by decide +kernel
/-- Rows 23696 to 23703. -/
theorem rows018 : run test 23696 8 = true := by decide +kernel
/-- Rows 23704 to 23711. -/
theorem rows019 : run test 23704 8 = true := by decide +kernel
/-- Rows 23712 to 23719. -/
theorem rows020 : run test 23712 8 = true := by decide +kernel
/-- Rows 23720 to 23727. -/
theorem rows021 : run test 23720 8 = true := by decide +kernel
/-- Rows 23728 to 23735. -/
theorem rows022 : run test 23728 8 = true := by decide +kernel
/-- Rows 23736 to 23743. -/
theorem rows023 : run test 23736 8 = true := by decide +kernel
/-- Rows 23744 to 23751. -/
theorem rows024 : run test 23744 8 = true := by decide +kernel
/-- Rows 23752 to 23759. -/
theorem rows025 : run test 23752 8 = true := by decide +kernel
/-- Rows 23760 to 23767. -/
theorem rows026 : run test 23760 8 = true := by decide +kernel
/-- Rows 23768 to 23775. -/
theorem rows027 : run test 23768 8 = true := by decide +kernel
/-- Rows 23776 to 23783. -/
theorem rows028 : run test 23776 8 = true := by decide +kernel
/-- Rows 23784 to 23791. -/
theorem rows029 : run test 23784 8 = true := by decide +kernel
/-- Rows 23792 to 23799. -/
theorem rows030 : run test 23792 8 = true := by decide +kernel
/-- Rows 23800 to 23807. -/
theorem rows031 : run test 23800 8 = true := by decide +kernel
/-- Rows 23808 to 23815. -/
theorem rows032 : run test 23808 8 = true := by decide +kernel
/-- Rows 23816 to 23823. -/
theorem rows033 : run test 23816 8 = true := by decide +kernel
/-- Rows 23824 to 23831. -/
theorem rows034 : run test 23824 8 = true := by decide +kernel
/-- Rows 23832 to 23839. -/
theorem rows035 : run test 23832 8 = true := by decide +kernel
/-- Rows 23840 to 23847. -/
theorem rows036 : run test 23840 8 = true := by decide +kernel
/-- Rows 23848 to 23855. -/
theorem rows037 : run test 23848 8 = true := by decide +kernel
/-- Rows 23856 to 23863. -/
theorem rows038 : run test 23856 8 = true := by decide +kernel
/-- Rows 23864 to 23871. -/
theorem rows039 : run test 23864 8 = true := by decide +kernel
/-- Rows 23872 to 23879. -/
theorem rows040 : run test 23872 8 = true := by decide +kernel
/-- Rows 23880 to 23887. -/
theorem rows041 : run test 23880 8 = true := by decide +kernel
/-- Rows 23888 to 23895. -/
theorem rows042 : run test 23888 8 = true := by decide +kernel
/-- Rows 23896 to 23903. -/
theorem rows043 : run test 23896 8 = true := by decide +kernel
/-- Rows 23904 to 23911. -/
theorem rows044 : run test 23904 8 = true := by decide +kernel
/-- Rows 23912 to 23919. -/
theorem rows045 : run test 23912 8 = true := by decide +kernel
/-- Rows 23920 to 23927. -/
theorem rows046 : run test 23920 8 = true := by decide +kernel
/-- Rows 23928 to 23935. -/
theorem rows047 : run test 23928 8 = true := by decide +kernel
/-- Rows 23936 to 23943. -/
theorem rows048 : run test 23936 8 = true := by decide +kernel
/-- Rows 23944 to 23951. -/
theorem rows049 : run test 23944 8 = true := by decide +kernel
/-- Rows 23952 to 23959. -/
theorem rows050 : run test 23952 8 = true := by decide +kernel
/-- Rows 23960 to 23967. -/
theorem rows051 : run test 23960 8 = true := by decide +kernel
/-- Rows 23968 to 23975. -/
theorem rows052 : run test 23968 8 = true := by decide +kernel
/-- Rows 23976 to 23983. -/
theorem rows053 : run test 23976 8 = true := by decide +kernel
/-- Rows 23984 to 23991. -/
theorem rows054 : run test 23984 8 = true := by decide +kernel
/-- Rows 23992 to 23999. -/
theorem rows055 : run test 23992 8 = true := by decide +kernel
/-- Rows 24000 to 24007. -/
theorem rows056 : run test 24000 8 = true := by decide +kernel
/-- Rows 24008 to 24015. -/
theorem rows057 : run test 24008 8 = true := by decide +kernel
/-- Rows 24016 to 24023. -/
theorem rows058 : run test 24016 8 = true := by decide +kernel
/-- Rows 24024 to 24031. -/
theorem rows059 : run test 24024 8 = true := by decide +kernel
/-- Rows 24032 to 24039. -/
theorem rows060 : run test 24032 8 = true := by decide +kernel
/-- Rows 24040 to 24047. -/
theorem rows061 : run test 24040 8 = true := by decide +kernel
/-- Rows 24048 to 24055. -/
theorem rows062 : run test 24048 8 = true := by decide +kernel
/-- Rows 24056 to 24063. -/
theorem rows063 : run test 24056 8 = true := by decide +kernel
/-- Rows 24064 to 24071. -/
theorem rows064 : run test 24064 8 = true := by decide +kernel
/-- Rows 24072 to 24079. -/
theorem rows065 : run test 24072 8 = true := by decide +kernel
/-- Rows 24080 to 24087. -/
theorem rows066 : run test 24080 8 = true := by decide +kernel
/-- Rows 24088 to 24095. -/
theorem rows067 : run test 24088 8 = true := by decide +kernel
/-- Rows 24096 to 24103. -/
theorem rows068 : run test 24096 8 = true := by decide +kernel
/-- Rows 24104 to 24111. -/
theorem rows069 : run test 24104 8 = true := by decide +kernel
/-- Rows 24112 to 24119. -/
theorem rows070 : run test 24112 8 = true := by decide +kernel
/-- Rows 24120 to 24127. -/
theorem rows071 : run test 24120 8 = true := by decide +kernel
/-- Rows 24128 to 24135. -/
theorem rows072 : run test 24128 8 = true := by decide +kernel
/-- Rows 24136 to 24143. -/
theorem rows073 : run test 24136 8 = true := by decide +kernel
/-- Rows 24144 to 24151. -/
theorem rows074 : run test 24144 8 = true := by decide +kernel
/-- Rows 24152 to 24159. -/
theorem rows075 : run test 24152 8 = true := by decide +kernel
/-- Rows 24160 to 24167. -/
theorem rows076 : run test 24160 8 = true := by decide +kernel
/-- Rows 24168 to 24175. -/
theorem rows077 : run test 24168 8 = true := by decide +kernel
/-- Rows 24176 to 24183. -/
theorem rows078 : run test 24176 8 = true := by decide +kernel
/-- Rows 24184 to 24191. -/
theorem rows079 : run test 24184 8 = true := by decide +kernel
/-- Rows 24192 to 24199. -/
theorem rows080 : run test 24192 8 = true := by decide +kernel
/-- Rows 24200 to 24207. -/
theorem rows081 : run test 24200 8 = true := by decide +kernel
/-- Rows 24208 to 24215. -/
theorem rows082 : run test 24208 8 = true := by decide +kernel
/-- Rows 24216 to 24223. -/
theorem rows083 : run test 24216 8 = true := by decide +kernel
/-- Rows 24224 to 24231. -/
theorem rows084 : run test 24224 8 = true := by decide +kernel
/-- Rows 24232 to 24239. -/
theorem rows085 : run test 24232 8 = true := by decide +kernel
/-- Rows 24240 to 24247. -/
theorem rows086 : run test 24240 8 = true := by decide +kernel
/-- Rows 24248 to 24255. -/
theorem rows087 : run test 24248 8 = true := by decide +kernel
/-- Rows 24256 to 24263. -/
theorem rows088 : run test 24256 8 = true := by decide +kernel
/-- Rows 24264 to 24271. -/
theorem rows089 : run test 24264 8 = true := by decide +kernel
/-- Rows 24272 to 24279. -/
theorem rows090 : run test 24272 8 = true := by decide +kernel
/-- Rows 24280 to 24287. -/
theorem rows091 : run test 24280 8 = true := by decide +kernel
/-- Rows 24288 to 24295. -/
theorem rows092 : run test 24288 8 = true := by decide +kernel
/-- Rows 24296 to 24303. -/
theorem rows093 : run test 24296 8 = true := by decide +kernel
/-- Rows 24304 to 24311. -/
theorem rows094 : run test 24304 8 = true := by decide +kernel
/-- Rows 24312 to 24319. -/
theorem rows095 : run test 24312 8 = true := by decide +kernel
/-- Rows 24320 to 24327. -/
theorem rows096 : run test 24320 8 = true := by decide +kernel
/-- Rows 24328 to 24335. -/
theorem rows097 : run test 24328 8 = true := by decide +kernel
/-- Rows 24336 to 24343. -/
theorem rows098 : run test 24336 8 = true := by decide +kernel
/-- Rows 24344 to 24351. -/
theorem rows099 : run test 24344 8 = true := by decide +kernel
/-- Rows 24352 to 24359. -/
theorem rows100 : run test 24352 8 = true := by decide +kernel
/-- Rows 24360 to 24367. -/
theorem rows101 : run test 24360 8 = true := by decide +kernel
/-- Rows 24368 to 24375. -/
theorem rows102 : run test 24368 8 = true := by decide +kernel
/-- Rows 24376 to 24383. -/
theorem rows103 : run test 24376 8 = true := by decide +kernel
/-- Rows 24384 to 24391. -/
theorem rows104 : run test 24384 8 = true := by decide +kernel
/-- Rows 24392 to 24399. -/
theorem rows105 : run test 24392 8 = true := by decide +kernel
/-- Rows 24400 to 24407. -/
theorem rows106 : run test 24400 8 = true := by decide +kernel
/-- Rows 24408 to 24415. -/
theorem rows107 : run test 24408 8 = true := by decide +kernel
/-- Rows 24416 to 24423. -/
theorem rows108 : run test 24416 8 = true := by decide +kernel
/-- Rows 24424 to 24431. -/
theorem rows109 : run test 24424 8 = true := by decide +kernel
/-- Rows 24432 to 24439. -/
theorem rows110 : run test 24432 8 = true := by decide +kernel
/-- Rows 24440 to 24447. -/
theorem rows111 : run test 24440 8 = true := by decide +kernel
/-- Rows 24448 to 24455. -/
theorem rows112 : run test 24448 8 = true := by decide +kernel
/-- Rows 24456 to 24463. -/
theorem rows113 : run test 24456 8 = true := by decide +kernel
/-- Rows 24464 to 24471. -/
theorem rows114 : run test 24464 8 = true := by decide +kernel
/-- Rows 24472 to 24479. -/
theorem rows115 : run test 24472 8 = true := by decide +kernel
/-- Rows 24480 to 24487. -/
theorem rows116 : run test 24480 8 = true := by decide +kernel
/-- Rows 24488 to 24495. -/
theorem rows117 : run test 24488 8 = true := by decide +kernel
/-- Rows 24496 to 24503. -/
theorem rows118 : run test 24496 8 = true := by decide +kernel
/-- Rows 24504 to 24511. -/
theorem rows119 : run test 24504 8 = true := by decide +kernel
/-- Rows 24512 to 24519. -/
theorem rows120 : run test 24512 8 = true := by decide +kernel
/-- Rows 24520 to 24527. -/
theorem rows121 : run test 24520 8 = true := by decide +kernel
/-- Rows 24528 to 24535. -/
theorem rows122 : run test 24528 8 = true := by decide +kernel
/-- Rows 24536 to 24543. -/
theorem rows123 : run test 24536 8 = true := by decide +kernel
/-- Rows 24544 to 24551. -/
theorem rows124 : run test 24544 8 = true := by decide +kernel
/-- Rows 24552 to 24559. -/
theorem rows125 : run test 24552 8 = true := by decide +kernel
/-- Rows 24560 to 24567. -/
theorem rows126 : run test 24560 8 = true := by decide +kernel
/-- Rows 24568 to 24575. -/
theorem rows127 : run test 24568 8 = true := by decide +kernel

/-- Rows 23552 to 23679 pass. -/
theorem upto0016 : Upto test 23552 128 :=
  Upto.nil (p := test) (a := 23552) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 23552 to 23807 pass. -/
theorem upto0032 : Upto test 23552 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 23552 to 23935 pass. -/
theorem upto0048 : Upto test 23552 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 23552 to 24063 pass. -/
theorem upto0064 : Upto test 23552 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 23552 to 24191 pass. -/
theorem upto0080 : Upto test 23552 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 23552 to 24319 pass. -/
theorem upto0096 : Upto test 23552 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 23552 to 24447 pass. -/
theorem upto0112 : Upto test 23552 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 23552 to 24575 pass. -/
theorem rows : Upto test 23552 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part023

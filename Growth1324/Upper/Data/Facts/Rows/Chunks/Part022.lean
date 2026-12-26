import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part029

/-! Rows 22528 to 23551 of the row test, window 22 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part022` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part022
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[6,23,24,27,28,29,30,31,32,33,34,35,81,82,84,86,87,88,89,90,91],[22],
    [0,2,3,4,10,11],[196,197,198,199,200,201,202,203,204,205,206,207,208,738,739,740,741,742,743,744,745,746,747,748,
    749,750,792,884,885,886,887,888,889,890,891,892,893,894,895,896,900,901,902,903,904,905,906,907,908,909,910,911,
    912,913,914,915,916,917,918,919,920,921,922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,
    940,941,942,943,944,945,946,947,948,949,950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,
    968,969,970,971,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,
    996,997,998,999,1000,1001,1002,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,
    1019,1020,1021,1022,1023,1024,1025,1026,1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,
    1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,
    1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,
    1085,1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,
    1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1134,
    1141,2275,2281,2287,2293,2300,2301,2302,2303,2304,2305,2306,2307,2308,2309,2310,2311,2312,2313,2314,2315,2316,
    2317],[4,11],[180],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 34 (.fork 29 (.fork 24 (.fork 23 (.fork 6 (.one 6 Edges.chunk00006) (.one 23
    Edges.chunk00023)) (.one 24 Edges.chunk00024)) (.fork 28 (.fork 27 (.one 27 Edges.chunk00027) (.one 28
    Edges.chunk00028)) (.one 29 Edges.chunk00029))) (.fork 32 (.fork 31 (.fork 30 (.one 30 Edges.chunk00030) (.one 31
    Edges.chunk00031)) (.one 32 Edges.chunk00032)) (.fork 33 (.one 33 Edges.chunk00033) (.one 34 Edges.chunk00034))))
    (.fork 86 (.fork 82 (.fork 81 (.fork 35 (.one 35 Edges.chunk00035) (.one 81 Edges.chunk00081)) (.one 82
    Edges.chunk00082)) (.fork 84 (.one 84 Edges.chunk00084) (.one 86 Edges.chunk00086))) (.fork 89 (.fork 88
    (.fork 87 (.one 87 Edges.chunk00087) (.one 88 Edges.chunk00088)) (.one 89 Edges.chunk00089)) (.fork 90 (.one 90
    Edges.chunk00090) (.one 91 Edges.chunk00091)))))
  gauge := ChunkTree.get (.one 22 Gauges.chunk00022)
  start := ChunkTree.get (.fork 3 (.fork 2 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 2
    OutputStarts.chunk00002)) (.one 3 OutputStarts.chunk00003)) (.fork 10 (.fork 4 (.one 4 OutputStarts.chunk00004)
    (.one 10 OutputStarts.chunk00010)) (.one 11 OutputStarts.chunk00011)))
  out := ChunkTree.get (.fork 1005 (.fork 932 (.fork 893 (.fork 743 (.fork 205 (.fork 200 (.fork 198 (.fork 197
    (.fork 196 (.one 196 Outputs.chunk00196) (.one 197 Outputs.chunk00197)) (.one 198 Outputs.chunk00198)) (.fork 199
    (.one 199 Outputs.chunk00199) (.one 200 Outputs.chunk00200))) (.fork 203 (.fork 202 (.fork 201 (.one 201
    Outputs.chunk00201) (.one 202 Outputs.chunk00202)) (.one 203 Outputs.chunk00203)) (.fork 204 (.one 204
    Outputs.chunk00204) (.one 205 Outputs.chunk00205)))) (.fork 739 (.fork 208 (.fork 207 (.fork 206 (.one 206
    Outputs.chunk00206) (.one 207 Outputs.chunk00207)) (.one 208 Outputs.chunk00208)) (.fork 738 (.one 738
    Outputs.chunk00738) (.one 739 Outputs.chunk00739))) (.fork 741 (.fork 740 (.one 740 Outputs.chunk00740) (.one 741
    Outputs.chunk00741)) (.fork 742 (.one 742 Outputs.chunk00742) (.one 743 Outputs.chunk00743))))) (.fork 884
    (.fork 748 (.fork 746 (.fork 745 (.fork 744 (.one 744 Outputs.chunk00744) (.one 745 Outputs.chunk00745))
    (.one 746 Outputs.chunk00746)) (.fork 747 (.one 747 Outputs.chunk00747) (.one 748 Outputs.chunk00748)))
    (.fork 750 (.fork 749 (.one 749 Outputs.chunk00749) (.one 750 Outputs.chunk00750)) (.fork 792 (.one 792
    Outputs.chunk00792) (.one 884 Outputs.chunk00884)))) (.fork 889 (.fork 887 (.fork 886 (.fork 885 (.one 885
    Outputs.chunk00885) (.one 886 Outputs.chunk00886)) (.one 887 Outputs.chunk00887)) (.fork 888 (.one 888
    Outputs.chunk00888) (.one 889 Outputs.chunk00889))) (.fork 891 (.fork 890 (.one 890 Outputs.chunk00890) (.one 891
    Outputs.chunk00891)) (.fork 892 (.one 892 Outputs.chunk00892) (.one 893 Outputs.chunk00893)))))) (.fork 914
    (.fork 905 (.fork 901 (.fork 896 (.fork 895 (.fork 894 (.one 894 Outputs.chunk00894) (.one 895
    Outputs.chunk00895)) (.one 896 Outputs.chunk00896)) (.fork 900 (.one 900 Outputs.chunk00900) (.one 901
    Outputs.chunk00901))) (.fork 903 (.fork 902 (.one 902 Outputs.chunk00902) (.one 903 Outputs.chunk00903))
    (.fork 904 (.one 904 Outputs.chunk00904) (.one 905 Outputs.chunk00905)))) (.fork 910 (.fork 908 (.fork 907
    (.fork 906 (.one 906 Outputs.chunk00906) (.one 907 Outputs.chunk00907)) (.one 908 Outputs.chunk00908)) (.fork 909
    (.one 909 Outputs.chunk00909) (.one 910 Outputs.chunk00910))) (.fork 912 (.fork 911 (.one 911 Outputs.chunk00911)
    (.one 912 Outputs.chunk00912)) (.fork 913 (.one 913 Outputs.chunk00913) (.one 914 Outputs.chunk00914)))))
    (.fork 923 (.fork 919 (.fork 917 (.fork 916 (.fork 915 (.one 915 Outputs.chunk00915) (.one 916
    Outputs.chunk00916)) (.one 917 Outputs.chunk00917)) (.fork 918 (.one 918 Outputs.chunk00918) (.one 919
    Outputs.chunk00919))) (.fork 921 (.fork 920 (.one 920 Outputs.chunk00920) (.one 921 Outputs.chunk00921))
    (.fork 922 (.one 922 Outputs.chunk00922) (.one 923 Outputs.chunk00923)))) (.fork 928 (.fork 926 (.fork 925
    (.fork 924 (.one 924 Outputs.chunk00924) (.one 925 Outputs.chunk00925)) (.one 926 Outputs.chunk00926)) (.fork 927
    (.one 927 Outputs.chunk00927) (.one 928 Outputs.chunk00928))) (.fork 930 (.fork 929 (.one 929 Outputs.chunk00929)
    (.one 930 Outputs.chunk00930)) (.fork 931 (.one 931 Outputs.chunk00931) (.one 932 Outputs.chunk00932)))))))
    (.fork 969 (.fork 951 (.fork 942 (.fork 937 (.fork 935 (.fork 934 (.fork 933 (.one 933 Outputs.chunk00933)
    (.one 934 Outputs.chunk00934)) (.one 935 Outputs.chunk00935)) (.fork 936 (.one 936 Outputs.chunk00936) (.one 937
    Outputs.chunk00937))) (.fork 940 (.fork 939 (.fork 938 (.one 938 Outputs.chunk00938) (.one 939
    Outputs.chunk00939)) (.one 940 Outputs.chunk00940)) (.fork 941 (.one 941 Outputs.chunk00941) (.one 942
    Outputs.chunk00942)))) (.fork 947 (.fork 945 (.fork 944 (.fork 943 (.one 943 Outputs.chunk00943) (.one 944
    Outputs.chunk00944)) (.one 945 Outputs.chunk00945)) (.fork 946 (.one 946 Outputs.chunk00946) (.one 947
    Outputs.chunk00947))) (.fork 949 (.fork 948 (.one 948 Outputs.chunk00948) (.one 949 Outputs.chunk00949))
    (.fork 950 (.one 950 Outputs.chunk00950) (.one 951 Outputs.chunk00951))))) (.fork 960 (.fork 956 (.fork 954
    (.fork 953 (.fork 952 (.one 952 Outputs.chunk00952) (.one 953 Outputs.chunk00953)) (.one 954 Outputs.chunk00954))
    (.fork 955 (.one 955 Outputs.chunk00955) (.one 956 Outputs.chunk00956))) (.fork 958 (.fork 957 (.one 957
    Outputs.chunk00957) (.one 958 Outputs.chunk00958)) (.fork 959 (.one 959 Outputs.chunk00959) (.one 960
    Outputs.chunk00960)))) (.fork 965 (.fork 963 (.fork 962 (.fork 961 (.one 961 Outputs.chunk00961) (.one 962
    Outputs.chunk00962)) (.one 963 Outputs.chunk00963)) (.fork 964 (.one 964 Outputs.chunk00964) (.one 965
    Outputs.chunk00965))) (.fork 967 (.fork 966 (.one 966 Outputs.chunk00966) (.one 967 Outputs.chunk00967))
    (.fork 968 (.one 968 Outputs.chunk00968) (.one 969 Outputs.chunk00969)))))) (.fork 987 (.fork 978 (.fork 974
    (.fork 972 (.fork 971 (.fork 970 (.one 970 Outputs.chunk00970) (.one 971 Outputs.chunk00971)) (.one 972
    Outputs.chunk00972)) (.fork 973 (.one 973 Outputs.chunk00973) (.one 974 Outputs.chunk00974))) (.fork 976
    (.fork 975 (.one 975 Outputs.chunk00975) (.one 976 Outputs.chunk00976)) (.fork 977 (.one 977 Outputs.chunk00977)
    (.one 978 Outputs.chunk00978)))) (.fork 983 (.fork 981 (.fork 980 (.fork 979 (.one 979 Outputs.chunk00979)
    (.one 980 Outputs.chunk00980)) (.one 981 Outputs.chunk00981)) (.fork 982 (.one 982 Outputs.chunk00982) (.one 983
    Outputs.chunk00983))) (.fork 985 (.fork 984 (.one 984 Outputs.chunk00984) (.one 985 Outputs.chunk00985))
    (.fork 986 (.one 986 Outputs.chunk00986) (.one 987 Outputs.chunk00987))))) (.fork 996 (.fork 992 (.fork 990
    (.fork 989 (.fork 988 (.one 988 Outputs.chunk00988) (.one 989 Outputs.chunk00989)) (.one 990 Outputs.chunk00990))
    (.fork 991 (.one 991 Outputs.chunk00991) (.one 992 Outputs.chunk00992))) (.fork 994 (.fork 993 (.one 993
    Outputs.chunk00993) (.one 994 Outputs.chunk00994)) (.fork 995 (.one 995 Outputs.chunk00995) (.one 996
    Outputs.chunk00996)))) (.fork 1001 (.fork 999 (.fork 998 (.fork 997 (.one 997 Outputs.chunk00997) (.one 998
    Outputs.chunk00998)) (.one 999 Outputs.chunk00999)) (.fork 1000 (.one 1000 Outputs.chunk01000) (.one 1001
    Outputs.chunk01001))) (.fork 1003 (.fork 1002 (.one 1002 Outputs.chunk01002) (.one 1003 Outputs.chunk01003))
    (.fork 1004 (.one 1004 Outputs.chunk01004) (.one 1005 Outputs.chunk01005)))))))) (.fork 1078 (.fork 1042
    (.fork 1024 (.fork 1015 (.fork 1010 (.fork 1008 (.fork 1007 (.fork 1006 (.one 1006 Outputs.chunk01006) (.one 1007
    Outputs.chunk01007)) (.one 1008 Outputs.chunk01008)) (.fork 1009 (.one 1009 Outputs.chunk01009) (.one 1010
    Outputs.chunk01010))) (.fork 1013 (.fork 1012 (.fork 1011 (.one 1011 Outputs.chunk01011) (.one 1012
    Outputs.chunk01012)) (.one 1013 Outputs.chunk01013)) (.fork 1014 (.one 1014 Outputs.chunk01014) (.one 1015
    Outputs.chunk01015)))) (.fork 1020 (.fork 1018 (.fork 1017 (.fork 1016 (.one 1016 Outputs.chunk01016) (.one 1017
    Outputs.chunk01017)) (.one 1018 Outputs.chunk01018)) (.fork 1019 (.one 1019 Outputs.chunk01019) (.one 1020
    Outputs.chunk01020))) (.fork 1022 (.fork 1021 (.one 1021 Outputs.chunk01021) (.one 1022 Outputs.chunk01022))
    (.fork 1023 (.one 1023 Outputs.chunk01023) (.one 1024 Outputs.chunk01024))))) (.fork 1033 (.fork 1029 (.fork 1027
    (.fork 1026 (.fork 1025 (.one 1025 Outputs.chunk01025) (.one 1026 Outputs.chunk01026)) (.one 1027
    Outputs.chunk01027)) (.fork 1028 (.one 1028 Outputs.chunk01028) (.one 1029 Outputs.chunk01029))) (.fork 1031
    (.fork 1030 (.one 1030 Outputs.chunk01030) (.one 1031 Outputs.chunk01031)) (.fork 1032 (.one 1032
    Outputs.chunk01032) (.one 1033 Outputs.chunk01033)))) (.fork 1038 (.fork 1036 (.fork 1035 (.fork 1034 (.one 1034
    Outputs.chunk01034) (.one 1035 Outputs.chunk01035)) (.one 1036 Outputs.chunk01036)) (.fork 1037 (.one 1037
    Outputs.chunk01037) (.one 1038 Outputs.chunk01038))) (.fork 1040 (.fork 1039 (.one 1039 Outputs.chunk01039)
    (.one 1040 Outputs.chunk01040)) (.fork 1041 (.one 1041 Outputs.chunk01041) (.one 1042 Outputs.chunk01042))))))
    (.fork 1060 (.fork 1051 (.fork 1047 (.fork 1045 (.fork 1044 (.fork 1043 (.one 1043 Outputs.chunk01043) (.one 1044
    Outputs.chunk01044)) (.one 1045 Outputs.chunk01045)) (.fork 1046 (.one 1046 Outputs.chunk01046) (.one 1047
    Outputs.chunk01047))) (.fork 1049 (.fork 1048 (.one 1048 Outputs.chunk01048) (.one 1049 Outputs.chunk01049))
    (.fork 1050 (.one 1050 Outputs.chunk01050) (.one 1051 Outputs.chunk01051)))) (.fork 1056 (.fork 1054 (.fork 1053
    (.fork 1052 (.one 1052 Outputs.chunk01052) (.one 1053 Outputs.chunk01053)) (.one 1054 Outputs.chunk01054))
    (.fork 1055 (.one 1055 Outputs.chunk01055) (.one 1056 Outputs.chunk01056))) (.fork 1058 (.fork 1057 (.one 1057
    Outputs.chunk01057) (.one 1058 Outputs.chunk01058)) (.fork 1059 (.one 1059 Outputs.chunk01059) (.one 1060
    Outputs.chunk01060))))) (.fork 1069 (.fork 1065 (.fork 1063 (.fork 1062 (.fork 1061 (.one 1061
    Outputs.chunk01061) (.one 1062 Outputs.chunk01062)) (.one 1063 Outputs.chunk01063)) (.fork 1064 (.one 1064
    Outputs.chunk01064) (.one 1065 Outputs.chunk01065))) (.fork 1067 (.fork 1066 (.one 1066 Outputs.chunk01066)
    (.one 1067 Outputs.chunk01067)) (.fork 1068 (.one 1068 Outputs.chunk01068) (.one 1069 Outputs.chunk01069))))
    (.fork 1074 (.fork 1072 (.fork 1071 (.fork 1070 (.one 1070 Outputs.chunk01070) (.one 1071 Outputs.chunk01071))
    (.one 1072 Outputs.chunk01072)) (.fork 1073 (.one 1073 Outputs.chunk01073) (.one 1074 Outputs.chunk01074)))
    (.fork 1076 (.fork 1075 (.one 1075 Outputs.chunk01075) (.one 1076 Outputs.chunk01076)) (.fork 1077 (.one 1077
    Outputs.chunk01077) (.one 1078 Outputs.chunk01078))))))) (.fork 1115 (.fork 1097 (.fork 1088 (.fork 1083
    (.fork 1081 (.fork 1080 (.fork 1079 (.one 1079 Outputs.chunk01079) (.one 1080 Outputs.chunk01080)) (.one 1081
    Outputs.chunk01081)) (.fork 1082 (.one 1082 Outputs.chunk01082) (.one 1083 Outputs.chunk01083))) (.fork 1086
    (.fork 1085 (.fork 1084 (.one 1084 Outputs.chunk01084) (.one 1085 Outputs.chunk01085)) (.one 1086
    Outputs.chunk01086)) (.fork 1087 (.one 1087 Outputs.chunk01087) (.one 1088 Outputs.chunk01088)))) (.fork 1093
    (.fork 1091 (.fork 1090 (.fork 1089 (.one 1089 Outputs.chunk01089) (.one 1090 Outputs.chunk01090)) (.one 1091
    Outputs.chunk01091)) (.fork 1092 (.one 1092 Outputs.chunk01092) (.one 1093 Outputs.chunk01093))) (.fork 1095
    (.fork 1094 (.one 1094 Outputs.chunk01094) (.one 1095 Outputs.chunk01095)) (.fork 1096 (.one 1096
    Outputs.chunk01096) (.one 1097 Outputs.chunk01097))))) (.fork 1106 (.fork 1102 (.fork 1100 (.fork 1099
    (.fork 1098 (.one 1098 Outputs.chunk01098) (.one 1099 Outputs.chunk01099)) (.one 1100 Outputs.chunk01100))
    (.fork 1101 (.one 1101 Outputs.chunk01101) (.one 1102 Outputs.chunk01102))) (.fork 1104 (.fork 1103 (.one 1103
    Outputs.chunk01103) (.one 1104 Outputs.chunk01104)) (.fork 1105 (.one 1105 Outputs.chunk01105) (.one 1106
    Outputs.chunk01106)))) (.fork 1111 (.fork 1109 (.fork 1108 (.fork 1107 (.one 1107 Outputs.chunk01107) (.one 1108
    Outputs.chunk01108)) (.one 1109 Outputs.chunk01109)) (.fork 1110 (.one 1110 Outputs.chunk01110) (.one 1111
    Outputs.chunk01111))) (.fork 1113 (.fork 1112 (.one 1112 Outputs.chunk01112) (.one 1113 Outputs.chunk01113))
    (.fork 1114 (.one 1114 Outputs.chunk01114) (.one 1115 Outputs.chunk01115)))))) (.fork 2293 (.fork 1124
    (.fork 1120 (.fork 1118 (.fork 1117 (.fork 1116 (.one 1116 Outputs.chunk01116) (.one 1117 Outputs.chunk01117))
    (.one 1118 Outputs.chunk01118)) (.fork 1119 (.one 1119 Outputs.chunk01119) (.one 1120 Outputs.chunk01120)))
    (.fork 1122 (.fork 1121 (.one 1121 Outputs.chunk01121) (.one 1122 Outputs.chunk01122)) (.fork 1123 (.one 1123
    Outputs.chunk01123) (.one 1124 Outputs.chunk01124)))) (.fork 1141 (.fork 1127 (.fork 1126 (.fork 1125 (.one 1125
    Outputs.chunk01125) (.one 1126 Outputs.chunk01126)) (.one 1127 Outputs.chunk01127)) (.fork 1134 (.one 1134
    Outputs.chunk01134) (.one 1141 Outputs.chunk01141))) (.fork 2281 (.fork 2275 (.one 2275 Outputs.chunk02275)
    (.one 2281 Outputs.chunk02281)) (.fork 2287 (.one 2287 Outputs.chunk02287) (.one 2293 Outputs.chunk02293)))))
    (.fork 2308 (.fork 2304 (.fork 2302 (.fork 2301 (.fork 2300 (.one 2300 Outputs.chunk02300) (.one 2301
    Outputs.chunk02301)) (.one 2302 Outputs.chunk02302)) (.fork 2303 (.one 2303 Outputs.chunk02303) (.one 2304
    Outputs.chunk02304))) (.fork 2306 (.fork 2305 (.one 2305 Outputs.chunk02305) (.one 2306 Outputs.chunk02306))
    (.fork 2307 (.one 2307 Outputs.chunk02307) (.one 2308 Outputs.chunk02308)))) (.fork 2313 (.fork 2311 (.fork 2310
    (.fork 2309 (.one 2309 Outputs.chunk02309) (.one 2310 Outputs.chunk02310)) (.one 2311 Outputs.chunk02311))
    (.fork 2312 (.one 2312 Outputs.chunk02312) (.one 2313 Outputs.chunk02313))) (.fork 2315 (.fork 2314 (.one 2314
    Outputs.chunk02314) (.one 2315 Outputs.chunk02315)) (.fork 2316 (.one 2316 Outputs.chunk02316) (.one 2317
    Outputs.chunk02317)))))))))
  cstart := ChunkTree.get (.fork 4 (.one 4 CopyStarts.chunk00004) (.one 11 CopyStarts.chunk00011))
  copy := ChunkTree.get (.one 180 Copies.chunk00180)
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 22528 to 22535. -/
theorem rows000 : run test 22528 8 = true := by decide +kernel
/-- Rows 22536 to 22543. -/
theorem rows001 : run test 22536 8 = true := by decide +kernel
/-- Rows 22544 to 22551. -/
theorem rows002 : run test 22544 8 = true := by decide +kernel
/-- Rows 22552 to 22559. -/
theorem rows003 : run test 22552 8 = true := by decide +kernel
/-- Rows 22560 to 22567. -/
theorem rows004 : run test 22560 8 = true := by decide +kernel
/-- Rows 22568 to 22575. -/
theorem rows005 : run test 22568 8 = true := by decide +kernel
/-- Rows 22576 to 22583. -/
theorem rows006 : run test 22576 8 = true := by decide +kernel
/-- Rows 22584 to 22591. -/
theorem rows007 : run test 22584 8 = true := by decide +kernel
/-- Rows 22592 to 22599. -/
theorem rows008 : run test 22592 8 = true := by decide +kernel
/-- Rows 22600 to 22607. -/
theorem rows009 : run test 22600 8 = true := by decide +kernel
/-- Rows 22608 to 22615. -/
theorem rows010 : run test 22608 8 = true := by decide +kernel
/-- Rows 22616 to 22623. -/
theorem rows011 : run test 22616 8 = true := by decide +kernel
/-- Rows 22624 to 22631. -/
theorem rows012 : run test 22624 8 = true := by decide +kernel
/-- Rows 22632 to 22639. -/
theorem rows013 : run test 22632 8 = true := by decide +kernel
/-- Rows 22640 to 22647. -/
theorem rows014 : run test 22640 8 = true := by decide +kernel
/-- Rows 22648 to 22655. -/
theorem rows015 : run test 22648 8 = true := by decide +kernel
/-- Rows 22656 to 22663. -/
theorem rows016 : run test 22656 8 = true := by decide +kernel
/-- Rows 22664 to 22671. -/
theorem rows017 : run test 22664 8 = true := by decide +kernel
/-- Rows 22672 to 22679. -/
theorem rows018 : run test 22672 8 = true := by decide +kernel
/-- Rows 22680 to 22687. -/
theorem rows019 : run test 22680 8 = true := by decide +kernel
/-- Rows 22688 to 22695. -/
theorem rows020 : run test 22688 8 = true := by decide +kernel
/-- Rows 22696 to 22703. -/
theorem rows021 : run test 22696 8 = true := by decide +kernel
/-- Rows 22704 to 22711. -/
theorem rows022 : run test 22704 8 = true := by decide +kernel
/-- Rows 22712 to 22719. -/
theorem rows023 : run test 22712 8 = true := by decide +kernel
/-- Rows 22720 to 22727. -/
theorem rows024 : run test 22720 8 = true := by decide +kernel
/-- Rows 22728 to 22735. -/
theorem rows025 : run test 22728 8 = true := by decide +kernel
/-- Rows 22736 to 22743. -/
theorem rows026 : run test 22736 8 = true := by decide +kernel
/-- Rows 22744 to 22751. -/
theorem rows027 : run test 22744 8 = true := by decide +kernel
/-- Rows 22752 to 22759. -/
theorem rows028 : run test 22752 8 = true := by decide +kernel
/-- Rows 22760 to 22767. -/
theorem rows029 : run test 22760 8 = true := by decide +kernel
/-- Rows 22768 to 22775. -/
theorem rows030 : run test 22768 8 = true := by decide +kernel
/-- Rows 22776 to 22783. -/
theorem rows031 : run test 22776 8 = true := by decide +kernel
/-- Rows 22784 to 22791. -/
theorem rows032 : run test 22784 8 = true := by decide +kernel
/-- Rows 22792 to 22799. -/
theorem rows033 : run test 22792 8 = true := by decide +kernel
/-- Rows 22800 to 22807. -/
theorem rows034 : run test 22800 8 = true := by decide +kernel
/-- Rows 22808 to 22815. -/
theorem rows035 : run test 22808 8 = true := by decide +kernel
/-- Rows 22816 to 22823. -/
theorem rows036 : run test 22816 8 = true := by decide +kernel
/-- Rows 22824 to 22831. -/
theorem rows037 : run test 22824 8 = true := by decide +kernel
/-- Rows 22832 to 22839. -/
theorem rows038 : run test 22832 8 = true := by decide +kernel
/-- Rows 22840 to 22847. -/
theorem rows039 : run test 22840 8 = true := by decide +kernel
/-- Rows 22848 to 22855. -/
theorem rows040 : run test 22848 8 = true := by decide +kernel
/-- Rows 22856 to 22863. -/
theorem rows041 : run test 22856 8 = true := by decide +kernel
/-- Rows 22864 to 22871. -/
theorem rows042 : run test 22864 8 = true := by decide +kernel
/-- Rows 22872 to 22879. -/
theorem rows043 : run test 22872 8 = true := by decide +kernel
/-- Rows 22880 to 22887. -/
theorem rows044 : run test 22880 8 = true := by decide +kernel
/-- Rows 22888 to 22895. -/
theorem rows045 : run test 22888 8 = true := by decide +kernel
/-- Rows 22896 to 22903. -/
theorem rows046 : run test 22896 8 = true := by decide +kernel
/-- Rows 22904 to 22911. -/
theorem rows047 : run test 22904 8 = true := by decide +kernel
/-- Rows 22912 to 22919. -/
theorem rows048 : run test 22912 8 = true := by decide +kernel
/-- Rows 22920 to 22927. -/
theorem rows049 : run test 22920 8 = true := by decide +kernel
/-- Rows 22928 to 22935. -/
theorem rows050 : run test 22928 8 = true := by decide +kernel
/-- Rows 22936 to 22943. -/
theorem rows051 : run test 22936 8 = true := by decide +kernel
/-- Rows 22944 to 22951. -/
theorem rows052 : run test 22944 8 = true := by decide +kernel
/-- Rows 22952 to 22959. -/
theorem rows053 : run test 22952 8 = true := by decide +kernel
/-- Rows 22960 to 22967. -/
theorem rows054 : run test 22960 8 = true := by decide +kernel
/-- Rows 22968 to 22975. -/
theorem rows055 : run test 22968 8 = true := by decide +kernel
/-- Rows 22976 to 22983. -/
theorem rows056 : run test 22976 8 = true := by decide +kernel
/-- Rows 22984 to 22991. -/
theorem rows057 : run test 22984 8 = true := by decide +kernel
/-- Rows 22992 to 22999. -/
theorem rows058 : run test 22992 8 = true := by decide +kernel
/-- Rows 23000 to 23007. -/
theorem rows059 : run test 23000 8 = true := by decide +kernel
/-- Rows 23008 to 23015. -/
theorem rows060 : run test 23008 8 = true := by decide +kernel
/-- Rows 23016 to 23023. -/
theorem rows061 : run test 23016 8 = true := by decide +kernel
/-- Rows 23024 to 23031. -/
theorem rows062 : run test 23024 8 = true := by decide +kernel
/-- Rows 23032 to 23039. -/
theorem rows063 : run test 23032 8 = true := by decide +kernel
/-- Rows 23040 to 23047. -/
theorem rows064 : run test 23040 8 = true := by decide +kernel
/-- Rows 23048 to 23055. -/
theorem rows065 : run test 23048 8 = true := by decide +kernel
/-- Rows 23056 to 23063. -/
theorem rows066 : run test 23056 8 = true := by decide +kernel
/-- Rows 23064 to 23071. -/
theorem rows067 : run test 23064 8 = true := by decide +kernel
/-- Rows 23072 to 23079. -/
theorem rows068 : run test 23072 8 = true := by decide +kernel
/-- Rows 23080 to 23087. -/
theorem rows069 : run test 23080 8 = true := by decide +kernel
/-- Rows 23088 to 23095. -/
theorem rows070 : run test 23088 8 = true := by decide +kernel
/-- Rows 23096 to 23103. -/
theorem rows071 : run test 23096 8 = true := by decide +kernel
/-- Rows 23104 to 23111. -/
theorem rows072 : run test 23104 8 = true := by decide +kernel
/-- Rows 23112 to 23119. -/
theorem rows073 : run test 23112 8 = true := by decide +kernel
/-- Rows 23120 to 23127. -/
theorem rows074 : run test 23120 8 = true := by decide +kernel
/-- Rows 23128 to 23135. -/
theorem rows075 : run test 23128 8 = true := by decide +kernel
/-- Rows 23136 to 23143. -/
theorem rows076 : run test 23136 8 = true := by decide +kernel
/-- Rows 23144 to 23151. -/
theorem rows077 : run test 23144 8 = true := by decide +kernel
/-- Rows 23152 to 23159. -/
theorem rows078 : run test 23152 8 = true := by decide +kernel
/-- Rows 23160 to 23167. -/
theorem rows079 : run test 23160 8 = true := by decide +kernel
/-- Rows 23168 to 23175. -/
theorem rows080 : run test 23168 8 = true := by decide +kernel
/-- Rows 23176 to 23183. -/
theorem rows081 : run test 23176 8 = true := by decide +kernel
/-- Rows 23184 to 23191. -/
theorem rows082 : run test 23184 8 = true := by decide +kernel
/-- Rows 23192 to 23199. -/
theorem rows083 : run test 23192 8 = true := by decide +kernel
/-- Rows 23200 to 23207. -/
theorem rows084 : run test 23200 8 = true := by decide +kernel
/-- Rows 23208 to 23215. -/
theorem rows085 : run test 23208 8 = true := by decide +kernel
/-- Rows 23216 to 23223. -/
theorem rows086 : run test 23216 8 = true := by decide +kernel
/-- Rows 23224 to 23231. -/
theorem rows087 : run test 23224 8 = true := by decide +kernel
/-- Rows 23232 to 23239. -/
theorem rows088 : run test 23232 8 = true := by decide +kernel
/-- Rows 23240 to 23247. -/
theorem rows089 : run test 23240 8 = true := by decide +kernel
/-- Rows 23248 to 23255. -/
theorem rows090 : run test 23248 8 = true := by decide +kernel
/-- Rows 23256 to 23263. -/
theorem rows091 : run test 23256 8 = true := by decide +kernel
/-- Rows 23264 to 23271. -/
theorem rows092 : run test 23264 8 = true := by decide +kernel
/-- Rows 23272 to 23279. -/
theorem rows093 : run test 23272 8 = true := by decide +kernel
/-- Rows 23280 to 23287. -/
theorem rows094 : run test 23280 8 = true := by decide +kernel
/-- Rows 23288 to 23295. -/
theorem rows095 : run test 23288 8 = true := by decide +kernel
/-- Rows 23296 to 23303. -/
theorem rows096 : run test 23296 8 = true := by decide +kernel
/-- Rows 23304 to 23311. -/
theorem rows097 : run test 23304 8 = true := by decide +kernel
/-- Rows 23312 to 23319. -/
theorem rows098 : run test 23312 8 = true := by decide +kernel
/-- Rows 23320 to 23327. -/
theorem rows099 : run test 23320 8 = true := by decide +kernel
/-- Rows 23328 to 23335. -/
theorem rows100 : run test 23328 8 = true := by decide +kernel
/-- Rows 23336 to 23343. -/
theorem rows101 : run test 23336 8 = true := by decide +kernel
/-- Rows 23344 to 23351. -/
theorem rows102 : run test 23344 8 = true := by decide +kernel
/-- Rows 23352 to 23359. -/
theorem rows103 : run test 23352 8 = true := by decide +kernel
/-- Rows 23360 to 23367. -/
theorem rows104 : run test 23360 8 = true := by decide +kernel
/-- Rows 23368 to 23375. -/
theorem rows105 : run test 23368 8 = true := by decide +kernel
/-- Rows 23376 to 23383. -/
theorem rows106 : run test 23376 8 = true := by decide +kernel
/-- Rows 23384 to 23391. -/
theorem rows107 : run test 23384 8 = true := by decide +kernel
/-- Rows 23392 to 23399. -/
theorem rows108 : run test 23392 8 = true := by decide +kernel
/-- Rows 23400 to 23407. -/
theorem rows109 : run test 23400 8 = true := by decide +kernel
/-- Rows 23408 to 23415. -/
theorem rows110 : run test 23408 8 = true := by decide +kernel
/-- Rows 23416 to 23423. -/
theorem rows111 : run test 23416 8 = true := by decide +kernel
/-- Rows 23424 to 23431. -/
theorem rows112 : run test 23424 8 = true := by decide +kernel
/-- Rows 23432 to 23439. -/
theorem rows113 : run test 23432 8 = true := by decide +kernel
/-- Rows 23440 to 23447. -/
theorem rows114 : run test 23440 8 = true := by decide +kernel
/-- Rows 23448 to 23455. -/
theorem rows115 : run test 23448 8 = true := by decide +kernel
/-- Rows 23456 to 23463. -/
theorem rows116 : run test 23456 8 = true := by decide +kernel
/-- Rows 23464 to 23471. -/
theorem rows117 : run test 23464 8 = true := by decide +kernel
/-- Rows 23472 to 23479. -/
theorem rows118 : run test 23472 8 = true := by decide +kernel
/-- Rows 23480 to 23487. -/
theorem rows119 : run test 23480 8 = true := by decide +kernel
/-- Rows 23488 to 23495. -/
theorem rows120 : run test 23488 8 = true := by decide +kernel
/-- Rows 23496 to 23503. -/
theorem rows121 : run test 23496 8 = true := by decide +kernel
/-- Rows 23504 to 23511. -/
theorem rows122 : run test 23504 8 = true := by decide +kernel
/-- Rows 23512 to 23519. -/
theorem rows123 : run test 23512 8 = true := by decide +kernel
/-- Rows 23520 to 23527. -/
theorem rows124 : run test 23520 8 = true := by decide +kernel
/-- Rows 23528 to 23535. -/
theorem rows125 : run test 23528 8 = true := by decide +kernel
/-- Rows 23536 to 23543. -/
theorem rows126 : run test 23536 8 = true := by decide +kernel
/-- Rows 23544 to 23551. -/
theorem rows127 : run test 23544 8 = true := by decide +kernel

/-- Rows 22528 to 22655 pass. -/
theorem upto0016 : Upto test 22528 128 :=
  Upto.nil (p := test) (a := 22528) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 22528 to 22783 pass. -/
theorem upto0032 : Upto test 22528 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 22528 to 22911 pass. -/
theorem upto0048 : Upto test 22528 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 22528 to 23039 pass. -/
theorem upto0064 : Upto test 22528 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 22528 to 23167 pass. -/
theorem upto0080 : Upto test 22528 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 22528 to 23295 pass. -/
theorem upto0096 : Upto test 22528 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 22528 to 23423 pass. -/
theorem upto0112 : Upto test 22528 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 22528 to 23551 pass. -/
theorem rows : Upto test 22528 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part022

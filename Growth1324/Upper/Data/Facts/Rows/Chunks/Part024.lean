import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part029
import Growth1324.Upper.Data.Rows.Outputs.Part030

/-! Rows 24576 to 25599 of the row test, window 24 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part024` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part024
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[28,29,30,31,32,35,36,37,95,96,97,98,99],[24],[3,4,11,12],[920,921,
    922,923,924,925,926,927,928,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,
    950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,976,977,
    978,979,980,981,982,983,984,985,986,987,988,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,1003,1004,
    1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,1020,1021,1022,1023,1024,1025,1026,
    1027,1028,1029,1030,1031,1032,1033,1034,1035,1036,1037,1038,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048,
    1144,1145,1146,1147,1148,1150,1151,1152,1153,1154,1155,1156,1158,1159,1160,1161,1162,1199,2332,2333,2334,2335,
    2336,2337,2338,2339,2340,2341,2342,2343,2344,2345,2346,2347,2348,2349],[4,12],[181],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 36 (.fork 31 (.fork 29 (.fork 28 (.one 28 Edges.chunk00028) (.one 29
    Edges.chunk00029)) (.fork 30 (.one 30 Edges.chunk00030) (.one 31 Edges.chunk00031))) (.fork 35 (.fork 32 (.one 32
    Edges.chunk00032) (.one 35 Edges.chunk00035)) (.one 36 Edges.chunk00036))) (.fork 96 (.fork 95 (.fork 37 (.one 37
    Edges.chunk00037) (.one 95 Edges.chunk00095)) (.one 96 Edges.chunk00096)) (.fork 98 (.fork 97 (.one 97
    Edges.chunk00097) (.one 98 Edges.chunk00098)) (.one 99 Edges.chunk00099))))
  gauge := ChunkTree.get (.one 24 Gauges.chunk00024)
  start := ChunkTree.get (.fork 4 (.fork 3 (.one 3 OutputStarts.chunk00003) (.one 4 OutputStarts.chunk00004))
    (.fork 11 (.one 11 OutputStarts.chunk00011) (.one 12 OutputStarts.chunk00012)))
  out := ChunkTree.get (.fork 1002 (.fork 961 (.fork 940 (.fork 930 (.fork 925 (.fork 922 (.fork 921 (.fork 920
    (.one 920 Outputs.chunk00920) (.one 921 Outputs.chunk00921)) (.one 922 Outputs.chunk00922)) (.fork 924 (.fork 923
    (.one 923 Outputs.chunk00923) (.one 924 Outputs.chunk00924)) (.one 925 Outputs.chunk00925))) (.fork 928
    (.fork 927 (.fork 926 (.one 926 Outputs.chunk00926) (.one 927 Outputs.chunk00927)) (.one 928 Outputs.chunk00928))
    (.fork 929 (.one 929 Outputs.chunk00929) (.one 930 Outputs.chunk00930)))) (.fork 935 (.fork 933 (.fork 932
    (.fork 931 (.one 931 Outputs.chunk00931) (.one 932 Outputs.chunk00932)) (.one 933 Outputs.chunk00933)) (.fork 934
    (.one 934 Outputs.chunk00934) (.one 935 Outputs.chunk00935))) (.fork 938 (.fork 937 (.fork 936 (.one 936
    Outputs.chunk00936) (.one 937 Outputs.chunk00937)) (.one 938 Outputs.chunk00938)) (.fork 939 (.one 939
    Outputs.chunk00939) (.one 940 Outputs.chunk00940))))) (.fork 951 (.fork 946 (.fork 943 (.fork 942 (.fork 941
    (.one 941 Outputs.chunk00941) (.one 942 Outputs.chunk00942)) (.one 943 Outputs.chunk00943)) (.fork 945 (.fork 944
    (.one 944 Outputs.chunk00944) (.one 945 Outputs.chunk00945)) (.one 946 Outputs.chunk00946))) (.fork 949
    (.fork 948 (.fork 947 (.one 947 Outputs.chunk00947) (.one 948 Outputs.chunk00948)) (.one 949 Outputs.chunk00949))
    (.fork 950 (.one 950 Outputs.chunk00950) (.one 951 Outputs.chunk00951)))) (.fork 956 (.fork 954 (.fork 953
    (.fork 952 (.one 952 Outputs.chunk00952) (.one 953 Outputs.chunk00953)) (.one 954 Outputs.chunk00954)) (.fork 955
    (.one 955 Outputs.chunk00955) (.one 956 Outputs.chunk00956))) (.fork 959 (.fork 958 (.fork 957 (.one 957
    Outputs.chunk00957) (.one 958 Outputs.chunk00958)) (.one 959 Outputs.chunk00959)) (.fork 960 (.one 960
    Outputs.chunk00960) (.one 961 Outputs.chunk00961)))))) (.fork 982 (.fork 972 (.fork 967 (.fork 964 (.fork 963
    (.fork 962 (.one 962 Outputs.chunk00962) (.one 963 Outputs.chunk00963)) (.one 964 Outputs.chunk00964)) (.fork 966
    (.fork 965 (.one 965 Outputs.chunk00965) (.one 966 Outputs.chunk00966)) (.one 967 Outputs.chunk00967)))
    (.fork 970 (.fork 969 (.fork 968 (.one 968 Outputs.chunk00968) (.one 969 Outputs.chunk00969)) (.one 970
    Outputs.chunk00970)) (.fork 971 (.one 971 Outputs.chunk00971) (.one 972 Outputs.chunk00972)))) (.fork 977
    (.fork 975 (.fork 974 (.fork 973 (.one 973 Outputs.chunk00973) (.one 974 Outputs.chunk00974)) (.one 975
    Outputs.chunk00975)) (.fork 976 (.one 976 Outputs.chunk00976) (.one 977 Outputs.chunk00977))) (.fork 980
    (.fork 979 (.fork 978 (.one 978 Outputs.chunk00978) (.one 979 Outputs.chunk00979)) (.one 980 Outputs.chunk00980))
    (.fork 981 (.one 981 Outputs.chunk00981) (.one 982 Outputs.chunk00982))))) (.fork 992 (.fork 987 (.fork 985
    (.fork 984 (.fork 983 (.one 983 Outputs.chunk00983) (.one 984 Outputs.chunk00984)) (.one 985 Outputs.chunk00985))
    (.fork 986 (.one 986 Outputs.chunk00986) (.one 987 Outputs.chunk00987))) (.fork 990 (.fork 989 (.fork 988
    (.one 988 Outputs.chunk00988) (.one 989 Outputs.chunk00989)) (.one 990 Outputs.chunk00990)) (.fork 991 (.one 991
    Outputs.chunk00991) (.one 992 Outputs.chunk00992)))) (.fork 997 (.fork 995 (.fork 994 (.fork 993 (.one 993
    Outputs.chunk00993) (.one 994 Outputs.chunk00994)) (.one 995 Outputs.chunk00995)) (.fork 996 (.one 996
    Outputs.chunk00996) (.one 997 Outputs.chunk00997))) (.fork 1000 (.fork 999 (.fork 998 (.one 998
    Outputs.chunk00998) (.one 999 Outputs.chunk00999)) (.one 1000 Outputs.chunk01000)) (.fork 1001 (.one 1001
    Outputs.chunk01001) (.one 1002 Outputs.chunk01002))))))) (.fork 1043 (.fork 1023 (.fork 1013 (.fork 1008
    (.fork 1005 (.fork 1004 (.fork 1003 (.one 1003 Outputs.chunk01003) (.one 1004 Outputs.chunk01004)) (.one 1005
    Outputs.chunk01005)) (.fork 1007 (.fork 1006 (.one 1006 Outputs.chunk01006) (.one 1007 Outputs.chunk01007))
    (.one 1008 Outputs.chunk01008))) (.fork 1011 (.fork 1010 (.fork 1009 (.one 1009 Outputs.chunk01009) (.one 1010
    Outputs.chunk01010)) (.one 1011 Outputs.chunk01011)) (.fork 1012 (.one 1012 Outputs.chunk01012) (.one 1013
    Outputs.chunk01013)))) (.fork 1018 (.fork 1016 (.fork 1015 (.fork 1014 (.one 1014 Outputs.chunk01014) (.one 1015
    Outputs.chunk01015)) (.one 1016 Outputs.chunk01016)) (.fork 1017 (.one 1017 Outputs.chunk01017) (.one 1018
    Outputs.chunk01018))) (.fork 1021 (.fork 1020 (.fork 1019 (.one 1019 Outputs.chunk01019) (.one 1020
    Outputs.chunk01020)) (.one 1021 Outputs.chunk01021)) (.fork 1022 (.one 1022 Outputs.chunk01022) (.one 1023
    Outputs.chunk01023))))) (.fork 1033 (.fork 1028 (.fork 1026 (.fork 1025 (.fork 1024 (.one 1024
    Outputs.chunk01024) (.one 1025 Outputs.chunk01025)) (.one 1026 Outputs.chunk01026)) (.fork 1027 (.one 1027
    Outputs.chunk01027) (.one 1028 Outputs.chunk01028))) (.fork 1031 (.fork 1030 (.fork 1029 (.one 1029
    Outputs.chunk01029) (.one 1030 Outputs.chunk01030)) (.one 1031 Outputs.chunk01031)) (.fork 1032 (.one 1032
    Outputs.chunk01032) (.one 1033 Outputs.chunk01033)))) (.fork 1038 (.fork 1036 (.fork 1035 (.fork 1034 (.one 1034
    Outputs.chunk01034) (.one 1035 Outputs.chunk01035)) (.one 1036 Outputs.chunk01036)) (.fork 1037 (.one 1037
    Outputs.chunk01037) (.one 1038 Outputs.chunk01038))) (.fork 1041 (.fork 1040 (.fork 1039 (.one 1039
    Outputs.chunk01039) (.one 1040 Outputs.chunk01040)) (.one 1041 Outputs.chunk01041)) (.fork 1042 (.one 1042
    Outputs.chunk01042) (.one 1043 Outputs.chunk01043)))))) (.fork 1161 (.fork 1150 (.fork 1144 (.fork 1046
    (.fork 1045 (.fork 1044 (.one 1044 Outputs.chunk01044) (.one 1045 Outputs.chunk01045)) (.one 1046
    Outputs.chunk01046)) (.fork 1048 (.fork 1047 (.one 1047 Outputs.chunk01047) (.one 1048 Outputs.chunk01048))
    (.one 1144 Outputs.chunk01144))) (.fork 1147 (.fork 1146 (.fork 1145 (.one 1145 Outputs.chunk01145) (.one 1146
    Outputs.chunk01146)) (.one 1147 Outputs.chunk01147)) (.fork 1148 (.one 1148 Outputs.chunk01148) (.one 1150
    Outputs.chunk01150)))) (.fork 1155 (.fork 1153 (.fork 1152 (.fork 1151 (.one 1151 Outputs.chunk01151) (.one 1152
    Outputs.chunk01152)) (.one 1153 Outputs.chunk01153)) (.fork 1154 (.one 1154 Outputs.chunk01154) (.one 1155
    Outputs.chunk01155))) (.fork 1159 (.fork 1158 (.fork 1156 (.one 1156 Outputs.chunk01156) (.one 1158
    Outputs.chunk01158)) (.one 1159 Outputs.chunk01159)) (.fork 1160 (.one 1160 Outputs.chunk01160) (.one 1161
    Outputs.chunk01161))))) (.fork 2339 (.fork 2334 (.fork 2332 (.fork 1199 (.fork 1162 (.one 1162
    Outputs.chunk01162) (.one 1199 Outputs.chunk01199)) (.one 2332 Outputs.chunk02332)) (.fork 2333 (.one 2333
    Outputs.chunk02333) (.one 2334 Outputs.chunk02334))) (.fork 2337 (.fork 2336 (.fork 2335 (.one 2335
    Outputs.chunk02335) (.one 2336 Outputs.chunk02336)) (.one 2337 Outputs.chunk02337)) (.fork 2338 (.one 2338
    Outputs.chunk02338) (.one 2339 Outputs.chunk02339)))) (.fork 2344 (.fork 2342 (.fork 2341 (.fork 2340 (.one 2340
    Outputs.chunk02340) (.one 2341 Outputs.chunk02341)) (.one 2342 Outputs.chunk02342)) (.fork 2343 (.one 2343
    Outputs.chunk02343) (.one 2344 Outputs.chunk02344))) (.fork 2347 (.fork 2346 (.fork 2345 (.one 2345
    Outputs.chunk02345) (.one 2346 Outputs.chunk02346)) (.one 2347 Outputs.chunk02347)) (.fork 2348 (.one 2348
    Outputs.chunk02348) (.one 2349 Outputs.chunk02349))))))))
  cstart := ChunkTree.get (.fork 4 (.one 4 CopyStarts.chunk00004) (.one 12 CopyStarts.chunk00012))
  copy := ChunkTree.get (.one 181 Copies.chunk00181)
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 24576 to 24583. -/
theorem rows000 : run test 24576 8 = true := by decide +kernel
/-- Rows 24584 to 24591. -/
theorem rows001 : run test 24584 8 = true := by decide +kernel
/-- Rows 24592 to 24599. -/
theorem rows002 : run test 24592 8 = true := by decide +kernel
/-- Rows 24600 to 24607. -/
theorem rows003 : run test 24600 8 = true := by decide +kernel
/-- Rows 24608 to 24615. -/
theorem rows004 : run test 24608 8 = true := by decide +kernel
/-- Rows 24616 to 24623. -/
theorem rows005 : run test 24616 8 = true := by decide +kernel
/-- Rows 24624 to 24631. -/
theorem rows006 : run test 24624 8 = true := by decide +kernel
/-- Rows 24632 to 24639. -/
theorem rows007 : run test 24632 8 = true := by decide +kernel
/-- Rows 24640 to 24647. -/
theorem rows008 : run test 24640 8 = true := by decide +kernel
/-- Rows 24648 to 24655. -/
theorem rows009 : run test 24648 8 = true := by decide +kernel
/-- Rows 24656 to 24663. -/
theorem rows010 : run test 24656 8 = true := by decide +kernel
/-- Rows 24664 to 24671. -/
theorem rows011 : run test 24664 8 = true := by decide +kernel
/-- Rows 24672 to 24679. -/
theorem rows012 : run test 24672 8 = true := by decide +kernel
/-- Rows 24680 to 24687. -/
theorem rows013 : run test 24680 8 = true := by decide +kernel
/-- Rows 24688 to 24695. -/
theorem rows014 : run test 24688 8 = true := by decide +kernel
/-- Rows 24696 to 24703. -/
theorem rows015 : run test 24696 8 = true := by decide +kernel
/-- Rows 24704 to 24711. -/
theorem rows016 : run test 24704 8 = true := by decide +kernel
/-- Rows 24712 to 24719. -/
theorem rows017 : run test 24712 8 = true := by decide +kernel
/-- Rows 24720 to 24727. -/
theorem rows018 : run test 24720 8 = true := by decide +kernel
/-- Rows 24728 to 24735. -/
theorem rows019 : run test 24728 8 = true := by decide +kernel
/-- Rows 24736 to 24743. -/
theorem rows020 : run test 24736 8 = true := by decide +kernel
/-- Rows 24744 to 24751. -/
theorem rows021 : run test 24744 8 = true := by decide +kernel
/-- Rows 24752 to 24759. -/
theorem rows022 : run test 24752 8 = true := by decide +kernel
/-- Rows 24760 to 24767. -/
theorem rows023 : run test 24760 8 = true := by decide +kernel
/-- Rows 24768 to 24775. -/
theorem rows024 : run test 24768 8 = true := by decide +kernel
/-- Rows 24776 to 24783. -/
theorem rows025 : run test 24776 8 = true := by decide +kernel
/-- Rows 24784 to 24791. -/
theorem rows026 : run test 24784 8 = true := by decide +kernel
/-- Rows 24792 to 24799. -/
theorem rows027 : run test 24792 8 = true := by decide +kernel
/-- Rows 24800 to 24807. -/
theorem rows028 : run test 24800 8 = true := by decide +kernel
/-- Rows 24808 to 24815. -/
theorem rows029 : run test 24808 8 = true := by decide +kernel
/-- Rows 24816 to 24823. -/
theorem rows030 : run test 24816 8 = true := by decide +kernel
/-- Rows 24824 to 24831. -/
theorem rows031 : run test 24824 8 = true := by decide +kernel
/-- Rows 24832 to 24839. -/
theorem rows032 : run test 24832 8 = true := by decide +kernel
/-- Rows 24840 to 24847. -/
theorem rows033 : run test 24840 8 = true := by decide +kernel
/-- Rows 24848 to 24855. -/
theorem rows034 : run test 24848 8 = true := by decide +kernel
/-- Rows 24856 to 24863. -/
theorem rows035 : run test 24856 8 = true := by decide +kernel
/-- Rows 24864 to 24871. -/
theorem rows036 : run test 24864 8 = true := by decide +kernel
/-- Rows 24872 to 24879. -/
theorem rows037 : run test 24872 8 = true := by decide +kernel
/-- Rows 24880 to 24887. -/
theorem rows038 : run test 24880 8 = true := by decide +kernel
/-- Rows 24888 to 24895. -/
theorem rows039 : run test 24888 8 = true := by decide +kernel
/-- Rows 24896 to 24903. -/
theorem rows040 : run test 24896 8 = true := by decide +kernel
/-- Rows 24904 to 24911. -/
theorem rows041 : run test 24904 8 = true := by decide +kernel
/-- Rows 24912 to 24919. -/
theorem rows042 : run test 24912 8 = true := by decide +kernel
/-- Rows 24920 to 24927. -/
theorem rows043 : run test 24920 8 = true := by decide +kernel
/-- Rows 24928 to 24935. -/
theorem rows044 : run test 24928 8 = true := by decide +kernel
/-- Rows 24936 to 24943. -/
theorem rows045 : run test 24936 8 = true := by decide +kernel
/-- Rows 24944 to 24951. -/
theorem rows046 : run test 24944 8 = true := by decide +kernel
/-- Rows 24952 to 24959. -/
theorem rows047 : run test 24952 8 = true := by decide +kernel
/-- Rows 24960 to 24967. -/
theorem rows048 : run test 24960 8 = true := by decide +kernel
/-- Rows 24968 to 24975. -/
theorem rows049 : run test 24968 8 = true := by decide +kernel
/-- Rows 24976 to 24983. -/
theorem rows050 : run test 24976 8 = true := by decide +kernel
/-- Rows 24984 to 24991. -/
theorem rows051 : run test 24984 8 = true := by decide +kernel
/-- Rows 24992 to 24999. -/
theorem rows052 : run test 24992 8 = true := by decide +kernel
/-- Rows 25000 to 25007. -/
theorem rows053 : run test 25000 8 = true := by decide +kernel
/-- Rows 25008 to 25015. -/
theorem rows054 : run test 25008 8 = true := by decide +kernel
/-- Rows 25016 to 25023. -/
theorem rows055 : run test 25016 8 = true := by decide +kernel
/-- Rows 25024 to 25031. -/
theorem rows056 : run test 25024 8 = true := by decide +kernel
/-- Rows 25032 to 25039. -/
theorem rows057 : run test 25032 8 = true := by decide +kernel
/-- Rows 25040 to 25047. -/
theorem rows058 : run test 25040 8 = true := by decide +kernel
/-- Rows 25048 to 25055. -/
theorem rows059 : run test 25048 8 = true := by decide +kernel
/-- Rows 25056 to 25063. -/
theorem rows060 : run test 25056 8 = true := by decide +kernel
/-- Rows 25064 to 25071. -/
theorem rows061 : run test 25064 8 = true := by decide +kernel
/-- Rows 25072 to 25079. -/
theorem rows062 : run test 25072 8 = true := by decide +kernel
/-- Rows 25080 to 25087. -/
theorem rows063 : run test 25080 8 = true := by decide +kernel
/-- Rows 25088 to 25095. -/
theorem rows064 : run test 25088 8 = true := by decide +kernel
/-- Rows 25096 to 25103. -/
theorem rows065 : run test 25096 8 = true := by decide +kernel
/-- Rows 25104 to 25111. -/
theorem rows066 : run test 25104 8 = true := by decide +kernel
/-- Rows 25112 to 25119. -/
theorem rows067 : run test 25112 8 = true := by decide +kernel
/-- Rows 25120 to 25127. -/
theorem rows068 : run test 25120 8 = true := by decide +kernel
/-- Rows 25128 to 25135. -/
theorem rows069 : run test 25128 8 = true := by decide +kernel
/-- Rows 25136 to 25143. -/
theorem rows070 : run test 25136 8 = true := by decide +kernel
/-- Rows 25144 to 25151. -/
theorem rows071 : run test 25144 8 = true := by decide +kernel
/-- Rows 25152 to 25159. -/
theorem rows072 : run test 25152 8 = true := by decide +kernel
/-- Rows 25160 to 25167. -/
theorem rows073 : run test 25160 8 = true := by decide +kernel
/-- Rows 25168 to 25175. -/
theorem rows074 : run test 25168 8 = true := by decide +kernel
/-- Rows 25176 to 25183. -/
theorem rows075 : run test 25176 8 = true := by decide +kernel
/-- Rows 25184 to 25191. -/
theorem rows076 : run test 25184 8 = true := by decide +kernel
/-- Rows 25192 to 25199. -/
theorem rows077 : run test 25192 8 = true := by decide +kernel
/-- Rows 25200 to 25207. -/
theorem rows078 : run test 25200 8 = true := by decide +kernel
/-- Rows 25208 to 25215. -/
theorem rows079 : run test 25208 8 = true := by decide +kernel
/-- Rows 25216 to 25223. -/
theorem rows080 : run test 25216 8 = true := by decide +kernel
/-- Rows 25224 to 25231. -/
theorem rows081 : run test 25224 8 = true := by decide +kernel
/-- Rows 25232 to 25239. -/
theorem rows082 : run test 25232 8 = true := by decide +kernel
/-- Rows 25240 to 25247. -/
theorem rows083 : run test 25240 8 = true := by decide +kernel
/-- Rows 25248 to 25255. -/
theorem rows084 : run test 25248 8 = true := by decide +kernel
/-- Rows 25256 to 25263. -/
theorem rows085 : run test 25256 8 = true := by decide +kernel
/-- Rows 25264 to 25271. -/
theorem rows086 : run test 25264 8 = true := by decide +kernel
/-- Rows 25272 to 25279. -/
theorem rows087 : run test 25272 8 = true := by decide +kernel
/-- Rows 25280 to 25287. -/
theorem rows088 : run test 25280 8 = true := by decide +kernel
/-- Rows 25288 to 25295. -/
theorem rows089 : run test 25288 8 = true := by decide +kernel
/-- Rows 25296 to 25303. -/
theorem rows090 : run test 25296 8 = true := by decide +kernel
/-- Rows 25304 to 25311. -/
theorem rows091 : run test 25304 8 = true := by decide +kernel
/-- Rows 25312 to 25319. -/
theorem rows092 : run test 25312 8 = true := by decide +kernel
/-- Rows 25320 to 25327. -/
theorem rows093 : run test 25320 8 = true := by decide +kernel
/-- Rows 25328 to 25335. -/
theorem rows094 : run test 25328 8 = true := by decide +kernel
/-- Rows 25336 to 25343. -/
theorem rows095 : run test 25336 8 = true := by decide +kernel
/-- Rows 25344 to 25351. -/
theorem rows096 : run test 25344 8 = true := by decide +kernel
/-- Rows 25352 to 25359. -/
theorem rows097 : run test 25352 8 = true := by decide +kernel
/-- Rows 25360 to 25367. -/
theorem rows098 : run test 25360 8 = true := by decide +kernel
/-- Rows 25368 to 25375. -/
theorem rows099 : run test 25368 8 = true := by decide +kernel
/-- Rows 25376 to 25383. -/
theorem rows100 : run test 25376 8 = true := by decide +kernel
/-- Rows 25384 to 25391. -/
theorem rows101 : run test 25384 8 = true := by decide +kernel
/-- Rows 25392 to 25399. -/
theorem rows102 : run test 25392 8 = true := by decide +kernel
/-- Rows 25400 to 25407. -/
theorem rows103 : run test 25400 8 = true := by decide +kernel
/-- Rows 25408 to 25415. -/
theorem rows104 : run test 25408 8 = true := by decide +kernel
/-- Rows 25416 to 25423. -/
theorem rows105 : run test 25416 8 = true := by decide +kernel
/-- Rows 25424 to 25431. -/
theorem rows106 : run test 25424 8 = true := by decide +kernel
/-- Rows 25432 to 25439. -/
theorem rows107 : run test 25432 8 = true := by decide +kernel
/-- Rows 25440 to 25447. -/
theorem rows108 : run test 25440 8 = true := by decide +kernel
/-- Rows 25448 to 25455. -/
theorem rows109 : run test 25448 8 = true := by decide +kernel
/-- Rows 25456 to 25463. -/
theorem rows110 : run test 25456 8 = true := by decide +kernel
/-- Rows 25464 to 25471. -/
theorem rows111 : run test 25464 8 = true := by decide +kernel
/-- Rows 25472 to 25479. -/
theorem rows112 : run test 25472 8 = true := by decide +kernel
/-- Rows 25480 to 25487. -/
theorem rows113 : run test 25480 8 = true := by decide +kernel
/-- Rows 25488 to 25495. -/
theorem rows114 : run test 25488 8 = true := by decide +kernel
/-- Rows 25496 to 25503. -/
theorem rows115 : run test 25496 8 = true := by decide +kernel
/-- Rows 25504 to 25511. -/
theorem rows116 : run test 25504 8 = true := by decide +kernel
/-- Rows 25512 to 25519. -/
theorem rows117 : run test 25512 8 = true := by decide +kernel
/-- Rows 25520 to 25527. -/
theorem rows118 : run test 25520 8 = true := by decide +kernel
/-- Rows 25528 to 25535. -/
theorem rows119 : run test 25528 8 = true := by decide +kernel
/-- Rows 25536 to 25543. -/
theorem rows120 : run test 25536 8 = true := by decide +kernel
/-- Rows 25544 to 25551. -/
theorem rows121 : run test 25544 8 = true := by decide +kernel
/-- Rows 25552 to 25559. -/
theorem rows122 : run test 25552 8 = true := by decide +kernel
/-- Rows 25560 to 25567. -/
theorem rows123 : run test 25560 8 = true := by decide +kernel
/-- Rows 25568 to 25575. -/
theorem rows124 : run test 25568 8 = true := by decide +kernel
/-- Rows 25576 to 25583. -/
theorem rows125 : run test 25576 8 = true := by decide +kernel
/-- Rows 25584 to 25591. -/
theorem rows126 : run test 25584 8 = true := by decide +kernel
/-- Rows 25592 to 25599. -/
theorem rows127 : run test 25592 8 = true := by decide +kernel

/-- Rows 24576 to 24703 pass. -/
theorem upto0016 : Upto test 24576 128 :=
  Upto.nil (p := test) (a := 24576) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 24576 to 24831 pass. -/
theorem upto0032 : Upto test 24576 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 24576 to 24959 pass. -/
theorem upto0048 : Upto test 24576 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 24576 to 25087 pass. -/
theorem upto0064 : Upto test 24576 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 24576 to 25215 pass. -/
theorem upto0080 : Upto test 24576 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 24576 to 25343 pass. -/
theorem upto0096 : Upto test 24576 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 24576 to 25471 pass. -/
theorem upto0112 : Upto test 24576 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 24576 to 25599 pass. -/
theorem rows : Upto test 24576 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part024

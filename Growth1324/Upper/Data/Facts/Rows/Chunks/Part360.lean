import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201

/-! Rows 368640 to 369663 of the row test, window 360 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part360` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part360
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,
    1180,1181,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1225,1226,1227,1228,1435,1436,1437,1438,1439,
    1440,1441,1442,1443],[360],[145,146,147,148,149,153,179,180],[13912,13913,13914,13915,13916,13917,13918,13919,
    13921,13923,13925,13927,13928,13929,13930,13935,13936,13937,13938,13939,13940,13941,13942,13943,13944,13945,13946,
    13947,13948,13949,13950,13952,13953,13954,13956,13958,13960,13961,13962,13963,13964,13965,13967,13968,13969,13970,
    13974,13976,13977,13978,13979,13980,13982,13983,13984,13985,13986,13987,13989,13991,13995,13996,13997,13998,13999,
    14000,14002,14004,14012,14013,14014,14015,14016,14017,14018,14019,14020,14021,14022,14023,14024,14025,14026,14027,
    14028,14029,14030,14034,14036,14038,14039,14040,14042,14043,14044,14046,14047,14048,14049,14050,14051,14052,14053,
    14054,14055,14057,14059,14061,14062,14063,14065,14066,14067,14068,14069,14070,14072,14073,14074,14075,14078,14079,
    14081,14082,14083,14084,14085,14086,14087,14089,14090,14272,14273,14274,14275,14276,14277,14278,14279,14280,14281,
    14282,14283,14284,14285,14286,14287,14288,14289,14290,14291,14292,14293,14294,14295,14296,14297,14298,14299,14300,
    14301,14302,14303,14304,14305,14306,14307,14308,14309,14310,14311,14312,14313,14314,14315,14316,14317,14318,14319,
    14320,14321,14322,14323,14324,14325,15640,15641,15642,15643,15644,15645,15646,15647,15648,15657,15658,15659,15660,
    15661,15662,15663,15664,15665,15666,15667,15668,15669,15670,15671,15672,15673,15674,15675,15676,15677,15678,15679,
    15680,15681,15682,15683,15684,15685,15686,15687],[145,146,147,148,149,153,180],[968,969,970,971,972,973,974,975,
    976,977,978,979,980,981,982,983,984,985,986,987,988,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1187 (.fork 1176 (.fork 1171 (.fork 1169 (.fork 1168 (.fork 1167 (.one 1167
    Edges.chunk01167) (.one 1168 Edges.chunk01168)) (.one 1169 Edges.chunk01169)) (.fork 1170 (.one 1170
    Edges.chunk01170) (.one 1171 Edges.chunk01171))) (.fork 1174 (.fork 1173 (.fork 1172 (.one 1172 Edges.chunk01172)
    (.one 1173 Edges.chunk01173)) (.one 1174 Edges.chunk01174)) (.fork 1175 (.one 1175 Edges.chunk01175) (.one 1176
    Edges.chunk01176)))) (.fork 1181 (.fork 1179 (.fork 1178 (.fork 1177 (.one 1177 Edges.chunk01177) (.one 1178
    Edges.chunk01178)) (.one 1179 Edges.chunk01179)) (.fork 1180 (.one 1180 Edges.chunk01180) (.one 1181
    Edges.chunk01181))) (.fork 1185 (.fork 1184 (.fork 1183 (.one 1183 Edges.chunk01183) (.one 1184
    Edges.chunk01184)) (.one 1185 Edges.chunk01185)) (.fork 1186 (.one 1186 Edges.chunk01186) (.one 1187
    Edges.chunk01187))))) (.fork 1228 (.fork 1192 (.fork 1190 (.fork 1189 (.fork 1188 (.one 1188 Edges.chunk01188)
    (.one 1189 Edges.chunk01189)) (.one 1190 Edges.chunk01190)) (.fork 1191 (.one 1191 Edges.chunk01191) (.one 1192
    Edges.chunk01192))) (.fork 1226 (.fork 1225 (.fork 1193 (.one 1193 Edges.chunk01193) (.one 1225
    Edges.chunk01225)) (.one 1226 Edges.chunk01226)) (.fork 1227 (.one 1227 Edges.chunk01227) (.one 1228
    Edges.chunk01228)))) (.fork 1439 (.fork 1437 (.fork 1436 (.fork 1435 (.one 1435 Edges.chunk01435) (.one 1436
    Edges.chunk01436)) (.one 1437 Edges.chunk01437)) (.fork 1438 (.one 1438 Edges.chunk01438) (.one 1439
    Edges.chunk01439))) (.fork 1441 (.fork 1440 (.one 1440 Edges.chunk01440) (.one 1441 Edges.chunk01441))
    (.fork 1442 (.one 1442 Edges.chunk01442) (.one 1443 Edges.chunk01443))))))
  gauge := ChunkTree.get (.one 360 Gauges.chunk00360)
  start := ChunkTree.get (.fork 148 (.fork 146 (.fork 145 (.one 145 OutputStarts.chunk00145) (.one 146
    OutputStarts.chunk00146)) (.fork 147 (.one 147 OutputStarts.chunk00147) (.one 148 OutputStarts.chunk00148)))
    (.fork 153 (.fork 149 (.one 149 OutputStarts.chunk00149) (.one 153 OutputStarts.chunk00153)) (.fork 179 (.one 179
    OutputStarts.chunk00179) (.one 180 OutputStarts.chunk00180))))
  out := ChunkTree.get (.fork 14067 (.fork 13986 (.fork 13948 (.fork 13930 (.fork 13919 (.fork 13915 (.fork 13913
    (.fork 13912 (.one 13912 Outputs.chunk13912) (.one 13913 Outputs.chunk13913)) (.fork 13914 (.one 13914
    Outputs.chunk13914) (.one 13915 Outputs.chunk13915))) (.fork 13917 (.fork 13916 (.one 13916 Outputs.chunk13916)
    (.one 13917 Outputs.chunk13917)) (.fork 13918 (.one 13918 Outputs.chunk13918) (.one 13919 Outputs.chunk13919))))
    (.fork 13927 (.fork 13923 (.fork 13921 (.one 13921 Outputs.chunk13921) (.one 13923 Outputs.chunk13923))
    (.fork 13925 (.one 13925 Outputs.chunk13925) (.one 13927 Outputs.chunk13927))) (.fork 13929 (.fork 13928
    (.one 13928 Outputs.chunk13928) (.one 13929 Outputs.chunk13929)) (.one 13930 Outputs.chunk13930)))) (.fork 13941
    (.fork 13938 (.fork 13936 (.fork 13935 (.one 13935 Outputs.chunk13935) (.one 13936 Outputs.chunk13936))
    (.fork 13937 (.one 13937 Outputs.chunk13937) (.one 13938 Outputs.chunk13938))) (.fork 13940 (.fork 13939
    (.one 13939 Outputs.chunk13939) (.one 13940 Outputs.chunk13940)) (.one 13941 Outputs.chunk13941))) (.fork 13945
    (.fork 13943 (.fork 13942 (.one 13942 Outputs.chunk13942) (.one 13943 Outputs.chunk13943)) (.fork 13944
    (.one 13944 Outputs.chunk13944) (.one 13945 Outputs.chunk13945))) (.fork 13947 (.fork 13946 (.one 13946
    Outputs.chunk13946) (.one 13947 Outputs.chunk13947)) (.one 13948 Outputs.chunk13948))))) (.fork 13967
    (.fork 13958 (.fork 13953 (.fork 13950 (.fork 13949 (.one 13949 Outputs.chunk13949) (.one 13950
    Outputs.chunk13950)) (.fork 13952 (.one 13952 Outputs.chunk13952) (.one 13953 Outputs.chunk13953))) (.fork 13956
    (.fork 13954 (.one 13954 Outputs.chunk13954) (.one 13956 Outputs.chunk13956)) (.one 13958 Outputs.chunk13958)))
    (.fork 13963 (.fork 13961 (.fork 13960 (.one 13960 Outputs.chunk13960) (.one 13961 Outputs.chunk13961))
    (.fork 13962 (.one 13962 Outputs.chunk13962) (.one 13963 Outputs.chunk13963))) (.fork 13965 (.fork 13964
    (.one 13964 Outputs.chunk13964) (.one 13965 Outputs.chunk13965)) (.one 13967 Outputs.chunk13967)))) (.fork 13978
    (.fork 13974 (.fork 13969 (.fork 13968 (.one 13968 Outputs.chunk13968) (.one 13969 Outputs.chunk13969))
    (.fork 13970 (.one 13970 Outputs.chunk13970) (.one 13974 Outputs.chunk13974))) (.fork 13977 (.fork 13976
    (.one 13976 Outputs.chunk13976) (.one 13977 Outputs.chunk13977)) (.one 13978 Outputs.chunk13978))) (.fork 13983
    (.fork 13980 (.fork 13979 (.one 13979 Outputs.chunk13979) (.one 13980 Outputs.chunk13980)) (.fork 13982
    (.one 13982 Outputs.chunk13982) (.one 13983 Outputs.chunk13983))) (.fork 13985 (.fork 13984 (.one 13984
    Outputs.chunk13984) (.one 13985 Outputs.chunk13985)) (.one 13986 Outputs.chunk13986)))))) (.fork 14028
    (.fork 14014 (.fork 13998 (.fork 13995 (.fork 13989 (.fork 13987 (.one 13987 Outputs.chunk13987) (.one 13989
    Outputs.chunk13989)) (.fork 13991 (.one 13991 Outputs.chunk13991) (.one 13995 Outputs.chunk13995))) (.fork 13997
    (.fork 13996 (.one 13996 Outputs.chunk13996) (.one 13997 Outputs.chunk13997)) (.one 13998 Outputs.chunk13998)))
    (.fork 14004 (.fork 14000 (.fork 13999 (.one 13999 Outputs.chunk13999) (.one 14000 Outputs.chunk14000))
    (.fork 14002 (.one 14002 Outputs.chunk14002) (.one 14004 Outputs.chunk14004))) (.fork 14013 (.fork 14012
    (.one 14012 Outputs.chunk14012) (.one 14013 Outputs.chunk14013)) (.one 14014 Outputs.chunk14014)))) (.fork 14021
    (.fork 14018 (.fork 14016 (.fork 14015 (.one 14015 Outputs.chunk14015) (.one 14016 Outputs.chunk14016))
    (.fork 14017 (.one 14017 Outputs.chunk14017) (.one 14018 Outputs.chunk14018))) (.fork 14020 (.fork 14019
    (.one 14019 Outputs.chunk14019) (.one 14020 Outputs.chunk14020)) (.one 14021 Outputs.chunk14021))) (.fork 14025
    (.fork 14023 (.fork 14022 (.one 14022 Outputs.chunk14022) (.one 14023 Outputs.chunk14023)) (.fork 14024
    (.one 14024 Outputs.chunk14024) (.one 14025 Outputs.chunk14025))) (.fork 14027 (.fork 14026 (.one 14026
    Outputs.chunk14026) (.one 14027 Outputs.chunk14027)) (.one 14028 Outputs.chunk14028))))) (.fork 14049
    (.fork 14040 (.fork 14036 (.fork 14030 (.fork 14029 (.one 14029 Outputs.chunk14029) (.one 14030
    Outputs.chunk14030)) (.fork 14034 (.one 14034 Outputs.chunk14034) (.one 14036 Outputs.chunk14036))) (.fork 14039
    (.fork 14038 (.one 14038 Outputs.chunk14038) (.one 14039 Outputs.chunk14039)) (.one 14040 Outputs.chunk14040)))
    (.fork 14046 (.fork 14043 (.fork 14042 (.one 14042 Outputs.chunk14042) (.one 14043 Outputs.chunk14043))
    (.fork 14044 (.one 14044 Outputs.chunk14044) (.one 14046 Outputs.chunk14046))) (.fork 14048 (.fork 14047
    (.one 14047 Outputs.chunk14047) (.one 14048 Outputs.chunk14048)) (.one 14049 Outputs.chunk14049)))) (.fork 14057
    (.fork 14053 (.fork 14051 (.fork 14050 (.one 14050 Outputs.chunk14050) (.one 14051 Outputs.chunk14051))
    (.fork 14052 (.one 14052 Outputs.chunk14052) (.one 14053 Outputs.chunk14053))) (.fork 14055 (.fork 14054
    (.one 14054 Outputs.chunk14054) (.one 14055 Outputs.chunk14055)) (.one 14057 Outputs.chunk14057))) (.fork 14063
    (.fork 14061 (.fork 14059 (.one 14059 Outputs.chunk14059) (.one 14061 Outputs.chunk14061)) (.fork 14062
    (.one 14062 Outputs.chunk14062) (.one 14063 Outputs.chunk14063))) (.fork 14066 (.fork 14065 (.one 14065
    Outputs.chunk14065) (.one 14066 Outputs.chunk14066)) (.one 14067 Outputs.chunk14067))))))) (.fork 14309
    (.fork 14281 (.fork 14085 (.fork 14075 (.fork 14072 (.fork 14069 (.fork 14068 (.one 14068 Outputs.chunk14068)
    (.one 14069 Outputs.chunk14069)) (.fork 14070 (.one 14070 Outputs.chunk14070) (.one 14072 Outputs.chunk14072)))
    (.fork 14074 (.fork 14073 (.one 14073 Outputs.chunk14073) (.one 14074 Outputs.chunk14074)) (.one 14075
    Outputs.chunk14075))) (.fork 14082 (.fork 14079 (.fork 14078 (.one 14078 Outputs.chunk14078) (.one 14079
    Outputs.chunk14079)) (.fork 14081 (.one 14081 Outputs.chunk14081) (.one 14082 Outputs.chunk14082))) (.fork 14084
    (.fork 14083 (.one 14083 Outputs.chunk14083) (.one 14084 Outputs.chunk14084)) (.one 14085 Outputs.chunk14085))))
    (.fork 14274 (.fork 14090 (.fork 14087 (.fork 14086 (.one 14086 Outputs.chunk14086) (.one 14087
    Outputs.chunk14087)) (.fork 14089 (.one 14089 Outputs.chunk14089) (.one 14090 Outputs.chunk14090))) (.fork 14273
    (.fork 14272 (.one 14272 Outputs.chunk14272) (.one 14273 Outputs.chunk14273)) (.one 14274 Outputs.chunk14274)))
    (.fork 14278 (.fork 14276 (.fork 14275 (.one 14275 Outputs.chunk14275) (.one 14276 Outputs.chunk14276))
    (.fork 14277 (.one 14277 Outputs.chunk14277) (.one 14278 Outputs.chunk14278))) (.fork 14280 (.fork 14279
    (.one 14279 Outputs.chunk14279) (.one 14280 Outputs.chunk14280)) (.one 14281 Outputs.chunk14281))))) (.fork 14295
    (.fork 14288 (.fork 14285 (.fork 14283 (.fork 14282 (.one 14282 Outputs.chunk14282) (.one 14283
    Outputs.chunk14283)) (.fork 14284 (.one 14284 Outputs.chunk14284) (.one 14285 Outputs.chunk14285))) (.fork 14287
    (.fork 14286 (.one 14286 Outputs.chunk14286) (.one 14287 Outputs.chunk14287)) (.one 14288 Outputs.chunk14288)))
    (.fork 14292 (.fork 14290 (.fork 14289 (.one 14289 Outputs.chunk14289) (.one 14290 Outputs.chunk14290))
    (.fork 14291 (.one 14291 Outputs.chunk14291) (.one 14292 Outputs.chunk14292))) (.fork 14294 (.fork 14293
    (.one 14293 Outputs.chunk14293) (.one 14294 Outputs.chunk14294)) (.one 14295 Outputs.chunk14295)))) (.fork 14302
    (.fork 14299 (.fork 14297 (.fork 14296 (.one 14296 Outputs.chunk14296) (.one 14297 Outputs.chunk14297))
    (.fork 14298 (.one 14298 Outputs.chunk14298) (.one 14299 Outputs.chunk14299))) (.fork 14301 (.fork 14300
    (.one 14300 Outputs.chunk14300) (.one 14301 Outputs.chunk14301)) (.one 14302 Outputs.chunk14302))) (.fork 14306
    (.fork 14304 (.fork 14303 (.one 14303 Outputs.chunk14303) (.one 14304 Outputs.chunk14304)) (.fork 14305
    (.one 14305 Outputs.chunk14305) (.one 14306 Outputs.chunk14306))) (.fork 14308 (.fork 14307 (.one 14307
    Outputs.chunk14307) (.one 14308 Outputs.chunk14308)) (.one 14309 Outputs.chunk14309)))))) (.fork 15659
    (.fork 14323 (.fork 14316 (.fork 14313 (.fork 14311 (.fork 14310 (.one 14310 Outputs.chunk14310) (.one 14311
    Outputs.chunk14311)) (.fork 14312 (.one 14312 Outputs.chunk14312) (.one 14313 Outputs.chunk14313))) (.fork 14315
    (.fork 14314 (.one 14314 Outputs.chunk14314) (.one 14315 Outputs.chunk14315)) (.one 14316 Outputs.chunk14316)))
    (.fork 14320 (.fork 14318 (.fork 14317 (.one 14317 Outputs.chunk14317) (.one 14318 Outputs.chunk14318))
    (.fork 14319 (.one 14319 Outputs.chunk14319) (.one 14320 Outputs.chunk14320))) (.fork 14322 (.fork 14321
    (.one 14321 Outputs.chunk14321) (.one 14322 Outputs.chunk14322)) (.one 14323 Outputs.chunk14323)))) (.fork 15644
    (.fork 15641 (.fork 14325 (.fork 14324 (.one 14324 Outputs.chunk14324) (.one 14325 Outputs.chunk14325))
    (.fork 15640 (.one 15640 Outputs.chunk15640) (.one 15641 Outputs.chunk15641))) (.fork 15643 (.fork 15642
    (.one 15642 Outputs.chunk15642) (.one 15643 Outputs.chunk15643)) (.one 15644 Outputs.chunk15644))) (.fork 15648
    (.fork 15646 (.fork 15645 (.one 15645 Outputs.chunk15645) (.one 15646 Outputs.chunk15646)) (.fork 15647
    (.one 15647 Outputs.chunk15647) (.one 15648 Outputs.chunk15648))) (.fork 15658 (.fork 15657 (.one 15657
    Outputs.chunk15657) (.one 15658 Outputs.chunk15658)) (.one 15659 Outputs.chunk15659))))) (.fork 15673
    (.fork 15666 (.fork 15663 (.fork 15661 (.fork 15660 (.one 15660 Outputs.chunk15660) (.one 15661
    Outputs.chunk15661)) (.fork 15662 (.one 15662 Outputs.chunk15662) (.one 15663 Outputs.chunk15663))) (.fork 15665
    (.fork 15664 (.one 15664 Outputs.chunk15664) (.one 15665 Outputs.chunk15665)) (.one 15666 Outputs.chunk15666)))
    (.fork 15670 (.fork 15668 (.fork 15667 (.one 15667 Outputs.chunk15667) (.one 15668 Outputs.chunk15668))
    (.fork 15669 (.one 15669 Outputs.chunk15669) (.one 15670 Outputs.chunk15670))) (.fork 15672 (.fork 15671
    (.one 15671 Outputs.chunk15671) (.one 15672 Outputs.chunk15672)) (.one 15673 Outputs.chunk15673)))) (.fork 15680
    (.fork 15677 (.fork 15675 (.fork 15674 (.one 15674 Outputs.chunk15674) (.one 15675 Outputs.chunk15675))
    (.fork 15676 (.one 15676 Outputs.chunk15676) (.one 15677 Outputs.chunk15677))) (.fork 15679 (.fork 15678
    (.one 15678 Outputs.chunk15678) (.one 15679 Outputs.chunk15679)) (.one 15680 Outputs.chunk15680))) (.fork 15684
    (.fork 15682 (.fork 15681 (.one 15681 Outputs.chunk15681) (.one 15682 Outputs.chunk15682)) (.fork 15683
    (.one 15683 Outputs.chunk15683) (.one 15684 Outputs.chunk15684))) (.fork 15686 (.fork 15685 (.one 15685
    Outputs.chunk15685) (.one 15686 Outputs.chunk15686)) (.one 15687 Outputs.chunk15687))))))))
  cstart := ChunkTree.get (.fork 148 (.fork 146 (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 146
    CopyStarts.chunk00146)) (.fork 147 (.one 147 CopyStarts.chunk00147) (.one 148 CopyStarts.chunk00148))) (.fork 153
    (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 153 CopyStarts.chunk00153)) (.one 180 CopyStarts.chunk00180)))
  copy := ChunkTree.get (.fork 983 (.fork 975 (.fork 971 (.fork 969 (.fork 968 (.one 968 Copies.chunk00968) (.one 969
    Copies.chunk00969)) (.fork 970 (.one 970 Copies.chunk00970) (.one 971 Copies.chunk00971))) (.fork 973 (.fork 972
    (.one 972 Copies.chunk00972) (.one 973 Copies.chunk00973)) (.fork 974 (.one 974 Copies.chunk00974) (.one 975
    Copies.chunk00975)))) (.fork 979 (.fork 977 (.fork 976 (.one 976 Copies.chunk00976) (.one 977 Copies.chunk00977))
    (.fork 978 (.one 978 Copies.chunk00978) (.one 979 Copies.chunk00979))) (.fork 981 (.fork 980 (.one 980
    Copies.chunk00980) (.one 981 Copies.chunk00981)) (.fork 982 (.one 982 Copies.chunk00982) (.one 983
    Copies.chunk00983))))) (.fork 1008 (.fork 987 (.fork 985 (.fork 984 (.one 984 Copies.chunk00984) (.one 985
    Copies.chunk00985)) (.fork 986 (.one 986 Copies.chunk00986) (.one 987 Copies.chunk00987))) (.fork 1006 (.fork 988
    (.one 988 Copies.chunk00988) (.one 1006 Copies.chunk01006)) (.fork 1007 (.one 1007 Copies.chunk01007) (.one 1008
    Copies.chunk01008)))) (.fork 1012 (.fork 1010 (.fork 1009 (.one 1009 Copies.chunk01009) (.one 1010
    Copies.chunk01010)) (.fork 1011 (.one 1011 Copies.chunk01011) (.one 1012 Copies.chunk01012))) (.fork 1014
    (.fork 1013 (.one 1013 Copies.chunk01013) (.one 1014 Copies.chunk01014)) (.one 1015 Copies.chunk01015)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 368640 to 368647. -/
theorem rows000 : run test 368640 8 = true := by decide +kernel
/-- Rows 368648 to 368655. -/
theorem rows001 : run test 368648 8 = true := by decide +kernel
/-- Rows 368656 to 368663. -/
theorem rows002 : run test 368656 8 = true := by decide +kernel
/-- Rows 368664 to 368671. -/
theorem rows003 : run test 368664 8 = true := by decide +kernel
/-- Rows 368672 to 368679. -/
theorem rows004 : run test 368672 8 = true := by decide +kernel
/-- Rows 368680 to 368687. -/
theorem rows005 : run test 368680 8 = true := by decide +kernel
/-- Rows 368688 to 368695. -/
theorem rows006 : run test 368688 8 = true := by decide +kernel
/-- Rows 368696 to 368703. -/
theorem rows007 : run test 368696 8 = true := by decide +kernel
/-- Rows 368704 to 368711. -/
theorem rows008 : run test 368704 8 = true := by decide +kernel
/-- Rows 368712 to 368719. -/
theorem rows009 : run test 368712 8 = true := by decide +kernel
/-- Rows 368720 to 368727. -/
theorem rows010 : run test 368720 8 = true := by decide +kernel
/-- Rows 368728 to 368735. -/
theorem rows011 : run test 368728 8 = true := by decide +kernel
/-- Rows 368736 to 368743. -/
theorem rows012 : run test 368736 8 = true := by decide +kernel
/-- Rows 368744 to 368751. -/
theorem rows013 : run test 368744 8 = true := by decide +kernel
/-- Rows 368752 to 368759. -/
theorem rows014 : run test 368752 8 = true := by decide +kernel
/-- Rows 368760 to 368767. -/
theorem rows015 : run test 368760 8 = true := by decide +kernel
/-- Rows 368768 to 368775. -/
theorem rows016 : run test 368768 8 = true := by decide +kernel
/-- Rows 368776 to 368783. -/
theorem rows017 : run test 368776 8 = true := by decide +kernel
/-- Rows 368784 to 368791. -/
theorem rows018 : run test 368784 8 = true := by decide +kernel
/-- Rows 368792 to 368799. -/
theorem rows019 : run test 368792 8 = true := by decide +kernel
/-- Rows 368800 to 368807. -/
theorem rows020 : run test 368800 8 = true := by decide +kernel
/-- Rows 368808 to 368815. -/
theorem rows021 : run test 368808 8 = true := by decide +kernel
/-- Rows 368816 to 368823. -/
theorem rows022 : run test 368816 8 = true := by decide +kernel
/-- Rows 368824 to 368831. -/
theorem rows023 : run test 368824 8 = true := by decide +kernel
/-- Rows 368832 to 368839. -/
theorem rows024 : run test 368832 8 = true := by decide +kernel
/-- Rows 368840 to 368847. -/
theorem rows025 : run test 368840 8 = true := by decide +kernel
/-- Rows 368848 to 368855. -/
theorem rows026 : run test 368848 8 = true := by decide +kernel
/-- Rows 368856 to 368863. -/
theorem rows027 : run test 368856 8 = true := by decide +kernel
/-- Rows 368864 to 368871. -/
theorem rows028 : run test 368864 8 = true := by decide +kernel
/-- Rows 368872 to 368879. -/
theorem rows029 : run test 368872 8 = true := by decide +kernel
/-- Rows 368880 to 368887. -/
theorem rows030 : run test 368880 8 = true := by decide +kernel
/-- Rows 368888 to 368895. -/
theorem rows031 : run test 368888 8 = true := by decide +kernel
/-- Rows 368896 to 368903. -/
theorem rows032 : run test 368896 8 = true := by decide +kernel
/-- Rows 368904 to 368911. -/
theorem rows033 : run test 368904 8 = true := by decide +kernel
/-- Rows 368912 to 368919. -/
theorem rows034 : run test 368912 8 = true := by decide +kernel
/-- Rows 368920 to 368927. -/
theorem rows035 : run test 368920 8 = true := by decide +kernel
/-- Rows 368928 to 368935. -/
theorem rows036 : run test 368928 8 = true := by decide +kernel
/-- Rows 368936 to 368943. -/
theorem rows037 : run test 368936 8 = true := by decide +kernel
/-- Rows 368944 to 368951. -/
theorem rows038 : run test 368944 8 = true := by decide +kernel
/-- Rows 368952 to 368959. -/
theorem rows039 : run test 368952 8 = true := by decide +kernel
/-- Rows 368960 to 368967. -/
theorem rows040 : run test 368960 8 = true := by decide +kernel
/-- Rows 368968 to 368975. -/
theorem rows041 : run test 368968 8 = true := by decide +kernel
/-- Rows 368976 to 368983. -/
theorem rows042 : run test 368976 8 = true := by decide +kernel
/-- Rows 368984 to 368991. -/
theorem rows043 : run test 368984 8 = true := by decide +kernel
/-- Rows 368992 to 368999. -/
theorem rows044 : run test 368992 8 = true := by decide +kernel
/-- Rows 369000 to 369007. -/
theorem rows045 : run test 369000 8 = true := by decide +kernel
/-- Rows 369008 to 369015. -/
theorem rows046 : run test 369008 8 = true := by decide +kernel
/-- Rows 369016 to 369023. -/
theorem rows047 : run test 369016 8 = true := by decide +kernel
/-- Rows 369024 to 369031. -/
theorem rows048 : run test 369024 8 = true := by decide +kernel
/-- Rows 369032 to 369039. -/
theorem rows049 : run test 369032 8 = true := by decide +kernel
/-- Rows 369040 to 369047. -/
theorem rows050 : run test 369040 8 = true := by decide +kernel
/-- Rows 369048 to 369055. -/
theorem rows051 : run test 369048 8 = true := by decide +kernel
/-- Rows 369056 to 369063. -/
theorem rows052 : run test 369056 8 = true := by decide +kernel
/-- Rows 369064 to 369071. -/
theorem rows053 : run test 369064 8 = true := by decide +kernel
/-- Rows 369072 to 369079. -/
theorem rows054 : run test 369072 8 = true := by decide +kernel
/-- Rows 369080 to 369087. -/
theorem rows055 : run test 369080 8 = true := by decide +kernel
/-- Rows 369088 to 369095. -/
theorem rows056 : run test 369088 8 = true := by decide +kernel
/-- Rows 369096 to 369103. -/
theorem rows057 : run test 369096 8 = true := by decide +kernel
/-- Rows 369104 to 369111. -/
theorem rows058 : run test 369104 8 = true := by decide +kernel
/-- Rows 369112 to 369119. -/
theorem rows059 : run test 369112 8 = true := by decide +kernel
/-- Rows 369120 to 369127. -/
theorem rows060 : run test 369120 8 = true := by decide +kernel
/-- Rows 369128 to 369135. -/
theorem rows061 : run test 369128 8 = true := by decide +kernel
/-- Rows 369136 to 369143. -/
theorem rows062 : run test 369136 8 = true := by decide +kernel
/-- Rows 369144 to 369151. -/
theorem rows063 : run test 369144 8 = true := by decide +kernel
/-- Rows 369152 to 369159. -/
theorem rows064 : run test 369152 8 = true := by decide +kernel
/-- Rows 369160 to 369167. -/
theorem rows065 : run test 369160 8 = true := by decide +kernel
/-- Rows 369168 to 369175. -/
theorem rows066 : run test 369168 8 = true := by decide +kernel
/-- Rows 369176 to 369183. -/
theorem rows067 : run test 369176 8 = true := by decide +kernel
/-- Rows 369184 to 369191. -/
theorem rows068 : run test 369184 8 = true := by decide +kernel
/-- Rows 369192 to 369199. -/
theorem rows069 : run test 369192 8 = true := by decide +kernel
/-- Rows 369200 to 369207. -/
theorem rows070 : run test 369200 8 = true := by decide +kernel
/-- Rows 369208 to 369215. -/
theorem rows071 : run test 369208 8 = true := by decide +kernel
/-- Rows 369216 to 369223. -/
theorem rows072 : run test 369216 8 = true := by decide +kernel
/-- Rows 369224 to 369231. -/
theorem rows073 : run test 369224 8 = true := by decide +kernel
/-- Rows 369232 to 369239. -/
theorem rows074 : run test 369232 8 = true := by decide +kernel
/-- Rows 369240 to 369247. -/
theorem rows075 : run test 369240 8 = true := by decide +kernel
/-- Rows 369248 to 369255. -/
theorem rows076 : run test 369248 8 = true := by decide +kernel
/-- Rows 369256 to 369263. -/
theorem rows077 : run test 369256 8 = true := by decide +kernel
/-- Rows 369264 to 369271. -/
theorem rows078 : run test 369264 8 = true := by decide +kernel
/-- Rows 369272 to 369279. -/
theorem rows079 : run test 369272 8 = true := by decide +kernel
/-- Rows 369280 to 369287. -/
theorem rows080 : run test 369280 8 = true := by decide +kernel
/-- Rows 369288 to 369295. -/
theorem rows081 : run test 369288 8 = true := by decide +kernel
/-- Rows 369296 to 369303. -/
theorem rows082 : run test 369296 8 = true := by decide +kernel
/-- Rows 369304 to 369311. -/
theorem rows083 : run test 369304 8 = true := by decide +kernel
/-- Rows 369312 to 369319. -/
theorem rows084 : run test 369312 8 = true := by decide +kernel
/-- Rows 369320 to 369327. -/
theorem rows085 : run test 369320 8 = true := by decide +kernel
/-- Rows 369328 to 369335. -/
theorem rows086 : run test 369328 8 = true := by decide +kernel
/-- Rows 369336 to 369343. -/
theorem rows087 : run test 369336 8 = true := by decide +kernel
/-- Rows 369344 to 369351. -/
theorem rows088 : run test 369344 8 = true := by decide +kernel
/-- Rows 369352 to 369359. -/
theorem rows089 : run test 369352 8 = true := by decide +kernel
/-- Rows 369360 to 369367. -/
theorem rows090 : run test 369360 8 = true := by decide +kernel
/-- Rows 369368 to 369375. -/
theorem rows091 : run test 369368 8 = true := by decide +kernel
/-- Rows 369376 to 369383. -/
theorem rows092 : run test 369376 8 = true := by decide +kernel
/-- Rows 369384 to 369391. -/
theorem rows093 : run test 369384 8 = true := by decide +kernel
/-- Rows 369392 to 369399. -/
theorem rows094 : run test 369392 8 = true := by decide +kernel
/-- Rows 369400 to 369407. -/
theorem rows095 : run test 369400 8 = true := by decide +kernel
/-- Rows 369408 to 369415. -/
theorem rows096 : run test 369408 8 = true := by decide +kernel
/-- Rows 369416 to 369423. -/
theorem rows097 : run test 369416 8 = true := by decide +kernel
/-- Rows 369424 to 369431. -/
theorem rows098 : run test 369424 8 = true := by decide +kernel
/-- Rows 369432 to 369439. -/
theorem rows099 : run test 369432 8 = true := by decide +kernel
/-- Rows 369440 to 369447. -/
theorem rows100 : run test 369440 8 = true := by decide +kernel
/-- Rows 369448 to 369455. -/
theorem rows101 : run test 369448 8 = true := by decide +kernel
/-- Rows 369456 to 369463. -/
theorem rows102 : run test 369456 8 = true := by decide +kernel
/-- Rows 369464 to 369471. -/
theorem rows103 : run test 369464 8 = true := by decide +kernel
/-- Rows 369472 to 369479. -/
theorem rows104 : run test 369472 8 = true := by decide +kernel
/-- Rows 369480 to 369487. -/
theorem rows105 : run test 369480 8 = true := by decide +kernel
/-- Rows 369488 to 369495. -/
theorem rows106 : run test 369488 8 = true := by decide +kernel
/-- Rows 369496 to 369503. -/
theorem rows107 : run test 369496 8 = true := by decide +kernel
/-- Rows 369504 to 369511. -/
theorem rows108 : run test 369504 8 = true := by decide +kernel
/-- Rows 369512 to 369519. -/
theorem rows109 : run test 369512 8 = true := by decide +kernel
/-- Rows 369520 to 369527. -/
theorem rows110 : run test 369520 8 = true := by decide +kernel
/-- Rows 369528 to 369535. -/
theorem rows111 : run test 369528 8 = true := by decide +kernel
/-- Rows 369536 to 369543. -/
theorem rows112 : run test 369536 8 = true := by decide +kernel
/-- Rows 369544 to 369551. -/
theorem rows113 : run test 369544 8 = true := by decide +kernel
/-- Rows 369552 to 369559. -/
theorem rows114 : run test 369552 8 = true := by decide +kernel
/-- Rows 369560 to 369567. -/
theorem rows115 : run test 369560 8 = true := by decide +kernel
/-- Rows 369568 to 369575. -/
theorem rows116 : run test 369568 8 = true := by decide +kernel
/-- Rows 369576 to 369583. -/
theorem rows117 : run test 369576 8 = true := by decide +kernel
/-- Rows 369584 to 369591. -/
theorem rows118 : run test 369584 8 = true := by decide +kernel
/-- Rows 369592 to 369599. -/
theorem rows119 : run test 369592 8 = true := by decide +kernel
/-- Rows 369600 to 369607. -/
theorem rows120 : run test 369600 8 = true := by decide +kernel
/-- Rows 369608 to 369615. -/
theorem rows121 : run test 369608 8 = true := by decide +kernel
/-- Rows 369616 to 369623. -/
theorem rows122 : run test 369616 8 = true := by decide +kernel
/-- Rows 369624 to 369631. -/
theorem rows123 : run test 369624 8 = true := by decide +kernel
/-- Rows 369632 to 369639. -/
theorem rows124 : run test 369632 8 = true := by decide +kernel
/-- Rows 369640 to 369647. -/
theorem rows125 : run test 369640 8 = true := by decide +kernel
/-- Rows 369648 to 369655. -/
theorem rows126 : run test 369648 8 = true := by decide +kernel
/-- Rows 369656 to 369663. -/
theorem rows127 : run test 369656 8 = true := by decide +kernel

/-- Rows 368640 to 368767 pass. -/
theorem upto0016 : Upto test 368640 128 :=
  Upto.nil (p := test) (a := 368640) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 368640 to 368895 pass. -/
theorem upto0032 : Upto test 368640 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 368640 to 369023 pass. -/
theorem upto0048 : Upto test 368640 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 368640 to 369151 pass. -/
theorem upto0064 : Upto test 368640 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 368640 to 369279 pass. -/
theorem upto0080 : Upto test 368640 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 368640 to 369407 pass. -/
theorem upto0096 : Upto test 368640 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 368640 to 369535 pass. -/
theorem upto0112 : Upto test 368640 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 368640 to 369663 pass. -/
theorem rows : Upto test 368640 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part360

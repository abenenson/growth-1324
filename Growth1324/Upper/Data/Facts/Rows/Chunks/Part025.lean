import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part013
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part030

/-! Rows 25600 to 26623 of the row test, window 25 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part025` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part025
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[32,33,34,35,36,37,38,98,99,100,101,102,103],[25],[4,12,13],[1048,
    1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,1063,1064,1065,1066,1067,1068,1069,1070,
    1071,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,1090,1091,1092,
    1093,1094,1095,1096,1097,1098,1099,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,
    1120,1121,1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,
    1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,
    1164,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,
    1186,1187,1188,1189,1190,1191,1193,1194,1195,1196,1197,1198,1199,1201,1202,1203,1204,1205,1206,1207,1208,1209,
    1210,1211,1212,1213,1214,1215,1216,1217,1218,1219,1220,2344,2345,2346,2347,2348,2349,2350,2351,2352,2353,2354,
    2355,2356,2357,2358,2359,2360,2361,2362,2363,2364,2365],[4,12,13],[181,182,183],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 38 (.fork 35 (.fork 33 (.fork 32 (.one 32 Edges.chunk00032) (.one 33
    Edges.chunk00033)) (.fork 34 (.one 34 Edges.chunk00034) (.one 35 Edges.chunk00035))) (.fork 37 (.fork 36 (.one 36
    Edges.chunk00036) (.one 37 Edges.chunk00037)) (.one 38 Edges.chunk00038))) (.fork 100 (.fork 99 (.fork 98
    (.one 98 Edges.chunk00098) (.one 99 Edges.chunk00099)) (.one 100 Edges.chunk00100)) (.fork 102 (.fork 101
    (.one 101 Edges.chunk00101) (.one 102 Edges.chunk00102)) (.one 103 Edges.chunk00103))))
  gauge := ChunkTree.get (.one 25 Gauges.chunk00025)
  start := ChunkTree.get (.fork 12 (.fork 4 (.one 4 OutputStarts.chunk00004) (.one 12 OutputStarts.chunk00012))
    (.one 13 OutputStarts.chunk00013))
  out := ChunkTree.get (.fork 1146 (.fork 1094 (.fork 1071 (.fork 1059 (.fork 1053 (.fork 1050 (.fork 1049
    (.fork 1048 (.one 1048 Outputs.chunk01048) (.one 1049 Outputs.chunk01049)) (.one 1050 Outputs.chunk01050))
    (.fork 1052 (.fork 1051 (.one 1051 Outputs.chunk01051) (.one 1052 Outputs.chunk01052)) (.one 1053
    Outputs.chunk01053))) (.fork 1056 (.fork 1055 (.fork 1054 (.one 1054 Outputs.chunk01054) (.one 1055
    Outputs.chunk01055)) (.one 1056 Outputs.chunk01056)) (.fork 1058 (.fork 1057 (.one 1057 Outputs.chunk01057)
    (.one 1058 Outputs.chunk01058)) (.one 1059 Outputs.chunk01059)))) (.fork 1065 (.fork 1062 (.fork 1061 (.fork 1060
    (.one 1060 Outputs.chunk01060) (.one 1061 Outputs.chunk01061)) (.one 1062 Outputs.chunk01062)) (.fork 1064
    (.fork 1063 (.one 1063 Outputs.chunk01063) (.one 1064 Outputs.chunk01064)) (.one 1065 Outputs.chunk01065)))
    (.fork 1068 (.fork 1067 (.fork 1066 (.one 1066 Outputs.chunk01066) (.one 1067 Outputs.chunk01067)) (.one 1068
    Outputs.chunk01068)) (.fork 1070 (.fork 1069 (.one 1069 Outputs.chunk01069) (.one 1070 Outputs.chunk01070))
    (.one 1071 Outputs.chunk01071))))) (.fork 1083 (.fork 1077 (.fork 1074 (.fork 1073 (.fork 1072 (.one 1072
    Outputs.chunk01072) (.one 1073 Outputs.chunk01073)) (.one 1074 Outputs.chunk01074)) (.fork 1076 (.fork 1075
    (.one 1075 Outputs.chunk01075) (.one 1076 Outputs.chunk01076)) (.one 1077 Outputs.chunk01077))) (.fork 1080
    (.fork 1079 (.fork 1078 (.one 1078 Outputs.chunk01078) (.one 1079 Outputs.chunk01079)) (.one 1080
    Outputs.chunk01080)) (.fork 1082 (.fork 1081 (.one 1081 Outputs.chunk01081) (.one 1082 Outputs.chunk01082))
    (.one 1083 Outputs.chunk01083)))) (.fork 1089 (.fork 1086 (.fork 1085 (.fork 1084 (.one 1084 Outputs.chunk01084)
    (.one 1085 Outputs.chunk01085)) (.one 1086 Outputs.chunk01086)) (.fork 1088 (.fork 1087 (.one 1087
    Outputs.chunk01087) (.one 1088 Outputs.chunk01088)) (.one 1089 Outputs.chunk01089))) (.fork 1092 (.fork 1091
    (.fork 1090 (.one 1090 Outputs.chunk01090) (.one 1091 Outputs.chunk01091)) (.one 1092 Outputs.chunk01092))
    (.fork 1093 (.one 1093 Outputs.chunk01093) (.one 1094 Outputs.chunk01094)))))) (.fork 1123 (.fork 1111
    (.fork 1105 (.fork 1097 (.fork 1096 (.fork 1095 (.one 1095 Outputs.chunk01095) (.one 1096 Outputs.chunk01096))
    (.one 1097 Outputs.chunk01097)) (.fork 1099 (.fork 1098 (.one 1098 Outputs.chunk01098) (.one 1099
    Outputs.chunk01099)) (.one 1105 Outputs.chunk01105))) (.fork 1108 (.fork 1107 (.fork 1106 (.one 1106
    Outputs.chunk01106) (.one 1107 Outputs.chunk01107)) (.one 1108 Outputs.chunk01108)) (.fork 1110 (.fork 1109
    (.one 1109 Outputs.chunk01109) (.one 1110 Outputs.chunk01110)) (.one 1111 Outputs.chunk01111)))) (.fork 1117
    (.fork 1114 (.fork 1113 (.fork 1112 (.one 1112 Outputs.chunk01112) (.one 1113 Outputs.chunk01113)) (.one 1114
    Outputs.chunk01114)) (.fork 1116 (.fork 1115 (.one 1115 Outputs.chunk01115) (.one 1116 Outputs.chunk01116))
    (.one 1117 Outputs.chunk01117))) (.fork 1120 (.fork 1119 (.fork 1118 (.one 1118 Outputs.chunk01118) (.one 1119
    Outputs.chunk01119)) (.one 1120 Outputs.chunk01120)) (.fork 1122 (.fork 1121 (.one 1121 Outputs.chunk01121)
    (.one 1122 Outputs.chunk01122)) (.one 1123 Outputs.chunk01123))))) (.fork 1135 (.fork 1129 (.fork 1126
    (.fork 1125 (.fork 1124 (.one 1124 Outputs.chunk01124) (.one 1125 Outputs.chunk01125)) (.one 1126
    Outputs.chunk01126)) (.fork 1128 (.fork 1127 (.one 1127 Outputs.chunk01127) (.one 1128 Outputs.chunk01128))
    (.one 1129 Outputs.chunk01129))) (.fork 1132 (.fork 1131 (.fork 1130 (.one 1130 Outputs.chunk01130) (.one 1131
    Outputs.chunk01131)) (.one 1132 Outputs.chunk01132)) (.fork 1134 (.fork 1133 (.one 1133 Outputs.chunk01133)
    (.one 1134 Outputs.chunk01134)) (.one 1135 Outputs.chunk01135)))) (.fork 1141 (.fork 1138 (.fork 1137 (.fork 1136
    (.one 1136 Outputs.chunk01136) (.one 1137 Outputs.chunk01137)) (.one 1138 Outputs.chunk01138)) (.fork 1140
    (.fork 1139 (.one 1139 Outputs.chunk01139) (.one 1140 Outputs.chunk01140)) (.one 1141 Outputs.chunk01141)))
    (.fork 1144 (.fork 1143 (.fork 1142 (.one 1142 Outputs.chunk01142) (.one 1143 Outputs.chunk01143)) (.one 1144
    Outputs.chunk01144)) (.fork 1145 (.one 1145 Outputs.chunk01145) (.one 1146 Outputs.chunk01146))))))) (.fork 1194
    (.fork 1170 (.fork 1158 (.fork 1152 (.fork 1149 (.fork 1148 (.fork 1147 (.one 1147 Outputs.chunk01147) (.one 1148
    Outputs.chunk01148)) (.one 1149 Outputs.chunk01149)) (.fork 1151 (.fork 1150 (.one 1150 Outputs.chunk01150)
    (.one 1151 Outputs.chunk01151)) (.one 1152 Outputs.chunk01152))) (.fork 1155 (.fork 1154 (.fork 1153 (.one 1153
    Outputs.chunk01153) (.one 1154 Outputs.chunk01154)) (.one 1155 Outputs.chunk01155)) (.fork 1157 (.fork 1156
    (.one 1156 Outputs.chunk01156) (.one 1157 Outputs.chunk01157)) (.one 1158 Outputs.chunk01158)))) (.fork 1164
    (.fork 1161 (.fork 1160 (.fork 1159 (.one 1159 Outputs.chunk01159) (.one 1160 Outputs.chunk01160)) (.one 1161
    Outputs.chunk01161)) (.fork 1163 (.fork 1162 (.one 1162 Outputs.chunk01162) (.one 1163 Outputs.chunk01163))
    (.one 1164 Outputs.chunk01164))) (.fork 1167 (.fork 1166 (.fork 1165 (.one 1165 Outputs.chunk01165) (.one 1166
    Outputs.chunk01166)) (.one 1167 Outputs.chunk01167)) (.fork 1169 (.fork 1168 (.one 1168 Outputs.chunk01168)
    (.one 1169 Outputs.chunk01169)) (.one 1170 Outputs.chunk01170))))) (.fork 1182 (.fork 1176 (.fork 1173
    (.fork 1172 (.fork 1171 (.one 1171 Outputs.chunk01171) (.one 1172 Outputs.chunk01172)) (.one 1173
    Outputs.chunk01173)) (.fork 1175 (.fork 1174 (.one 1174 Outputs.chunk01174) (.one 1175 Outputs.chunk01175))
    (.one 1176 Outputs.chunk01176))) (.fork 1179 (.fork 1178 (.fork 1177 (.one 1177 Outputs.chunk01177) (.one 1178
    Outputs.chunk01178)) (.one 1179 Outputs.chunk01179)) (.fork 1181 (.fork 1180 (.one 1180 Outputs.chunk01180)
    (.one 1181 Outputs.chunk01181)) (.one 1182 Outputs.chunk01182)))) (.fork 1188 (.fork 1185 (.fork 1184 (.fork 1183
    (.one 1183 Outputs.chunk01183) (.one 1184 Outputs.chunk01184)) (.one 1185 Outputs.chunk01185)) (.fork 1187
    (.fork 1186 (.one 1186 Outputs.chunk01186) (.one 1187 Outputs.chunk01187)) (.one 1188 Outputs.chunk01188)))
    (.fork 1191 (.fork 1190 (.fork 1189 (.one 1189 Outputs.chunk01189) (.one 1190 Outputs.chunk01190)) (.one 1191
    Outputs.chunk01191)) (.fork 1193 (.one 1193 Outputs.chunk01193) (.one 1194 Outputs.chunk01194)))))) (.fork 1219
    (.fork 1207 (.fork 1201 (.fork 1197 (.fork 1196 (.fork 1195 (.one 1195 Outputs.chunk01195) (.one 1196
    Outputs.chunk01196)) (.one 1197 Outputs.chunk01197)) (.fork 1199 (.fork 1198 (.one 1198 Outputs.chunk01198)
    (.one 1199 Outputs.chunk01199)) (.one 1201 Outputs.chunk01201))) (.fork 1204 (.fork 1203 (.fork 1202 (.one 1202
    Outputs.chunk01202) (.one 1203 Outputs.chunk01203)) (.one 1204 Outputs.chunk01204)) (.fork 1206 (.fork 1205
    (.one 1205 Outputs.chunk01205) (.one 1206 Outputs.chunk01206)) (.one 1207 Outputs.chunk01207)))) (.fork 1213
    (.fork 1210 (.fork 1209 (.fork 1208 (.one 1208 Outputs.chunk01208) (.one 1209 Outputs.chunk01209)) (.one 1210
    Outputs.chunk01210)) (.fork 1212 (.fork 1211 (.one 1211 Outputs.chunk01211) (.one 1212 Outputs.chunk01212))
    (.one 1213 Outputs.chunk01213))) (.fork 1216 (.fork 1215 (.fork 1214 (.one 1214 Outputs.chunk01214) (.one 1215
    Outputs.chunk01215)) (.one 1216 Outputs.chunk01216)) (.fork 1218 (.fork 1217 (.one 1217 Outputs.chunk01217)
    (.one 1218 Outputs.chunk01218)) (.one 1219 Outputs.chunk01219))))) (.fork 2354 (.fork 2348 (.fork 2345
    (.fork 2344 (.fork 1220 (.one 1220 Outputs.chunk01220) (.one 2344 Outputs.chunk02344)) (.one 2345
    Outputs.chunk02345)) (.fork 2347 (.fork 2346 (.one 2346 Outputs.chunk02346) (.one 2347 Outputs.chunk02347))
    (.one 2348 Outputs.chunk02348))) (.fork 2351 (.fork 2350 (.fork 2349 (.one 2349 Outputs.chunk02349) (.one 2350
    Outputs.chunk02350)) (.one 2351 Outputs.chunk02351)) (.fork 2353 (.fork 2352 (.one 2352 Outputs.chunk02352)
    (.one 2353 Outputs.chunk02353)) (.one 2354 Outputs.chunk02354)))) (.fork 2360 (.fork 2357 (.fork 2356 (.fork 2355
    (.one 2355 Outputs.chunk02355) (.one 2356 Outputs.chunk02356)) (.one 2357 Outputs.chunk02357)) (.fork 2359
    (.fork 2358 (.one 2358 Outputs.chunk02358) (.one 2359 Outputs.chunk02359)) (.one 2360 Outputs.chunk02360)))
    (.fork 2363 (.fork 2362 (.fork 2361 (.one 2361 Outputs.chunk02361) (.one 2362 Outputs.chunk02362)) (.one 2363
    Outputs.chunk02363)) (.fork 2364 (.one 2364 Outputs.chunk02364) (.one 2365 Outputs.chunk02365))))))))
  cstart := ChunkTree.get (.fork 12 (.fork 4 (.one 4 CopyStarts.chunk00004) (.one 12 CopyStarts.chunk00012)) (.one 13
    CopyStarts.chunk00013))
  copy := ChunkTree.get (.fork 182 (.fork 181 (.one 181 Copies.chunk00181) (.one 182 Copies.chunk00182)) (.one 183
    Copies.chunk00183))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 25600 to 25607. -/
theorem rows000 : run test 25600 8 = true := by decide +kernel
/-- Rows 25608 to 25615. -/
theorem rows001 : run test 25608 8 = true := by decide +kernel
/-- Rows 25616 to 25623. -/
theorem rows002 : run test 25616 8 = true := by decide +kernel
/-- Rows 25624 to 25631. -/
theorem rows003 : run test 25624 8 = true := by decide +kernel
/-- Rows 25632 to 25639. -/
theorem rows004 : run test 25632 8 = true := by decide +kernel
/-- Rows 25640 to 25647. -/
theorem rows005 : run test 25640 8 = true := by decide +kernel
/-- Rows 25648 to 25655. -/
theorem rows006 : run test 25648 8 = true := by decide +kernel
/-- Rows 25656 to 25663. -/
theorem rows007 : run test 25656 8 = true := by decide +kernel
/-- Rows 25664 to 25671. -/
theorem rows008 : run test 25664 8 = true := by decide +kernel
/-- Rows 25672 to 25679. -/
theorem rows009 : run test 25672 8 = true := by decide +kernel
/-- Rows 25680 to 25687. -/
theorem rows010 : run test 25680 8 = true := by decide +kernel
/-- Rows 25688 to 25695. -/
theorem rows011 : run test 25688 8 = true := by decide +kernel
/-- Rows 25696 to 25703. -/
theorem rows012 : run test 25696 8 = true := by decide +kernel
/-- Rows 25704 to 25711. -/
theorem rows013 : run test 25704 8 = true := by decide +kernel
/-- Rows 25712 to 25719. -/
theorem rows014 : run test 25712 8 = true := by decide +kernel
/-- Rows 25720 to 25727. -/
theorem rows015 : run test 25720 8 = true := by decide +kernel
/-- Rows 25728 to 25735. -/
theorem rows016 : run test 25728 8 = true := by decide +kernel
/-- Rows 25736 to 25743. -/
theorem rows017 : run test 25736 8 = true := by decide +kernel
/-- Rows 25744 to 25751. -/
theorem rows018 : run test 25744 8 = true := by decide +kernel
/-- Rows 25752 to 25759. -/
theorem rows019 : run test 25752 8 = true := by decide +kernel
/-- Rows 25760 to 25767. -/
theorem rows020 : run test 25760 8 = true := by decide +kernel
/-- Rows 25768 to 25775. -/
theorem rows021 : run test 25768 8 = true := by decide +kernel
/-- Rows 25776 to 25783. -/
theorem rows022 : run test 25776 8 = true := by decide +kernel
/-- Rows 25784 to 25791. -/
theorem rows023 : run test 25784 8 = true := by decide +kernel
/-- Rows 25792 to 25799. -/
theorem rows024 : run test 25792 8 = true := by decide +kernel
/-- Rows 25800 to 25807. -/
theorem rows025 : run test 25800 8 = true := by decide +kernel
/-- Rows 25808 to 25815. -/
theorem rows026 : run test 25808 8 = true := by decide +kernel
/-- Rows 25816 to 25823. -/
theorem rows027 : run test 25816 8 = true := by decide +kernel
/-- Rows 25824 to 25831. -/
theorem rows028 : run test 25824 8 = true := by decide +kernel
/-- Rows 25832 to 25839. -/
theorem rows029 : run test 25832 8 = true := by decide +kernel
/-- Rows 25840 to 25847. -/
theorem rows030 : run test 25840 8 = true := by decide +kernel
/-- Rows 25848 to 25855. -/
theorem rows031 : run test 25848 8 = true := by decide +kernel
/-- Rows 25856 to 25863. -/
theorem rows032 : run test 25856 8 = true := by decide +kernel
/-- Rows 25864 to 25871. -/
theorem rows033 : run test 25864 8 = true := by decide +kernel
/-- Rows 25872 to 25879. -/
theorem rows034 : run test 25872 8 = true := by decide +kernel
/-- Rows 25880 to 25887. -/
theorem rows035 : run test 25880 8 = true := by decide +kernel
/-- Rows 25888 to 25895. -/
theorem rows036 : run test 25888 8 = true := by decide +kernel
/-- Rows 25896 to 25903. -/
theorem rows037 : run test 25896 8 = true := by decide +kernel
/-- Rows 25904 to 25911. -/
theorem rows038 : run test 25904 8 = true := by decide +kernel
/-- Rows 25912 to 25919. -/
theorem rows039 : run test 25912 8 = true := by decide +kernel
/-- Rows 25920 to 25927. -/
theorem rows040 : run test 25920 8 = true := by decide +kernel
/-- Rows 25928 to 25935. -/
theorem rows041 : run test 25928 8 = true := by decide +kernel
/-- Rows 25936 to 25943. -/
theorem rows042 : run test 25936 8 = true := by decide +kernel
/-- Rows 25944 to 25951. -/
theorem rows043 : run test 25944 8 = true := by decide +kernel
/-- Rows 25952 to 25959. -/
theorem rows044 : run test 25952 8 = true := by decide +kernel
/-- Rows 25960 to 25967. -/
theorem rows045 : run test 25960 8 = true := by decide +kernel
/-- Rows 25968 to 25975. -/
theorem rows046 : run test 25968 8 = true := by decide +kernel
/-- Rows 25976 to 25983. -/
theorem rows047 : run test 25976 8 = true := by decide +kernel
/-- Rows 25984 to 25991. -/
theorem rows048 : run test 25984 8 = true := by decide +kernel
/-- Rows 25992 to 25999. -/
theorem rows049 : run test 25992 8 = true := by decide +kernel
/-- Rows 26000 to 26007. -/
theorem rows050 : run test 26000 8 = true := by decide +kernel
/-- Rows 26008 to 26015. -/
theorem rows051 : run test 26008 8 = true := by decide +kernel
/-- Rows 26016 to 26023. -/
theorem rows052 : run test 26016 8 = true := by decide +kernel
/-- Rows 26024 to 26031. -/
theorem rows053 : run test 26024 8 = true := by decide +kernel
/-- Rows 26032 to 26039. -/
theorem rows054 : run test 26032 8 = true := by decide +kernel
/-- Rows 26040 to 26047. -/
theorem rows055 : run test 26040 8 = true := by decide +kernel
/-- Rows 26048 to 26055. -/
theorem rows056 : run test 26048 8 = true := by decide +kernel
/-- Rows 26056 to 26063. -/
theorem rows057 : run test 26056 8 = true := by decide +kernel
/-- Rows 26064 to 26071. -/
theorem rows058 : run test 26064 8 = true := by decide +kernel
/-- Rows 26072 to 26079. -/
theorem rows059 : run test 26072 8 = true := by decide +kernel
/-- Rows 26080 to 26087. -/
theorem rows060 : run test 26080 8 = true := by decide +kernel
/-- Rows 26088 to 26095. -/
theorem rows061 : run test 26088 8 = true := by decide +kernel
/-- Rows 26096 to 26103. -/
theorem rows062 : run test 26096 8 = true := by decide +kernel
/-- Rows 26104 to 26111. -/
theorem rows063 : run test 26104 8 = true := by decide +kernel
/-- Rows 26112 to 26119. -/
theorem rows064 : run test 26112 8 = true := by decide +kernel
/-- Rows 26120 to 26127. -/
theorem rows065 : run test 26120 8 = true := by decide +kernel
/-- Rows 26128 to 26135. -/
theorem rows066 : run test 26128 8 = true := by decide +kernel
/-- Rows 26136 to 26143. -/
theorem rows067 : run test 26136 8 = true := by decide +kernel
/-- Rows 26144 to 26151. -/
theorem rows068 : run test 26144 8 = true := by decide +kernel
/-- Rows 26152 to 26159. -/
theorem rows069 : run test 26152 8 = true := by decide +kernel
/-- Rows 26160 to 26167. -/
theorem rows070 : run test 26160 8 = true := by decide +kernel
/-- Rows 26168 to 26175. -/
theorem rows071 : run test 26168 8 = true := by decide +kernel
/-- Rows 26176 to 26183. -/
theorem rows072 : run test 26176 8 = true := by decide +kernel
/-- Rows 26184 to 26191. -/
theorem rows073 : run test 26184 8 = true := by decide +kernel
/-- Rows 26192 to 26199. -/
theorem rows074 : run test 26192 8 = true := by decide +kernel
/-- Rows 26200 to 26207. -/
theorem rows075 : run test 26200 8 = true := by decide +kernel
/-- Rows 26208 to 26215. -/
theorem rows076 : run test 26208 8 = true := by decide +kernel
/-- Rows 26216 to 26223. -/
theorem rows077 : run test 26216 8 = true := by decide +kernel
/-- Rows 26224 to 26231. -/
theorem rows078 : run test 26224 8 = true := by decide +kernel
/-- Rows 26232 to 26239. -/
theorem rows079 : run test 26232 8 = true := by decide +kernel
/-- Rows 26240 to 26247. -/
theorem rows080 : run test 26240 8 = true := by decide +kernel
/-- Rows 26248 to 26255. -/
theorem rows081 : run test 26248 8 = true := by decide +kernel
/-- Rows 26256 to 26263. -/
theorem rows082 : run test 26256 8 = true := by decide +kernel
/-- Rows 26264 to 26271. -/
theorem rows083 : run test 26264 8 = true := by decide +kernel
/-- Rows 26272 to 26279. -/
theorem rows084 : run test 26272 8 = true := by decide +kernel
/-- Rows 26280 to 26287. -/
theorem rows085 : run test 26280 8 = true := by decide +kernel
/-- Rows 26288 to 26295. -/
theorem rows086 : run test 26288 8 = true := by decide +kernel
/-- Rows 26296 to 26303. -/
theorem rows087 : run test 26296 8 = true := by decide +kernel
/-- Rows 26304 to 26311. -/
theorem rows088 : run test 26304 8 = true := by decide +kernel
/-- Rows 26312 to 26319. -/
theorem rows089 : run test 26312 8 = true := by decide +kernel
/-- Rows 26320 to 26327. -/
theorem rows090 : run test 26320 8 = true := by decide +kernel
/-- Rows 26328 to 26335. -/
theorem rows091 : run test 26328 8 = true := by decide +kernel
/-- Rows 26336 to 26343. -/
theorem rows092 : run test 26336 8 = true := by decide +kernel
/-- Rows 26344 to 26351. -/
theorem rows093 : run test 26344 8 = true := by decide +kernel
/-- Rows 26352 to 26359. -/
theorem rows094 : run test 26352 8 = true := by decide +kernel
/-- Rows 26360 to 26367. -/
theorem rows095 : run test 26360 8 = true := by decide +kernel
/-- Rows 26368 to 26375. -/
theorem rows096 : run test 26368 8 = true := by decide +kernel
/-- Rows 26376 to 26383. -/
theorem rows097 : run test 26376 8 = true := by decide +kernel
/-- Rows 26384 to 26391. -/
theorem rows098 : run test 26384 8 = true := by decide +kernel
/-- Rows 26392 to 26399. -/
theorem rows099 : run test 26392 8 = true := by decide +kernel
/-- Rows 26400 to 26407. -/
theorem rows100 : run test 26400 8 = true := by decide +kernel
/-- Rows 26408 to 26415. -/
theorem rows101 : run test 26408 8 = true := by decide +kernel
/-- Rows 26416 to 26423. -/
theorem rows102 : run test 26416 8 = true := by decide +kernel
/-- Rows 26424 to 26431. -/
theorem rows103 : run test 26424 8 = true := by decide +kernel
/-- Rows 26432 to 26439. -/
theorem rows104 : run test 26432 8 = true := by decide +kernel
/-- Rows 26440 to 26447. -/
theorem rows105 : run test 26440 8 = true := by decide +kernel
/-- Rows 26448 to 26455. -/
theorem rows106 : run test 26448 8 = true := by decide +kernel
/-- Rows 26456 to 26463. -/
theorem rows107 : run test 26456 8 = true := by decide +kernel
/-- Rows 26464 to 26471. -/
theorem rows108 : run test 26464 8 = true := by decide +kernel
/-- Rows 26472 to 26479. -/
theorem rows109 : run test 26472 8 = true := by decide +kernel
/-- Rows 26480 to 26487. -/
theorem rows110 : run test 26480 8 = true := by decide +kernel
/-- Rows 26488 to 26495. -/
theorem rows111 : run test 26488 8 = true := by decide +kernel
/-- Rows 26496 to 26503. -/
theorem rows112 : run test 26496 8 = true := by decide +kernel
/-- Rows 26504 to 26511. -/
theorem rows113 : run test 26504 8 = true := by decide +kernel
/-- Rows 26512 to 26519. -/
theorem rows114 : run test 26512 8 = true := by decide +kernel
/-- Rows 26520 to 26527. -/
theorem rows115 : run test 26520 8 = true := by decide +kernel
/-- Rows 26528 to 26535. -/
theorem rows116 : run test 26528 8 = true := by decide +kernel
/-- Rows 26536 to 26543. -/
theorem rows117 : run test 26536 8 = true := by decide +kernel
/-- Rows 26544 to 26551. -/
theorem rows118 : run test 26544 8 = true := by decide +kernel
/-- Rows 26552 to 26559. -/
theorem rows119 : run test 26552 8 = true := by decide +kernel
/-- Rows 26560 to 26567. -/
theorem rows120 : run test 26560 8 = true := by decide +kernel
/-- Rows 26568 to 26575. -/
theorem rows121 : run test 26568 8 = true := by decide +kernel
/-- Rows 26576 to 26583. -/
theorem rows122 : run test 26576 8 = true := by decide +kernel
/-- Rows 26584 to 26591. -/
theorem rows123 : run test 26584 8 = true := by decide +kernel
/-- Rows 26592 to 26599. -/
theorem rows124 : run test 26592 8 = true := by decide +kernel
/-- Rows 26600 to 26607. -/
theorem rows125 : run test 26600 8 = true := by decide +kernel
/-- Rows 26608 to 26615. -/
theorem rows126 : run test 26608 8 = true := by decide +kernel
/-- Rows 26616 to 26623. -/
theorem rows127 : run test 26616 8 = true := by decide +kernel

/-- Rows 25600 to 25727 pass. -/
theorem upto0016 : Upto test 25600 128 :=
  Upto.nil (p := test) (a := 25600) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 25600 to 25855 pass. -/
theorem upto0032 : Upto test 25600 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 25600 to 25983 pass. -/
theorem upto0048 : Upto test 25600 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 25600 to 26111 pass. -/
theorem upto0064 : Upto test 25600 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 25600 to 26239 pass. -/
theorem upto0080 : Upto test 25600 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 25600 to 26367 pass. -/
theorem upto0096 : Upto test 25600 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 25600 to 26495 pass. -/
theorem upto0112 : Upto test 25600 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 25600 to 26623 pass. -/
theorem rows : Upto test 25600 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part025

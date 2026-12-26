import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003

/-! Rows 1024 to 2047 of the row test, window 1 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part001` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part001
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,2,3,4,5,6,7],[1],[0,1],[10,11,12,13,14,15,16,17,32,33,34,35,36,
    37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,
    75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,128,129,130,131,132,133,134,135,136,137,138,
    139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,
    167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,
    195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,
    223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,
    251,252,253,254,255],[0,1],[6,7,8,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 3 (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001)) (.fork 2
    (.one 2 Edges.chunk00002) (.one 3 Edges.chunk00003))) (.fork 5 (.fork 4 (.one 4 Edges.chunk00004) (.one 5
    Edges.chunk00005)) (.fork 6 (.one 6 Edges.chunk00006) (.one 7 Edges.chunk00007))))
  gauge := ChunkTree.get (.one 1 Gauges.chunk00001)
  start := ChunkTree.get (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
  out := ChunkTree.get (.fork 154 (.fork 74 (.fork 49 (.fork 36 (.fork 16 (.fork 13 (.fork 11 (.fork 10 (.one 10
    Outputs.chunk00010) (.one 11 Outputs.chunk00011)) (.fork 12 (.one 12 Outputs.chunk00012) (.one 13
    Outputs.chunk00013))) (.fork 15 (.fork 14 (.one 14 Outputs.chunk00014) (.one 15 Outputs.chunk00015)) (.one 16
    Outputs.chunk00016))) (.fork 33 (.fork 32 (.fork 17 (.one 17 Outputs.chunk00017) (.one 32 Outputs.chunk00032))
    (.one 33 Outputs.chunk00033)) (.fork 35 (.fork 34 (.one 34 Outputs.chunk00034) (.one 35 Outputs.chunk00035))
    (.one 36 Outputs.chunk00036)))) (.fork 43 (.fork 40 (.fork 38 (.fork 37 (.one 37 Outputs.chunk00037) (.one 38
    Outputs.chunk00038)) (.fork 39 (.one 39 Outputs.chunk00039) (.one 40 Outputs.chunk00040))) (.fork 42 (.fork 41
    (.one 41 Outputs.chunk00041) (.one 42 Outputs.chunk00042)) (.one 43 Outputs.chunk00043))) (.fork 46 (.fork 45
    (.fork 44 (.one 44 Outputs.chunk00044) (.one 45 Outputs.chunk00045)) (.one 46 Outputs.chunk00046)) (.fork 48
    (.fork 47 (.one 47 Outputs.chunk00047) (.one 48 Outputs.chunk00048)) (.one 49 Outputs.chunk00049))))) (.fork 62
    (.fork 56 (.fork 53 (.fork 51 (.fork 50 (.one 50 Outputs.chunk00050) (.one 51 Outputs.chunk00051)) (.fork 52
    (.one 52 Outputs.chunk00052) (.one 53 Outputs.chunk00053))) (.fork 55 (.fork 54 (.one 54 Outputs.chunk00054)
    (.one 55 Outputs.chunk00055)) (.one 56 Outputs.chunk00056))) (.fork 59 (.fork 58 (.fork 57 (.one 57
    Outputs.chunk00057) (.one 58 Outputs.chunk00058)) (.one 59 Outputs.chunk00059)) (.fork 61 (.fork 60 (.one 60
    Outputs.chunk00060) (.one 61 Outputs.chunk00061)) (.one 62 Outputs.chunk00062)))) (.fork 68 (.fork 65 (.fork 64
    (.fork 63 (.one 63 Outputs.chunk00063) (.one 64 Outputs.chunk00064)) (.one 65 Outputs.chunk00065)) (.fork 67
    (.fork 66 (.one 66 Outputs.chunk00066) (.one 67 Outputs.chunk00067)) (.one 68 Outputs.chunk00068))) (.fork 71
    (.fork 70 (.fork 69 (.one 69 Outputs.chunk00069) (.one 70 Outputs.chunk00070)) (.one 71 Outputs.chunk00071))
    (.fork 73 (.fork 72 (.one 72 Outputs.chunk00072) (.one 73 Outputs.chunk00073)) (.one 74 Outputs.chunk00074))))))
    (.fork 129 (.fork 87 (.fork 81 (.fork 78 (.fork 76 (.fork 75 (.one 75 Outputs.chunk00075) (.one 76
    Outputs.chunk00076)) (.fork 77 (.one 77 Outputs.chunk00077) (.one 78 Outputs.chunk00078))) (.fork 80 (.fork 79
    (.one 79 Outputs.chunk00079) (.one 80 Outputs.chunk00080)) (.one 81 Outputs.chunk00081))) (.fork 84 (.fork 83
    (.fork 82 (.one 82 Outputs.chunk00082) (.one 83 Outputs.chunk00083)) (.one 84 Outputs.chunk00084)) (.fork 86
    (.fork 85 (.one 85 Outputs.chunk00085) (.one 86 Outputs.chunk00086)) (.one 87 Outputs.chunk00087)))) (.fork 93
    (.fork 90 (.fork 89 (.fork 88 (.one 88 Outputs.chunk00088) (.one 89 Outputs.chunk00089)) (.one 90
    Outputs.chunk00090)) (.fork 92 (.fork 91 (.one 91 Outputs.chunk00091) (.one 92 Outputs.chunk00092)) (.one 93
    Outputs.chunk00093))) (.fork 96 (.fork 95 (.fork 94 (.one 94 Outputs.chunk00094) (.one 95 Outputs.chunk00095))
    (.one 96 Outputs.chunk00096)) (.fork 128 (.fork 97 (.one 97 Outputs.chunk00097) (.one 128 Outputs.chunk00128))
    (.one 129 Outputs.chunk00129))))) (.fork 142 (.fork 136 (.fork 133 (.fork 131 (.fork 130 (.one 130
    Outputs.chunk00130) (.one 131 Outputs.chunk00131)) (.fork 132 (.one 132 Outputs.chunk00132) (.one 133
    Outputs.chunk00133))) (.fork 135 (.fork 134 (.one 134 Outputs.chunk00134) (.one 135 Outputs.chunk00135))
    (.one 136 Outputs.chunk00136))) (.fork 139 (.fork 138 (.fork 137 (.one 137 Outputs.chunk00137) (.one 138
    Outputs.chunk00138)) (.one 139 Outputs.chunk00139)) (.fork 141 (.fork 140 (.one 140 Outputs.chunk00140) (.one 141
    Outputs.chunk00141)) (.one 142 Outputs.chunk00142)))) (.fork 148 (.fork 145 (.fork 144 (.fork 143 (.one 143
    Outputs.chunk00143) (.one 144 Outputs.chunk00144)) (.one 145 Outputs.chunk00145)) (.fork 147 (.fork 146 (.one 146
    Outputs.chunk00146) (.one 147 Outputs.chunk00147)) (.one 148 Outputs.chunk00148))) (.fork 151 (.fork 150
    (.fork 149 (.one 149 Outputs.chunk00149) (.one 150 Outputs.chunk00150)) (.one 151 Outputs.chunk00151)) (.fork 153
    (.fork 152 (.one 152 Outputs.chunk00152) (.one 153 Outputs.chunk00153)) (.one 154 Outputs.chunk00154)))))))
    (.fork 205 (.fork 180 (.fork 167 (.fork 161 (.fork 158 (.fork 156 (.fork 155 (.one 155 Outputs.chunk00155)
    (.one 156 Outputs.chunk00156)) (.fork 157 (.one 157 Outputs.chunk00157) (.one 158 Outputs.chunk00158)))
    (.fork 160 (.fork 159 (.one 159 Outputs.chunk00159) (.one 160 Outputs.chunk00160)) (.one 161
    Outputs.chunk00161))) (.fork 164 (.fork 163 (.fork 162 (.one 162 Outputs.chunk00162) (.one 163
    Outputs.chunk00163)) (.one 164 Outputs.chunk00164)) (.fork 166 (.fork 165 (.one 165 Outputs.chunk00165) (.one 166
    Outputs.chunk00166)) (.one 167 Outputs.chunk00167)))) (.fork 174 (.fork 171 (.fork 169 (.fork 168 (.one 168
    Outputs.chunk00168) (.one 169 Outputs.chunk00169)) (.fork 170 (.one 170 Outputs.chunk00170) (.one 171
    Outputs.chunk00171))) (.fork 173 (.fork 172 (.one 172 Outputs.chunk00172) (.one 173 Outputs.chunk00173))
    (.one 174 Outputs.chunk00174))) (.fork 177 (.fork 176 (.fork 175 (.one 175 Outputs.chunk00175) (.one 176
    Outputs.chunk00176)) (.one 177 Outputs.chunk00177)) (.fork 179 (.fork 178 (.one 178 Outputs.chunk00178) (.one 179
    Outputs.chunk00179)) (.one 180 Outputs.chunk00180))))) (.fork 193 (.fork 187 (.fork 184 (.fork 182 (.fork 181
    (.one 181 Outputs.chunk00181) (.one 182 Outputs.chunk00182)) (.fork 183 (.one 183 Outputs.chunk00183) (.one 184
    Outputs.chunk00184))) (.fork 186 (.fork 185 (.one 185 Outputs.chunk00185) (.one 186 Outputs.chunk00186))
    (.one 187 Outputs.chunk00187))) (.fork 190 (.fork 189 (.fork 188 (.one 188 Outputs.chunk00188) (.one 189
    Outputs.chunk00189)) (.one 190 Outputs.chunk00190)) (.fork 192 (.fork 191 (.one 191 Outputs.chunk00191) (.one 192
    Outputs.chunk00192)) (.one 193 Outputs.chunk00193)))) (.fork 199 (.fork 196 (.fork 195 (.fork 194 (.one 194
    Outputs.chunk00194) (.one 195 Outputs.chunk00195)) (.one 196 Outputs.chunk00196)) (.fork 198 (.fork 197 (.one 197
    Outputs.chunk00197) (.one 198 Outputs.chunk00198)) (.one 199 Outputs.chunk00199))) (.fork 202 (.fork 201
    (.fork 200 (.one 200 Outputs.chunk00200) (.one 201 Outputs.chunk00201)) (.one 202 Outputs.chunk00202)) (.fork 204
    (.fork 203 (.one 203 Outputs.chunk00203) (.one 204 Outputs.chunk00204)) (.one 205 Outputs.chunk00205))))))
    (.fork 230 (.fork 218 (.fork 212 (.fork 209 (.fork 207 (.fork 206 (.one 206 Outputs.chunk00206) (.one 207
    Outputs.chunk00207)) (.fork 208 (.one 208 Outputs.chunk00208) (.one 209 Outputs.chunk00209))) (.fork 211
    (.fork 210 (.one 210 Outputs.chunk00210) (.one 211 Outputs.chunk00211)) (.one 212 Outputs.chunk00212)))
    (.fork 215 (.fork 214 (.fork 213 (.one 213 Outputs.chunk00213) (.one 214 Outputs.chunk00214)) (.one 215
    Outputs.chunk00215)) (.fork 217 (.fork 216 (.one 216 Outputs.chunk00216) (.one 217 Outputs.chunk00217)) (.one 218
    Outputs.chunk00218)))) (.fork 224 (.fork 221 (.fork 220 (.fork 219 (.one 219 Outputs.chunk00219) (.one 220
    Outputs.chunk00220)) (.one 221 Outputs.chunk00221)) (.fork 223 (.fork 222 (.one 222 Outputs.chunk00222) (.one 223
    Outputs.chunk00223)) (.one 224 Outputs.chunk00224))) (.fork 227 (.fork 226 (.fork 225 (.one 225
    Outputs.chunk00225) (.one 226 Outputs.chunk00226)) (.one 227 Outputs.chunk00227)) (.fork 229 (.fork 228 (.one 228
    Outputs.chunk00228) (.one 229 Outputs.chunk00229)) (.one 230 Outputs.chunk00230))))) (.fork 243 (.fork 237
    (.fork 234 (.fork 232 (.fork 231 (.one 231 Outputs.chunk00231) (.one 232 Outputs.chunk00232)) (.fork 233
    (.one 233 Outputs.chunk00233) (.one 234 Outputs.chunk00234))) (.fork 236 (.fork 235 (.one 235 Outputs.chunk00235)
    (.one 236 Outputs.chunk00236)) (.one 237 Outputs.chunk00237))) (.fork 240 (.fork 239 (.fork 238 (.one 238
    Outputs.chunk00238) (.one 239 Outputs.chunk00239)) (.one 240 Outputs.chunk00240)) (.fork 242 (.fork 241 (.one 241
    Outputs.chunk00241) (.one 242 Outputs.chunk00242)) (.one 243 Outputs.chunk00243)))) (.fork 249 (.fork 246
    (.fork 245 (.fork 244 (.one 244 Outputs.chunk00244) (.one 245 Outputs.chunk00245)) (.one 246 Outputs.chunk00246))
    (.fork 248 (.fork 247 (.one 247 Outputs.chunk00247) (.one 248 Outputs.chunk00248)) (.one 249
    Outputs.chunk00249))) (.fork 252 (.fork 251 (.fork 250 (.one 250 Outputs.chunk00250) (.one 251
    Outputs.chunk00251)) (.one 252 Outputs.chunk00252)) (.fork 254 (.fork 253 (.one 253 Outputs.chunk00253) (.one 254
    Outputs.chunk00254)) (.one 255 Outputs.chunk00255))))))))
  cstart := ChunkTree.get (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001))
  copy := ChunkTree.get (.fork 28 (.fork 22 (.fork 19 (.fork 7 (.fork 6 (.one 6 Copies.chunk00006) (.one 7
    Copies.chunk00007)) (.fork 8 (.one 8 Copies.chunk00008) (.one 19 Copies.chunk00019))) (.fork 21 (.fork 20
    (.one 20 Copies.chunk00020) (.one 21 Copies.chunk00021)) (.one 22 Copies.chunk00022))) (.fork 25 (.fork 24
    (.fork 23 (.one 23 Copies.chunk00023) (.one 24 Copies.chunk00024)) (.one 25 Copies.chunk00025)) (.fork 27
    (.fork 26 (.one 26 Copies.chunk00026) (.one 27 Copies.chunk00027)) (.one 28 Copies.chunk00028)))) (.fork 35
    (.fork 32 (.fork 30 (.fork 29 (.one 29 Copies.chunk00029) (.one 30 Copies.chunk00030)) (.fork 31 (.one 31
    Copies.chunk00031) (.one 32 Copies.chunk00032))) (.fork 34 (.fork 33 (.one 33 Copies.chunk00033) (.one 34
    Copies.chunk00034)) (.one 35 Copies.chunk00035))) (.fork 38 (.fork 37 (.fork 36 (.one 36 Copies.chunk00036)
    (.one 37 Copies.chunk00037)) (.one 38 Copies.chunk00038)) (.fork 40 (.fork 39 (.one 39 Copies.chunk00039)
    (.one 40 Copies.chunk00040)) (.one 41 Copies.chunk00041)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 1024 to 1031. -/
theorem rows000 : run test 1024 8 = true := by decide +kernel
/-- Rows 1032 to 1039. -/
theorem rows001 : run test 1032 8 = true := by decide +kernel
/-- Rows 1040 to 1047. -/
theorem rows002 : run test 1040 8 = true := by decide +kernel
/-- Rows 1048 to 1055. -/
theorem rows003 : run test 1048 8 = true := by decide +kernel
/-- Rows 1056 to 1063. -/
theorem rows004 : run test 1056 8 = true := by decide +kernel
/-- Rows 1064 to 1071. -/
theorem rows005 : run test 1064 8 = true := by decide +kernel
/-- Rows 1072 to 1079. -/
theorem rows006 : run test 1072 8 = true := by decide +kernel
/-- Rows 1080 to 1087. -/
theorem rows007 : run test 1080 8 = true := by decide +kernel
/-- Rows 1088 to 1095. -/
theorem rows008 : run test 1088 8 = true := by decide +kernel
/-- Rows 1096 to 1103. -/
theorem rows009 : run test 1096 8 = true := by decide +kernel
/-- Rows 1104 to 1111. -/
theorem rows010 : run test 1104 8 = true := by decide +kernel
/-- Rows 1112 to 1119. -/
theorem rows011 : run test 1112 8 = true := by decide +kernel
/-- Rows 1120 to 1127. -/
theorem rows012 : run test 1120 8 = true := by decide +kernel
/-- Rows 1128 to 1135. -/
theorem rows013 : run test 1128 8 = true := by decide +kernel
/-- Rows 1136 to 1143. -/
theorem rows014 : run test 1136 8 = true := by decide +kernel
/-- Rows 1144 to 1151. -/
theorem rows015 : run test 1144 8 = true := by decide +kernel
/-- Rows 1152 to 1159. -/
theorem rows016 : run test 1152 8 = true := by decide +kernel
/-- Rows 1160 to 1167. -/
theorem rows017 : run test 1160 8 = true := by decide +kernel
/-- Rows 1168 to 1175. -/
theorem rows018 : run test 1168 8 = true := by decide +kernel
/-- Rows 1176 to 1183. -/
theorem rows019 : run test 1176 8 = true := by decide +kernel
/-- Rows 1184 to 1191. -/
theorem rows020 : run test 1184 8 = true := by decide +kernel
/-- Rows 1192 to 1199. -/
theorem rows021 : run test 1192 8 = true := by decide +kernel
/-- Rows 1200 to 1207. -/
theorem rows022 : run test 1200 8 = true := by decide +kernel
/-- Rows 1208 to 1215. -/
theorem rows023 : run test 1208 8 = true := by decide +kernel
/-- Rows 1216 to 1223. -/
theorem rows024 : run test 1216 8 = true := by decide +kernel
/-- Rows 1224 to 1231. -/
theorem rows025 : run test 1224 8 = true := by decide +kernel
/-- Rows 1232 to 1239. -/
theorem rows026 : run test 1232 8 = true := by decide +kernel
/-- Rows 1240 to 1247. -/
theorem rows027 : run test 1240 8 = true := by decide +kernel
/-- Rows 1248 to 1255. -/
theorem rows028 : run test 1248 8 = true := by decide +kernel
/-- Rows 1256 to 1263. -/
theorem rows029 : run test 1256 8 = true := by decide +kernel
/-- Rows 1264 to 1271. -/
theorem rows030 : run test 1264 8 = true := by decide +kernel
/-- Rows 1272 to 1279. -/
theorem rows031 : run test 1272 8 = true := by decide +kernel
/-- Rows 1280 to 1287. -/
theorem rows032 : run test 1280 8 = true := by decide +kernel
/-- Rows 1288 to 1295. -/
theorem rows033 : run test 1288 8 = true := by decide +kernel
/-- Rows 1296 to 1303. -/
theorem rows034 : run test 1296 8 = true := by decide +kernel
/-- Rows 1304 to 1311. -/
theorem rows035 : run test 1304 8 = true := by decide +kernel
/-- Rows 1312 to 1319. -/
theorem rows036 : run test 1312 8 = true := by decide +kernel
/-- Rows 1320 to 1327. -/
theorem rows037 : run test 1320 8 = true := by decide +kernel
/-- Rows 1328 to 1335. -/
theorem rows038 : run test 1328 8 = true := by decide +kernel
/-- Rows 1336 to 1343. -/
theorem rows039 : run test 1336 8 = true := by decide +kernel
/-- Rows 1344 to 1351. -/
theorem rows040 : run test 1344 8 = true := by decide +kernel
/-- Rows 1352 to 1359. -/
theorem rows041 : run test 1352 8 = true := by decide +kernel
/-- Rows 1360 to 1367. -/
theorem rows042 : run test 1360 8 = true := by decide +kernel
/-- Rows 1368 to 1375. -/
theorem rows043 : run test 1368 8 = true := by decide +kernel
/-- Rows 1376 to 1383. -/
theorem rows044 : run test 1376 8 = true := by decide +kernel
/-- Rows 1384 to 1391. -/
theorem rows045 : run test 1384 8 = true := by decide +kernel
/-- Rows 1392 to 1399. -/
theorem rows046 : run test 1392 8 = true := by decide +kernel
/-- Rows 1400 to 1407. -/
theorem rows047 : run test 1400 8 = true := by decide +kernel
/-- Rows 1408 to 1415. -/
theorem rows048 : run test 1408 8 = true := by decide +kernel
/-- Rows 1416 to 1423. -/
theorem rows049 : run test 1416 8 = true := by decide +kernel
/-- Rows 1424 to 1431. -/
theorem rows050 : run test 1424 8 = true := by decide +kernel
/-- Rows 1432 to 1439. -/
theorem rows051 : run test 1432 8 = true := by decide +kernel
/-- Rows 1440 to 1447. -/
theorem rows052 : run test 1440 8 = true := by decide +kernel
/-- Rows 1448 to 1455. -/
theorem rows053 : run test 1448 8 = true := by decide +kernel
/-- Rows 1456 to 1463. -/
theorem rows054 : run test 1456 8 = true := by decide +kernel
/-- Rows 1464 to 1471. -/
theorem rows055 : run test 1464 8 = true := by decide +kernel
/-- Rows 1472 to 1479. -/
theorem rows056 : run test 1472 8 = true := by decide +kernel
/-- Rows 1480 to 1487. -/
theorem rows057 : run test 1480 8 = true := by decide +kernel
/-- Rows 1488 to 1495. -/
theorem rows058 : run test 1488 8 = true := by decide +kernel
/-- Rows 1496 to 1503. -/
theorem rows059 : run test 1496 8 = true := by decide +kernel
/-- Rows 1504 to 1511. -/
theorem rows060 : run test 1504 8 = true := by decide +kernel
/-- Rows 1512 to 1519. -/
theorem rows061 : run test 1512 8 = true := by decide +kernel
/-- Rows 1520 to 1527. -/
theorem rows062 : run test 1520 8 = true := by decide +kernel
/-- Rows 1528 to 1535. -/
theorem rows063 : run test 1528 8 = true := by decide +kernel
/-- Rows 1536 to 1543. -/
theorem rows064 : run test 1536 8 = true := by decide +kernel
/-- Rows 1544 to 1551. -/
theorem rows065 : run test 1544 8 = true := by decide +kernel
/-- Rows 1552 to 1559. -/
theorem rows066 : run test 1552 8 = true := by decide +kernel
/-- Rows 1560 to 1567. -/
theorem rows067 : run test 1560 8 = true := by decide +kernel
/-- Rows 1568 to 1575. -/
theorem rows068 : run test 1568 8 = true := by decide +kernel
/-- Rows 1576 to 1583. -/
theorem rows069 : run test 1576 8 = true := by decide +kernel
/-- Rows 1584 to 1591. -/
theorem rows070 : run test 1584 8 = true := by decide +kernel
/-- Rows 1592 to 1599. -/
theorem rows071 : run test 1592 8 = true := by decide +kernel
/-- Rows 1600 to 1607. -/
theorem rows072 : run test 1600 8 = true := by decide +kernel
/-- Rows 1608 to 1615. -/
theorem rows073 : run test 1608 8 = true := by decide +kernel
/-- Rows 1616 to 1623. -/
theorem rows074 : run test 1616 8 = true := by decide +kernel
/-- Rows 1624 to 1631. -/
theorem rows075 : run test 1624 8 = true := by decide +kernel
/-- Rows 1632 to 1639. -/
theorem rows076 : run test 1632 8 = true := by decide +kernel
/-- Rows 1640 to 1647. -/
theorem rows077 : run test 1640 8 = true := by decide +kernel
/-- Rows 1648 to 1655. -/
theorem rows078 : run test 1648 8 = true := by decide +kernel
/-- Rows 1656 to 1663. -/
theorem rows079 : run test 1656 8 = true := by decide +kernel
/-- Rows 1664 to 1671. -/
theorem rows080 : run test 1664 8 = true := by decide +kernel
/-- Rows 1672 to 1679. -/
theorem rows081 : run test 1672 8 = true := by decide +kernel
/-- Rows 1680 to 1687. -/
theorem rows082 : run test 1680 8 = true := by decide +kernel
/-- Rows 1688 to 1695. -/
theorem rows083 : run test 1688 8 = true := by decide +kernel
/-- Rows 1696 to 1703. -/
theorem rows084 : run test 1696 8 = true := by decide +kernel
/-- Rows 1704 to 1711. -/
theorem rows085 : run test 1704 8 = true := by decide +kernel
/-- Rows 1712 to 1719. -/
theorem rows086 : run test 1712 8 = true := by decide +kernel
/-- Rows 1720 to 1727. -/
theorem rows087 : run test 1720 8 = true := by decide +kernel
/-- Rows 1728 to 1735. -/
theorem rows088 : run test 1728 8 = true := by decide +kernel
/-- Rows 1736 to 1743. -/
theorem rows089 : run test 1736 8 = true := by decide +kernel
/-- Rows 1744 to 1751. -/
theorem rows090 : run test 1744 8 = true := by decide +kernel
/-- Rows 1752 to 1759. -/
theorem rows091 : run test 1752 8 = true := by decide +kernel
/-- Rows 1760 to 1767. -/
theorem rows092 : run test 1760 8 = true := by decide +kernel
/-- Rows 1768 to 1775. -/
theorem rows093 : run test 1768 8 = true := by decide +kernel
/-- Rows 1776 to 1783. -/
theorem rows094 : run test 1776 8 = true := by decide +kernel
/-- Rows 1784 to 1791. -/
theorem rows095 : run test 1784 8 = true := by decide +kernel
/-- Rows 1792 to 1799. -/
theorem rows096 : run test 1792 8 = true := by decide +kernel
/-- Rows 1800 to 1807. -/
theorem rows097 : run test 1800 8 = true := by decide +kernel
/-- Rows 1808 to 1815. -/
theorem rows098 : run test 1808 8 = true := by decide +kernel
/-- Rows 1816 to 1823. -/
theorem rows099 : run test 1816 8 = true := by decide +kernel
/-- Rows 1824 to 1831. -/
theorem rows100 : run test 1824 8 = true := by decide +kernel
/-- Rows 1832 to 1839. -/
theorem rows101 : run test 1832 8 = true := by decide +kernel
/-- Rows 1840 to 1847. -/
theorem rows102 : run test 1840 8 = true := by decide +kernel
/-- Rows 1848 to 1855. -/
theorem rows103 : run test 1848 8 = true := by decide +kernel
/-- Rows 1856 to 1863. -/
theorem rows104 : run test 1856 8 = true := by decide +kernel
/-- Rows 1864 to 1871. -/
theorem rows105 : run test 1864 8 = true := by decide +kernel
/-- Rows 1872 to 1879. -/
theorem rows106 : run test 1872 8 = true := by decide +kernel
/-- Rows 1880 to 1887. -/
theorem rows107 : run test 1880 8 = true := by decide +kernel
/-- Rows 1888 to 1895. -/
theorem rows108 : run test 1888 8 = true := by decide +kernel
/-- Rows 1896 to 1903. -/
theorem rows109 : run test 1896 8 = true := by decide +kernel
/-- Rows 1904 to 1911. -/
theorem rows110 : run test 1904 8 = true := by decide +kernel
/-- Rows 1912 to 1919. -/
theorem rows111 : run test 1912 8 = true := by decide +kernel
/-- Rows 1920 to 1927. -/
theorem rows112 : run test 1920 8 = true := by decide +kernel
/-- Rows 1928 to 1935. -/
theorem rows113 : run test 1928 8 = true := by decide +kernel
/-- Rows 1936 to 1943. -/
theorem rows114 : run test 1936 8 = true := by decide +kernel
/-- Rows 1944 to 1951. -/
theorem rows115 : run test 1944 8 = true := by decide +kernel
/-- Rows 1952 to 1959. -/
theorem rows116 : run test 1952 8 = true := by decide +kernel
/-- Rows 1960 to 1967. -/
theorem rows117 : run test 1960 8 = true := by decide +kernel
/-- Rows 1968 to 1975. -/
theorem rows118 : run test 1968 8 = true := by decide +kernel
/-- Rows 1976 to 1983. -/
theorem rows119 : run test 1976 8 = true := by decide +kernel
/-- Rows 1984 to 1991. -/
theorem rows120 : run test 1984 8 = true := by decide +kernel
/-- Rows 1992 to 1999. -/
theorem rows121 : run test 1992 8 = true := by decide +kernel
/-- Rows 2000 to 2007. -/
theorem rows122 : run test 2000 8 = true := by decide +kernel
/-- Rows 2008 to 2015. -/
theorem rows123 : run test 2008 8 = true := by decide +kernel
/-- Rows 2016 to 2023. -/
theorem rows124 : run test 2016 8 = true := by decide +kernel
/-- Rows 2024 to 2031. -/
theorem rows125 : run test 2024 8 = true := by decide +kernel
/-- Rows 2032 to 2039. -/
theorem rows126 : run test 2032 8 = true := by decide +kernel
/-- Rows 2040 to 2047. -/
theorem rows127 : run test 2040 8 = true := by decide +kernel

/-- Rows 1024 to 1151 pass. -/
theorem upto0016 : Upto test 1024 128 :=
  Upto.nil (p := test) (a := 1024) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 1024 to 1279 pass. -/
theorem upto0032 : Upto test 1024 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 1024 to 1407 pass. -/
theorem upto0048 : Upto test 1024 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 1024 to 1535 pass. -/
theorem upto0064 : Upto test 1024 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 1024 to 1663 pass. -/
theorem upto0080 : Upto test 1024 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 1024 to 1791 pass. -/
theorem upto0096 : Upto test 1024 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 1024 to 1919 pass. -/
theorem upto0112 : Upto test 1024 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 1024 to 2047 pass. -/
theorem rows : Upto test 1024 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part001

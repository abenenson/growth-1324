import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part034
import Growth1324.Upper.Data.Rows.Outputs.Part035

/-! Rows 49152 to 50175 of the row test, window 48 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part048` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part048
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[36,37,38,39,40,60,61,191,192,193,194,195],[48],[4,5,7,23,24],[1160,
    1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,
    1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,
    1205,1226,1227,1228,1229,1230,1231,1232,1233,1240,1241,1242,1243,1244,1245,1246,1247,1252,1253,1254,1255,1256,
    1257,1258,1259,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,
    1281,1282,1283,1284,1285,1286,1287,1288,1926,1927,1928,1929,1930,1931,1932,1933,1934,1935,1936,1937,1938,1939,
    1940,1941,1942,1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953,1954,1955,1956,1957,1958,1959,1960,1961,
    1962,1963,1964,1965,1966,1967,1968,1969,2717,2718,2719,2720,2721,2722,2723,2724,2725,2726,2727,2728,2729,2730,
    2731,2732,2733],[7,24],[204,205,206,207,208],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 60 (.fork 38 (.fork 37 (.fork 36 (.one 36 Edges.chunk00036) (.one 37
    Edges.chunk00037)) (.one 38 Edges.chunk00038)) (.fork 40 (.fork 39 (.one 39 Edges.chunk00039) (.one 40
    Edges.chunk00040)) (.one 60 Edges.chunk00060))) (.fork 192 (.fork 191 (.fork 61 (.one 61 Edges.chunk00061)
    (.one 191 Edges.chunk00191)) (.one 192 Edges.chunk00192)) (.fork 194 (.fork 193 (.one 193 Edges.chunk00193)
    (.one 194 Edges.chunk00194)) (.one 195 Edges.chunk00195))))
  gauge := ChunkTree.get (.one 48 Gauges.chunk00048)
  start := ChunkTree.get (.fork 7 (.fork 5 (.fork 4 (.one 4 OutputStarts.chunk00004) (.one 5
    OutputStarts.chunk00005)) (.one 7 OutputStarts.chunk00007)) (.fork 23 (.one 23 OutputStarts.chunk00023) (.one 24
    OutputStarts.chunk00024)))
  out := ChunkTree.get (.fork 1270 (.fork 1199 (.fork 1179 (.fork 1169 (.fork 1164 (.fork 1162 (.fork 1161
    (.fork 1160 (.one 1160 Outputs.chunk01160) (.one 1161 Outputs.chunk01161)) (.one 1162 Outputs.chunk01162))
    (.fork 1163 (.one 1163 Outputs.chunk01163) (.one 1164 Outputs.chunk01164))) (.fork 1167 (.fork 1166 (.fork 1165
    (.one 1165 Outputs.chunk01165) (.one 1166 Outputs.chunk01166)) (.one 1167 Outputs.chunk01167)) (.fork 1168
    (.one 1168 Outputs.chunk01168) (.one 1169 Outputs.chunk01169)))) (.fork 1174 (.fork 1172 (.fork 1171 (.fork 1170
    (.one 1170 Outputs.chunk01170) (.one 1171 Outputs.chunk01171)) (.one 1172 Outputs.chunk01172)) (.fork 1173
    (.one 1173 Outputs.chunk01173) (.one 1174 Outputs.chunk01174))) (.fork 1177 (.fork 1176 (.fork 1175 (.one 1175
    Outputs.chunk01175) (.one 1176 Outputs.chunk01176)) (.one 1177 Outputs.chunk01177)) (.fork 1178 (.one 1178
    Outputs.chunk01178) (.one 1179 Outputs.chunk01179))))) (.fork 1189 (.fork 1184 (.fork 1182 (.fork 1181
    (.fork 1180 (.one 1180 Outputs.chunk01180) (.one 1181 Outputs.chunk01181)) (.one 1182 Outputs.chunk01182))
    (.fork 1183 (.one 1183 Outputs.chunk01183) (.one 1184 Outputs.chunk01184))) (.fork 1187 (.fork 1186 (.fork 1185
    (.one 1185 Outputs.chunk01185) (.one 1186 Outputs.chunk01186)) (.one 1187 Outputs.chunk01187)) (.fork 1188
    (.one 1188 Outputs.chunk01188) (.one 1189 Outputs.chunk01189)))) (.fork 1194 (.fork 1192 (.fork 1191 (.fork 1190
    (.one 1190 Outputs.chunk01190) (.one 1191 Outputs.chunk01191)) (.one 1192 Outputs.chunk01192)) (.fork 1193
    (.one 1193 Outputs.chunk01193) (.one 1194 Outputs.chunk01194))) (.fork 1197 (.fork 1196 (.fork 1195 (.one 1195
    Outputs.chunk01195) (.one 1196 Outputs.chunk01196)) (.one 1197 Outputs.chunk01197)) (.fork 1198 (.one 1198
    Outputs.chunk01198) (.one 1199 Outputs.chunk01199)))))) (.fork 1245 (.fork 1229 (.fork 1204 (.fork 1202
    (.fork 1201 (.fork 1200 (.one 1200 Outputs.chunk01200) (.one 1201 Outputs.chunk01201)) (.one 1202
    Outputs.chunk01202)) (.fork 1203 (.one 1203 Outputs.chunk01203) (.one 1204 Outputs.chunk01204))) (.fork 1227
    (.fork 1226 (.fork 1205 (.one 1205 Outputs.chunk01205) (.one 1226 Outputs.chunk01226)) (.one 1227
    Outputs.chunk01227)) (.fork 1228 (.one 1228 Outputs.chunk01228) (.one 1229 Outputs.chunk01229)))) (.fork 1240
    (.fork 1232 (.fork 1231 (.fork 1230 (.one 1230 Outputs.chunk01230) (.one 1231 Outputs.chunk01231)) (.one 1232
    Outputs.chunk01232)) (.fork 1233 (.one 1233 Outputs.chunk01233) (.one 1240 Outputs.chunk01240))) (.fork 1243
    (.fork 1242 (.fork 1241 (.one 1241 Outputs.chunk01241) (.one 1242 Outputs.chunk01242)) (.one 1243
    Outputs.chunk01243)) (.fork 1244 (.one 1244 Outputs.chunk01244) (.one 1245 Outputs.chunk01245))))) (.fork 1259
    (.fork 1254 (.fork 1252 (.fork 1247 (.fork 1246 (.one 1246 Outputs.chunk01246) (.one 1247 Outputs.chunk01247))
    (.one 1252 Outputs.chunk01252)) (.fork 1253 (.one 1253 Outputs.chunk01253) (.one 1254 Outputs.chunk01254)))
    (.fork 1257 (.fork 1256 (.fork 1255 (.one 1255 Outputs.chunk01255) (.one 1256 Outputs.chunk01256)) (.one 1257
    Outputs.chunk01257)) (.fork 1258 (.one 1258 Outputs.chunk01258) (.one 1259 Outputs.chunk01259)))) (.fork 1266
    (.fork 1264 (.fork 1263 (.fork 1262 (.one 1262 Outputs.chunk01262) (.one 1263 Outputs.chunk01263)) (.one 1264
    Outputs.chunk01264)) (.fork 1265 (.one 1265 Outputs.chunk01265) (.one 1266 Outputs.chunk01266))) (.fork 1268
    (.fork 1267 (.one 1267 Outputs.chunk01267) (.one 1268 Outputs.chunk01268)) (.fork 1269 (.one 1269
    Outputs.chunk01269) (.one 1270 Outputs.chunk01270))))))) (.fork 1947 (.fork 1927 (.fork 1280 (.fork 1275
    (.fork 1273 (.fork 1272 (.fork 1271 (.one 1271 Outputs.chunk01271) (.one 1272 Outputs.chunk01272)) (.one 1273
    Outputs.chunk01273)) (.fork 1274 (.one 1274 Outputs.chunk01274) (.one 1275 Outputs.chunk01275))) (.fork 1278
    (.fork 1277 (.fork 1276 (.one 1276 Outputs.chunk01276) (.one 1277 Outputs.chunk01277)) (.one 1278
    Outputs.chunk01278)) (.fork 1279 (.one 1279 Outputs.chunk01279) (.one 1280 Outputs.chunk01280)))) (.fork 1285
    (.fork 1283 (.fork 1282 (.fork 1281 (.one 1281 Outputs.chunk01281) (.one 1282 Outputs.chunk01282)) (.one 1283
    Outputs.chunk01283)) (.fork 1284 (.one 1284 Outputs.chunk01284) (.one 1285 Outputs.chunk01285))) (.fork 1288
    (.fork 1287 (.fork 1286 (.one 1286 Outputs.chunk01286) (.one 1287 Outputs.chunk01287)) (.one 1288
    Outputs.chunk01288)) (.fork 1926 (.one 1926 Outputs.chunk01926) (.one 1927 Outputs.chunk01927))))) (.fork 1937
    (.fork 1932 (.fork 1930 (.fork 1929 (.fork 1928 (.one 1928 Outputs.chunk01928) (.one 1929 Outputs.chunk01929))
    (.one 1930 Outputs.chunk01930)) (.fork 1931 (.one 1931 Outputs.chunk01931) (.one 1932 Outputs.chunk01932)))
    (.fork 1935 (.fork 1934 (.fork 1933 (.one 1933 Outputs.chunk01933) (.one 1934 Outputs.chunk01934)) (.one 1935
    Outputs.chunk01935)) (.fork 1936 (.one 1936 Outputs.chunk01936) (.one 1937 Outputs.chunk01937)))) (.fork 1942
    (.fork 1940 (.fork 1939 (.fork 1938 (.one 1938 Outputs.chunk01938) (.one 1939 Outputs.chunk01939)) (.one 1940
    Outputs.chunk01940)) (.fork 1941 (.one 1941 Outputs.chunk01941) (.one 1942 Outputs.chunk01942))) (.fork 1945
    (.fork 1944 (.fork 1943 (.one 1943 Outputs.chunk01943) (.one 1944 Outputs.chunk01944)) (.one 1945
    Outputs.chunk01945)) (.fork 1946 (.one 1946 Outputs.chunk01946) (.one 1947 Outputs.chunk01947)))))) (.fork 1967
    (.fork 1957 (.fork 1952 (.fork 1950 (.fork 1949 (.fork 1948 (.one 1948 Outputs.chunk01948) (.one 1949
    Outputs.chunk01949)) (.one 1950 Outputs.chunk01950)) (.fork 1951 (.one 1951 Outputs.chunk01951) (.one 1952
    Outputs.chunk01952))) (.fork 1955 (.fork 1954 (.fork 1953 (.one 1953 Outputs.chunk01953) (.one 1954
    Outputs.chunk01954)) (.one 1955 Outputs.chunk01955)) (.fork 1956 (.one 1956 Outputs.chunk01956) (.one 1957
    Outputs.chunk01957)))) (.fork 1962 (.fork 1960 (.fork 1959 (.fork 1958 (.one 1958 Outputs.chunk01958) (.one 1959
    Outputs.chunk01959)) (.one 1960 Outputs.chunk01960)) (.fork 1961 (.one 1961 Outputs.chunk01961) (.one 1962
    Outputs.chunk01962))) (.fork 1965 (.fork 1964 (.fork 1963 (.one 1963 Outputs.chunk01963) (.one 1964
    Outputs.chunk01964)) (.one 1965 Outputs.chunk01965)) (.fork 1966 (.one 1966 Outputs.chunk01966) (.one 1967
    Outputs.chunk01967))))) (.fork 2724 (.fork 2719 (.fork 2717 (.fork 1969 (.fork 1968 (.one 1968
    Outputs.chunk01968) (.one 1969 Outputs.chunk01969)) (.one 2717 Outputs.chunk02717)) (.fork 2718 (.one 2718
    Outputs.chunk02718) (.one 2719 Outputs.chunk02719))) (.fork 2722 (.fork 2721 (.fork 2720 (.one 2720
    Outputs.chunk02720) (.one 2721 Outputs.chunk02721)) (.one 2722 Outputs.chunk02722)) (.fork 2723 (.one 2723
    Outputs.chunk02723) (.one 2724 Outputs.chunk02724)))) (.fork 2729 (.fork 2727 (.fork 2726 (.fork 2725 (.one 2725
    Outputs.chunk02725) (.one 2726 Outputs.chunk02726)) (.one 2727 Outputs.chunk02727)) (.fork 2728 (.one 2728
    Outputs.chunk02728) (.one 2729 Outputs.chunk02729))) (.fork 2731 (.fork 2730 (.one 2730 Outputs.chunk02730)
    (.one 2731 Outputs.chunk02731)) (.fork 2732 (.one 2732 Outputs.chunk02732) (.one 2733 Outputs.chunk02733))))))))
  cstart := ChunkTree.get (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 24 CopyStarts.chunk00024))
  copy := ChunkTree.get (.fork 206 (.fork 205 (.fork 204 (.one 204 Copies.chunk00204) (.one 205 Copies.chunk00205))
    (.one 206 Copies.chunk00206)) (.fork 207 (.one 207 Copies.chunk00207) (.one 208 Copies.chunk00208)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 49152 to 49159. -/
theorem rows000 : run test 49152 8 = true := by decide +kernel
/-- Rows 49160 to 49167. -/
theorem rows001 : run test 49160 8 = true := by decide +kernel
/-- Rows 49168 to 49175. -/
theorem rows002 : run test 49168 8 = true := by decide +kernel
/-- Rows 49176 to 49183. -/
theorem rows003 : run test 49176 8 = true := by decide +kernel
/-- Rows 49184 to 49191. -/
theorem rows004 : run test 49184 8 = true := by decide +kernel
/-- Rows 49192 to 49199. -/
theorem rows005 : run test 49192 8 = true := by decide +kernel
/-- Rows 49200 to 49207. -/
theorem rows006 : run test 49200 8 = true := by decide +kernel
/-- Rows 49208 to 49215. -/
theorem rows007 : run test 49208 8 = true := by decide +kernel
/-- Rows 49216 to 49223. -/
theorem rows008 : run test 49216 8 = true := by decide +kernel
/-- Rows 49224 to 49231. -/
theorem rows009 : run test 49224 8 = true := by decide +kernel
/-- Rows 49232 to 49239. -/
theorem rows010 : run test 49232 8 = true := by decide +kernel
/-- Rows 49240 to 49247. -/
theorem rows011 : run test 49240 8 = true := by decide +kernel
/-- Rows 49248 to 49255. -/
theorem rows012 : run test 49248 8 = true := by decide +kernel
/-- Rows 49256 to 49263. -/
theorem rows013 : run test 49256 8 = true := by decide +kernel
/-- Rows 49264 to 49271. -/
theorem rows014 : run test 49264 8 = true := by decide +kernel
/-- Rows 49272 to 49279. -/
theorem rows015 : run test 49272 8 = true := by decide +kernel
/-- Rows 49280 to 49287. -/
theorem rows016 : run test 49280 8 = true := by decide +kernel
/-- Rows 49288 to 49295. -/
theorem rows017 : run test 49288 8 = true := by decide +kernel
/-- Rows 49296 to 49303. -/
theorem rows018 : run test 49296 8 = true := by decide +kernel
/-- Rows 49304 to 49311. -/
theorem rows019 : run test 49304 8 = true := by decide +kernel
/-- Rows 49312 to 49319. -/
theorem rows020 : run test 49312 8 = true := by decide +kernel
/-- Rows 49320 to 49327. -/
theorem rows021 : run test 49320 8 = true := by decide +kernel
/-- Rows 49328 to 49335. -/
theorem rows022 : run test 49328 8 = true := by decide +kernel
/-- Rows 49336 to 49343. -/
theorem rows023 : run test 49336 8 = true := by decide +kernel
/-- Rows 49344 to 49351. -/
theorem rows024 : run test 49344 8 = true := by decide +kernel
/-- Rows 49352 to 49359. -/
theorem rows025 : run test 49352 8 = true := by decide +kernel
/-- Rows 49360 to 49367. -/
theorem rows026 : run test 49360 8 = true := by decide +kernel
/-- Rows 49368 to 49375. -/
theorem rows027 : run test 49368 8 = true := by decide +kernel
/-- Rows 49376 to 49383. -/
theorem rows028 : run test 49376 8 = true := by decide +kernel
/-- Rows 49384 to 49391. -/
theorem rows029 : run test 49384 8 = true := by decide +kernel
/-- Rows 49392 to 49399. -/
theorem rows030 : run test 49392 8 = true := by decide +kernel
/-- Rows 49400 to 49407. -/
theorem rows031 : run test 49400 8 = true := by decide +kernel
/-- Rows 49408 to 49415. -/
theorem rows032 : run test 49408 8 = true := by decide +kernel
/-- Rows 49416 to 49423. -/
theorem rows033 : run test 49416 8 = true := by decide +kernel
/-- Rows 49424 to 49431. -/
theorem rows034 : run test 49424 8 = true := by decide +kernel
/-- Rows 49432 to 49439. -/
theorem rows035 : run test 49432 8 = true := by decide +kernel
/-- Rows 49440 to 49447. -/
theorem rows036 : run test 49440 8 = true := by decide +kernel
/-- Rows 49448 to 49455. -/
theorem rows037 : run test 49448 8 = true := by decide +kernel
/-- Rows 49456 to 49463. -/
theorem rows038 : run test 49456 8 = true := by decide +kernel
/-- Rows 49464 to 49471. -/
theorem rows039 : run test 49464 8 = true := by decide +kernel
/-- Rows 49472 to 49479. -/
theorem rows040 : run test 49472 8 = true := by decide +kernel
/-- Rows 49480 to 49487. -/
theorem rows041 : run test 49480 8 = true := by decide +kernel
/-- Rows 49488 to 49495. -/
theorem rows042 : run test 49488 8 = true := by decide +kernel
/-- Rows 49496 to 49503. -/
theorem rows043 : run test 49496 8 = true := by decide +kernel
/-- Rows 49504 to 49511. -/
theorem rows044 : run test 49504 8 = true := by decide +kernel
/-- Rows 49512 to 49519. -/
theorem rows045 : run test 49512 8 = true := by decide +kernel
/-- Rows 49520 to 49527. -/
theorem rows046 : run test 49520 8 = true := by decide +kernel
/-- Rows 49528 to 49535. -/
theorem rows047 : run test 49528 8 = true := by decide +kernel
/-- Rows 49536 to 49543. -/
theorem rows048 : run test 49536 8 = true := by decide +kernel
/-- Rows 49544 to 49551. -/
theorem rows049 : run test 49544 8 = true := by decide +kernel
/-- Rows 49552 to 49559. -/
theorem rows050 : run test 49552 8 = true := by decide +kernel
/-- Rows 49560 to 49567. -/
theorem rows051 : run test 49560 8 = true := by decide +kernel
/-- Rows 49568 to 49575. -/
theorem rows052 : run test 49568 8 = true := by decide +kernel
/-- Rows 49576 to 49583. -/
theorem rows053 : run test 49576 8 = true := by decide +kernel
/-- Rows 49584 to 49591. -/
theorem rows054 : run test 49584 8 = true := by decide +kernel
/-- Rows 49592 to 49599. -/
theorem rows055 : run test 49592 8 = true := by decide +kernel
/-- Rows 49600 to 49607. -/
theorem rows056 : run test 49600 8 = true := by decide +kernel
/-- Rows 49608 to 49615. -/
theorem rows057 : run test 49608 8 = true := by decide +kernel
/-- Rows 49616 to 49623. -/
theorem rows058 : run test 49616 8 = true := by decide +kernel
/-- Rows 49624 to 49631. -/
theorem rows059 : run test 49624 8 = true := by decide +kernel
/-- Rows 49632 to 49639. -/
theorem rows060 : run test 49632 8 = true := by decide +kernel
/-- Rows 49640 to 49647. -/
theorem rows061 : run test 49640 8 = true := by decide +kernel
/-- Rows 49648 to 49655. -/
theorem rows062 : run test 49648 8 = true := by decide +kernel
/-- Rows 49656 to 49663. -/
theorem rows063 : run test 49656 8 = true := by decide +kernel
/-- Rows 49664 to 49671. -/
theorem rows064 : run test 49664 8 = true := by decide +kernel
/-- Rows 49672 to 49679. -/
theorem rows065 : run test 49672 8 = true := by decide +kernel
/-- Rows 49680 to 49687. -/
theorem rows066 : run test 49680 8 = true := by decide +kernel
/-- Rows 49688 to 49695. -/
theorem rows067 : run test 49688 8 = true := by decide +kernel
/-- Rows 49696 to 49703. -/
theorem rows068 : run test 49696 8 = true := by decide +kernel
/-- Rows 49704 to 49711. -/
theorem rows069 : run test 49704 8 = true := by decide +kernel
/-- Rows 49712 to 49719. -/
theorem rows070 : run test 49712 8 = true := by decide +kernel
/-- Rows 49720 to 49727. -/
theorem rows071 : run test 49720 8 = true := by decide +kernel
/-- Rows 49728 to 49735. -/
theorem rows072 : run test 49728 8 = true := by decide +kernel
/-- Rows 49736 to 49743. -/
theorem rows073 : run test 49736 8 = true := by decide +kernel
/-- Rows 49744 to 49751. -/
theorem rows074 : run test 49744 8 = true := by decide +kernel
/-- Rows 49752 to 49759. -/
theorem rows075 : run test 49752 8 = true := by decide +kernel
/-- Rows 49760 to 49767. -/
theorem rows076 : run test 49760 8 = true := by decide +kernel
/-- Rows 49768 to 49775. -/
theorem rows077 : run test 49768 8 = true := by decide +kernel
/-- Rows 49776 to 49783. -/
theorem rows078 : run test 49776 8 = true := by decide +kernel
/-- Rows 49784 to 49791. -/
theorem rows079 : run test 49784 8 = true := by decide +kernel
/-- Rows 49792 to 49799. -/
theorem rows080 : run test 49792 8 = true := by decide +kernel
/-- Rows 49800 to 49807. -/
theorem rows081 : run test 49800 8 = true := by decide +kernel
/-- Rows 49808 to 49815. -/
theorem rows082 : run test 49808 8 = true := by decide +kernel
/-- Rows 49816 to 49823. -/
theorem rows083 : run test 49816 8 = true := by decide +kernel
/-- Rows 49824 to 49831. -/
theorem rows084 : run test 49824 8 = true := by decide +kernel
/-- Rows 49832 to 49839. -/
theorem rows085 : run test 49832 8 = true := by decide +kernel
/-- Rows 49840 to 49847. -/
theorem rows086 : run test 49840 8 = true := by decide +kernel
/-- Rows 49848 to 49855. -/
theorem rows087 : run test 49848 8 = true := by decide +kernel
/-- Rows 49856 to 49863. -/
theorem rows088 : run test 49856 8 = true := by decide +kernel
/-- Rows 49864 to 49871. -/
theorem rows089 : run test 49864 8 = true := by decide +kernel
/-- Rows 49872 to 49879. -/
theorem rows090 : run test 49872 8 = true := by decide +kernel
/-- Rows 49880 to 49887. -/
theorem rows091 : run test 49880 8 = true := by decide +kernel
/-- Rows 49888 to 49895. -/
theorem rows092 : run test 49888 8 = true := by decide +kernel
/-- Rows 49896 to 49903. -/
theorem rows093 : run test 49896 8 = true := by decide +kernel
/-- Rows 49904 to 49911. -/
theorem rows094 : run test 49904 8 = true := by decide +kernel
/-- Rows 49912 to 49919. -/
theorem rows095 : run test 49912 8 = true := by decide +kernel
/-- Rows 49920 to 49927. -/
theorem rows096 : run test 49920 8 = true := by decide +kernel
/-- Rows 49928 to 49935. -/
theorem rows097 : run test 49928 8 = true := by decide +kernel
/-- Rows 49936 to 49943. -/
theorem rows098 : run test 49936 8 = true := by decide +kernel
/-- Rows 49944 to 49951. -/
theorem rows099 : run test 49944 8 = true := by decide +kernel
/-- Rows 49952 to 49959. -/
theorem rows100 : run test 49952 8 = true := by decide +kernel
/-- Rows 49960 to 49967. -/
theorem rows101 : run test 49960 8 = true := by decide +kernel
/-- Rows 49968 to 49975. -/
theorem rows102 : run test 49968 8 = true := by decide +kernel
/-- Rows 49976 to 49983. -/
theorem rows103 : run test 49976 8 = true := by decide +kernel
/-- Rows 49984 to 49991. -/
theorem rows104 : run test 49984 8 = true := by decide +kernel
/-- Rows 49992 to 49999. -/
theorem rows105 : run test 49992 8 = true := by decide +kernel
/-- Rows 50000 to 50007. -/
theorem rows106 : run test 50000 8 = true := by decide +kernel
/-- Rows 50008 to 50015. -/
theorem rows107 : run test 50008 8 = true := by decide +kernel
/-- Rows 50016 to 50023. -/
theorem rows108 : run test 50016 8 = true := by decide +kernel
/-- Rows 50024 to 50031. -/
theorem rows109 : run test 50024 8 = true := by decide +kernel
/-- Rows 50032 to 50039. -/
theorem rows110 : run test 50032 8 = true := by decide +kernel
/-- Rows 50040 to 50047. -/
theorem rows111 : run test 50040 8 = true := by decide +kernel
/-- Rows 50048 to 50055. -/
theorem rows112 : run test 50048 8 = true := by decide +kernel
/-- Rows 50056 to 50063. -/
theorem rows113 : run test 50056 8 = true := by decide +kernel
/-- Rows 50064 to 50071. -/
theorem rows114 : run test 50064 8 = true := by decide +kernel
/-- Rows 50072 to 50079. -/
theorem rows115 : run test 50072 8 = true := by decide +kernel
/-- Rows 50080 to 50087. -/
theorem rows116 : run test 50080 8 = true := by decide +kernel
/-- Rows 50088 to 50095. -/
theorem rows117 : run test 50088 8 = true := by decide +kernel
/-- Rows 50096 to 50103. -/
theorem rows118 : run test 50096 8 = true := by decide +kernel
/-- Rows 50104 to 50111. -/
theorem rows119 : run test 50104 8 = true := by decide +kernel
/-- Rows 50112 to 50119. -/
theorem rows120 : run test 50112 8 = true := by decide +kernel
/-- Rows 50120 to 50127. -/
theorem rows121 : run test 50120 8 = true := by decide +kernel
/-- Rows 50128 to 50135. -/
theorem rows122 : run test 50128 8 = true := by decide +kernel
/-- Rows 50136 to 50143. -/
theorem rows123 : run test 50136 8 = true := by decide +kernel
/-- Rows 50144 to 50151. -/
theorem rows124 : run test 50144 8 = true := by decide +kernel
/-- Rows 50152 to 50159. -/
theorem rows125 : run test 50152 8 = true := by decide +kernel
/-- Rows 50160 to 50167. -/
theorem rows126 : run test 50160 8 = true := by decide +kernel
/-- Rows 50168 to 50175. -/
theorem rows127 : run test 50168 8 = true := by decide +kernel

/-- Rows 49152 to 49279 pass. -/
theorem upto0016 : Upto test 49152 128 :=
  Upto.nil (p := test) (a := 49152) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 49152 to 49407 pass. -/
theorem upto0032 : Upto test 49152 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 49152 to 49535 pass. -/
theorem upto0048 : Upto test 49152 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 49152 to 49663 pass. -/
theorem upto0064 : Upto test 49152 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 49152 to 49791 pass. -/
theorem upto0080 : Upto test 49152 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 49152 to 49919 pass. -/
theorem upto0096 : Upto test 49152 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 49152 to 50047 pass. -/
theorem upto0112 : Upto test 49152 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 49152 to 50175 pass. -/
theorem rows : Upto test 49152 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part048

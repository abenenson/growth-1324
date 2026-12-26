import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part001
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part007
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part030

/-! Rows 26624 to 27647 of the row test, window 26 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part026` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part026
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[18,19,36,37,38,39,40,103,104,105,106,107],[26],[2,4,5,12,13],[582,
    583,584,585,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,602,603,604,605,606,607,608,609,610,
    611,612,613,614,615,616,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,1193,
    1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,1215,
    1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233,1234,1235,1236,1237,
    1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,1259,
    1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1283,2365,2366,2367,2368,
    2369,2370,2371,2372,2373,2374,2375,2376,2377,2378,2379,2380,2381],[4,5,13],[181,182,183,184],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 39 (.fork 36 (.fork 19 (.fork 18 (.one 18 Edges.chunk00018) (.one 19
    Edges.chunk00019)) (.one 36 Edges.chunk00036)) (.fork 38 (.fork 37 (.one 37 Edges.chunk00037) (.one 38
    Edges.chunk00038)) (.one 39 Edges.chunk00039))) (.fork 104 (.fork 103 (.fork 40 (.one 40 Edges.chunk00040)
    (.one 103 Edges.chunk00103)) (.one 104 Edges.chunk00104)) (.fork 106 (.fork 105 (.one 105 Edges.chunk00105)
    (.one 106 Edges.chunk00106)) (.one 107 Edges.chunk00107))))
  gauge := ChunkTree.get (.one 26 Gauges.chunk00026)
  start := ChunkTree.get (.fork 5 (.fork 4 (.fork 2 (.one 2 OutputStarts.chunk00002) (.one 4
    OutputStarts.chunk00004)) (.one 5 OutputStarts.chunk00005)) (.fork 12 (.one 12 OutputStarts.chunk00012) (.one 13
    OutputStarts.chunk00013)))
  out := ChunkTree.get (.fork 1217 (.fork 1179 (.fork 601 (.fork 591 (.fork 586 (.fork 584 (.fork 583 (.fork 582
    (.one 582 Outputs.chunk00582) (.one 583 Outputs.chunk00583)) (.one 584 Outputs.chunk00584)) (.fork 585 (.one 585
    Outputs.chunk00585) (.one 586 Outputs.chunk00586))) (.fork 589 (.fork 588 (.fork 587 (.one 587
    Outputs.chunk00587) (.one 588 Outputs.chunk00588)) (.one 589 Outputs.chunk00589)) (.fork 590 (.one 590
    Outputs.chunk00590) (.one 591 Outputs.chunk00591)))) (.fork 596 (.fork 594 (.fork 593 (.fork 592 (.one 592
    Outputs.chunk00592) (.one 593 Outputs.chunk00593)) (.one 594 Outputs.chunk00594)) (.fork 595 (.one 595
    Outputs.chunk00595) (.one 596 Outputs.chunk00596))) (.fork 599 (.fork 598 (.fork 597 (.one 597
    Outputs.chunk00597) (.one 598 Outputs.chunk00598)) (.one 599 Outputs.chunk00599)) (.fork 600 (.one 600
    Outputs.chunk00600) (.one 601 Outputs.chunk00601))))) (.fork 611 (.fork 606 (.fork 604 (.fork 603 (.fork 602
    (.one 602 Outputs.chunk00602) (.one 603 Outputs.chunk00603)) (.one 604 Outputs.chunk00604)) (.fork 605 (.one 605
    Outputs.chunk00605) (.one 606 Outputs.chunk00606))) (.fork 609 (.fork 608 (.fork 607 (.one 607
    Outputs.chunk00607) (.one 608 Outputs.chunk00608)) (.one 609 Outputs.chunk00609)) (.fork 610 (.one 610
    Outputs.chunk00610) (.one 611 Outputs.chunk00611)))) (.fork 616 (.fork 614 (.fork 613 (.fork 612 (.one 612
    Outputs.chunk00612) (.one 613 Outputs.chunk00613)) (.one 614 Outputs.chunk00614)) (.fork 615 (.one 615
    Outputs.chunk00615) (.one 616 Outputs.chunk00616))) (.fork 1177 (.fork 1176 (.one 1176 Outputs.chunk01176)
    (.one 1177 Outputs.chunk01177)) (.fork 1178 (.one 1178 Outputs.chunk01178) (.one 1179 Outputs.chunk01179))))))
    (.fork 1198 (.fork 1189 (.fork 1184 (.fork 1182 (.fork 1181 (.fork 1180 (.one 1180 Outputs.chunk01180) (.one 1181
    Outputs.chunk01181)) (.one 1182 Outputs.chunk01182)) (.fork 1183 (.one 1183 Outputs.chunk01183) (.one 1184
    Outputs.chunk01184))) (.fork 1187 (.fork 1186 (.fork 1185 (.one 1185 Outputs.chunk01185) (.one 1186
    Outputs.chunk01186)) (.one 1187 Outputs.chunk01187)) (.fork 1188 (.one 1188 Outputs.chunk01188) (.one 1189
    Outputs.chunk01189)))) (.fork 1194 (.fork 1192 (.fork 1191 (.fork 1190 (.one 1190 Outputs.chunk01190) (.one 1191
    Outputs.chunk01191)) (.one 1192 Outputs.chunk01192)) (.fork 1193 (.one 1193 Outputs.chunk01193) (.one 1194
    Outputs.chunk01194))) (.fork 1196 (.fork 1195 (.one 1195 Outputs.chunk01195) (.one 1196 Outputs.chunk01196))
    (.fork 1197 (.one 1197 Outputs.chunk01197) (.one 1198 Outputs.chunk01198))))) (.fork 1208 (.fork 1203 (.fork 1201
    (.fork 1200 (.fork 1199 (.one 1199 Outputs.chunk01199) (.one 1200 Outputs.chunk01200)) (.one 1201
    Outputs.chunk01201)) (.fork 1202 (.one 1202 Outputs.chunk01202) (.one 1203 Outputs.chunk01203))) (.fork 1206
    (.fork 1205 (.fork 1204 (.one 1204 Outputs.chunk01204) (.one 1205 Outputs.chunk01205)) (.one 1206
    Outputs.chunk01206)) (.fork 1207 (.one 1207 Outputs.chunk01207) (.one 1208 Outputs.chunk01208)))) (.fork 1213
    (.fork 1211 (.fork 1210 (.fork 1209 (.one 1209 Outputs.chunk01209) (.one 1210 Outputs.chunk01210)) (.one 1211
    Outputs.chunk01211)) (.fork 1212 (.one 1212 Outputs.chunk01212) (.one 1213 Outputs.chunk01213))) (.fork 1215
    (.fork 1214 (.one 1214 Outputs.chunk01214) (.one 1215 Outputs.chunk01215)) (.fork 1216 (.one 1216
    Outputs.chunk01216) (.one 1217 Outputs.chunk01217))))))) (.fork 1256 (.fork 1237 (.fork 1227 (.fork 1222
    (.fork 1220 (.fork 1219 (.fork 1218 (.one 1218 Outputs.chunk01218) (.one 1219 Outputs.chunk01219)) (.one 1220
    Outputs.chunk01220)) (.fork 1221 (.one 1221 Outputs.chunk01221) (.one 1222 Outputs.chunk01222))) (.fork 1225
    (.fork 1224 (.fork 1223 (.one 1223 Outputs.chunk01223) (.one 1224 Outputs.chunk01224)) (.one 1225
    Outputs.chunk01225)) (.fork 1226 (.one 1226 Outputs.chunk01226) (.one 1227 Outputs.chunk01227)))) (.fork 1232
    (.fork 1230 (.fork 1229 (.fork 1228 (.one 1228 Outputs.chunk01228) (.one 1229 Outputs.chunk01229)) (.one 1230
    Outputs.chunk01230)) (.fork 1231 (.one 1231 Outputs.chunk01231) (.one 1232 Outputs.chunk01232))) (.fork 1235
    (.fork 1234 (.fork 1233 (.one 1233 Outputs.chunk01233) (.one 1234 Outputs.chunk01234)) (.one 1235
    Outputs.chunk01235)) (.fork 1236 (.one 1236 Outputs.chunk01236) (.one 1237 Outputs.chunk01237))))) (.fork 1247
    (.fork 1242 (.fork 1240 (.fork 1239 (.fork 1238 (.one 1238 Outputs.chunk01238) (.one 1239 Outputs.chunk01239))
    (.one 1240 Outputs.chunk01240)) (.fork 1241 (.one 1241 Outputs.chunk01241) (.one 1242 Outputs.chunk01242)))
    (.fork 1245 (.fork 1244 (.fork 1243 (.one 1243 Outputs.chunk01243) (.one 1244 Outputs.chunk01244)) (.one 1245
    Outputs.chunk01245)) (.fork 1246 (.one 1246 Outputs.chunk01246) (.one 1247 Outputs.chunk01247)))) (.fork 1252
    (.fork 1250 (.fork 1249 (.fork 1248 (.one 1248 Outputs.chunk01248) (.one 1249 Outputs.chunk01249)) (.one 1250
    Outputs.chunk01250)) (.fork 1251 (.one 1251 Outputs.chunk01251) (.one 1252 Outputs.chunk01252))) (.fork 1254
    (.fork 1253 (.one 1253 Outputs.chunk01253) (.one 1254 Outputs.chunk01254)) (.fork 1255 (.one 1255
    Outputs.chunk01255) (.one 1256 Outputs.chunk01256)))))) (.fork 1275 (.fork 1266 (.fork 1261 (.fork 1259
    (.fork 1258 (.fork 1257 (.one 1257 Outputs.chunk01257) (.one 1258 Outputs.chunk01258)) (.one 1259
    Outputs.chunk01259)) (.fork 1260 (.one 1260 Outputs.chunk01260) (.one 1261 Outputs.chunk01261))) (.fork 1264
    (.fork 1263 (.fork 1262 (.one 1262 Outputs.chunk01262) (.one 1263 Outputs.chunk01263)) (.one 1264
    Outputs.chunk01264)) (.fork 1265 (.one 1265 Outputs.chunk01265) (.one 1266 Outputs.chunk01266)))) (.fork 1271
    (.fork 1269 (.fork 1268 (.fork 1267 (.one 1267 Outputs.chunk01267) (.one 1268 Outputs.chunk01268)) (.one 1269
    Outputs.chunk01269)) (.fork 1270 (.one 1270 Outputs.chunk01270) (.one 1271 Outputs.chunk01271))) (.fork 1273
    (.fork 1272 (.one 1272 Outputs.chunk01272) (.one 1273 Outputs.chunk01273)) (.fork 1274 (.one 1274
    Outputs.chunk01274) (.one 1275 Outputs.chunk01275))))) (.fork 2372 (.fork 2367 (.fork 2365 (.fork 1283
    (.fork 1276 (.one 1276 Outputs.chunk01276) (.one 1283 Outputs.chunk01283)) (.one 2365 Outputs.chunk02365))
    (.fork 2366 (.one 2366 Outputs.chunk02366) (.one 2367 Outputs.chunk02367))) (.fork 2370 (.fork 2369 (.fork 2368
    (.one 2368 Outputs.chunk02368) (.one 2369 Outputs.chunk02369)) (.one 2370 Outputs.chunk02370)) (.fork 2371
    (.one 2371 Outputs.chunk02371) (.one 2372 Outputs.chunk02372)))) (.fork 2377 (.fork 2375 (.fork 2374 (.fork 2373
    (.one 2373 Outputs.chunk02373) (.one 2374 Outputs.chunk02374)) (.one 2375 Outputs.chunk02375)) (.fork 2376
    (.one 2376 Outputs.chunk02376) (.one 2377 Outputs.chunk02377))) (.fork 2379 (.fork 2378 (.one 2378
    Outputs.chunk02378) (.one 2379 Outputs.chunk02379)) (.fork 2380 (.one 2380 Outputs.chunk02380) (.one 2381
    Outputs.chunk02381))))))))
  cstart := ChunkTree.get (.fork 5 (.fork 4 (.one 4 CopyStarts.chunk00004) (.one 5 CopyStarts.chunk00005)) (.one 13
    CopyStarts.chunk00013))
  copy := ChunkTree.get (.fork 182 (.fork 181 (.one 181 Copies.chunk00181) (.one 182 Copies.chunk00182)) (.fork 183
    (.one 183 Copies.chunk00183) (.one 184 Copies.chunk00184)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 26624 to 26631. -/
theorem rows000 : run test 26624 8 = true := by decide +kernel
/-- Rows 26632 to 26639. -/
theorem rows001 : run test 26632 8 = true := by decide +kernel
/-- Rows 26640 to 26647. -/
theorem rows002 : run test 26640 8 = true := by decide +kernel
/-- Rows 26648 to 26655. -/
theorem rows003 : run test 26648 8 = true := by decide +kernel
/-- Rows 26656 to 26663. -/
theorem rows004 : run test 26656 8 = true := by decide +kernel
/-- Rows 26664 to 26671. -/
theorem rows005 : run test 26664 8 = true := by decide +kernel
/-- Rows 26672 to 26679. -/
theorem rows006 : run test 26672 8 = true := by decide +kernel
/-- Rows 26680 to 26687. -/
theorem rows007 : run test 26680 8 = true := by decide +kernel
/-- Rows 26688 to 26695. -/
theorem rows008 : run test 26688 8 = true := by decide +kernel
/-- Rows 26696 to 26703. -/
theorem rows009 : run test 26696 8 = true := by decide +kernel
/-- Rows 26704 to 26711. -/
theorem rows010 : run test 26704 8 = true := by decide +kernel
/-- Rows 26712 to 26719. -/
theorem rows011 : run test 26712 8 = true := by decide +kernel
/-- Rows 26720 to 26727. -/
theorem rows012 : run test 26720 8 = true := by decide +kernel
/-- Rows 26728 to 26735. -/
theorem rows013 : run test 26728 8 = true := by decide +kernel
/-- Rows 26736 to 26743. -/
theorem rows014 : run test 26736 8 = true := by decide +kernel
/-- Rows 26744 to 26751. -/
theorem rows015 : run test 26744 8 = true := by decide +kernel
/-- Rows 26752 to 26759. -/
theorem rows016 : run test 26752 8 = true := by decide +kernel
/-- Rows 26760 to 26767. -/
theorem rows017 : run test 26760 8 = true := by decide +kernel
/-- Rows 26768 to 26775. -/
theorem rows018 : run test 26768 8 = true := by decide +kernel
/-- Rows 26776 to 26783. -/
theorem rows019 : run test 26776 8 = true := by decide +kernel
/-- Rows 26784 to 26791. -/
theorem rows020 : run test 26784 8 = true := by decide +kernel
/-- Rows 26792 to 26799. -/
theorem rows021 : run test 26792 8 = true := by decide +kernel
/-- Rows 26800 to 26807. -/
theorem rows022 : run test 26800 8 = true := by decide +kernel
/-- Rows 26808 to 26815. -/
theorem rows023 : run test 26808 8 = true := by decide +kernel
/-- Rows 26816 to 26823. -/
theorem rows024 : run test 26816 8 = true := by decide +kernel
/-- Rows 26824 to 26831. -/
theorem rows025 : run test 26824 8 = true := by decide +kernel
/-- Rows 26832 to 26839. -/
theorem rows026 : run test 26832 8 = true := by decide +kernel
/-- Rows 26840 to 26847. -/
theorem rows027 : run test 26840 8 = true := by decide +kernel
/-- Rows 26848 to 26855. -/
theorem rows028 : run test 26848 8 = true := by decide +kernel
/-- Rows 26856 to 26863. -/
theorem rows029 : run test 26856 8 = true := by decide +kernel
/-- Rows 26864 to 26871. -/
theorem rows030 : run test 26864 8 = true := by decide +kernel
/-- Rows 26872 to 26879. -/
theorem rows031 : run test 26872 8 = true := by decide +kernel
/-- Rows 26880 to 26887. -/
theorem rows032 : run test 26880 8 = true := by decide +kernel
/-- Rows 26888 to 26895. -/
theorem rows033 : run test 26888 8 = true := by decide +kernel
/-- Rows 26896 to 26903. -/
theorem rows034 : run test 26896 8 = true := by decide +kernel
/-- Rows 26904 to 26911. -/
theorem rows035 : run test 26904 8 = true := by decide +kernel
/-- Rows 26912 to 26919. -/
theorem rows036 : run test 26912 8 = true := by decide +kernel
/-- Rows 26920 to 26927. -/
theorem rows037 : run test 26920 8 = true := by decide +kernel
/-- Rows 26928 to 26935. -/
theorem rows038 : run test 26928 8 = true := by decide +kernel
/-- Rows 26936 to 26943. -/
theorem rows039 : run test 26936 8 = true := by decide +kernel
/-- Rows 26944 to 26951. -/
theorem rows040 : run test 26944 8 = true := by decide +kernel
/-- Rows 26952 to 26959. -/
theorem rows041 : run test 26952 8 = true := by decide +kernel
/-- Rows 26960 to 26967. -/
theorem rows042 : run test 26960 8 = true := by decide +kernel
/-- Rows 26968 to 26975. -/
theorem rows043 : run test 26968 8 = true := by decide +kernel
/-- Rows 26976 to 26983. -/
theorem rows044 : run test 26976 8 = true := by decide +kernel
/-- Rows 26984 to 26991. -/
theorem rows045 : run test 26984 8 = true := by decide +kernel
/-- Rows 26992 to 26999. -/
theorem rows046 : run test 26992 8 = true := by decide +kernel
/-- Rows 27000 to 27007. -/
theorem rows047 : run test 27000 8 = true := by decide +kernel
/-- Rows 27008 to 27015. -/
theorem rows048 : run test 27008 8 = true := by decide +kernel
/-- Rows 27016 to 27023. -/
theorem rows049 : run test 27016 8 = true := by decide +kernel
/-- Rows 27024 to 27031. -/
theorem rows050 : run test 27024 8 = true := by decide +kernel
/-- Rows 27032 to 27039. -/
theorem rows051 : run test 27032 8 = true := by decide +kernel
/-- Rows 27040 to 27047. -/
theorem rows052 : run test 27040 8 = true := by decide +kernel
/-- Rows 27048 to 27055. -/
theorem rows053 : run test 27048 8 = true := by decide +kernel
/-- Rows 27056 to 27063. -/
theorem rows054 : run test 27056 8 = true := by decide +kernel
/-- Rows 27064 to 27071. -/
theorem rows055 : run test 27064 8 = true := by decide +kernel
/-- Rows 27072 to 27079. -/
theorem rows056 : run test 27072 8 = true := by decide +kernel
/-- Rows 27080 to 27087. -/
theorem rows057 : run test 27080 8 = true := by decide +kernel
/-- Rows 27088 to 27095. -/
theorem rows058 : run test 27088 8 = true := by decide +kernel
/-- Rows 27096 to 27103. -/
theorem rows059 : run test 27096 8 = true := by decide +kernel
/-- Rows 27104 to 27111. -/
theorem rows060 : run test 27104 8 = true := by decide +kernel
/-- Rows 27112 to 27119. -/
theorem rows061 : run test 27112 8 = true := by decide +kernel
/-- Rows 27120 to 27127. -/
theorem rows062 : run test 27120 8 = true := by decide +kernel
/-- Rows 27128 to 27135. -/
theorem rows063 : run test 27128 8 = true := by decide +kernel
/-- Rows 27136 to 27143. -/
theorem rows064 : run test 27136 8 = true := by decide +kernel
/-- Rows 27144 to 27151. -/
theorem rows065 : run test 27144 8 = true := by decide +kernel
/-- Rows 27152 to 27159. -/
theorem rows066 : run test 27152 8 = true := by decide +kernel
/-- Rows 27160 to 27167. -/
theorem rows067 : run test 27160 8 = true := by decide +kernel
/-- Rows 27168 to 27175. -/
theorem rows068 : run test 27168 8 = true := by decide +kernel
/-- Rows 27176 to 27183. -/
theorem rows069 : run test 27176 8 = true := by decide +kernel
/-- Rows 27184 to 27191. -/
theorem rows070 : run test 27184 8 = true := by decide +kernel
/-- Rows 27192 to 27199. -/
theorem rows071 : run test 27192 8 = true := by decide +kernel
/-- Rows 27200 to 27207. -/
theorem rows072 : run test 27200 8 = true := by decide +kernel
/-- Rows 27208 to 27215. -/
theorem rows073 : run test 27208 8 = true := by decide +kernel
/-- Rows 27216 to 27223. -/
theorem rows074 : run test 27216 8 = true := by decide +kernel
/-- Rows 27224 to 27231. -/
theorem rows075 : run test 27224 8 = true := by decide +kernel
/-- Rows 27232 to 27239. -/
theorem rows076 : run test 27232 8 = true := by decide +kernel
/-- Rows 27240 to 27247. -/
theorem rows077 : run test 27240 8 = true := by decide +kernel
/-- Rows 27248 to 27255. -/
theorem rows078 : run test 27248 8 = true := by decide +kernel
/-- Rows 27256 to 27263. -/
theorem rows079 : run test 27256 8 = true := by decide +kernel
/-- Rows 27264 to 27271. -/
theorem rows080 : run test 27264 8 = true := by decide +kernel
/-- Rows 27272 to 27279. -/
theorem rows081 : run test 27272 8 = true := by decide +kernel
/-- Rows 27280 to 27287. -/
theorem rows082 : run test 27280 8 = true := by decide +kernel
/-- Rows 27288 to 27295. -/
theorem rows083 : run test 27288 8 = true := by decide +kernel
/-- Rows 27296 to 27303. -/
theorem rows084 : run test 27296 8 = true := by decide +kernel
/-- Rows 27304 to 27311. -/
theorem rows085 : run test 27304 8 = true := by decide +kernel
/-- Rows 27312 to 27319. -/
theorem rows086 : run test 27312 8 = true := by decide +kernel
/-- Rows 27320 to 27327. -/
theorem rows087 : run test 27320 8 = true := by decide +kernel
/-- Rows 27328 to 27335. -/
theorem rows088 : run test 27328 8 = true := by decide +kernel
/-- Rows 27336 to 27343. -/
theorem rows089 : run test 27336 8 = true := by decide +kernel
/-- Rows 27344 to 27351. -/
theorem rows090 : run test 27344 8 = true := by decide +kernel
/-- Rows 27352 to 27359. -/
theorem rows091 : run test 27352 8 = true := by decide +kernel
/-- Rows 27360 to 27367. -/
theorem rows092 : run test 27360 8 = true := by decide +kernel
/-- Rows 27368 to 27375. -/
theorem rows093 : run test 27368 8 = true := by decide +kernel
/-- Rows 27376 to 27383. -/
theorem rows094 : run test 27376 8 = true := by decide +kernel
/-- Rows 27384 to 27391. -/
theorem rows095 : run test 27384 8 = true := by decide +kernel
/-- Rows 27392 to 27399. -/
theorem rows096 : run test 27392 8 = true := by decide +kernel
/-- Rows 27400 to 27407. -/
theorem rows097 : run test 27400 8 = true := by decide +kernel
/-- Rows 27408 to 27415. -/
theorem rows098 : run test 27408 8 = true := by decide +kernel
/-- Rows 27416 to 27423. -/
theorem rows099 : run test 27416 8 = true := by decide +kernel
/-- Rows 27424 to 27431. -/
theorem rows100 : run test 27424 8 = true := by decide +kernel
/-- Rows 27432 to 27439. -/
theorem rows101 : run test 27432 8 = true := by decide +kernel
/-- Rows 27440 to 27447. -/
theorem rows102 : run test 27440 8 = true := by decide +kernel
/-- Rows 27448 to 27455. -/
theorem rows103 : run test 27448 8 = true := by decide +kernel
/-- Rows 27456 to 27463. -/
theorem rows104 : run test 27456 8 = true := by decide +kernel
/-- Rows 27464 to 27471. -/
theorem rows105 : run test 27464 8 = true := by decide +kernel
/-- Rows 27472 to 27479. -/
theorem rows106 : run test 27472 8 = true := by decide +kernel
/-- Rows 27480 to 27487. -/
theorem rows107 : run test 27480 8 = true := by decide +kernel
/-- Rows 27488 to 27495. -/
theorem rows108 : run test 27488 8 = true := by decide +kernel
/-- Rows 27496 to 27503. -/
theorem rows109 : run test 27496 8 = true := by decide +kernel
/-- Rows 27504 to 27511. -/
theorem rows110 : run test 27504 8 = true := by decide +kernel
/-- Rows 27512 to 27519. -/
theorem rows111 : run test 27512 8 = true := by decide +kernel
/-- Rows 27520 to 27527. -/
theorem rows112 : run test 27520 8 = true := by decide +kernel
/-- Rows 27528 to 27535. -/
theorem rows113 : run test 27528 8 = true := by decide +kernel
/-- Rows 27536 to 27543. -/
theorem rows114 : run test 27536 8 = true := by decide +kernel
/-- Rows 27544 to 27551. -/
theorem rows115 : run test 27544 8 = true := by decide +kernel
/-- Rows 27552 to 27559. -/
theorem rows116 : run test 27552 8 = true := by decide +kernel
/-- Rows 27560 to 27567. -/
theorem rows117 : run test 27560 8 = true := by decide +kernel
/-- Rows 27568 to 27575. -/
theorem rows118 : run test 27568 8 = true := by decide +kernel
/-- Rows 27576 to 27583. -/
theorem rows119 : run test 27576 8 = true := by decide +kernel
/-- Rows 27584 to 27591. -/
theorem rows120 : run test 27584 8 = true := by decide +kernel
/-- Rows 27592 to 27599. -/
theorem rows121 : run test 27592 8 = true := by decide +kernel
/-- Rows 27600 to 27607. -/
theorem rows122 : run test 27600 8 = true := by decide +kernel
/-- Rows 27608 to 27615. -/
theorem rows123 : run test 27608 8 = true := by decide +kernel
/-- Rows 27616 to 27623. -/
theorem rows124 : run test 27616 8 = true := by decide +kernel
/-- Rows 27624 to 27631. -/
theorem rows125 : run test 27624 8 = true := by decide +kernel
/-- Rows 27632 to 27639. -/
theorem rows126 : run test 27632 8 = true := by decide +kernel
/-- Rows 27640 to 27647. -/
theorem rows127 : run test 27640 8 = true := by decide +kernel

/-- Rows 26624 to 26751 pass. -/
theorem upto0016 : Upto test 26624 128 :=
  Upto.nil (p := test) (a := 26624) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 26624 to 26879 pass. -/
theorem upto0032 : Upto test 26624 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 26624 to 27007 pass. -/
theorem upto0048 : Upto test 26624 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 26624 to 27135 pass. -/
theorem upto0064 : Upto test 26624 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 26624 to 27263 pass. -/
theorem upto0080 : Upto test 26624 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 26624 to 27391 pass. -/
theorem upto0096 : Upto test 26624 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 26624 to 27519 pass. -/
theorem upto0112 : Upto test 26624 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 26624 to 27647 pass. -/
theorem rows : Upto test 26624 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part026

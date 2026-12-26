import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part014
import Growth1324.Upper.Data.Rows.Outputs.Part015
import Growth1324.Upper.Data.Rows.Outputs.Part016

/-! Rows 9216 to 10239 of the row test, window 9 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part009` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part009
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,5,6,7,11,12,13,35,36,37,38,39],[9],[0,1,4,5],[132,133,134,135,136,
    137,138,139,146,147,148,149,150,151,152,153,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,
    176,177,178,179,180,181,182,183,184,185,186,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,
    205,206,207,208,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,352,353,354,355,356,357,
    358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,
    386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,
    414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,
    442,443,1150,1151,1152,1153,1154,1155,1156,1157,1158,1159,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,
    1171,1172,1173,1174,1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,1189,1190,1191,1192,
    1193,1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,1211,1212,1213,1214,
    1215,1216,1217,1218,1219,1220,1221,1222,1223,1224,1225,1226,1227,1228,1229,1230,1231,1232,1233,1234,1235,1236,
    1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1249,1250,1251,1252,1253,1254,1255,1256,1257,1258,
    1259,1260,1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279],[1,4,5],
    [98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 12 (.fork 6 (.fork 5 (.fork 4 (.one 4 Edges.chunk00004) (.one 5 Edges.chunk00005))
    (.one 6 Edges.chunk00006)) (.fork 11 (.fork 7 (.one 7 Edges.chunk00007) (.one 11 Edges.chunk00011)) (.one 12
    Edges.chunk00012))) (.fork 36 (.fork 35 (.fork 13 (.one 13 Edges.chunk00013) (.one 35 Edges.chunk00035)) (.one 36
    Edges.chunk00036)) (.fork 38 (.fork 37 (.one 37 Edges.chunk00037) (.one 38 Edges.chunk00038)) (.one 39
    Edges.chunk00039))))
  gauge := ChunkTree.get (.one 9 Gauges.chunk00009)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
    (.fork 4 (.one 4 OutputStarts.chunk00004) (.one 5 OutputStarts.chunk00005)))
  out := ChunkTree.get (.fork 421 (.fork 222 (.fork 181 (.fork 162 (.fork 147 (.fork 136 (.fork 134 (.fork 133
    (.fork 132 (.one 132 Outputs.chunk00132) (.one 133 Outputs.chunk00133)) (.one 134 Outputs.chunk00134)) (.fork 135
    (.one 135 Outputs.chunk00135) (.one 136 Outputs.chunk00136))) (.fork 139 (.fork 138 (.fork 137 (.one 137
    Outputs.chunk00137) (.one 138 Outputs.chunk00138)) (.one 139 Outputs.chunk00139)) (.fork 146 (.one 146
    Outputs.chunk00146) (.one 147 Outputs.chunk00147)))) (.fork 152 (.fork 150 (.fork 149 (.fork 148 (.one 148
    Outputs.chunk00148) (.one 149 Outputs.chunk00149)) (.one 150 Outputs.chunk00150)) (.fork 151 (.one 151
    Outputs.chunk00151) (.one 152 Outputs.chunk00152))) (.fork 160 (.fork 159 (.fork 153 (.one 153
    Outputs.chunk00153) (.one 159 Outputs.chunk00159)) (.one 160 Outputs.chunk00160)) (.fork 161 (.one 161
    Outputs.chunk00161) (.one 162 Outputs.chunk00162))))) (.fork 172 (.fork 167 (.fork 165 (.fork 164 (.fork 163
    (.one 163 Outputs.chunk00163) (.one 164 Outputs.chunk00164)) (.one 165 Outputs.chunk00165)) (.fork 166 (.one 166
    Outputs.chunk00166) (.one 167 Outputs.chunk00167))) (.fork 170 (.fork 169 (.fork 168 (.one 168
    Outputs.chunk00168) (.one 169 Outputs.chunk00169)) (.one 170 Outputs.chunk00170)) (.fork 171 (.one 171
    Outputs.chunk00171) (.one 172 Outputs.chunk00172)))) (.fork 177 (.fork 175 (.fork 174 (.fork 173 (.one 173
    Outputs.chunk00173) (.one 174 Outputs.chunk00174)) (.one 175 Outputs.chunk00175)) (.fork 176 (.one 176
    Outputs.chunk00176) (.one 177 Outputs.chunk00177))) (.fork 179 (.fork 178 (.one 178 Outputs.chunk00178) (.one 179
    Outputs.chunk00179)) (.fork 180 (.one 180 Outputs.chunk00180) (.one 181 Outputs.chunk00181)))))) (.fork 201
    (.fork 192 (.fork 186 (.fork 184 (.fork 183 (.fork 182 (.one 182 Outputs.chunk00182) (.one 183
    Outputs.chunk00183)) (.one 184 Outputs.chunk00184)) (.fork 185 (.one 185 Outputs.chunk00185) (.one 186
    Outputs.chunk00186))) (.fork 190 (.fork 189 (.fork 188 (.one 188 Outputs.chunk00188) (.one 189
    Outputs.chunk00189)) (.one 190 Outputs.chunk00190)) (.fork 191 (.one 191 Outputs.chunk00191) (.one 192
    Outputs.chunk00192)))) (.fork 197 (.fork 195 (.fork 194 (.fork 193 (.one 193 Outputs.chunk00193) (.one 194
    Outputs.chunk00194)) (.one 195 Outputs.chunk00195)) (.fork 196 (.one 196 Outputs.chunk00196) (.one 197
    Outputs.chunk00197))) (.fork 199 (.fork 198 (.one 198 Outputs.chunk00198) (.one 199 Outputs.chunk00199))
    (.fork 200 (.one 200 Outputs.chunk00200) (.one 201 Outputs.chunk00201))))) (.fork 213 (.fork 206 (.fork 204
    (.fork 203 (.fork 202 (.one 202 Outputs.chunk00202) (.one 203 Outputs.chunk00203)) (.one 204 Outputs.chunk00204))
    (.fork 205 (.one 205 Outputs.chunk00205) (.one 206 Outputs.chunk00206))) (.fork 211 (.fork 208 (.fork 207
    (.one 207 Outputs.chunk00207) (.one 208 Outputs.chunk00208)) (.one 211 Outputs.chunk00211)) (.fork 212 (.one 212
    Outputs.chunk00212) (.one 213 Outputs.chunk00213)))) (.fork 218 (.fork 216 (.fork 215 (.fork 214 (.one 214
    Outputs.chunk00214) (.one 215 Outputs.chunk00215)) (.one 216 Outputs.chunk00216)) (.fork 217 (.one 217
    Outputs.chunk00217) (.one 218 Outputs.chunk00218))) (.fork 220 (.fork 219 (.one 219 Outputs.chunk00219) (.one 220
    Outputs.chunk00220)) (.fork 221 (.one 221 Outputs.chunk00221) (.one 222 Outputs.chunk00222))))))) (.fork 383
    (.fork 364 (.fork 355 (.fork 227 (.fork 225 (.fork 224 (.fork 223 (.one 223 Outputs.chunk00223) (.one 224
    Outputs.chunk00224)) (.one 225 Outputs.chunk00225)) (.fork 226 (.one 226 Outputs.chunk00226) (.one 227
    Outputs.chunk00227))) (.fork 353 (.fork 352 (.fork 228 (.one 228 Outputs.chunk00228) (.one 352
    Outputs.chunk00352)) (.one 353 Outputs.chunk00353)) (.fork 354 (.one 354 Outputs.chunk00354) (.one 355
    Outputs.chunk00355)))) (.fork 360 (.fork 358 (.fork 357 (.fork 356 (.one 356 Outputs.chunk00356) (.one 357
    Outputs.chunk00357)) (.one 358 Outputs.chunk00358)) (.fork 359 (.one 359 Outputs.chunk00359) (.one 360
    Outputs.chunk00360))) (.fork 362 (.fork 361 (.one 361 Outputs.chunk00361) (.one 362 Outputs.chunk00362))
    (.fork 363 (.one 363 Outputs.chunk00363) (.one 364 Outputs.chunk00364))))) (.fork 374 (.fork 369 (.fork 367
    (.fork 366 (.fork 365 (.one 365 Outputs.chunk00365) (.one 366 Outputs.chunk00366)) (.one 367 Outputs.chunk00367))
    (.fork 368 (.one 368 Outputs.chunk00368) (.one 369 Outputs.chunk00369))) (.fork 372 (.fork 371 (.fork 370
    (.one 370 Outputs.chunk00370) (.one 371 Outputs.chunk00371)) (.one 372 Outputs.chunk00372)) (.fork 373 (.one 373
    Outputs.chunk00373) (.one 374 Outputs.chunk00374)))) (.fork 379 (.fork 377 (.fork 376 (.fork 375 (.one 375
    Outputs.chunk00375) (.one 376 Outputs.chunk00376)) (.one 377 Outputs.chunk00377)) (.fork 378 (.one 378
    Outputs.chunk00378) (.one 379 Outputs.chunk00379))) (.fork 381 (.fork 380 (.one 380 Outputs.chunk00380) (.one 381
    Outputs.chunk00381)) (.fork 382 (.one 382 Outputs.chunk00382) (.one 383 Outputs.chunk00383)))))) (.fork 402
    (.fork 393 (.fork 388 (.fork 386 (.fork 385 (.fork 384 (.one 384 Outputs.chunk00384) (.one 385
    Outputs.chunk00385)) (.one 386 Outputs.chunk00386)) (.fork 387 (.one 387 Outputs.chunk00387) (.one 388
    Outputs.chunk00388))) (.fork 391 (.fork 390 (.fork 389 (.one 389 Outputs.chunk00389) (.one 390
    Outputs.chunk00390)) (.one 391 Outputs.chunk00391)) (.fork 392 (.one 392 Outputs.chunk00392) (.one 393
    Outputs.chunk00393)))) (.fork 398 (.fork 396 (.fork 395 (.fork 394 (.one 394 Outputs.chunk00394) (.one 395
    Outputs.chunk00395)) (.one 396 Outputs.chunk00396)) (.fork 397 (.one 397 Outputs.chunk00397) (.one 398
    Outputs.chunk00398))) (.fork 400 (.fork 399 (.one 399 Outputs.chunk00399) (.one 400 Outputs.chunk00400))
    (.fork 401 (.one 401 Outputs.chunk00401) (.one 402 Outputs.chunk00402))))) (.fork 412 (.fork 407 (.fork 405
    (.fork 404 (.fork 403 (.one 403 Outputs.chunk00403) (.one 404 Outputs.chunk00404)) (.one 405 Outputs.chunk00405))
    (.fork 406 (.one 406 Outputs.chunk00406) (.one 407 Outputs.chunk00407))) (.fork 410 (.fork 409 (.fork 408
    (.one 408 Outputs.chunk00408) (.one 409 Outputs.chunk00409)) (.one 410 Outputs.chunk00410)) (.fork 411 (.one 411
    Outputs.chunk00411) (.one 412 Outputs.chunk00412)))) (.fork 417 (.fork 415 (.fork 414 (.fork 413 (.one 413
    Outputs.chunk00413) (.one 414 Outputs.chunk00414)) (.one 415 Outputs.chunk00415)) (.fork 416 (.one 416
    Outputs.chunk00416) (.one 417 Outputs.chunk00417))) (.fork 419 (.fork 418 (.one 418 Outputs.chunk00418) (.one 419
    Outputs.chunk00419)) (.fork 420 (.one 420 Outputs.chunk00420) (.one 421 Outputs.chunk00421)))))))) (.fork 1203
    (.fork 1165 (.fork 440 (.fork 431 (.fork 426 (.fork 424 (.fork 423 (.fork 422 (.one 422 Outputs.chunk00422)
    (.one 423 Outputs.chunk00423)) (.one 424 Outputs.chunk00424)) (.fork 425 (.one 425 Outputs.chunk00425) (.one 426
    Outputs.chunk00426))) (.fork 429 (.fork 428 (.fork 427 (.one 427 Outputs.chunk00427) (.one 428
    Outputs.chunk00428)) (.one 429 Outputs.chunk00429)) (.fork 430 (.one 430 Outputs.chunk00430) (.one 431
    Outputs.chunk00431)))) (.fork 436 (.fork 434 (.fork 433 (.fork 432 (.one 432 Outputs.chunk00432) (.one 433
    Outputs.chunk00433)) (.one 434 Outputs.chunk00434)) (.fork 435 (.one 435 Outputs.chunk00435) (.one 436
    Outputs.chunk00436))) (.fork 438 (.fork 437 (.one 437 Outputs.chunk00437) (.one 438 Outputs.chunk00438))
    (.fork 439 (.one 439 Outputs.chunk00439) (.one 440 Outputs.chunk00440))))) (.fork 1156 (.fork 1151 (.fork 443
    (.fork 442 (.fork 441 (.one 441 Outputs.chunk00441) (.one 442 Outputs.chunk00442)) (.one 443 Outputs.chunk00443))
    (.fork 1150 (.one 1150 Outputs.chunk01150) (.one 1151 Outputs.chunk01151))) (.fork 1154 (.fork 1153 (.fork 1152
    (.one 1152 Outputs.chunk01152) (.one 1153 Outputs.chunk01153)) (.one 1154 Outputs.chunk01154)) (.fork 1155
    (.one 1155 Outputs.chunk01155) (.one 1156 Outputs.chunk01156)))) (.fork 1161 (.fork 1159 (.fork 1158 (.fork 1157
    (.one 1157 Outputs.chunk01157) (.one 1158 Outputs.chunk01158)) (.one 1159 Outputs.chunk01159)) (.fork 1160
    (.one 1160 Outputs.chunk01160) (.one 1161 Outputs.chunk01161))) (.fork 1163 (.fork 1162 (.one 1162
    Outputs.chunk01162) (.one 1163 Outputs.chunk01163)) (.fork 1164 (.one 1164 Outputs.chunk01164) (.one 1165
    Outputs.chunk01165)))))) (.fork 1184 (.fork 1175 (.fork 1170 (.fork 1168 (.fork 1167 (.fork 1166 (.one 1166
    Outputs.chunk01166) (.one 1167 Outputs.chunk01167)) (.one 1168 Outputs.chunk01168)) (.fork 1169 (.one 1169
    Outputs.chunk01169) (.one 1170 Outputs.chunk01170))) (.fork 1173 (.fork 1172 (.fork 1171 (.one 1171
    Outputs.chunk01171) (.one 1172 Outputs.chunk01172)) (.one 1173 Outputs.chunk01173)) (.fork 1174 (.one 1174
    Outputs.chunk01174) (.one 1175 Outputs.chunk01175)))) (.fork 1180 (.fork 1178 (.fork 1177 (.fork 1176 (.one 1176
    Outputs.chunk01176) (.one 1177 Outputs.chunk01177)) (.one 1178 Outputs.chunk01178)) (.fork 1179 (.one 1179
    Outputs.chunk01179) (.one 1180 Outputs.chunk01180))) (.fork 1182 (.fork 1181 (.one 1181 Outputs.chunk01181)
    (.one 1182 Outputs.chunk01182)) (.fork 1183 (.one 1183 Outputs.chunk01183) (.one 1184 Outputs.chunk01184)))))
    (.fork 1194 (.fork 1189 (.fork 1187 (.fork 1186 (.fork 1185 (.one 1185 Outputs.chunk01185) (.one 1186
    Outputs.chunk01186)) (.one 1187 Outputs.chunk01187)) (.fork 1188 (.one 1188 Outputs.chunk01188) (.one 1189
    Outputs.chunk01189))) (.fork 1192 (.fork 1191 (.fork 1190 (.one 1190 Outputs.chunk01190) (.one 1191
    Outputs.chunk01191)) (.one 1192 Outputs.chunk01192)) (.fork 1193 (.one 1193 Outputs.chunk01193) (.one 1194
    Outputs.chunk01194)))) (.fork 1199 (.fork 1197 (.fork 1196 (.fork 1195 (.one 1195 Outputs.chunk01195) (.one 1196
    Outputs.chunk01196)) (.one 1197 Outputs.chunk01197)) (.fork 1198 (.one 1198 Outputs.chunk01198) (.one 1199
    Outputs.chunk01199))) (.fork 1201 (.fork 1200 (.one 1200 Outputs.chunk01200) (.one 1201 Outputs.chunk01201))
    (.fork 1202 (.one 1202 Outputs.chunk01202) (.one 1203 Outputs.chunk01203))))))) (.fork 1241 (.fork 1222
    (.fork 1213 (.fork 1208 (.fork 1206 (.fork 1205 (.fork 1204 (.one 1204 Outputs.chunk01204) (.one 1205
    Outputs.chunk01205)) (.one 1206 Outputs.chunk01206)) (.fork 1207 (.one 1207 Outputs.chunk01207) (.one 1208
    Outputs.chunk01208))) (.fork 1211 (.fork 1210 (.fork 1209 (.one 1209 Outputs.chunk01209) (.one 1210
    Outputs.chunk01210)) (.one 1211 Outputs.chunk01211)) (.fork 1212 (.one 1212 Outputs.chunk01212) (.one 1213
    Outputs.chunk01213)))) (.fork 1218 (.fork 1216 (.fork 1215 (.fork 1214 (.one 1214 Outputs.chunk01214) (.one 1215
    Outputs.chunk01215)) (.one 1216 Outputs.chunk01216)) (.fork 1217 (.one 1217 Outputs.chunk01217) (.one 1218
    Outputs.chunk01218))) (.fork 1220 (.fork 1219 (.one 1219 Outputs.chunk01219) (.one 1220 Outputs.chunk01220))
    (.fork 1221 (.one 1221 Outputs.chunk01221) (.one 1222 Outputs.chunk01222))))) (.fork 1232 (.fork 1227 (.fork 1225
    (.fork 1224 (.fork 1223 (.one 1223 Outputs.chunk01223) (.one 1224 Outputs.chunk01224)) (.one 1225
    Outputs.chunk01225)) (.fork 1226 (.one 1226 Outputs.chunk01226) (.one 1227 Outputs.chunk01227))) (.fork 1230
    (.fork 1229 (.fork 1228 (.one 1228 Outputs.chunk01228) (.one 1229 Outputs.chunk01229)) (.one 1230
    Outputs.chunk01230)) (.fork 1231 (.one 1231 Outputs.chunk01231) (.one 1232 Outputs.chunk01232)))) (.fork 1237
    (.fork 1235 (.fork 1234 (.fork 1233 (.one 1233 Outputs.chunk01233) (.one 1234 Outputs.chunk01234)) (.one 1235
    Outputs.chunk01235)) (.fork 1236 (.one 1236 Outputs.chunk01236) (.one 1237 Outputs.chunk01237))) (.fork 1239
    (.fork 1238 (.one 1238 Outputs.chunk01238) (.one 1239 Outputs.chunk01239)) (.fork 1240 (.one 1240
    Outputs.chunk01240) (.one 1241 Outputs.chunk01241)))))) (.fork 1260 (.fork 1251 (.fork 1246 (.fork 1244
    (.fork 1243 (.fork 1242 (.one 1242 Outputs.chunk01242) (.one 1243 Outputs.chunk01243)) (.one 1244
    Outputs.chunk01244)) (.fork 1245 (.one 1245 Outputs.chunk01245) (.one 1246 Outputs.chunk01246))) (.fork 1249
    (.fork 1248 (.fork 1247 (.one 1247 Outputs.chunk01247) (.one 1248 Outputs.chunk01248)) (.one 1249
    Outputs.chunk01249)) (.fork 1250 (.one 1250 Outputs.chunk01250) (.one 1251 Outputs.chunk01251)))) (.fork 1256
    (.fork 1254 (.fork 1253 (.fork 1252 (.one 1252 Outputs.chunk01252) (.one 1253 Outputs.chunk01253)) (.one 1254
    Outputs.chunk01254)) (.fork 1255 (.one 1255 Outputs.chunk01255) (.one 1256 Outputs.chunk01256))) (.fork 1258
    (.fork 1257 (.one 1257 Outputs.chunk01257) (.one 1258 Outputs.chunk01258)) (.fork 1259 (.one 1259
    Outputs.chunk01259) (.one 1260 Outputs.chunk01260))))) (.fork 1270 (.fork 1265 (.fork 1263 (.fork 1262
    (.fork 1261 (.one 1261 Outputs.chunk01261) (.one 1262 Outputs.chunk01262)) (.one 1263 Outputs.chunk01263))
    (.fork 1264 (.one 1264 Outputs.chunk01264) (.one 1265 Outputs.chunk01265))) (.fork 1268 (.fork 1267 (.fork 1266
    (.one 1266 Outputs.chunk01266) (.one 1267 Outputs.chunk01267)) (.one 1268 Outputs.chunk01268)) (.fork 1269
    (.one 1269 Outputs.chunk01269) (.one 1270 Outputs.chunk01270)))) (.fork 1275 (.fork 1273 (.fork 1272 (.fork 1271
    (.one 1271 Outputs.chunk01271) (.one 1272 Outputs.chunk01272)) (.one 1273 Outputs.chunk01273)) (.fork 1274
    (.one 1274 Outputs.chunk01274) (.one 1275 Outputs.chunk01275))) (.fork 1277 (.fork 1276 (.one 1276
    Outputs.chunk01276) (.one 1277 Outputs.chunk01277)) (.fork 1278 (.one 1278 Outputs.chunk01278) (.one 1279
    Outputs.chunk01279)))))))))
  cstart := ChunkTree.get (.fork 4 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 4 CopyStarts.chunk00004)) (.one 5
    CopyStarts.chunk00005))
  copy := ChunkTree.get (.fork 108 (.fork 103 (.fork 100 (.fork 99 (.fork 98 (.one 98 Copies.chunk00098) (.one 99
    Copies.chunk00099)) (.one 100 Copies.chunk00100)) (.fork 102 (.fork 101 (.one 101 Copies.chunk00101) (.one 102
    Copies.chunk00102)) (.one 103 Copies.chunk00103))) (.fork 106 (.fork 105 (.fork 104 (.one 104 Copies.chunk00104)
    (.one 105 Copies.chunk00105)) (.one 106 Copies.chunk00106)) (.fork 107 (.one 107 Copies.chunk00107) (.one 108
    Copies.chunk00108)))) (.fork 113 (.fork 111 (.fork 110 (.fork 109 (.one 109 Copies.chunk00109) (.one 110
    Copies.chunk00110)) (.one 111 Copies.chunk00111)) (.fork 112 (.one 112 Copies.chunk00112) (.one 113
    Copies.chunk00113))) (.fork 116 (.fork 115 (.fork 114 (.one 114 Copies.chunk00114) (.one 115 Copies.chunk00115))
    (.one 116 Copies.chunk00116)) (.fork 117 (.one 117 Copies.chunk00117) (.one 118 Copies.chunk00118)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 9216 to 9223. -/
theorem rows000 : run test 9216 8 = true := by decide +kernel
/-- Rows 9224 to 9231. -/
theorem rows001 : run test 9224 8 = true := by decide +kernel
/-- Rows 9232 to 9239. -/
theorem rows002 : run test 9232 8 = true := by decide +kernel
/-- Rows 9240 to 9247. -/
theorem rows003 : run test 9240 8 = true := by decide +kernel
/-- Rows 9248 to 9255. -/
theorem rows004 : run test 9248 8 = true := by decide +kernel
/-- Rows 9256 to 9263. -/
theorem rows005 : run test 9256 8 = true := by decide +kernel
/-- Rows 9264 to 9271. -/
theorem rows006 : run test 9264 8 = true := by decide +kernel
/-- Rows 9272 to 9279. -/
theorem rows007 : run test 9272 8 = true := by decide +kernel
/-- Rows 9280 to 9287. -/
theorem rows008 : run test 9280 8 = true := by decide +kernel
/-- Rows 9288 to 9295. -/
theorem rows009 : run test 9288 8 = true := by decide +kernel
/-- Rows 9296 to 9303. -/
theorem rows010 : run test 9296 8 = true := by decide +kernel
/-- Rows 9304 to 9311. -/
theorem rows011 : run test 9304 8 = true := by decide +kernel
/-- Rows 9312 to 9319. -/
theorem rows012 : run test 9312 8 = true := by decide +kernel
/-- Rows 9320 to 9327. -/
theorem rows013 : run test 9320 8 = true := by decide +kernel
/-- Rows 9328 to 9335. -/
theorem rows014 : run test 9328 8 = true := by decide +kernel
/-- Rows 9336 to 9343. -/
theorem rows015 : run test 9336 8 = true := by decide +kernel
/-- Rows 9344 to 9351. -/
theorem rows016 : run test 9344 8 = true := by decide +kernel
/-- Rows 9352 to 9359. -/
theorem rows017 : run test 9352 8 = true := by decide +kernel
/-- Rows 9360 to 9367. -/
theorem rows018 : run test 9360 8 = true := by decide +kernel
/-- Rows 9368 to 9375. -/
theorem rows019 : run test 9368 8 = true := by decide +kernel
/-- Rows 9376 to 9383. -/
theorem rows020 : run test 9376 8 = true := by decide +kernel
/-- Rows 9384 to 9391. -/
theorem rows021 : run test 9384 8 = true := by decide +kernel
/-- Rows 9392 to 9399. -/
theorem rows022 : run test 9392 8 = true := by decide +kernel
/-- Rows 9400 to 9407. -/
theorem rows023 : run test 9400 8 = true := by decide +kernel
/-- Rows 9408 to 9415. -/
theorem rows024 : run test 9408 8 = true := by decide +kernel
/-- Rows 9416 to 9423. -/
theorem rows025 : run test 9416 8 = true := by decide +kernel
/-- Rows 9424 to 9431. -/
theorem rows026 : run test 9424 8 = true := by decide +kernel
/-- Rows 9432 to 9439. -/
theorem rows027 : run test 9432 8 = true := by decide +kernel
/-- Rows 9440 to 9447. -/
theorem rows028 : run test 9440 8 = true := by decide +kernel
/-- Rows 9448 to 9455. -/
theorem rows029 : run test 9448 8 = true := by decide +kernel
/-- Rows 9456 to 9463. -/
theorem rows030 : run test 9456 8 = true := by decide +kernel
/-- Rows 9464 to 9471. -/
theorem rows031 : run test 9464 8 = true := by decide +kernel
/-- Rows 9472 to 9479. -/
theorem rows032 : run test 9472 8 = true := by decide +kernel
/-- Rows 9480 to 9487. -/
theorem rows033 : run test 9480 8 = true := by decide +kernel
/-- Rows 9488 to 9495. -/
theorem rows034 : run test 9488 8 = true := by decide +kernel
/-- Rows 9496 to 9503. -/
theorem rows035 : run test 9496 8 = true := by decide +kernel
/-- Rows 9504 to 9511. -/
theorem rows036 : run test 9504 8 = true := by decide +kernel
/-- Rows 9512 to 9519. -/
theorem rows037 : run test 9512 8 = true := by decide +kernel
/-- Rows 9520 to 9527. -/
theorem rows038 : run test 9520 8 = true := by decide +kernel
/-- Rows 9528 to 9535. -/
theorem rows039 : run test 9528 8 = true := by decide +kernel
/-- Rows 9536 to 9543. -/
theorem rows040 : run test 9536 8 = true := by decide +kernel
/-- Rows 9544 to 9551. -/
theorem rows041 : run test 9544 8 = true := by decide +kernel
/-- Rows 9552 to 9559. -/
theorem rows042 : run test 9552 8 = true := by decide +kernel
/-- Rows 9560 to 9567. -/
theorem rows043 : run test 9560 8 = true := by decide +kernel
/-- Rows 9568 to 9575. -/
theorem rows044 : run test 9568 8 = true := by decide +kernel
/-- Rows 9576 to 9583. -/
theorem rows045 : run test 9576 8 = true := by decide +kernel
/-- Rows 9584 to 9591. -/
theorem rows046 : run test 9584 8 = true := by decide +kernel
/-- Rows 9592 to 9599. -/
theorem rows047 : run test 9592 8 = true := by decide +kernel
/-- Rows 9600 to 9607. -/
theorem rows048 : run test 9600 8 = true := by decide +kernel
/-- Rows 9608 to 9615. -/
theorem rows049 : run test 9608 8 = true := by decide +kernel
/-- Rows 9616 to 9623. -/
theorem rows050 : run test 9616 8 = true := by decide +kernel
/-- Rows 9624 to 9631. -/
theorem rows051 : run test 9624 8 = true := by decide +kernel
/-- Rows 9632 to 9639. -/
theorem rows052 : run test 9632 8 = true := by decide +kernel
/-- Rows 9640 to 9647. -/
theorem rows053 : run test 9640 8 = true := by decide +kernel
/-- Rows 9648 to 9655. -/
theorem rows054 : run test 9648 8 = true := by decide +kernel
/-- Rows 9656 to 9663. -/
theorem rows055 : run test 9656 8 = true := by decide +kernel
/-- Rows 9664 to 9671. -/
theorem rows056 : run test 9664 8 = true := by decide +kernel
/-- Rows 9672 to 9679. -/
theorem rows057 : run test 9672 8 = true := by decide +kernel
/-- Rows 9680 to 9687. -/
theorem rows058 : run test 9680 8 = true := by decide +kernel
/-- Rows 9688 to 9695. -/
theorem rows059 : run test 9688 8 = true := by decide +kernel
/-- Rows 9696 to 9703. -/
theorem rows060 : run test 9696 8 = true := by decide +kernel
/-- Rows 9704 to 9711. -/
theorem rows061 : run test 9704 8 = true := by decide +kernel
/-- Rows 9712 to 9719. -/
theorem rows062 : run test 9712 8 = true := by decide +kernel
/-- Rows 9720 to 9727. -/
theorem rows063 : run test 9720 8 = true := by decide +kernel
/-- Rows 9728 to 9735. -/
theorem rows064 : run test 9728 8 = true := by decide +kernel
/-- Rows 9736 to 9743. -/
theorem rows065 : run test 9736 8 = true := by decide +kernel
/-- Rows 9744 to 9751. -/
theorem rows066 : run test 9744 8 = true := by decide +kernel
/-- Rows 9752 to 9759. -/
theorem rows067 : run test 9752 8 = true := by decide +kernel
/-- Rows 9760 to 9767. -/
theorem rows068 : run test 9760 8 = true := by decide +kernel
/-- Rows 9768 to 9775. -/
theorem rows069 : run test 9768 8 = true := by decide +kernel
/-- Rows 9776 to 9783. -/
theorem rows070 : run test 9776 8 = true := by decide +kernel
/-- Rows 9784 to 9791. -/
theorem rows071 : run test 9784 8 = true := by decide +kernel
/-- Rows 9792 to 9799. -/
theorem rows072 : run test 9792 8 = true := by decide +kernel
/-- Rows 9800 to 9807. -/
theorem rows073 : run test 9800 8 = true := by decide +kernel
/-- Rows 9808 to 9815. -/
theorem rows074 : run test 9808 8 = true := by decide +kernel
/-- Rows 9816 to 9823. -/
theorem rows075 : run test 9816 8 = true := by decide +kernel
/-- Rows 9824 to 9831. -/
theorem rows076 : run test 9824 8 = true := by decide +kernel
/-- Rows 9832 to 9839. -/
theorem rows077 : run test 9832 8 = true := by decide +kernel
/-- Rows 9840 to 9847. -/
theorem rows078 : run test 9840 8 = true := by decide +kernel
/-- Rows 9848 to 9855. -/
theorem rows079 : run test 9848 8 = true := by decide +kernel
/-- Rows 9856 to 9863. -/
theorem rows080 : run test 9856 8 = true := by decide +kernel
/-- Rows 9864 to 9871. -/
theorem rows081 : run test 9864 8 = true := by decide +kernel
/-- Rows 9872 to 9879. -/
theorem rows082 : run test 9872 8 = true := by decide +kernel
/-- Rows 9880 to 9887. -/
theorem rows083 : run test 9880 8 = true := by decide +kernel
/-- Rows 9888 to 9895. -/
theorem rows084 : run test 9888 8 = true := by decide +kernel
/-- Rows 9896 to 9903. -/
theorem rows085 : run test 9896 8 = true := by decide +kernel
/-- Rows 9904 to 9911. -/
theorem rows086 : run test 9904 8 = true := by decide +kernel
/-- Rows 9912 to 9919. -/
theorem rows087 : run test 9912 8 = true := by decide +kernel
/-- Rows 9920 to 9927. -/
theorem rows088 : run test 9920 8 = true := by decide +kernel
/-- Rows 9928 to 9935. -/
theorem rows089 : run test 9928 8 = true := by decide +kernel
/-- Rows 9936 to 9943. -/
theorem rows090 : run test 9936 8 = true := by decide +kernel
/-- Rows 9944 to 9951. -/
theorem rows091 : run test 9944 8 = true := by decide +kernel
/-- Rows 9952 to 9959. -/
theorem rows092 : run test 9952 8 = true := by decide +kernel
/-- Rows 9960 to 9967. -/
theorem rows093 : run test 9960 8 = true := by decide +kernel
/-- Rows 9968 to 9975. -/
theorem rows094 : run test 9968 8 = true := by decide +kernel
/-- Rows 9976 to 9983. -/
theorem rows095 : run test 9976 8 = true := by decide +kernel
/-- Rows 9984 to 9991. -/
theorem rows096 : run test 9984 8 = true := by decide +kernel
/-- Rows 9992 to 9999. -/
theorem rows097 : run test 9992 8 = true := by decide +kernel
/-- Rows 10000 to 10007. -/
theorem rows098 : run test 10000 8 = true := by decide +kernel
/-- Rows 10008 to 10015. -/
theorem rows099 : run test 10008 8 = true := by decide +kernel
/-- Rows 10016 to 10023. -/
theorem rows100 : run test 10016 8 = true := by decide +kernel
/-- Rows 10024 to 10031. -/
theorem rows101 : run test 10024 8 = true := by decide +kernel
/-- Rows 10032 to 10039. -/
theorem rows102 : run test 10032 8 = true := by decide +kernel
/-- Rows 10040 to 10047. -/
theorem rows103 : run test 10040 8 = true := by decide +kernel
/-- Rows 10048 to 10055. -/
theorem rows104 : run test 10048 8 = true := by decide +kernel
/-- Rows 10056 to 10063. -/
theorem rows105 : run test 10056 8 = true := by decide +kernel
/-- Rows 10064 to 10071. -/
theorem rows106 : run test 10064 8 = true := by decide +kernel
/-- Rows 10072 to 10079. -/
theorem rows107 : run test 10072 8 = true := by decide +kernel
/-- Rows 10080 to 10087. -/
theorem rows108 : run test 10080 8 = true := by decide +kernel
/-- Rows 10088 to 10095. -/
theorem rows109 : run test 10088 8 = true := by decide +kernel
/-- Rows 10096 to 10103. -/
theorem rows110 : run test 10096 8 = true := by decide +kernel
/-- Rows 10104 to 10111. -/
theorem rows111 : run test 10104 8 = true := by decide +kernel
/-- Rows 10112 to 10119. -/
theorem rows112 : run test 10112 8 = true := by decide +kernel
/-- Rows 10120 to 10127. -/
theorem rows113 : run test 10120 8 = true := by decide +kernel
/-- Rows 10128 to 10135. -/
theorem rows114 : run test 10128 8 = true := by decide +kernel
/-- Rows 10136 to 10143. -/
theorem rows115 : run test 10136 8 = true := by decide +kernel
/-- Rows 10144 to 10151. -/
theorem rows116 : run test 10144 8 = true := by decide +kernel
/-- Rows 10152 to 10159. -/
theorem rows117 : run test 10152 8 = true := by decide +kernel
/-- Rows 10160 to 10167. -/
theorem rows118 : run test 10160 8 = true := by decide +kernel
/-- Rows 10168 to 10175. -/
theorem rows119 : run test 10168 8 = true := by decide +kernel
/-- Rows 10176 to 10183. -/
theorem rows120 : run test 10176 8 = true := by decide +kernel
/-- Rows 10184 to 10191. -/
theorem rows121 : run test 10184 8 = true := by decide +kernel
/-- Rows 10192 to 10199. -/
theorem rows122 : run test 10192 8 = true := by decide +kernel
/-- Rows 10200 to 10207. -/
theorem rows123 : run test 10200 8 = true := by decide +kernel
/-- Rows 10208 to 10215. -/
theorem rows124 : run test 10208 8 = true := by decide +kernel
/-- Rows 10216 to 10223. -/
theorem rows125 : run test 10216 8 = true := by decide +kernel
/-- Rows 10224 to 10231. -/
theorem rows126 : run test 10224 8 = true := by decide +kernel
/-- Rows 10232 to 10239. -/
theorem rows127 : run test 10232 8 = true := by decide +kernel

/-- Rows 9216 to 9343 pass. -/
theorem upto0016 : Upto test 9216 128 :=
  Upto.nil (p := test) (a := 9216) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 9216 to 9471 pass. -/
theorem upto0032 : Upto test 9216 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 9216 to 9599 pass. -/
theorem upto0048 : Upto test 9216 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 9216 to 9727 pass. -/
theorem upto0064 : Upto test 9216 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 9216 to 9855 pass. -/
theorem upto0080 : Upto test 9216 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 9216 to 9983 pass. -/
theorem upto0096 : Upto test 9216 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 9216 to 10111 pass. -/
theorem upto0112 : Upto test 9216 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 9216 to 10239 pass. -/
theorem rows : Upto test 9216 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part009

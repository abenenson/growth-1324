import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part006
import Growth1324.Upper.Data.Rows.Outputs.Part016
import Growth1324.Upper.Data.Rows.Outputs.Part017
import Growth1324.Upper.Data.Rows.Outputs.Part018

/-! Rows 10240 to 11263 of the row test, window 10 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part010` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part010
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[7,8,9,10,11,13,14,39,40,41,42,43],[10],[0,1,4,5],[228,229,230,231,
    232,233,234,235,236,237,238,239,249,250,251,252,253,254,255,256,261,262,263,264,265,266,267,268,271,272,273,274,
    275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,305,306,307,
    308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,
    336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,437,438,439,440,441,442,443,
    444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,
    472,473,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,1288,1289,1290,1291,1292,1293,1294,1295,1296,1297,
    1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,1308,1309,1310,1311,1312,1313,1314,1315,1316,1317,1318,1319,
    1320,1321,1322,1323,1324,1325,1326,1327,1328,1329,1330,1331,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,
    1342,1343,1344,1345,1346,1347,1348,1349,1350,1351,1352,1353,1354,1355,1356,1357,1358,1359,1360,1361,1362,1363,
    1364,1365,1366,1367,1368,1369,1370,1371,1372,1373,1374,1375,1376,1377,1378,1379,1380,1381,1382,1383,1384,1385,
    1386,1387,1388,1389,1390,1391,1392,1393,1394,1395,1396,1397,1398,1399,1400,1401,1402,1403,1404,1405,1406,1407],[1,
    5],[118,119,120,121,122,123,124,125,126,127,128,136],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 13 (.fork 9 (.fork 8 (.fork 7 (.one 7 Edges.chunk00007) (.one 8 Edges.chunk00008))
    (.one 9 Edges.chunk00009)) (.fork 11 (.fork 10 (.one 10 Edges.chunk00010) (.one 11 Edges.chunk00011)) (.one 13
    Edges.chunk00013))) (.fork 40 (.fork 39 (.fork 14 (.one 14 Edges.chunk00014) (.one 39 Edges.chunk00039)) (.one 40
    Edges.chunk00040)) (.fork 42 (.fork 41 (.one 41 Edges.chunk00041) (.one 42 Edges.chunk00042)) (.one 43
    Edges.chunk00043))))
  gauge := ChunkTree.get (.one 10 Gauges.chunk00010)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
    (.fork 4 (.one 4 OutputStarts.chunk00004) (.one 5 OutputStarts.chunk00005)))
  out := ChunkTree.get (.fork 466 (.fork 317 (.fork 277 (.fork 254 (.fork 236 (.fork 232 (.fork 230 (.fork 229
    (.fork 228 (.one 228 Outputs.chunk00228) (.one 229 Outputs.chunk00229)) (.one 230 Outputs.chunk00230)) (.fork 231
    (.one 231 Outputs.chunk00231) (.one 232 Outputs.chunk00232))) (.fork 234 (.fork 233 (.one 233 Outputs.chunk00233)
    (.one 234 Outputs.chunk00234)) (.fork 235 (.one 235 Outputs.chunk00235) (.one 236 Outputs.chunk00236))))
    (.fork 250 (.fork 239 (.fork 238 (.fork 237 (.one 237 Outputs.chunk00237) (.one 238 Outputs.chunk00238))
    (.one 239 Outputs.chunk00239)) (.fork 249 (.one 249 Outputs.chunk00249) (.one 250 Outputs.chunk00250)))
    (.fork 252 (.fork 251 (.one 251 Outputs.chunk00251) (.one 252 Outputs.chunk00252)) (.fork 253 (.one 253
    Outputs.chunk00253) (.one 254 Outputs.chunk00254))))) (.fork 267 (.fork 263 (.fork 261 (.fork 256 (.fork 255
    (.one 255 Outputs.chunk00255) (.one 256 Outputs.chunk00256)) (.one 261 Outputs.chunk00261)) (.fork 262 (.one 262
    Outputs.chunk00262) (.one 263 Outputs.chunk00263))) (.fork 265 (.fork 264 (.one 264 Outputs.chunk00264) (.one 265
    Outputs.chunk00265)) (.fork 266 (.one 266 Outputs.chunk00266) (.one 267 Outputs.chunk00267)))) (.fork 273
    (.fork 271 (.fork 268 (.one 268 Outputs.chunk00268) (.one 271 Outputs.chunk00271)) (.fork 272 (.one 272
    Outputs.chunk00272) (.one 273 Outputs.chunk00273))) (.fork 275 (.fork 274 (.one 274 Outputs.chunk00274) (.one 275
    Outputs.chunk00275)) (.fork 276 (.one 276 Outputs.chunk00276) (.one 277 Outputs.chunk00277)))))) (.fork 295
    (.fork 286 (.fork 282 (.fork 280 (.fork 279 (.fork 278 (.one 278 Outputs.chunk00278) (.one 279
    Outputs.chunk00279)) (.one 280 Outputs.chunk00280)) (.fork 281 (.one 281 Outputs.chunk00281) (.one 282
    Outputs.chunk00282))) (.fork 284 (.fork 283 (.one 283 Outputs.chunk00283) (.one 284 Outputs.chunk00284))
    (.fork 285 (.one 285 Outputs.chunk00285) (.one 286 Outputs.chunk00286)))) (.fork 291 (.fork 289 (.fork 288
    (.fork 287 (.one 287 Outputs.chunk00287) (.one 288 Outputs.chunk00288)) (.one 289 Outputs.chunk00289)) (.fork 290
    (.one 290 Outputs.chunk00290) (.one 291 Outputs.chunk00291))) (.fork 293 (.fork 292 (.one 292 Outputs.chunk00292)
    (.one 293 Outputs.chunk00293)) (.fork 294 (.one 294 Outputs.chunk00294) (.one 295 Outputs.chunk00295)))))
    (.fork 309 (.fork 305 (.fork 298 (.fork 297 (.fork 296 (.one 296 Outputs.chunk00296) (.one 297
    Outputs.chunk00297)) (.one 298 Outputs.chunk00298)) (.fork 299 (.one 299 Outputs.chunk00299) (.one 305
    Outputs.chunk00305))) (.fork 307 (.fork 306 (.one 306 Outputs.chunk00306) (.one 307 Outputs.chunk00307))
    (.fork 308 (.one 308 Outputs.chunk00308) (.one 309 Outputs.chunk00309)))) (.fork 313 (.fork 311 (.fork 310
    (.one 310 Outputs.chunk00310) (.one 311 Outputs.chunk00311)) (.fork 312 (.one 312 Outputs.chunk00312) (.one 313
    Outputs.chunk00313))) (.fork 315 (.fork 314 (.one 314 Outputs.chunk00314) (.one 315 Outputs.chunk00315))
    (.fork 316 (.one 316 Outputs.chunk00316) (.one 317 Outputs.chunk00317))))))) (.fork 352 (.fork 335 (.fork 326
    (.fork 322 (.fork 320 (.fork 319 (.fork 318 (.one 318 Outputs.chunk00318) (.one 319 Outputs.chunk00319))
    (.one 320 Outputs.chunk00320)) (.fork 321 (.one 321 Outputs.chunk00321) (.one 322 Outputs.chunk00322)))
    (.fork 324 (.fork 323 (.one 323 Outputs.chunk00323) (.one 324 Outputs.chunk00324)) (.fork 325 (.one 325
    Outputs.chunk00325) (.one 326 Outputs.chunk00326)))) (.fork 331 (.fork 329 (.fork 328 (.fork 327 (.one 327
    Outputs.chunk00327) (.one 328 Outputs.chunk00328)) (.one 329 Outputs.chunk00329)) (.fork 330 (.one 330
    Outputs.chunk00330) (.one 331 Outputs.chunk00331))) (.fork 333 (.fork 332 (.one 332 Outputs.chunk00332) (.one 333
    Outputs.chunk00333)) (.fork 334 (.one 334 Outputs.chunk00334) (.one 335 Outputs.chunk00335))))) (.fork 344
    (.fork 340 (.fork 338 (.fork 337 (.fork 336 (.one 336 Outputs.chunk00336) (.one 337 Outputs.chunk00337))
    (.one 338 Outputs.chunk00338)) (.fork 339 (.one 339 Outputs.chunk00339) (.one 340 Outputs.chunk00340)))
    (.fork 342 (.fork 341 (.one 341 Outputs.chunk00341) (.one 342 Outputs.chunk00342)) (.fork 343 (.one 343
    Outputs.chunk00343) (.one 344 Outputs.chunk00344)))) (.fork 348 (.fork 346 (.fork 345 (.one 345
    Outputs.chunk00345) (.one 346 Outputs.chunk00346)) (.fork 347 (.one 347 Outputs.chunk00347) (.one 348
    Outputs.chunk00348))) (.fork 350 (.fork 349 (.one 349 Outputs.chunk00349) (.one 350 Outputs.chunk00350))
    (.fork 351 (.one 351 Outputs.chunk00351) (.one 352 Outputs.chunk00352)))))) (.fork 449 (.fork 441 (.fork 437
    (.fork 355 (.fork 354 (.fork 353 (.one 353 Outputs.chunk00353) (.one 354 Outputs.chunk00354)) (.one 355
    Outputs.chunk00355)) (.fork 356 (.one 356 Outputs.chunk00356) (.one 437 Outputs.chunk00437))) (.fork 439
    (.fork 438 (.one 438 Outputs.chunk00438) (.one 439 Outputs.chunk00439)) (.fork 440 (.one 440 Outputs.chunk00440)
    (.one 441 Outputs.chunk00441)))) (.fork 445 (.fork 443 (.fork 442 (.one 442 Outputs.chunk00442) (.one 443
    Outputs.chunk00443)) (.fork 444 (.one 444 Outputs.chunk00444) (.one 445 Outputs.chunk00445))) (.fork 447
    (.fork 446 (.one 446 Outputs.chunk00446) (.one 447 Outputs.chunk00447)) (.fork 448 (.one 448 Outputs.chunk00448)
    (.one 449 Outputs.chunk00449))))) (.fork 458 (.fork 454 (.fork 452 (.fork 451 (.fork 450 (.one 450
    Outputs.chunk00450) (.one 451 Outputs.chunk00451)) (.one 452 Outputs.chunk00452)) (.fork 453 (.one 453
    Outputs.chunk00453) (.one 454 Outputs.chunk00454))) (.fork 456 (.fork 455 (.one 455 Outputs.chunk00455) (.one 456
    Outputs.chunk00456)) (.fork 457 (.one 457 Outputs.chunk00457) (.one 458 Outputs.chunk00458)))) (.fork 462
    (.fork 460 (.fork 459 (.one 459 Outputs.chunk00459) (.one 460 Outputs.chunk00460)) (.fork 461 (.one 461
    Outputs.chunk00461) (.one 462 Outputs.chunk00462))) (.fork 464 (.fork 463 (.one 463 Outputs.chunk00463) (.one 464
    Outputs.chunk00464)) (.fork 465 (.one 465 Outputs.chunk00465) (.one 466 Outputs.chunk00466)))))))) (.fork 1338
    (.fork 1304 (.fork 1287 (.fork 1278 (.fork 471 (.fork 469 (.fork 468 (.fork 467 (.one 467 Outputs.chunk00467)
    (.one 468 Outputs.chunk00468)) (.one 469 Outputs.chunk00469)) (.fork 470 (.one 470 Outputs.chunk00470) (.one 471
    Outputs.chunk00471))) (.fork 473 (.fork 472 (.one 472 Outputs.chunk00472) (.one 473 Outputs.chunk00473))
    (.fork 1277 (.one 1277 Outputs.chunk01277) (.one 1278 Outputs.chunk01278)))) (.fork 1283 (.fork 1281 (.fork 1280
    (.fork 1279 (.one 1279 Outputs.chunk01279) (.one 1280 Outputs.chunk01280)) (.one 1281 Outputs.chunk01281))
    (.fork 1282 (.one 1282 Outputs.chunk01282) (.one 1283 Outputs.chunk01283))) (.fork 1285 (.fork 1284 (.one 1284
    Outputs.chunk01284) (.one 1285 Outputs.chunk01285)) (.fork 1286 (.one 1286 Outputs.chunk01286) (.one 1287
    Outputs.chunk01287))))) (.fork 1296 (.fork 1292 (.fork 1290 (.fork 1289 (.fork 1288 (.one 1288
    Outputs.chunk01288) (.one 1289 Outputs.chunk01289)) (.one 1290 Outputs.chunk01290)) (.fork 1291 (.one 1291
    Outputs.chunk01291) (.one 1292 Outputs.chunk01292))) (.fork 1294 (.fork 1293 (.one 1293 Outputs.chunk01293)
    (.one 1294 Outputs.chunk01294)) (.fork 1295 (.one 1295 Outputs.chunk01295) (.one 1296 Outputs.chunk01296))))
    (.fork 1300 (.fork 1298 (.fork 1297 (.one 1297 Outputs.chunk01297) (.one 1298 Outputs.chunk01298)) (.fork 1299
    (.one 1299 Outputs.chunk01299) (.one 1300 Outputs.chunk01300))) (.fork 1302 (.fork 1301 (.one 1301
    Outputs.chunk01301) (.one 1302 Outputs.chunk01302)) (.fork 1303 (.one 1303 Outputs.chunk01303) (.one 1304
    Outputs.chunk01304)))))) (.fork 1321 (.fork 1313 (.fork 1309 (.fork 1307 (.fork 1306 (.fork 1305 (.one 1305
    Outputs.chunk01305) (.one 1306 Outputs.chunk01306)) (.one 1307 Outputs.chunk01307)) (.fork 1308 (.one 1308
    Outputs.chunk01308) (.one 1309 Outputs.chunk01309))) (.fork 1311 (.fork 1310 (.one 1310 Outputs.chunk01310)
    (.one 1311 Outputs.chunk01311)) (.fork 1312 (.one 1312 Outputs.chunk01312) (.one 1313 Outputs.chunk01313))))
    (.fork 1317 (.fork 1315 (.fork 1314 (.one 1314 Outputs.chunk01314) (.one 1315 Outputs.chunk01315)) (.fork 1316
    (.one 1316 Outputs.chunk01316) (.one 1317 Outputs.chunk01317))) (.fork 1319 (.fork 1318 (.one 1318
    Outputs.chunk01318) (.one 1319 Outputs.chunk01319)) (.fork 1320 (.one 1320 Outputs.chunk01320) (.one 1321
    Outputs.chunk01321))))) (.fork 1330 (.fork 1326 (.fork 1324 (.fork 1323 (.fork 1322 (.one 1322
    Outputs.chunk01322) (.one 1323 Outputs.chunk01323)) (.one 1324 Outputs.chunk01324)) (.fork 1325 (.one 1325
    Outputs.chunk01325) (.one 1326 Outputs.chunk01326))) (.fork 1328 (.fork 1327 (.one 1327 Outputs.chunk01327)
    (.one 1328 Outputs.chunk01328)) (.fork 1329 (.one 1329 Outputs.chunk01329) (.one 1330 Outputs.chunk01330))))
    (.fork 1334 (.fork 1332 (.fork 1331 (.one 1331 Outputs.chunk01331) (.one 1332 Outputs.chunk01332)) (.fork 1333
    (.one 1333 Outputs.chunk01333) (.one 1334 Outputs.chunk01334))) (.fork 1336 (.fork 1335 (.one 1335
    Outputs.chunk01335) (.one 1336 Outputs.chunk01336)) (.fork 1337 (.one 1337 Outputs.chunk01337) (.one 1338
    Outputs.chunk01338))))))) (.fork 1373 (.fork 1356 (.fork 1347 (.fork 1343 (.fork 1341 (.fork 1340 (.fork 1339
    (.one 1339 Outputs.chunk01339) (.one 1340 Outputs.chunk01340)) (.one 1341 Outputs.chunk01341)) (.fork 1342
    (.one 1342 Outputs.chunk01342) (.one 1343 Outputs.chunk01343))) (.fork 1345 (.fork 1344 (.one 1344
    Outputs.chunk01344) (.one 1345 Outputs.chunk01345)) (.fork 1346 (.one 1346 Outputs.chunk01346) (.one 1347
    Outputs.chunk01347)))) (.fork 1352 (.fork 1350 (.fork 1349 (.fork 1348 (.one 1348 Outputs.chunk01348) (.one 1349
    Outputs.chunk01349)) (.one 1350 Outputs.chunk01350)) (.fork 1351 (.one 1351 Outputs.chunk01351) (.one 1352
    Outputs.chunk01352))) (.fork 1354 (.fork 1353 (.one 1353 Outputs.chunk01353) (.one 1354 Outputs.chunk01354))
    (.fork 1355 (.one 1355 Outputs.chunk01355) (.one 1356 Outputs.chunk01356))))) (.fork 1365 (.fork 1361 (.fork 1359
    (.fork 1358 (.fork 1357 (.one 1357 Outputs.chunk01357) (.one 1358 Outputs.chunk01358)) (.one 1359
    Outputs.chunk01359)) (.fork 1360 (.one 1360 Outputs.chunk01360) (.one 1361 Outputs.chunk01361))) (.fork 1363
    (.fork 1362 (.one 1362 Outputs.chunk01362) (.one 1363 Outputs.chunk01363)) (.fork 1364 (.one 1364
    Outputs.chunk01364) (.one 1365 Outputs.chunk01365)))) (.fork 1369 (.fork 1367 (.fork 1366 (.one 1366
    Outputs.chunk01366) (.one 1367 Outputs.chunk01367)) (.fork 1368 (.one 1368 Outputs.chunk01368) (.one 1369
    Outputs.chunk01369))) (.fork 1371 (.fork 1370 (.one 1370 Outputs.chunk01370) (.one 1371 Outputs.chunk01371))
    (.fork 1372 (.one 1372 Outputs.chunk01372) (.one 1373 Outputs.chunk01373)))))) (.fork 1390 (.fork 1382
    (.fork 1378 (.fork 1376 (.fork 1375 (.fork 1374 (.one 1374 Outputs.chunk01374) (.one 1375 Outputs.chunk01375))
    (.one 1376 Outputs.chunk01376)) (.fork 1377 (.one 1377 Outputs.chunk01377) (.one 1378 Outputs.chunk01378)))
    (.fork 1380 (.fork 1379 (.one 1379 Outputs.chunk01379) (.one 1380 Outputs.chunk01380)) (.fork 1381 (.one 1381
    Outputs.chunk01381) (.one 1382 Outputs.chunk01382)))) (.fork 1386 (.fork 1384 (.fork 1383 (.one 1383
    Outputs.chunk01383) (.one 1384 Outputs.chunk01384)) (.fork 1385 (.one 1385 Outputs.chunk01385) (.one 1386
    Outputs.chunk01386))) (.fork 1388 (.fork 1387 (.one 1387 Outputs.chunk01387) (.one 1388 Outputs.chunk01388))
    (.fork 1389 (.one 1389 Outputs.chunk01389) (.one 1390 Outputs.chunk01390))))) (.fork 1399 (.fork 1395 (.fork 1393
    (.fork 1392 (.fork 1391 (.one 1391 Outputs.chunk01391) (.one 1392 Outputs.chunk01392)) (.one 1393
    Outputs.chunk01393)) (.fork 1394 (.one 1394 Outputs.chunk01394) (.one 1395 Outputs.chunk01395))) (.fork 1397
    (.fork 1396 (.one 1396 Outputs.chunk01396) (.one 1397 Outputs.chunk01397)) (.fork 1398 (.one 1398
    Outputs.chunk01398) (.one 1399 Outputs.chunk01399)))) (.fork 1403 (.fork 1401 (.fork 1400 (.one 1400
    Outputs.chunk01400) (.one 1401 Outputs.chunk01401)) (.fork 1402 (.one 1402 Outputs.chunk01402) (.one 1403
    Outputs.chunk01403))) (.fork 1405 (.fork 1404 (.one 1404 Outputs.chunk01404) (.one 1405 Outputs.chunk01405))
    (.fork 1406 (.one 1406 Outputs.chunk01406) (.one 1407 Outputs.chunk01407)))))))))
  cstart := ChunkTree.get (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 5 CopyStarts.chunk00005))
  copy := ChunkTree.get (.fork 123 (.fork 120 (.fork 119 (.fork 118 (.one 118 Copies.chunk00118) (.one 119
    Copies.chunk00119)) (.one 120 Copies.chunk00120)) (.fork 122 (.fork 121 (.one 121 Copies.chunk00121) (.one 122
    Copies.chunk00122)) (.one 123 Copies.chunk00123))) (.fork 126 (.fork 125 (.fork 124 (.one 124 Copies.chunk00124)
    (.one 125 Copies.chunk00125)) (.one 126 Copies.chunk00126)) (.fork 128 (.fork 127 (.one 127 Copies.chunk00127)
    (.one 128 Copies.chunk00128)) (.one 136 Copies.chunk00136))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 10240 to 10247. -/
theorem rows000 : run test 10240 8 = true := by decide +kernel
/-- Rows 10248 to 10255. -/
theorem rows001 : run test 10248 8 = true := by decide +kernel
/-- Rows 10256 to 10263. -/
theorem rows002 : run test 10256 8 = true := by decide +kernel
/-- Rows 10264 to 10271. -/
theorem rows003 : run test 10264 8 = true := by decide +kernel
/-- Rows 10272 to 10279. -/
theorem rows004 : run test 10272 8 = true := by decide +kernel
/-- Rows 10280 to 10287. -/
theorem rows005 : run test 10280 8 = true := by decide +kernel
/-- Rows 10288 to 10295. -/
theorem rows006 : run test 10288 8 = true := by decide +kernel
/-- Rows 10296 to 10303. -/
theorem rows007 : run test 10296 8 = true := by decide +kernel
/-- Rows 10304 to 10311. -/
theorem rows008 : run test 10304 8 = true := by decide +kernel
/-- Rows 10312 to 10319. -/
theorem rows009 : run test 10312 8 = true := by decide +kernel
/-- Rows 10320 to 10327. -/
theorem rows010 : run test 10320 8 = true := by decide +kernel
/-- Rows 10328 to 10335. -/
theorem rows011 : run test 10328 8 = true := by decide +kernel
/-- Rows 10336 to 10343. -/
theorem rows012 : run test 10336 8 = true := by decide +kernel
/-- Rows 10344 to 10351. -/
theorem rows013 : run test 10344 8 = true := by decide +kernel
/-- Rows 10352 to 10359. -/
theorem rows014 : run test 10352 8 = true := by decide +kernel
/-- Rows 10360 to 10367. -/
theorem rows015 : run test 10360 8 = true := by decide +kernel
/-- Rows 10368 to 10375. -/
theorem rows016 : run test 10368 8 = true := by decide +kernel
/-- Rows 10376 to 10383. -/
theorem rows017 : run test 10376 8 = true := by decide +kernel
/-- Rows 10384 to 10391. -/
theorem rows018 : run test 10384 8 = true := by decide +kernel
/-- Rows 10392 to 10399. -/
theorem rows019 : run test 10392 8 = true := by decide +kernel
/-- Rows 10400 to 10407. -/
theorem rows020 : run test 10400 8 = true := by decide +kernel
/-- Rows 10408 to 10415. -/
theorem rows021 : run test 10408 8 = true := by decide +kernel
/-- Rows 10416 to 10423. -/
theorem rows022 : run test 10416 8 = true := by decide +kernel
/-- Rows 10424 to 10431. -/
theorem rows023 : run test 10424 8 = true := by decide +kernel
/-- Rows 10432 to 10439. -/
theorem rows024 : run test 10432 8 = true := by decide +kernel
/-- Rows 10440 to 10447. -/
theorem rows025 : run test 10440 8 = true := by decide +kernel
/-- Rows 10448 to 10455. -/
theorem rows026 : run test 10448 8 = true := by decide +kernel
/-- Rows 10456 to 10463. -/
theorem rows027 : run test 10456 8 = true := by decide +kernel
/-- Rows 10464 to 10471. -/
theorem rows028 : run test 10464 8 = true := by decide +kernel
/-- Rows 10472 to 10479. -/
theorem rows029 : run test 10472 8 = true := by decide +kernel
/-- Rows 10480 to 10487. -/
theorem rows030 : run test 10480 8 = true := by decide +kernel
/-- Rows 10488 to 10495. -/
theorem rows031 : run test 10488 8 = true := by decide +kernel
/-- Rows 10496 to 10503. -/
theorem rows032 : run test 10496 8 = true := by decide +kernel
/-- Rows 10504 to 10511. -/
theorem rows033 : run test 10504 8 = true := by decide +kernel
/-- Rows 10512 to 10519. -/
theorem rows034 : run test 10512 8 = true := by decide +kernel
/-- Rows 10520 to 10527. -/
theorem rows035 : run test 10520 8 = true := by decide +kernel
/-- Rows 10528 to 10535. -/
theorem rows036 : run test 10528 8 = true := by decide +kernel
/-- Rows 10536 to 10543. -/
theorem rows037 : run test 10536 8 = true := by decide +kernel
/-- Rows 10544 to 10551. -/
theorem rows038 : run test 10544 8 = true := by decide +kernel
/-- Rows 10552 to 10559. -/
theorem rows039 : run test 10552 8 = true := by decide +kernel
/-- Rows 10560 to 10567. -/
theorem rows040 : run test 10560 8 = true := by decide +kernel
/-- Rows 10568 to 10575. -/
theorem rows041 : run test 10568 8 = true := by decide +kernel
/-- Rows 10576 to 10583. -/
theorem rows042 : run test 10576 8 = true := by decide +kernel
/-- Rows 10584 to 10591. -/
theorem rows043 : run test 10584 8 = true := by decide +kernel
/-- Rows 10592 to 10599. -/
theorem rows044 : run test 10592 8 = true := by decide +kernel
/-- Rows 10600 to 10607. -/
theorem rows045 : run test 10600 8 = true := by decide +kernel
/-- Rows 10608 to 10615. -/
theorem rows046 : run test 10608 8 = true := by decide +kernel
/-- Rows 10616 to 10623. -/
theorem rows047 : run test 10616 8 = true := by decide +kernel
/-- Rows 10624 to 10631. -/
theorem rows048 : run test 10624 8 = true := by decide +kernel
/-- Rows 10632 to 10639. -/
theorem rows049 : run test 10632 8 = true := by decide +kernel
/-- Rows 10640 to 10647. -/
theorem rows050 : run test 10640 8 = true := by decide +kernel
/-- Rows 10648 to 10655. -/
theorem rows051 : run test 10648 8 = true := by decide +kernel
/-- Rows 10656 to 10663. -/
theorem rows052 : run test 10656 8 = true := by decide +kernel
/-- Rows 10664 to 10671. -/
theorem rows053 : run test 10664 8 = true := by decide +kernel
/-- Rows 10672 to 10679. -/
theorem rows054 : run test 10672 8 = true := by decide +kernel
/-- Rows 10680 to 10687. -/
theorem rows055 : run test 10680 8 = true := by decide +kernel
/-- Rows 10688 to 10695. -/
theorem rows056 : run test 10688 8 = true := by decide +kernel
/-- Rows 10696 to 10703. -/
theorem rows057 : run test 10696 8 = true := by decide +kernel
/-- Rows 10704 to 10711. -/
theorem rows058 : run test 10704 8 = true := by decide +kernel
/-- Rows 10712 to 10719. -/
theorem rows059 : run test 10712 8 = true := by decide +kernel
/-- Rows 10720 to 10727. -/
theorem rows060 : run test 10720 8 = true := by decide +kernel
/-- Rows 10728 to 10735. -/
theorem rows061 : run test 10728 8 = true := by decide +kernel
/-- Rows 10736 to 10743. -/
theorem rows062 : run test 10736 8 = true := by decide +kernel
/-- Rows 10744 to 10751. -/
theorem rows063 : run test 10744 8 = true := by decide +kernel
/-- Rows 10752 to 10759. -/
theorem rows064 : run test 10752 8 = true := by decide +kernel
/-- Rows 10760 to 10767. -/
theorem rows065 : run test 10760 8 = true := by decide +kernel
/-- Rows 10768 to 10775. -/
theorem rows066 : run test 10768 8 = true := by decide +kernel
/-- Rows 10776 to 10783. -/
theorem rows067 : run test 10776 8 = true := by decide +kernel
/-- Rows 10784 to 10791. -/
theorem rows068 : run test 10784 8 = true := by decide +kernel
/-- Rows 10792 to 10799. -/
theorem rows069 : run test 10792 8 = true := by decide +kernel
/-- Rows 10800 to 10807. -/
theorem rows070 : run test 10800 8 = true := by decide +kernel
/-- Rows 10808 to 10815. -/
theorem rows071 : run test 10808 8 = true := by decide +kernel
/-- Rows 10816 to 10823. -/
theorem rows072 : run test 10816 8 = true := by decide +kernel
/-- Rows 10824 to 10831. -/
theorem rows073 : run test 10824 8 = true := by decide +kernel
/-- Rows 10832 to 10839. -/
theorem rows074 : run test 10832 8 = true := by decide +kernel
/-- Rows 10840 to 10847. -/
theorem rows075 : run test 10840 8 = true := by decide +kernel
/-- Rows 10848 to 10855. -/
theorem rows076 : run test 10848 8 = true := by decide +kernel
/-- Rows 10856 to 10863. -/
theorem rows077 : run test 10856 8 = true := by decide +kernel
/-- Rows 10864 to 10871. -/
theorem rows078 : run test 10864 8 = true := by decide +kernel
/-- Rows 10872 to 10879. -/
theorem rows079 : run test 10872 8 = true := by decide +kernel
/-- Rows 10880 to 10887. -/
theorem rows080 : run test 10880 8 = true := by decide +kernel
/-- Rows 10888 to 10895. -/
theorem rows081 : run test 10888 8 = true := by decide +kernel
/-- Rows 10896 to 10903. -/
theorem rows082 : run test 10896 8 = true := by decide +kernel
/-- Rows 10904 to 10911. -/
theorem rows083 : run test 10904 8 = true := by decide +kernel
/-- Rows 10912 to 10919. -/
theorem rows084 : run test 10912 8 = true := by decide +kernel
/-- Rows 10920 to 10927. -/
theorem rows085 : run test 10920 8 = true := by decide +kernel
/-- Rows 10928 to 10935. -/
theorem rows086 : run test 10928 8 = true := by decide +kernel
/-- Rows 10936 to 10943. -/
theorem rows087 : run test 10936 8 = true := by decide +kernel
/-- Rows 10944 to 10951. -/
theorem rows088 : run test 10944 8 = true := by decide +kernel
/-- Rows 10952 to 10959. -/
theorem rows089 : run test 10952 8 = true := by decide +kernel
/-- Rows 10960 to 10967. -/
theorem rows090 : run test 10960 8 = true := by decide +kernel
/-- Rows 10968 to 10975. -/
theorem rows091 : run test 10968 8 = true := by decide +kernel
/-- Rows 10976 to 10983. -/
theorem rows092 : run test 10976 8 = true := by decide +kernel
/-- Rows 10984 to 10991. -/
theorem rows093 : run test 10984 8 = true := by decide +kernel
/-- Rows 10992 to 10999. -/
theorem rows094 : run test 10992 8 = true := by decide +kernel
/-- Rows 11000 to 11007. -/
theorem rows095 : run test 11000 8 = true := by decide +kernel
/-- Rows 11008 to 11015. -/
theorem rows096 : run test 11008 8 = true := by decide +kernel
/-- Rows 11016 to 11023. -/
theorem rows097 : run test 11016 8 = true := by decide +kernel
/-- Rows 11024 to 11031. -/
theorem rows098 : run test 11024 8 = true := by decide +kernel
/-- Rows 11032 to 11039. -/
theorem rows099 : run test 11032 8 = true := by decide +kernel
/-- Rows 11040 to 11047. -/
theorem rows100 : run test 11040 8 = true := by decide +kernel
/-- Rows 11048 to 11055. -/
theorem rows101 : run test 11048 8 = true := by decide +kernel
/-- Rows 11056 to 11063. -/
theorem rows102 : run test 11056 8 = true := by decide +kernel
/-- Rows 11064 to 11071. -/
theorem rows103 : run test 11064 8 = true := by decide +kernel
/-- Rows 11072 to 11079. -/
theorem rows104 : run test 11072 8 = true := by decide +kernel
/-- Rows 11080 to 11087. -/
theorem rows105 : run test 11080 8 = true := by decide +kernel
/-- Rows 11088 to 11095. -/
theorem rows106 : run test 11088 8 = true := by decide +kernel
/-- Rows 11096 to 11103. -/
theorem rows107 : run test 11096 8 = true := by decide +kernel
/-- Rows 11104 to 11111. -/
theorem rows108 : run test 11104 8 = true := by decide +kernel
/-- Rows 11112 to 11119. -/
theorem rows109 : run test 11112 8 = true := by decide +kernel
/-- Rows 11120 to 11127. -/
theorem rows110 : run test 11120 8 = true := by decide +kernel
/-- Rows 11128 to 11135. -/
theorem rows111 : run test 11128 8 = true := by decide +kernel
/-- Rows 11136 to 11143. -/
theorem rows112 : run test 11136 8 = true := by decide +kernel
/-- Rows 11144 to 11151. -/
theorem rows113 : run test 11144 8 = true := by decide +kernel
/-- Rows 11152 to 11159. -/
theorem rows114 : run test 11152 8 = true := by decide +kernel
/-- Rows 11160 to 11167. -/
theorem rows115 : run test 11160 8 = true := by decide +kernel
/-- Rows 11168 to 11175. -/
theorem rows116 : run test 11168 8 = true := by decide +kernel
/-- Rows 11176 to 11183. -/
theorem rows117 : run test 11176 8 = true := by decide +kernel
/-- Rows 11184 to 11191. -/
theorem rows118 : run test 11184 8 = true := by decide +kernel
/-- Rows 11192 to 11199. -/
theorem rows119 : run test 11192 8 = true := by decide +kernel
/-- Rows 11200 to 11207. -/
theorem rows120 : run test 11200 8 = true := by decide +kernel
/-- Rows 11208 to 11215. -/
theorem rows121 : run test 11208 8 = true := by decide +kernel
/-- Rows 11216 to 11223. -/
theorem rows122 : run test 11216 8 = true := by decide +kernel
/-- Rows 11224 to 11231. -/
theorem rows123 : run test 11224 8 = true := by decide +kernel
/-- Rows 11232 to 11239. -/
theorem rows124 : run test 11232 8 = true := by decide +kernel
/-- Rows 11240 to 11247. -/
theorem rows125 : run test 11240 8 = true := by decide +kernel
/-- Rows 11248 to 11255. -/
theorem rows126 : run test 11248 8 = true := by decide +kernel
/-- Rows 11256 to 11263. -/
theorem rows127 : run test 11256 8 = true := by decide +kernel

/-- Rows 10240 to 10367 pass. -/
theorem upto0016 : Upto test 10240 128 :=
  Upto.nil (p := test) (a := 10240) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 10240 to 10495 pass. -/
theorem upto0032 : Upto test 10240 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 10240 to 10623 pass. -/
theorem upto0048 : Upto test 10240 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 10240 to 10751 pass. -/
theorem upto0064 : Upto test 10240 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 10240 to 10879 pass. -/
theorem upto0080 : Upto test 10240 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 10240 to 11007 pass. -/
theorem upto0096 : Upto test 10240 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 10240 to 11135 pass. -/
theorem upto0112 : Upto test 10240 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 10240 to 11263 pass. -/
theorem rows : Upto test 10240 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part010

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004

/-! Rows 2048 to 3071 of the row test, window 2 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part002` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part002
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[0,1,2,3,7,8,9,10,11],[2],[0,1],[9,16,18,20,21,22,24,25,42,48,49,50,
    51,52,53,54,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,91,92,93,94,95,
    96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,250,251,252,253,
    254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,
    282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,
    310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,
    338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,
    366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383],[0,1],[4,5,6,7,8,9,10,11,12,13,14,26,29,
    30,31,32,33,34,39,40,41,42,43,44,45,46,47,48,49,50,51],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 7 (.fork 2 (.fork 1 (.fork 0 (.one 0 Edges.chunk00000) (.one 1 Edges.chunk00001))
    (.one 2 Edges.chunk00002)) (.fork 3 (.one 3 Edges.chunk00003) (.one 7 Edges.chunk00007))) (.fork 9 (.fork 8
    (.one 8 Edges.chunk00008) (.one 9 Edges.chunk00009)) (.fork 10 (.one 10 Edges.chunk00010) (.one 11
    Edges.chunk00011))))
  gauge := ChunkTree.get (.one 2 Gauges.chunk00002)
  start := ChunkTree.get (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001))
  out := ChunkTree.get (.fork 279 (.fork 98 (.fork 67 (.fork 52 (.fork 24 (.fork 20 (.fork 16 (.fork 9 (.one 9
    Outputs.chunk00009) (.one 16 Outputs.chunk00016)) (.fork 18 (.one 18 Outputs.chunk00018) (.one 20
    Outputs.chunk00020))) (.fork 22 (.fork 21 (.one 21 Outputs.chunk00021) (.one 22 Outputs.chunk00022)) (.one 24
    Outputs.chunk00024))) (.fork 49 (.fork 42 (.fork 25 (.one 25 Outputs.chunk00025) (.one 42 Outputs.chunk00042))
    (.fork 48 (.one 48 Outputs.chunk00048) (.one 49 Outputs.chunk00049))) (.fork 51 (.fork 50 (.one 50
    Outputs.chunk00050) (.one 51 Outputs.chunk00051)) (.one 52 Outputs.chunk00052)))) (.fork 61 (.fork 58 (.fork 54
    (.fork 53 (.one 53 Outputs.chunk00053) (.one 54 Outputs.chunk00054)) (.fork 57 (.one 57 Outputs.chunk00057)
    (.one 58 Outputs.chunk00058))) (.fork 60 (.fork 59 (.one 59 Outputs.chunk00059) (.one 60 Outputs.chunk00060))
    (.one 61 Outputs.chunk00061))) (.fork 64 (.fork 63 (.fork 62 (.one 62 Outputs.chunk00062) (.one 63
    Outputs.chunk00063)) (.one 64 Outputs.chunk00064)) (.fork 66 (.fork 65 (.one 65 Outputs.chunk00065) (.one 66
    Outputs.chunk00066)) (.one 67 Outputs.chunk00067))))) (.fork 80 (.fork 74 (.fork 71 (.fork 69 (.fork 68 (.one 68
    Outputs.chunk00068) (.one 69 Outputs.chunk00069)) (.fork 70 (.one 70 Outputs.chunk00070) (.one 71
    Outputs.chunk00071))) (.fork 73 (.fork 72 (.one 72 Outputs.chunk00072) (.one 73 Outputs.chunk00073)) (.one 74
    Outputs.chunk00074))) (.fork 77 (.fork 76 (.fork 75 (.one 75 Outputs.chunk00075) (.one 76 Outputs.chunk00076))
    (.one 77 Outputs.chunk00077)) (.fork 79 (.fork 78 (.one 78 Outputs.chunk00078) (.one 79 Outputs.chunk00079))
    (.one 80 Outputs.chunk00080)))) (.fork 92 (.fork 84 (.fork 82 (.fork 81 (.one 81 Outputs.chunk00081) (.one 82
    Outputs.chunk00082)) (.fork 83 (.one 83 Outputs.chunk00083) (.one 84 Outputs.chunk00084))) (.fork 91 (.fork 85
    (.one 85 Outputs.chunk00085) (.one 91 Outputs.chunk00091)) (.one 92 Outputs.chunk00092))) (.fork 95 (.fork 94
    (.fork 93 (.one 93 Outputs.chunk00093) (.one 94 Outputs.chunk00094)) (.one 95 Outputs.chunk00095)) (.fork 97
    (.fork 96 (.one 96 Outputs.chunk00096) (.one 97 Outputs.chunk00097)) (.one 98 Outputs.chunk00098)))))) (.fork 253
    (.fork 111 (.fork 105 (.fork 102 (.fork 100 (.fork 99 (.one 99 Outputs.chunk00099) (.one 100 Outputs.chunk00100))
    (.fork 101 (.one 101 Outputs.chunk00101) (.one 102 Outputs.chunk00102))) (.fork 104 (.fork 103 (.one 103
    Outputs.chunk00103) (.one 104 Outputs.chunk00104)) (.one 105 Outputs.chunk00105))) (.fork 108 (.fork 107
    (.fork 106 (.one 106 Outputs.chunk00106) (.one 107 Outputs.chunk00107)) (.one 108 Outputs.chunk00108)) (.fork 110
    (.fork 109 (.one 109 Outputs.chunk00109) (.one 110 Outputs.chunk00110)) (.one 111 Outputs.chunk00111))))
    (.fork 118 (.fork 115 (.fork 113 (.fork 112 (.one 112 Outputs.chunk00112) (.one 113 Outputs.chunk00113))
    (.fork 114 (.one 114 Outputs.chunk00114) (.one 115 Outputs.chunk00115))) (.fork 117 (.fork 116 (.one 116
    Outputs.chunk00116) (.one 117 Outputs.chunk00117)) (.one 118 Outputs.chunk00118))) (.fork 250 (.fork 120
    (.fork 119 (.one 119 Outputs.chunk00119) (.one 120 Outputs.chunk00120)) (.one 250 Outputs.chunk00250)) (.fork 252
    (.fork 251 (.one 251 Outputs.chunk00251) (.one 252 Outputs.chunk00252)) (.one 253 Outputs.chunk00253)))))
    (.fork 266 (.fork 260 (.fork 257 (.fork 255 (.fork 254 (.one 254 Outputs.chunk00254) (.one 255
    Outputs.chunk00255)) (.fork 256 (.one 256 Outputs.chunk00256) (.one 257 Outputs.chunk00257))) (.fork 259
    (.fork 258 (.one 258 Outputs.chunk00258) (.one 259 Outputs.chunk00259)) (.one 260 Outputs.chunk00260)))
    (.fork 263 (.fork 262 (.fork 261 (.one 261 Outputs.chunk00261) (.one 262 Outputs.chunk00262)) (.one 263
    Outputs.chunk00263)) (.fork 265 (.fork 264 (.one 264 Outputs.chunk00264) (.one 265 Outputs.chunk00265)) (.one 266
    Outputs.chunk00266)))) (.fork 273 (.fork 270 (.fork 268 (.fork 267 (.one 267 Outputs.chunk00267) (.one 268
    Outputs.chunk00268)) (.fork 269 (.one 269 Outputs.chunk00269) (.one 270 Outputs.chunk00270))) (.fork 272
    (.fork 271 (.one 271 Outputs.chunk00271) (.one 272 Outputs.chunk00272)) (.one 273 Outputs.chunk00273)))
    (.fork 276 (.fork 275 (.fork 274 (.one 274 Outputs.chunk00274) (.one 275 Outputs.chunk00275)) (.one 276
    Outputs.chunk00276)) (.fork 278 (.fork 277 (.one 277 Outputs.chunk00277) (.one 278 Outputs.chunk00278)) (.one 279
    Outputs.chunk00279))))))) (.fork 331 (.fork 305 (.fork 292 (.fork 286 (.fork 283 (.fork 281 (.fork 280 (.one 280
    Outputs.chunk00280) (.one 281 Outputs.chunk00281)) (.fork 282 (.one 282 Outputs.chunk00282) (.one 283
    Outputs.chunk00283))) (.fork 285 (.fork 284 (.one 284 Outputs.chunk00284) (.one 285 Outputs.chunk00285))
    (.one 286 Outputs.chunk00286))) (.fork 289 (.fork 288 (.fork 287 (.one 287 Outputs.chunk00287) (.one 288
    Outputs.chunk00288)) (.one 289 Outputs.chunk00289)) (.fork 291 (.fork 290 (.one 290 Outputs.chunk00290) (.one 291
    Outputs.chunk00291)) (.one 292 Outputs.chunk00292)))) (.fork 299 (.fork 296 (.fork 294 (.fork 293 (.one 293
    Outputs.chunk00293) (.one 294 Outputs.chunk00294)) (.fork 295 (.one 295 Outputs.chunk00295) (.one 296
    Outputs.chunk00296))) (.fork 298 (.fork 297 (.one 297 Outputs.chunk00297) (.one 298 Outputs.chunk00298))
    (.one 299 Outputs.chunk00299))) (.fork 302 (.fork 301 (.fork 300 (.one 300 Outputs.chunk00300) (.one 301
    Outputs.chunk00301)) (.one 302 Outputs.chunk00302)) (.fork 304 (.fork 303 (.one 303 Outputs.chunk00303) (.one 304
    Outputs.chunk00304)) (.one 305 Outputs.chunk00305))))) (.fork 318 (.fork 312 (.fork 309 (.fork 307 (.fork 306
    (.one 306 Outputs.chunk00306) (.one 307 Outputs.chunk00307)) (.fork 308 (.one 308 Outputs.chunk00308) (.one 309
    Outputs.chunk00309))) (.fork 311 (.fork 310 (.one 310 Outputs.chunk00310) (.one 311 Outputs.chunk00311))
    (.one 312 Outputs.chunk00312))) (.fork 315 (.fork 314 (.fork 313 (.one 313 Outputs.chunk00313) (.one 314
    Outputs.chunk00314)) (.one 315 Outputs.chunk00315)) (.fork 317 (.fork 316 (.one 316 Outputs.chunk00316) (.one 317
    Outputs.chunk00317)) (.one 318 Outputs.chunk00318)))) (.fork 325 (.fork 322 (.fork 320 (.fork 319 (.one 319
    Outputs.chunk00319) (.one 320 Outputs.chunk00320)) (.fork 321 (.one 321 Outputs.chunk00321) (.one 322
    Outputs.chunk00322))) (.fork 324 (.fork 323 (.one 323 Outputs.chunk00323) (.one 324 Outputs.chunk00324))
    (.one 325 Outputs.chunk00325))) (.fork 328 (.fork 327 (.fork 326 (.one 326 Outputs.chunk00326) (.one 327
    Outputs.chunk00327)) (.one 328 Outputs.chunk00328)) (.fork 330 (.fork 329 (.one 329 Outputs.chunk00329) (.one 330
    Outputs.chunk00330)) (.one 331 Outputs.chunk00331)))))) (.fork 357 (.fork 344 (.fork 338 (.fork 335 (.fork 333
    (.fork 332 (.one 332 Outputs.chunk00332) (.one 333 Outputs.chunk00333)) (.fork 334 (.one 334 Outputs.chunk00334)
    (.one 335 Outputs.chunk00335))) (.fork 337 (.fork 336 (.one 336 Outputs.chunk00336) (.one 337
    Outputs.chunk00337)) (.one 338 Outputs.chunk00338))) (.fork 341 (.fork 340 (.fork 339 (.one 339
    Outputs.chunk00339) (.one 340 Outputs.chunk00340)) (.one 341 Outputs.chunk00341)) (.fork 343 (.fork 342 (.one 342
    Outputs.chunk00342) (.one 343 Outputs.chunk00343)) (.one 344 Outputs.chunk00344)))) (.fork 351 (.fork 348
    (.fork 346 (.fork 345 (.one 345 Outputs.chunk00345) (.one 346 Outputs.chunk00346)) (.fork 347 (.one 347
    Outputs.chunk00347) (.one 348 Outputs.chunk00348))) (.fork 350 (.fork 349 (.one 349 Outputs.chunk00349) (.one 350
    Outputs.chunk00350)) (.one 351 Outputs.chunk00351))) (.fork 354 (.fork 353 (.fork 352 (.one 352
    Outputs.chunk00352) (.one 353 Outputs.chunk00353)) (.one 354 Outputs.chunk00354)) (.fork 356 (.fork 355 (.one 355
    Outputs.chunk00355) (.one 356 Outputs.chunk00356)) (.one 357 Outputs.chunk00357))))) (.fork 370 (.fork 364
    (.fork 361 (.fork 359 (.fork 358 (.one 358 Outputs.chunk00358) (.one 359 Outputs.chunk00359)) (.fork 360
    (.one 360 Outputs.chunk00360) (.one 361 Outputs.chunk00361))) (.fork 363 (.fork 362 (.one 362 Outputs.chunk00362)
    (.one 363 Outputs.chunk00363)) (.one 364 Outputs.chunk00364))) (.fork 367 (.fork 366 (.fork 365 (.one 365
    Outputs.chunk00365) (.one 366 Outputs.chunk00366)) (.one 367 Outputs.chunk00367)) (.fork 369 (.fork 368 (.one 368
    Outputs.chunk00368) (.one 369 Outputs.chunk00369)) (.one 370 Outputs.chunk00370)))) (.fork 377 (.fork 374
    (.fork 372 (.fork 371 (.one 371 Outputs.chunk00371) (.one 372 Outputs.chunk00372)) (.fork 373 (.one 373
    Outputs.chunk00373) (.one 374 Outputs.chunk00374))) (.fork 376 (.fork 375 (.one 375 Outputs.chunk00375) (.one 376
    Outputs.chunk00376)) (.one 377 Outputs.chunk00377))) (.fork 380 (.fork 379 (.fork 378 (.one 378
    Outputs.chunk00378) (.one 379 Outputs.chunk00379)) (.one 380 Outputs.chunk00380)) (.fork 382 (.fork 381 (.one 381
    Outputs.chunk00381) (.one 382 Outputs.chunk00382)) (.one 383 Outputs.chunk00383))))))))
  cstart := ChunkTree.get (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001))
  copy := ChunkTree.get (.fork 32 (.fork 11 (.fork 7 (.fork 5 (.fork 4 (.one 4 Copies.chunk00004) (.one 5
    Copies.chunk00005)) (.fork 6 (.one 6 Copies.chunk00006) (.one 7 Copies.chunk00007))) (.fork 9 (.fork 8 (.one 8
    Copies.chunk00008) (.one 9 Copies.chunk00009)) (.fork 10 (.one 10 Copies.chunk00010) (.one 11
    Copies.chunk00011)))) (.fork 26 (.fork 13 (.fork 12 (.one 12 Copies.chunk00012) (.one 13 Copies.chunk00013))
    (.fork 14 (.one 14 Copies.chunk00014) (.one 26 Copies.chunk00026))) (.fork 30 (.fork 29 (.one 29
    Copies.chunk00029) (.one 30 Copies.chunk00030)) (.fork 31 (.one 31 Copies.chunk00031) (.one 32
    Copies.chunk00032))))) (.fork 44 (.fork 40 (.fork 34 (.fork 33 (.one 33 Copies.chunk00033) (.one 34
    Copies.chunk00034)) (.fork 39 (.one 39 Copies.chunk00039) (.one 40 Copies.chunk00040))) (.fork 42 (.fork 41
    (.one 41 Copies.chunk00041) (.one 42 Copies.chunk00042)) (.fork 43 (.one 43 Copies.chunk00043) (.one 44
    Copies.chunk00044)))) (.fork 48 (.fork 46 (.fork 45 (.one 45 Copies.chunk00045) (.one 46 Copies.chunk00046))
    (.fork 47 (.one 47 Copies.chunk00047) (.one 48 Copies.chunk00048))) (.fork 50 (.fork 49 (.one 49
    Copies.chunk00049) (.one 50 Copies.chunk00050)) (.one 51 Copies.chunk00051)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 2048 to 2055. -/
theorem rows000 : run test 2048 8 = true := by decide +kernel
/-- Rows 2056 to 2063. -/
theorem rows001 : run test 2056 8 = true := by decide +kernel
/-- Rows 2064 to 2071. -/
theorem rows002 : run test 2064 8 = true := by decide +kernel
/-- Rows 2072 to 2079. -/
theorem rows003 : run test 2072 8 = true := by decide +kernel
/-- Rows 2080 to 2087. -/
theorem rows004 : run test 2080 8 = true := by decide +kernel
/-- Rows 2088 to 2095. -/
theorem rows005 : run test 2088 8 = true := by decide +kernel
/-- Rows 2096 to 2103. -/
theorem rows006 : run test 2096 8 = true := by decide +kernel
/-- Rows 2104 to 2111. -/
theorem rows007 : run test 2104 8 = true := by decide +kernel
/-- Rows 2112 to 2119. -/
theorem rows008 : run test 2112 8 = true := by decide +kernel
/-- Rows 2120 to 2127. -/
theorem rows009 : run test 2120 8 = true := by decide +kernel
/-- Rows 2128 to 2135. -/
theorem rows010 : run test 2128 8 = true := by decide +kernel
/-- Rows 2136 to 2143. -/
theorem rows011 : run test 2136 8 = true := by decide +kernel
/-- Rows 2144 to 2151. -/
theorem rows012 : run test 2144 8 = true := by decide +kernel
/-- Rows 2152 to 2159. -/
theorem rows013 : run test 2152 8 = true := by decide +kernel
/-- Rows 2160 to 2167. -/
theorem rows014 : run test 2160 8 = true := by decide +kernel
/-- Rows 2168 to 2175. -/
theorem rows015 : run test 2168 8 = true := by decide +kernel
/-- Rows 2176 to 2183. -/
theorem rows016 : run test 2176 8 = true := by decide +kernel
/-- Rows 2184 to 2191. -/
theorem rows017 : run test 2184 8 = true := by decide +kernel
/-- Rows 2192 to 2199. -/
theorem rows018 : run test 2192 8 = true := by decide +kernel
/-- Rows 2200 to 2207. -/
theorem rows019 : run test 2200 8 = true := by decide +kernel
/-- Rows 2208 to 2215. -/
theorem rows020 : run test 2208 8 = true := by decide +kernel
/-- Rows 2216 to 2223. -/
theorem rows021 : run test 2216 8 = true := by decide +kernel
/-- Rows 2224 to 2231. -/
theorem rows022 : run test 2224 8 = true := by decide +kernel
/-- Rows 2232 to 2239. -/
theorem rows023 : run test 2232 8 = true := by decide +kernel
/-- Rows 2240 to 2247. -/
theorem rows024 : run test 2240 8 = true := by decide +kernel
/-- Rows 2248 to 2255. -/
theorem rows025 : run test 2248 8 = true := by decide +kernel
/-- Rows 2256 to 2263. -/
theorem rows026 : run test 2256 8 = true := by decide +kernel
/-- Rows 2264 to 2271. -/
theorem rows027 : run test 2264 8 = true := by decide +kernel
/-- Rows 2272 to 2279. -/
theorem rows028 : run test 2272 8 = true := by decide +kernel
/-- Rows 2280 to 2287. -/
theorem rows029 : run test 2280 8 = true := by decide +kernel
/-- Rows 2288 to 2295. -/
theorem rows030 : run test 2288 8 = true := by decide +kernel
/-- Rows 2296 to 2303. -/
theorem rows031 : run test 2296 8 = true := by decide +kernel
/-- Rows 2304 to 2311. -/
theorem rows032 : run test 2304 8 = true := by decide +kernel
/-- Rows 2312 to 2319. -/
theorem rows033 : run test 2312 8 = true := by decide +kernel
/-- Rows 2320 to 2327. -/
theorem rows034 : run test 2320 8 = true := by decide +kernel
/-- Rows 2328 to 2335. -/
theorem rows035 : run test 2328 8 = true := by decide +kernel
/-- Rows 2336 to 2343. -/
theorem rows036 : run test 2336 8 = true := by decide +kernel
/-- Rows 2344 to 2351. -/
theorem rows037 : run test 2344 8 = true := by decide +kernel
/-- Rows 2352 to 2359. -/
theorem rows038 : run test 2352 8 = true := by decide +kernel
/-- Rows 2360 to 2367. -/
theorem rows039 : run test 2360 8 = true := by decide +kernel
/-- Rows 2368 to 2375. -/
theorem rows040 : run test 2368 8 = true := by decide +kernel
/-- Rows 2376 to 2383. -/
theorem rows041 : run test 2376 8 = true := by decide +kernel
/-- Rows 2384 to 2391. -/
theorem rows042 : run test 2384 8 = true := by decide +kernel
/-- Rows 2392 to 2399. -/
theorem rows043 : run test 2392 8 = true := by decide +kernel
/-- Rows 2400 to 2407. -/
theorem rows044 : run test 2400 8 = true := by decide +kernel
/-- Rows 2408 to 2415. -/
theorem rows045 : run test 2408 8 = true := by decide +kernel
/-- Rows 2416 to 2423. -/
theorem rows046 : run test 2416 8 = true := by decide +kernel
/-- Rows 2424 to 2431. -/
theorem rows047 : run test 2424 8 = true := by decide +kernel
/-- Rows 2432 to 2439. -/
theorem rows048 : run test 2432 8 = true := by decide +kernel
/-- Rows 2440 to 2447. -/
theorem rows049 : run test 2440 8 = true := by decide +kernel
/-- Rows 2448 to 2455. -/
theorem rows050 : run test 2448 8 = true := by decide +kernel
/-- Rows 2456 to 2463. -/
theorem rows051 : run test 2456 8 = true := by decide +kernel
/-- Rows 2464 to 2471. -/
theorem rows052 : run test 2464 8 = true := by decide +kernel
/-- Rows 2472 to 2479. -/
theorem rows053 : run test 2472 8 = true := by decide +kernel
/-- Rows 2480 to 2487. -/
theorem rows054 : run test 2480 8 = true := by decide +kernel
/-- Rows 2488 to 2495. -/
theorem rows055 : run test 2488 8 = true := by decide +kernel
/-- Rows 2496 to 2503. -/
theorem rows056 : run test 2496 8 = true := by decide +kernel
/-- Rows 2504 to 2511. -/
theorem rows057 : run test 2504 8 = true := by decide +kernel
/-- Rows 2512 to 2519. -/
theorem rows058 : run test 2512 8 = true := by decide +kernel
/-- Rows 2520 to 2527. -/
theorem rows059 : run test 2520 8 = true := by decide +kernel
/-- Rows 2528 to 2535. -/
theorem rows060 : run test 2528 8 = true := by decide +kernel
/-- Rows 2536 to 2543. -/
theorem rows061 : run test 2536 8 = true := by decide +kernel
/-- Rows 2544 to 2551. -/
theorem rows062 : run test 2544 8 = true := by decide +kernel
/-- Rows 2552 to 2559. -/
theorem rows063 : run test 2552 8 = true := by decide +kernel
/-- Rows 2560 to 2567. -/
theorem rows064 : run test 2560 8 = true := by decide +kernel
/-- Rows 2568 to 2575. -/
theorem rows065 : run test 2568 8 = true := by decide +kernel
/-- Rows 2576 to 2583. -/
theorem rows066 : run test 2576 8 = true := by decide +kernel
/-- Rows 2584 to 2591. -/
theorem rows067 : run test 2584 8 = true := by decide +kernel
/-- Rows 2592 to 2599. -/
theorem rows068 : run test 2592 8 = true := by decide +kernel
/-- Rows 2600 to 2607. -/
theorem rows069 : run test 2600 8 = true := by decide +kernel
/-- Rows 2608 to 2615. -/
theorem rows070 : run test 2608 8 = true := by decide +kernel
/-- Rows 2616 to 2623. -/
theorem rows071 : run test 2616 8 = true := by decide +kernel
/-- Rows 2624 to 2631. -/
theorem rows072 : run test 2624 8 = true := by decide +kernel
/-- Rows 2632 to 2639. -/
theorem rows073 : run test 2632 8 = true := by decide +kernel
/-- Rows 2640 to 2647. -/
theorem rows074 : run test 2640 8 = true := by decide +kernel
/-- Rows 2648 to 2655. -/
theorem rows075 : run test 2648 8 = true := by decide +kernel
/-- Rows 2656 to 2663. -/
theorem rows076 : run test 2656 8 = true := by decide +kernel
/-- Rows 2664 to 2671. -/
theorem rows077 : run test 2664 8 = true := by decide +kernel
/-- Rows 2672 to 2679. -/
theorem rows078 : run test 2672 8 = true := by decide +kernel
/-- Rows 2680 to 2687. -/
theorem rows079 : run test 2680 8 = true := by decide +kernel
/-- Rows 2688 to 2695. -/
theorem rows080 : run test 2688 8 = true := by decide +kernel
/-- Rows 2696 to 2703. -/
theorem rows081 : run test 2696 8 = true := by decide +kernel
/-- Rows 2704 to 2711. -/
theorem rows082 : run test 2704 8 = true := by decide +kernel
/-- Rows 2712 to 2719. -/
theorem rows083 : run test 2712 8 = true := by decide +kernel
/-- Rows 2720 to 2727. -/
theorem rows084 : run test 2720 8 = true := by decide +kernel
/-- Rows 2728 to 2735. -/
theorem rows085 : run test 2728 8 = true := by decide +kernel
/-- Rows 2736 to 2743. -/
theorem rows086 : run test 2736 8 = true := by decide +kernel
/-- Rows 2744 to 2751. -/
theorem rows087 : run test 2744 8 = true := by decide +kernel
/-- Rows 2752 to 2759. -/
theorem rows088 : run test 2752 8 = true := by decide +kernel
/-- Rows 2760 to 2767. -/
theorem rows089 : run test 2760 8 = true := by decide +kernel
/-- Rows 2768 to 2775. -/
theorem rows090 : run test 2768 8 = true := by decide +kernel
/-- Rows 2776 to 2783. -/
theorem rows091 : run test 2776 8 = true := by decide +kernel
/-- Rows 2784 to 2791. -/
theorem rows092 : run test 2784 8 = true := by decide +kernel
/-- Rows 2792 to 2799. -/
theorem rows093 : run test 2792 8 = true := by decide +kernel
/-- Rows 2800 to 2807. -/
theorem rows094 : run test 2800 8 = true := by decide +kernel
/-- Rows 2808 to 2815. -/
theorem rows095 : run test 2808 8 = true := by decide +kernel
/-- Rows 2816 to 2823. -/
theorem rows096 : run test 2816 8 = true := by decide +kernel
/-- Rows 2824 to 2831. -/
theorem rows097 : run test 2824 8 = true := by decide +kernel
/-- Rows 2832 to 2839. -/
theorem rows098 : run test 2832 8 = true := by decide +kernel
/-- Rows 2840 to 2847. -/
theorem rows099 : run test 2840 8 = true := by decide +kernel
/-- Rows 2848 to 2855. -/
theorem rows100 : run test 2848 8 = true := by decide +kernel
/-- Rows 2856 to 2863. -/
theorem rows101 : run test 2856 8 = true := by decide +kernel
/-- Rows 2864 to 2871. -/
theorem rows102 : run test 2864 8 = true := by decide +kernel
/-- Rows 2872 to 2879. -/
theorem rows103 : run test 2872 8 = true := by decide +kernel
/-- Rows 2880 to 2887. -/
theorem rows104 : run test 2880 8 = true := by decide +kernel
/-- Rows 2888 to 2895. -/
theorem rows105 : run test 2888 8 = true := by decide +kernel
/-- Rows 2896 to 2903. -/
theorem rows106 : run test 2896 8 = true := by decide +kernel
/-- Rows 2904 to 2911. -/
theorem rows107 : run test 2904 8 = true := by decide +kernel
/-- Rows 2912 to 2919. -/
theorem rows108 : run test 2912 8 = true := by decide +kernel
/-- Rows 2920 to 2927. -/
theorem rows109 : run test 2920 8 = true := by decide +kernel
/-- Rows 2928 to 2935. -/
theorem rows110 : run test 2928 8 = true := by decide +kernel
/-- Rows 2936 to 2943. -/
theorem rows111 : run test 2936 8 = true := by decide +kernel
/-- Rows 2944 to 2951. -/
theorem rows112 : run test 2944 8 = true := by decide +kernel
/-- Rows 2952 to 2959. -/
theorem rows113 : run test 2952 8 = true := by decide +kernel
/-- Rows 2960 to 2967. -/
theorem rows114 : run test 2960 8 = true := by decide +kernel
/-- Rows 2968 to 2975. -/
theorem rows115 : run test 2968 8 = true := by decide +kernel
/-- Rows 2976 to 2983. -/
theorem rows116 : run test 2976 8 = true := by decide +kernel
/-- Rows 2984 to 2991. -/
theorem rows117 : run test 2984 8 = true := by decide +kernel
/-- Rows 2992 to 2999. -/
theorem rows118 : run test 2992 8 = true := by decide +kernel
/-- Rows 3000 to 3007. -/
theorem rows119 : run test 3000 8 = true := by decide +kernel
/-- Rows 3008 to 3015. -/
theorem rows120 : run test 3008 8 = true := by decide +kernel
/-- Rows 3016 to 3023. -/
theorem rows121 : run test 3016 8 = true := by decide +kernel
/-- Rows 3024 to 3031. -/
theorem rows122 : run test 3024 8 = true := by decide +kernel
/-- Rows 3032 to 3039. -/
theorem rows123 : run test 3032 8 = true := by decide +kernel
/-- Rows 3040 to 3047. -/
theorem rows124 : run test 3040 8 = true := by decide +kernel
/-- Rows 3048 to 3055. -/
theorem rows125 : run test 3048 8 = true := by decide +kernel
/-- Rows 3056 to 3063. -/
theorem rows126 : run test 3056 8 = true := by decide +kernel
/-- Rows 3064 to 3071. -/
theorem rows127 : run test 3064 8 = true := by decide +kernel

/-- Rows 2048 to 2175 pass. -/
theorem upto0016 : Upto test 2048 128 :=
  Upto.nil (p := test) (a := 2048) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 2048 to 2303 pass. -/
theorem upto0032 : Upto test 2048 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 2048 to 2431 pass. -/
theorem upto0048 : Upto test 2048 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 2048 to 2559 pass. -/
theorem upto0064 : Upto test 2048 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 2048 to 2687 pass. -/
theorem upto0080 : Upto test 2048 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 2048 to 2815 pass. -/
theorem upto0096 : Upto test 2048 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 2048 to 2943 pass. -/
theorem upto0112 : Upto test 2048 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 2048 to 3071 pass. -/
theorem rows : Upto test 2048 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part002

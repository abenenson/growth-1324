import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179

/-! Rows 300032 to 301055 of the row test, window 293 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part293` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part293
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[760,761,763,764,766,767,768,769,776,1162,1163,1164,1165,1171,1172,
    1173,1174,1175],[293],[95,96,97,145,146,147],[10281,10282,10283,10284,10285,10286,10287,10288,10289,10290,10291,
    10292,10293,10294,10295,10296,10297,10298,10299,10300,10301,10302,10303,10304,10305,10306,10307,10308,10309,10310,
    10311,10312,10313,10314,10315,10316,10317,10324,10325,10326,10327,10328,10329,10330,10331,10332,10333,10334,10335,
    10336,10337,10338,10339,10340,10341,10342,10343,10344,10345,10346,10347,10348,10349,10350,10351,10352,10353,10354,
    10355,10356,10357,10358,10359,10360,10361,10362,10363,10364,10370,10371,10372,10373,10374,10375,10376,10377,10378,
    10379,10380,10381,10382,10383,10384,10385,10386,10387,10388,10389,10390,10391,10392,10393,10394,10395,10396,10397,
    10398,10399,10400,10401,10402,10409,10410,10411,10412,10413,10414,10415,10416,10417,10464,10465,10466,10467,10468,
    10469,10470,10471,10472,10473,10474,13859,13860,13861,13862,13863,13864,13865,13866,13867,13868,13869,13870,13871,
    13873,13874,13875,13876,13877,13878,13879,13886,13887,13888,13942,13943,13944,13945,13946,13947,13948,13949,13950,
    13951,13952,13953,13954,13955,13956,13957,13958,13959,13960,13961,13962,13963,13964,13965,13966,13967,13968,13969,
    13970],[95,96,97,145,146,147],[731,732,733,734,735,736,737,738,739,961,962,963,964],[62],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 776 (.fork 766 (.fork 763 (.fork 761 (.fork 760 (.one 760 Edges.chunk00760) (.one 761
    Edges.chunk00761)) (.one 763 Edges.chunk00763)) (.fork 764 (.one 764 Edges.chunk00764) (.one 766
    Edges.chunk00766))) (.fork 768 (.fork 767 (.one 767 Edges.chunk00767) (.one 768 Edges.chunk00768)) (.fork 769
    (.one 769 Edges.chunk00769) (.one 776 Edges.chunk00776)))) (.fork 1171 (.fork 1164 (.fork 1163 (.fork 1162
    (.one 1162 Edges.chunk01162) (.one 1163 Edges.chunk01163)) (.one 1164 Edges.chunk01164)) (.fork 1165 (.one 1165
    Edges.chunk01165) (.one 1171 Edges.chunk01171))) (.fork 1173 (.fork 1172 (.one 1172 Edges.chunk01172) (.one 1173
    Edges.chunk01173)) (.fork 1174 (.one 1174 Edges.chunk01174) (.one 1175 Edges.chunk01175)))))
  gauge := ChunkTree.get (.one 293 Gauges.chunk00293)
  start := ChunkTree.get (.fork 97 (.fork 96 (.fork 95 (.one 95 OutputStarts.chunk00095) (.one 96
    OutputStarts.chunk00096)) (.one 97 OutputStarts.chunk00097)) (.fork 146 (.fork 145 (.one 145
    OutputStarts.chunk00145) (.one 146 OutputStarts.chunk00146)) (.one 147 OutputStarts.chunk00147)))
  out := ChunkTree.get (.fork 10383 (.fork 10332 (.fork 10303 (.fork 10292 (.fork 10286 (.fork 10283 (.fork 10282
    (.fork 10281 (.one 10281 Outputs.chunk10281) (.one 10282 Outputs.chunk10282)) (.one 10283 Outputs.chunk10283))
    (.fork 10285 (.fork 10284 (.one 10284 Outputs.chunk10284) (.one 10285 Outputs.chunk10285)) (.one 10286
    Outputs.chunk10286))) (.fork 10289 (.fork 10288 (.fork 10287 (.one 10287 Outputs.chunk10287) (.one 10288
    Outputs.chunk10288)) (.one 10289 Outputs.chunk10289)) (.fork 10291 (.fork 10290 (.one 10290 Outputs.chunk10290)
    (.one 10291 Outputs.chunk10291)) (.one 10292 Outputs.chunk10292)))) (.fork 10298 (.fork 10295 (.fork 10294
    (.fork 10293 (.one 10293 Outputs.chunk10293) (.one 10294 Outputs.chunk10294)) (.one 10295 Outputs.chunk10295))
    (.fork 10297 (.fork 10296 (.one 10296 Outputs.chunk10296) (.one 10297 Outputs.chunk10297)) (.one 10298
    Outputs.chunk10298))) (.fork 10301 (.fork 10300 (.fork 10299 (.one 10299 Outputs.chunk10299) (.one 10300
    Outputs.chunk10300)) (.one 10301 Outputs.chunk10301)) (.fork 10302 (.one 10302 Outputs.chunk10302) (.one 10303
    Outputs.chunk10303))))) (.fork 10315 (.fork 10309 (.fork 10306 (.fork 10305 (.fork 10304 (.one 10304
    Outputs.chunk10304) (.one 10305 Outputs.chunk10305)) (.one 10306 Outputs.chunk10306)) (.fork 10308 (.fork 10307
    (.one 10307 Outputs.chunk10307) (.one 10308 Outputs.chunk10308)) (.one 10309 Outputs.chunk10309))) (.fork 10312
    (.fork 10311 (.fork 10310 (.one 10310 Outputs.chunk10310) (.one 10311 Outputs.chunk10311)) (.one 10312
    Outputs.chunk10312)) (.fork 10314 (.fork 10313 (.one 10313 Outputs.chunk10313) (.one 10314 Outputs.chunk10314))
    (.one 10315 Outputs.chunk10315)))) (.fork 10327 (.fork 10324 (.fork 10317 (.fork 10316 (.one 10316
    Outputs.chunk10316) (.one 10317 Outputs.chunk10317)) (.one 10324 Outputs.chunk10324)) (.fork 10326 (.fork 10325
    (.one 10325 Outputs.chunk10325) (.one 10326 Outputs.chunk10326)) (.one 10327 Outputs.chunk10327))) (.fork 10330
    (.fork 10329 (.fork 10328 (.one 10328 Outputs.chunk10328) (.one 10329 Outputs.chunk10329)) (.one 10330
    Outputs.chunk10330)) (.fork 10331 (.one 10331 Outputs.chunk10331) (.one 10332 Outputs.chunk10332))))))
    (.fork 10355 (.fork 10344 (.fork 10338 (.fork 10335 (.fork 10334 (.fork 10333 (.one 10333 Outputs.chunk10333)
    (.one 10334 Outputs.chunk10334)) (.one 10335 Outputs.chunk10335)) (.fork 10337 (.fork 10336 (.one 10336
    Outputs.chunk10336) (.one 10337 Outputs.chunk10337)) (.one 10338 Outputs.chunk10338))) (.fork 10341 (.fork 10340
    (.fork 10339 (.one 10339 Outputs.chunk10339) (.one 10340 Outputs.chunk10340)) (.one 10341 Outputs.chunk10341))
    (.fork 10343 (.fork 10342 (.one 10342 Outputs.chunk10342) (.one 10343 Outputs.chunk10343)) (.one 10344
    Outputs.chunk10344)))) (.fork 10350 (.fork 10347 (.fork 10346 (.fork 10345 (.one 10345 Outputs.chunk10345)
    (.one 10346 Outputs.chunk10346)) (.one 10347 Outputs.chunk10347)) (.fork 10349 (.fork 10348 (.one 10348
    Outputs.chunk10348) (.one 10349 Outputs.chunk10349)) (.one 10350 Outputs.chunk10350))) (.fork 10353 (.fork 10352
    (.fork 10351 (.one 10351 Outputs.chunk10351) (.one 10352 Outputs.chunk10352)) (.one 10353 Outputs.chunk10353))
    (.fork 10354 (.one 10354 Outputs.chunk10354) (.one 10355 Outputs.chunk10355))))) (.fork 10372 (.fork 10361
    (.fork 10358 (.fork 10357 (.fork 10356 (.one 10356 Outputs.chunk10356) (.one 10357 Outputs.chunk10357))
    (.one 10358 Outputs.chunk10358)) (.fork 10360 (.fork 10359 (.one 10359 Outputs.chunk10359) (.one 10360
    Outputs.chunk10360)) (.one 10361 Outputs.chunk10361))) (.fork 10364 (.fork 10363 (.fork 10362 (.one 10362
    Outputs.chunk10362) (.one 10363 Outputs.chunk10363)) (.one 10364 Outputs.chunk10364)) (.fork 10371 (.fork 10370
    (.one 10370 Outputs.chunk10370) (.one 10371 Outputs.chunk10371)) (.one 10372 Outputs.chunk10372)))) (.fork 10378
    (.fork 10375 (.fork 10374 (.fork 10373 (.one 10373 Outputs.chunk10373) (.one 10374 Outputs.chunk10374))
    (.one 10375 Outputs.chunk10375)) (.fork 10377 (.fork 10376 (.one 10376 Outputs.chunk10376) (.one 10377
    Outputs.chunk10377)) (.one 10378 Outputs.chunk10378))) (.fork 10381 (.fork 10380 (.fork 10379 (.one 10379
    Outputs.chunk10379) (.one 10380 Outputs.chunk10380)) (.one 10381 Outputs.chunk10381)) (.fork 10382 (.one 10382
    Outputs.chunk10382) (.one 10383 Outputs.chunk10383))))))) (.fork 13865 (.fork 10412 (.fork 10395 (.fork 10389
    (.fork 10386 (.fork 10385 (.fork 10384 (.one 10384 Outputs.chunk10384) (.one 10385 Outputs.chunk10385))
    (.one 10386 Outputs.chunk10386)) (.fork 10388 (.fork 10387 (.one 10387 Outputs.chunk10387) (.one 10388
    Outputs.chunk10388)) (.one 10389 Outputs.chunk10389))) (.fork 10392 (.fork 10391 (.fork 10390 (.one 10390
    Outputs.chunk10390) (.one 10391 Outputs.chunk10391)) (.one 10392 Outputs.chunk10392)) (.fork 10394 (.fork 10393
    (.one 10393 Outputs.chunk10393) (.one 10394 Outputs.chunk10394)) (.one 10395 Outputs.chunk10395)))) (.fork 10401
    (.fork 10398 (.fork 10397 (.fork 10396 (.one 10396 Outputs.chunk10396) (.one 10397 Outputs.chunk10397))
    (.one 10398 Outputs.chunk10398)) (.fork 10400 (.fork 10399 (.one 10399 Outputs.chunk10399) (.one 10400
    Outputs.chunk10400)) (.one 10401 Outputs.chunk10401))) (.fork 10410 (.fork 10409 (.fork 10402 (.one 10402
    Outputs.chunk10402) (.one 10409 Outputs.chunk10409)) (.one 10410 Outputs.chunk10410)) (.fork 10411 (.one 10411
    Outputs.chunk10411) (.one 10412 Outputs.chunk10412))))) (.fork 10470 (.fork 10464 (.fork 10415 (.fork 10414
    (.fork 10413 (.one 10413 Outputs.chunk10413) (.one 10414 Outputs.chunk10414)) (.one 10415 Outputs.chunk10415))
    (.fork 10417 (.fork 10416 (.one 10416 Outputs.chunk10416) (.one 10417 Outputs.chunk10417)) (.one 10464
    Outputs.chunk10464))) (.fork 10467 (.fork 10466 (.fork 10465 (.one 10465 Outputs.chunk10465) (.one 10466
    Outputs.chunk10466)) (.one 10467 Outputs.chunk10467)) (.fork 10469 (.fork 10468 (.one 10468 Outputs.chunk10468)
    (.one 10469 Outputs.chunk10469)) (.one 10470 Outputs.chunk10470)))) (.fork 13860 (.fork 10473 (.fork 10472
    (.fork 10471 (.one 10471 Outputs.chunk10471) (.one 10472 Outputs.chunk10472)) (.one 10473 Outputs.chunk10473))
    (.fork 13859 (.fork 10474 (.one 10474 Outputs.chunk10474) (.one 13859 Outputs.chunk13859)) (.one 13860
    Outputs.chunk13860))) (.fork 13863 (.fork 13862 (.fork 13861 (.one 13861 Outputs.chunk13861) (.one 13862
    Outputs.chunk13862)) (.one 13863 Outputs.chunk13863)) (.fork 13864 (.one 13864 Outputs.chunk13864) (.one 13865
    Outputs.chunk13865)))))) (.fork 13948 (.fork 13878 (.fork 13871 (.fork 13868 (.fork 13867 (.fork 13866
    (.one 13866 Outputs.chunk13866) (.one 13867 Outputs.chunk13867)) (.one 13868 Outputs.chunk13868)) (.fork 13870
    (.fork 13869 (.one 13869 Outputs.chunk13869) (.one 13870 Outputs.chunk13870)) (.one 13871 Outputs.chunk13871)))
    (.fork 13875 (.fork 13874 (.fork 13873 (.one 13873 Outputs.chunk13873) (.one 13874 Outputs.chunk13874))
    (.one 13875 Outputs.chunk13875)) (.fork 13877 (.fork 13876 (.one 13876 Outputs.chunk13876) (.one 13877
    Outputs.chunk13877)) (.one 13878 Outputs.chunk13878)))) (.fork 13943 (.fork 13887 (.fork 13886 (.fork 13879
    (.one 13879 Outputs.chunk13879) (.one 13886 Outputs.chunk13886)) (.one 13887 Outputs.chunk13887)) (.fork 13942
    (.fork 13888 (.one 13888 Outputs.chunk13888) (.one 13942 Outputs.chunk13942)) (.one 13943 Outputs.chunk13943)))
    (.fork 13946 (.fork 13945 (.fork 13944 (.one 13944 Outputs.chunk13944) (.one 13945 Outputs.chunk13945))
    (.one 13946 Outputs.chunk13946)) (.fork 13947 (.one 13947 Outputs.chunk13947) (.one 13948 Outputs.chunk13948)))))
    (.fork 13959 (.fork 13954 (.fork 13951 (.fork 13950 (.fork 13949 (.one 13949 Outputs.chunk13949) (.one 13950
    Outputs.chunk13950)) (.one 13951 Outputs.chunk13951)) (.fork 13953 (.fork 13952 (.one 13952 Outputs.chunk13952)
    (.one 13953 Outputs.chunk13953)) (.one 13954 Outputs.chunk13954))) (.fork 13957 (.fork 13956 (.fork 13955
    (.one 13955 Outputs.chunk13955) (.one 13956 Outputs.chunk13956)) (.one 13957 Outputs.chunk13957)) (.fork 13958
    (.one 13958 Outputs.chunk13958) (.one 13959 Outputs.chunk13959)))) (.fork 13965 (.fork 13962 (.fork 13961
    (.fork 13960 (.one 13960 Outputs.chunk13960) (.one 13961 Outputs.chunk13961)) (.one 13962 Outputs.chunk13962))
    (.fork 13964 (.fork 13963 (.one 13963 Outputs.chunk13963) (.one 13964 Outputs.chunk13964)) (.one 13965
    Outputs.chunk13965))) (.fork 13968 (.fork 13967 (.fork 13966 (.one 13966 Outputs.chunk13966) (.one 13967
    Outputs.chunk13967)) (.one 13968 Outputs.chunk13968)) (.fork 13969 (.one 13969 Outputs.chunk13969) (.one 13970
    Outputs.chunk13970))))))))
  cstart := ChunkTree.get (.fork 97 (.fork 96 (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 96
    CopyStarts.chunk00096)) (.one 97 CopyStarts.chunk00097)) (.fork 146 (.fork 145 (.one 145 CopyStarts.chunk00145)
    (.one 146 CopyStarts.chunk00146)) (.one 147 CopyStarts.chunk00147)))
  copy := ChunkTree.get (.fork 737 (.fork 734 (.fork 732 (.fork 731 (.one 731 Copies.chunk00731) (.one 732
    Copies.chunk00732)) (.fork 733 (.one 733 Copies.chunk00733) (.one 734 Copies.chunk00734))) (.fork 736 (.fork 735
    (.one 735 Copies.chunk00735) (.one 736 Copies.chunk00736)) (.one 737 Copies.chunk00737))) (.fork 961 (.fork 739
    (.fork 738 (.one 738 Copies.chunk00738) (.one 739 Copies.chunk00739)) (.one 961 Copies.chunk00961)) (.fork 963
    (.fork 962 (.one 962 Copies.chunk00962) (.one 963 Copies.chunk00963)) (.one 964 Copies.chunk00964))))
  label := ChunkTree.get (.one 62 Labels.chunk00062)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 300032 to 300039. -/
theorem rows000 : run test 300032 8 = true := by decide +kernel
/-- Rows 300040 to 300047. -/
theorem rows001 : run test 300040 8 = true := by decide +kernel
/-- Rows 300048 to 300055. -/
theorem rows002 : run test 300048 8 = true := by decide +kernel
/-- Rows 300056 to 300063. -/
theorem rows003 : run test 300056 8 = true := by decide +kernel
/-- Rows 300064 to 300071. -/
theorem rows004 : run test 300064 8 = true := by decide +kernel
/-- Rows 300072 to 300079. -/
theorem rows005 : run test 300072 8 = true := by decide +kernel
/-- Rows 300080 to 300087. -/
theorem rows006 : run test 300080 8 = true := by decide +kernel
/-- Rows 300088 to 300095. -/
theorem rows007 : run test 300088 8 = true := by decide +kernel
/-- Rows 300096 to 300103. -/
theorem rows008 : run test 300096 8 = true := by decide +kernel
/-- Rows 300104 to 300111. -/
theorem rows009 : run test 300104 8 = true := by decide +kernel
/-- Rows 300112 to 300119. -/
theorem rows010 : run test 300112 8 = true := by decide +kernel
/-- Rows 300120 to 300127. -/
theorem rows011 : run test 300120 8 = true := by decide +kernel
/-- Rows 300128 to 300135. -/
theorem rows012 : run test 300128 8 = true := by decide +kernel
/-- Rows 300136 to 300143. -/
theorem rows013 : run test 300136 8 = true := by decide +kernel
/-- Rows 300144 to 300151. -/
theorem rows014 : run test 300144 8 = true := by decide +kernel
/-- Rows 300152 to 300159. -/
theorem rows015 : run test 300152 8 = true := by decide +kernel
/-- Rows 300160 to 300167. -/
theorem rows016 : run test 300160 8 = true := by decide +kernel
/-- Rows 300168 to 300175. -/
theorem rows017 : run test 300168 8 = true := by decide +kernel
/-- Rows 300176 to 300183. -/
theorem rows018 : run test 300176 8 = true := by decide +kernel
/-- Rows 300184 to 300191. -/
theorem rows019 : run test 300184 8 = true := by decide +kernel
/-- Rows 300192 to 300199. -/
theorem rows020 : run test 300192 8 = true := by decide +kernel
/-- Rows 300200 to 300207. -/
theorem rows021 : run test 300200 8 = true := by decide +kernel
/-- Rows 300208 to 300215. -/
theorem rows022 : run test 300208 8 = true := by decide +kernel
/-- Rows 300216 to 300223. -/
theorem rows023 : run test 300216 8 = true := by decide +kernel
/-- Rows 300224 to 300231. -/
theorem rows024 : run test 300224 8 = true := by decide +kernel
/-- Rows 300232 to 300239. -/
theorem rows025 : run test 300232 8 = true := by decide +kernel
/-- Rows 300240 to 300247. -/
theorem rows026 : run test 300240 8 = true := by decide +kernel
/-- Rows 300248 to 300255. -/
theorem rows027 : run test 300248 8 = true := by decide +kernel
/-- Rows 300256 to 300263. -/
theorem rows028 : run test 300256 8 = true := by decide +kernel
/-- Rows 300264 to 300271. -/
theorem rows029 : run test 300264 8 = true := by decide +kernel
/-- Rows 300272 to 300279. -/
theorem rows030 : run test 300272 8 = true := by decide +kernel
/-- Rows 300280 to 300287. -/
theorem rows031 : run test 300280 8 = true := by decide +kernel
/-- Rows 300288 to 300295. -/
theorem rows032 : run test 300288 8 = true := by decide +kernel
/-- Rows 300296 to 300303. -/
theorem rows033 : run test 300296 8 = true := by decide +kernel
/-- Rows 300304 to 300311. -/
theorem rows034 : run test 300304 8 = true := by decide +kernel
/-- Rows 300312 to 300319. -/
theorem rows035 : run test 300312 8 = true := by decide +kernel
/-- Rows 300320 to 300327. -/
theorem rows036 : run test 300320 8 = true := by decide +kernel
/-- Rows 300328 to 300335. -/
theorem rows037 : run test 300328 8 = true := by decide +kernel
/-- Rows 300336 to 300343. -/
theorem rows038 : run test 300336 8 = true := by decide +kernel
/-- Rows 300344 to 300351. -/
theorem rows039 : run test 300344 8 = true := by decide +kernel
/-- Rows 300352 to 300359. -/
theorem rows040 : run test 300352 8 = true := by decide +kernel
/-- Rows 300360 to 300367. -/
theorem rows041 : run test 300360 8 = true := by decide +kernel
/-- Rows 300368 to 300375. -/
theorem rows042 : run test 300368 8 = true := by decide +kernel
/-- Rows 300376 to 300383. -/
theorem rows043 : run test 300376 8 = true := by decide +kernel
/-- Rows 300384 to 300391. -/
theorem rows044 : run test 300384 8 = true := by decide +kernel
/-- Rows 300392 to 300399. -/
theorem rows045 : run test 300392 8 = true := by decide +kernel
/-- Rows 300400 to 300407. -/
theorem rows046 : run test 300400 8 = true := by decide +kernel
/-- Rows 300408 to 300415. -/
theorem rows047 : run test 300408 8 = true := by decide +kernel
/-- Rows 300416 to 300423. -/
theorem rows048 : run test 300416 8 = true := by decide +kernel
/-- Rows 300424 to 300431. -/
theorem rows049 : run test 300424 8 = true := by decide +kernel
/-- Rows 300432 to 300439. -/
theorem rows050 : run test 300432 8 = true := by decide +kernel
/-- Rows 300440 to 300447. -/
theorem rows051 : run test 300440 8 = true := by decide +kernel
/-- Rows 300448 to 300455. -/
theorem rows052 : run test 300448 8 = true := by decide +kernel
/-- Rows 300456 to 300463. -/
theorem rows053 : run test 300456 8 = true := by decide +kernel
/-- Rows 300464 to 300471. -/
theorem rows054 : run test 300464 8 = true := by decide +kernel
/-- Rows 300472 to 300479. -/
theorem rows055 : run test 300472 8 = true := by decide +kernel
/-- Rows 300480 to 300487. -/
theorem rows056 : run test 300480 8 = true := by decide +kernel
/-- Rows 300488 to 300495. -/
theorem rows057 : run test 300488 8 = true := by decide +kernel
/-- Rows 300496 to 300503. -/
theorem rows058 : run test 300496 8 = true := by decide +kernel
/-- Rows 300504 to 300511. -/
theorem rows059 : run test 300504 8 = true := by decide +kernel
/-- Rows 300512 to 300519. -/
theorem rows060 : run test 300512 8 = true := by decide +kernel
/-- Rows 300520 to 300527. -/
theorem rows061 : run test 300520 8 = true := by decide +kernel
/-- Rows 300528 to 300535. -/
theorem rows062 : run test 300528 8 = true := by decide +kernel
/-- Rows 300536 to 300543. -/
theorem rows063 : run test 300536 8 = true := by decide +kernel
/-- Rows 300544 to 300551. -/
theorem rows064 : run test 300544 8 = true := by decide +kernel
/-- Rows 300552 to 300559. -/
theorem rows065 : run test 300552 8 = true := by decide +kernel
/-- Rows 300560 to 300567. -/
theorem rows066 : run test 300560 8 = true := by decide +kernel
/-- Rows 300568 to 300575. -/
theorem rows067 : run test 300568 8 = true := by decide +kernel
/-- Rows 300576 to 300583. -/
theorem rows068 : run test 300576 8 = true := by decide +kernel
/-- Rows 300584 to 300591. -/
theorem rows069 : run test 300584 8 = true := by decide +kernel
/-- Rows 300592 to 300599. -/
theorem rows070 : run test 300592 8 = true := by decide +kernel
/-- Rows 300600 to 300607. -/
theorem rows071 : run test 300600 8 = true := by decide +kernel
/-- Rows 300608 to 300615. -/
theorem rows072 : run test 300608 8 = true := by decide +kernel
/-- Rows 300616 to 300623. -/
theorem rows073 : run test 300616 8 = true := by decide +kernel
/-- Rows 300624 to 300631. -/
theorem rows074 : run test 300624 8 = true := by decide +kernel
/-- Rows 300632 to 300639. -/
theorem rows075 : run test 300632 8 = true := by decide +kernel
/-- Rows 300640 to 300647. -/
theorem rows076 : run test 300640 8 = true := by decide +kernel
/-- Rows 300648 to 300655. -/
theorem rows077 : run test 300648 8 = true := by decide +kernel
/-- Rows 300656 to 300663. -/
theorem rows078 : run test 300656 8 = true := by decide +kernel
/-- Rows 300664 to 300671. -/
theorem rows079 : run test 300664 8 = true := by decide +kernel
/-- Rows 300672 to 300679. -/
theorem rows080 : run test 300672 8 = true := by decide +kernel
/-- Rows 300680 to 300687. -/
theorem rows081 : run test 300680 8 = true := by decide +kernel
/-- Rows 300688 to 300695. -/
theorem rows082 : run test 300688 8 = true := by decide +kernel
/-- Rows 300696 to 300703. -/
theorem rows083 : run test 300696 8 = true := by decide +kernel
/-- Rows 300704 to 300711. -/
theorem rows084 : run test 300704 8 = true := by decide +kernel
/-- Rows 300712 to 300719. -/
theorem rows085 : run test 300712 8 = true := by decide +kernel
/-- Rows 300720 to 300727. -/
theorem rows086 : run test 300720 8 = true := by decide +kernel
/-- Rows 300728 to 300735. -/
theorem rows087 : run test 300728 8 = true := by decide +kernel
/-- Rows 300736 to 300743. -/
theorem rows088 : run test 300736 8 = true := by decide +kernel
/-- Rows 300744 to 300751. -/
theorem rows089 : run test 300744 8 = true := by decide +kernel
/-- Rows 300752 to 300759. -/
theorem rows090 : run test 300752 8 = true := by decide +kernel
/-- Rows 300760 to 300767. -/
theorem rows091 : run test 300760 8 = true := by decide +kernel
/-- Rows 300768 to 300775. -/
theorem rows092 : run test 300768 8 = true := by decide +kernel
/-- Rows 300776 to 300783. -/
theorem rows093 : run test 300776 8 = true := by decide +kernel
/-- Rows 300784 to 300791. -/
theorem rows094 : run test 300784 8 = true := by decide +kernel
/-- Rows 300792 to 300799. -/
theorem rows095 : run test 300792 8 = true := by decide +kernel
/-- Rows 300800 to 300807. -/
theorem rows096 : run test 300800 8 = true := by decide +kernel
/-- Rows 300808 to 300815. -/
theorem rows097 : run test 300808 8 = true := by decide +kernel
/-- Rows 300816 to 300823. -/
theorem rows098 : run test 300816 8 = true := by decide +kernel
/-- Rows 300824 to 300831. -/
theorem rows099 : run test 300824 8 = true := by decide +kernel
/-- Rows 300832 to 300839. -/
theorem rows100 : run test 300832 8 = true := by decide +kernel
/-- Rows 300840 to 300847. -/
theorem rows101 : run test 300840 8 = true := by decide +kernel
/-- Rows 300848 to 300855. -/
theorem rows102 : run test 300848 8 = true := by decide +kernel
/-- Rows 300856 to 300863. -/
theorem rows103 : run test 300856 8 = true := by decide +kernel
/-- Rows 300864 to 300871. -/
theorem rows104 : run test 300864 8 = true := by decide +kernel
/-- Rows 300872 to 300879. -/
theorem rows105 : run test 300872 8 = true := by decide +kernel
/-- Rows 300880 to 300887. -/
theorem rows106 : run test 300880 8 = true := by decide +kernel
/-- Rows 300888 to 300895. -/
theorem rows107 : run test 300888 8 = true := by decide +kernel
/-- Rows 300896 to 300903. -/
theorem rows108 : run test 300896 8 = true := by decide +kernel
/-- Rows 300904 to 300911. -/
theorem rows109 : run test 300904 8 = true := by decide +kernel
/-- Rows 300912 to 300919. -/
theorem rows110 : run test 300912 8 = true := by decide +kernel
/-- Rows 300920 to 300927. -/
theorem rows111 : run test 300920 8 = true := by decide +kernel
/-- Rows 300928 to 300935. -/
theorem rows112 : run test 300928 8 = true := by decide +kernel
/-- Rows 300936 to 300943. -/
theorem rows113 : run test 300936 8 = true := by decide +kernel
/-- Rows 300944 to 300951. -/
theorem rows114 : run test 300944 8 = true := by decide +kernel
/-- Rows 300952 to 300959. -/
theorem rows115 : run test 300952 8 = true := by decide +kernel
/-- Rows 300960 to 300967. -/
theorem rows116 : run test 300960 8 = true := by decide +kernel
/-- Rows 300968 to 300975. -/
theorem rows117 : run test 300968 8 = true := by decide +kernel
/-- Rows 300976 to 300983. -/
theorem rows118 : run test 300976 8 = true := by decide +kernel
/-- Rows 300984 to 300991. -/
theorem rows119 : run test 300984 8 = true := by decide +kernel
/-- Rows 300992 to 300999. -/
theorem rows120 : run test 300992 8 = true := by decide +kernel
/-- Rows 301000 to 301007. -/
theorem rows121 : run test 301000 8 = true := by decide +kernel
/-- Rows 301008 to 301015. -/
theorem rows122 : run test 301008 8 = true := by decide +kernel
/-- Rows 301016 to 301023. -/
theorem rows123 : run test 301016 8 = true := by decide +kernel
/-- Rows 301024 to 301031. -/
theorem rows124 : run test 301024 8 = true := by decide +kernel
/-- Rows 301032 to 301039. -/
theorem rows125 : run test 301032 8 = true := by decide +kernel
/-- Rows 301040 to 301047. -/
theorem rows126 : run test 301040 8 = true := by decide +kernel
/-- Rows 301048 to 301055. -/
theorem rows127 : run test 301048 8 = true := by decide +kernel

/-- Rows 300032 to 300159 pass. -/
theorem upto0016 : Upto test 300032 128 :=
  Upto.nil (p := test) (a := 300032) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 300032 to 300287 pass. -/
theorem upto0032 : Upto test 300032 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 300032 to 300415 pass. -/
theorem upto0048 : Upto test 300032 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 300032 to 300543 pass. -/
theorem upto0064 : Upto test 300032 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 300032 to 300671 pass. -/
theorem upto0080 : Upto test 300032 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 300032 to 300799 pass. -/
theorem upto0096 : Upto test 300032 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 300032 to 300927 pass. -/
theorem upto0112 : Upto test 300032 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 300032 to 301055 pass. -/
theorem rows : Upto test 300032 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part293

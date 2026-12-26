import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part197
import Growth1324.Upper.Data.Rows.Outputs.Part202

/-! Rows 374784 to 375807 of the row test, window 366 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part366` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part366
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[310,314,315,316,317,318,320,321,322,324,326,328,329,331,332,333,334,
    335,1389,1390,1391,1463,1464,1465,1466,1467],[366],[40,173,182,183],[3898,15378,15380,15381,15382,15383,15384,
    15385,15386,15387,15388,15389,15390,15391,15392,15798,15799,15800,15801,15802,15803,15804,15805,15806,15807,15808,
    15809,15810,15811,15812,15813,15814,15815,15816,15817,15818,15819,15820,15821,15822,15823,15824,15825,15826,15827,
    15828,15829,15830],[38,39,40,41,173,183],[329,339,341,342,344,346,347,348,350,352,354,356,357,358,360,362,364,366,
    367,369,370,371,372,373,374,375,376,378,381,383,385,386,388,390,393,395,397,400,403,1120,1128,1129,1130,1131,1132,
    1133,1134,1135,1136],[21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 329 (.fork 320 (.fork 316 (.fork 314 (.fork 310 (.one 310 Edges.chunk00310) (.one 314
    Edges.chunk00314)) (.fork 315 (.one 315 Edges.chunk00315) (.one 316 Edges.chunk00316))) (.fork 318 (.fork 317
    (.one 317 Edges.chunk00317) (.one 318 Edges.chunk00318)) (.one 320 Edges.chunk00320))) (.fork 324 (.fork 322
    (.fork 321 (.one 321 Edges.chunk00321) (.one 322 Edges.chunk00322)) (.one 324 Edges.chunk00324)) (.fork 328
    (.fork 326 (.one 326 Edges.chunk00326) (.one 328 Edges.chunk00328)) (.one 329 Edges.chunk00329)))) (.fork 1390
    (.fork 334 (.fork 332 (.fork 331 (.one 331 Edges.chunk00331) (.one 332 Edges.chunk00332)) (.fork 333 (.one 333
    Edges.chunk00333) (.one 334 Edges.chunk00334))) (.fork 1389 (.fork 335 (.one 335 Edges.chunk00335) (.one 1389
    Edges.chunk01389)) (.one 1390 Edges.chunk01390))) (.fork 1464 (.fork 1463 (.fork 1391 (.one 1391
    Edges.chunk01391) (.one 1463 Edges.chunk01463)) (.one 1464 Edges.chunk01464)) (.fork 1466 (.fork 1465 (.one 1465
    Edges.chunk01465) (.one 1466 Edges.chunk01466)) (.one 1467 Edges.chunk01467)))))
  gauge := ChunkTree.get (.one 366 Gauges.chunk00366)
  start := ChunkTree.get (.fork 173 (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 173 OutputStarts.chunk00173))
    (.fork 182 (.one 182 OutputStarts.chunk00182) (.one 183 OutputStarts.chunk00183)))
  out := ChunkTree.get (.fork 15806 (.fork 15389 (.fork 15383 (.fork 15380 (.fork 15378 (.fork 3898 (.one 3898
    Outputs.chunk03898) (.one 15378 Outputs.chunk15378)) (.one 15380 Outputs.chunk15380)) (.fork 15382 (.fork 15381
    (.one 15381 Outputs.chunk15381) (.one 15382 Outputs.chunk15382)) (.one 15383 Outputs.chunk15383))) (.fork 15386
    (.fork 15385 (.fork 15384 (.one 15384 Outputs.chunk15384) (.one 15385 Outputs.chunk15385)) (.one 15386
    Outputs.chunk15386)) (.fork 15388 (.fork 15387 (.one 15387 Outputs.chunk15387) (.one 15388 Outputs.chunk15388))
    (.one 15389 Outputs.chunk15389)))) (.fork 15800 (.fork 15392 (.fork 15391 (.fork 15390 (.one 15390
    Outputs.chunk15390) (.one 15391 Outputs.chunk15391)) (.one 15392 Outputs.chunk15392)) (.fork 15799 (.fork 15798
    (.one 15798 Outputs.chunk15798) (.one 15799 Outputs.chunk15799)) (.one 15800 Outputs.chunk15800))) (.fork 15803
    (.fork 15802 (.fork 15801 (.one 15801 Outputs.chunk15801) (.one 15802 Outputs.chunk15802)) (.one 15803
    Outputs.chunk15803)) (.fork 15805 (.fork 15804 (.one 15804 Outputs.chunk15804) (.one 15805 Outputs.chunk15805))
    (.one 15806 Outputs.chunk15806))))) (.fork 15818 (.fork 15812 (.fork 15809 (.fork 15808 (.fork 15807 (.one 15807
    Outputs.chunk15807) (.one 15808 Outputs.chunk15808)) (.one 15809 Outputs.chunk15809)) (.fork 15811 (.fork 15810
    (.one 15810 Outputs.chunk15810) (.one 15811 Outputs.chunk15811)) (.one 15812 Outputs.chunk15812))) (.fork 15815
    (.fork 15814 (.fork 15813 (.one 15813 Outputs.chunk15813) (.one 15814 Outputs.chunk15814)) (.one 15815
    Outputs.chunk15815)) (.fork 15817 (.fork 15816 (.one 15816 Outputs.chunk15816) (.one 15817 Outputs.chunk15817))
    (.one 15818 Outputs.chunk15818)))) (.fork 15824 (.fork 15821 (.fork 15820 (.fork 15819 (.one 15819
    Outputs.chunk15819) (.one 15820 Outputs.chunk15820)) (.one 15821 Outputs.chunk15821)) (.fork 15823 (.fork 15822
    (.one 15822 Outputs.chunk15822) (.one 15823 Outputs.chunk15823)) (.one 15824 Outputs.chunk15824))) (.fork 15827
    (.fork 15826 (.fork 15825 (.one 15825 Outputs.chunk15825) (.one 15826 Outputs.chunk15826)) (.one 15827
    Outputs.chunk15827)) (.fork 15829 (.fork 15828 (.one 15828 Outputs.chunk15828) (.one 15829 Outputs.chunk15829))
    (.one 15830 Outputs.chunk15830))))))
  cstart := ChunkTree.get (.fork 40 (.fork 39 (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 39
    CopyStarts.chunk00039)) (.one 40 CopyStarts.chunk00040)) (.fork 173 (.fork 41 (.one 41 CopyStarts.chunk00041)
    (.one 173 CopyStarts.chunk00173)) (.one 183 CopyStarts.chunk00183)))
  copy := ChunkTree.get (.fork 374 (.fork 357 (.fork 347 (.fork 342 (.fork 339 (.fork 329 (.one 329
    Copies.chunk00329) (.one 339 Copies.chunk00339)) (.fork 341 (.one 341 Copies.chunk00341) (.one 342
    Copies.chunk00342))) (.fork 346 (.fork 344 (.one 344 Copies.chunk00344) (.one 346 Copies.chunk00346)) (.one 347
    Copies.chunk00347))) (.fork 352 (.fork 350 (.fork 348 (.one 348 Copies.chunk00348) (.one 350 Copies.chunk00350))
    (.one 352 Copies.chunk00352)) (.fork 356 (.fork 354 (.one 354 Copies.chunk00354) (.one 356 Copies.chunk00356))
    (.one 357 Copies.chunk00357)))) (.fork 367 (.fork 362 (.fork 360 (.fork 358 (.one 358 Copies.chunk00358)
    (.one 360 Copies.chunk00360)) (.one 362 Copies.chunk00362)) (.fork 366 (.fork 364 (.one 364 Copies.chunk00364)
    (.one 366 Copies.chunk00366)) (.one 367 Copies.chunk00367))) (.fork 371 (.fork 370 (.fork 369 (.one 369
    Copies.chunk00369) (.one 370 Copies.chunk00370)) (.one 371 Copies.chunk00371)) (.fork 373 (.fork 372 (.one 372
    Copies.chunk00372) (.one 373 Copies.chunk00373)) (.one 374 Copies.chunk00374))))) (.fork 397 (.fork 385
    (.fork 378 (.fork 376 (.fork 375 (.one 375 Copies.chunk00375) (.one 376 Copies.chunk00376)) (.one 378
    Copies.chunk00378)) (.fork 383 (.fork 381 (.one 381 Copies.chunk00381) (.one 383 Copies.chunk00383)) (.one 385
    Copies.chunk00385))) (.fork 390 (.fork 388 (.fork 386 (.one 386 Copies.chunk00386) (.one 388 Copies.chunk00388))
    (.one 390 Copies.chunk00390)) (.fork 395 (.fork 393 (.one 393 Copies.chunk00393) (.one 395 Copies.chunk00395))
    (.one 397 Copies.chunk00397)))) (.fork 1130 (.fork 1120 (.fork 403 (.fork 400 (.one 400 Copies.chunk00400)
    (.one 403 Copies.chunk00403)) (.one 1120 Copies.chunk01120)) (.fork 1129 (.fork 1128 (.one 1128
    Copies.chunk01128) (.one 1129 Copies.chunk01129)) (.one 1130 Copies.chunk01130))) (.fork 1133 (.fork 1132
    (.fork 1131 (.one 1131 Copies.chunk01131) (.one 1132 Copies.chunk01132)) (.one 1133 Copies.chunk01133))
    (.fork 1135 (.fork 1134 (.one 1134 Copies.chunk01134) (.one 1135 Copies.chunk01135)) (.one 1136
    Copies.chunk01136))))))
  label := ChunkTree.get (.fork 30 (.fork 25 (.fork 23 (.fork 22 (.fork 21 (.one 21 Labels.chunk00021) (.one 22
    Labels.chunk00022)) (.one 23 Labels.chunk00023)) (.fork 24 (.one 24 Labels.chunk00024) (.one 25
    Labels.chunk00025))) (.fork 28 (.fork 27 (.fork 26 (.one 26 Labels.chunk00026) (.one 27 Labels.chunk00027))
    (.one 28 Labels.chunk00028)) (.fork 29 (.one 29 Labels.chunk00029) (.one 30 Labels.chunk00030)))) (.fork 35
    (.fork 33 (.fork 32 (.fork 31 (.one 31 Labels.chunk00031) (.one 32 Labels.chunk00032)) (.one 33
    Labels.chunk00033)) (.fork 34 (.one 34 Labels.chunk00034) (.one 35 Labels.chunk00035))) (.fork 37 (.fork 36
    (.one 36 Labels.chunk00036) (.one 37 Labels.chunk00037)) (.fork 38 (.one 38 Labels.chunk00038) (.one 39
    Labels.chunk00039)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 374784 to 374791. -/
theorem rows000 : run test 374784 8 = true := by decide +kernel
/-- Rows 374792 to 374799. -/
theorem rows001 : run test 374792 8 = true := by decide +kernel
/-- Rows 374800 to 374807. -/
theorem rows002 : run test 374800 8 = true := by decide +kernel
/-- Rows 374808 to 374815. -/
theorem rows003 : run test 374808 8 = true := by decide +kernel
/-- Rows 374816 to 374823. -/
theorem rows004 : run test 374816 8 = true := by decide +kernel
/-- Rows 374824 to 374831. -/
theorem rows005 : run test 374824 8 = true := by decide +kernel
/-- Rows 374832 to 374839. -/
theorem rows006 : run test 374832 8 = true := by decide +kernel
/-- Rows 374840 to 374847. -/
theorem rows007 : run test 374840 8 = true := by decide +kernel
/-- Rows 374848 to 374855. -/
theorem rows008 : run test 374848 8 = true := by decide +kernel
/-- Rows 374856 to 374863. -/
theorem rows009 : run test 374856 8 = true := by decide +kernel
/-- Rows 374864 to 374871. -/
theorem rows010 : run test 374864 8 = true := by decide +kernel
/-- Rows 374872 to 374879. -/
theorem rows011 : run test 374872 8 = true := by decide +kernel
/-- Rows 374880 to 374887. -/
theorem rows012 : run test 374880 8 = true := by decide +kernel
/-- Rows 374888 to 374895. -/
theorem rows013 : run test 374888 8 = true := by decide +kernel
/-- Rows 374896 to 374903. -/
theorem rows014 : run test 374896 8 = true := by decide +kernel
/-- Rows 374904 to 374911. -/
theorem rows015 : run test 374904 8 = true := by decide +kernel
/-- Rows 374912 to 374919. -/
theorem rows016 : run test 374912 8 = true := by decide +kernel
/-- Rows 374920 to 374927. -/
theorem rows017 : run test 374920 8 = true := by decide +kernel
/-- Rows 374928 to 374935. -/
theorem rows018 : run test 374928 8 = true := by decide +kernel
/-- Rows 374936 to 374943. -/
theorem rows019 : run test 374936 8 = true := by decide +kernel
/-- Rows 374944 to 374951. -/
theorem rows020 : run test 374944 8 = true := by decide +kernel
/-- Rows 374952 to 374959. -/
theorem rows021 : run test 374952 8 = true := by decide +kernel
/-- Rows 374960 to 374967. -/
theorem rows022 : run test 374960 8 = true := by decide +kernel
/-- Rows 374968 to 374975. -/
theorem rows023 : run test 374968 8 = true := by decide +kernel
/-- Rows 374976 to 374983. -/
theorem rows024 : run test 374976 8 = true := by decide +kernel
/-- Rows 374984 to 374991. -/
theorem rows025 : run test 374984 8 = true := by decide +kernel
/-- Rows 374992 to 374999. -/
theorem rows026 : run test 374992 8 = true := by decide +kernel
/-- Rows 375000 to 375007. -/
theorem rows027 : run test 375000 8 = true := by decide +kernel
/-- Rows 375008 to 375015. -/
theorem rows028 : run test 375008 8 = true := by decide +kernel
/-- Rows 375016 to 375023. -/
theorem rows029 : run test 375016 8 = true := by decide +kernel
/-- Rows 375024 to 375031. -/
theorem rows030 : run test 375024 8 = true := by decide +kernel
/-- Rows 375032 to 375039. -/
theorem rows031 : run test 375032 8 = true := by decide +kernel
/-- Rows 375040 to 375047. -/
theorem rows032 : run test 375040 8 = true := by decide +kernel
/-- Rows 375048 to 375055. -/
theorem rows033 : run test 375048 8 = true := by decide +kernel
/-- Rows 375056 to 375063. -/
theorem rows034 : run test 375056 8 = true := by decide +kernel
/-- Rows 375064 to 375071. -/
theorem rows035 : run test 375064 8 = true := by decide +kernel
/-- Rows 375072 to 375079. -/
theorem rows036 : run test 375072 8 = true := by decide +kernel
/-- Rows 375080 to 375087. -/
theorem rows037 : run test 375080 8 = true := by decide +kernel
/-- Rows 375088 to 375095. -/
theorem rows038 : run test 375088 8 = true := by decide +kernel
/-- Rows 375096 to 375103. -/
theorem rows039 : run test 375096 8 = true := by decide +kernel
/-- Rows 375104 to 375111. -/
theorem rows040 : run test 375104 8 = true := by decide +kernel
/-- Rows 375112 to 375119. -/
theorem rows041 : run test 375112 8 = true := by decide +kernel
/-- Rows 375120 to 375127. -/
theorem rows042 : run test 375120 8 = true := by decide +kernel
/-- Rows 375128 to 375135. -/
theorem rows043 : run test 375128 8 = true := by decide +kernel
/-- Rows 375136 to 375143. -/
theorem rows044 : run test 375136 8 = true := by decide +kernel
/-- Rows 375144 to 375151. -/
theorem rows045 : run test 375144 8 = true := by decide +kernel
/-- Rows 375152 to 375159. -/
theorem rows046 : run test 375152 8 = true := by decide +kernel
/-- Rows 375160 to 375167. -/
theorem rows047 : run test 375160 8 = true := by decide +kernel
/-- Rows 375168 to 375175. -/
theorem rows048 : run test 375168 8 = true := by decide +kernel
/-- Rows 375176 to 375183. -/
theorem rows049 : run test 375176 8 = true := by decide +kernel
/-- Rows 375184 to 375191. -/
theorem rows050 : run test 375184 8 = true := by decide +kernel
/-- Rows 375192 to 375199. -/
theorem rows051 : run test 375192 8 = true := by decide +kernel
/-- Rows 375200 to 375207. -/
theorem rows052 : run test 375200 8 = true := by decide +kernel
/-- Rows 375208 to 375215. -/
theorem rows053 : run test 375208 8 = true := by decide +kernel
/-- Rows 375216 to 375223. -/
theorem rows054 : run test 375216 8 = true := by decide +kernel
/-- Rows 375224 to 375231. -/
theorem rows055 : run test 375224 8 = true := by decide +kernel
/-- Rows 375232 to 375239. -/
theorem rows056 : run test 375232 8 = true := by decide +kernel
/-- Rows 375240 to 375247. -/
theorem rows057 : run test 375240 8 = true := by decide +kernel
/-- Rows 375248 to 375255. -/
theorem rows058 : run test 375248 8 = true := by decide +kernel
/-- Rows 375256 to 375263. -/
theorem rows059 : run test 375256 8 = true := by decide +kernel
/-- Rows 375264 to 375271. -/
theorem rows060 : run test 375264 8 = true := by decide +kernel
/-- Rows 375272 to 375279. -/
theorem rows061 : run test 375272 8 = true := by decide +kernel
/-- Rows 375280 to 375287. -/
theorem rows062 : run test 375280 8 = true := by decide +kernel
/-- Rows 375288 to 375295. -/
theorem rows063 : run test 375288 8 = true := by decide +kernel
/-- Rows 375296 to 375303. -/
theorem rows064 : run test 375296 8 = true := by decide +kernel
/-- Rows 375304 to 375311. -/
theorem rows065 : run test 375304 8 = true := by decide +kernel
/-- Rows 375312 to 375319. -/
theorem rows066 : run test 375312 8 = true := by decide +kernel
/-- Rows 375320 to 375327. -/
theorem rows067 : run test 375320 8 = true := by decide +kernel
/-- Rows 375328 to 375335. -/
theorem rows068 : run test 375328 8 = true := by decide +kernel
/-- Rows 375336 to 375343. -/
theorem rows069 : run test 375336 8 = true := by decide +kernel
/-- Rows 375344 to 375351. -/
theorem rows070 : run test 375344 8 = true := by decide +kernel
/-- Rows 375352 to 375359. -/
theorem rows071 : run test 375352 8 = true := by decide +kernel
/-- Rows 375360 to 375367. -/
theorem rows072 : run test 375360 8 = true := by decide +kernel
/-- Rows 375368 to 375375. -/
theorem rows073 : run test 375368 8 = true := by decide +kernel
/-- Rows 375376 to 375383. -/
theorem rows074 : run test 375376 8 = true := by decide +kernel
/-- Rows 375384 to 375391. -/
theorem rows075 : run test 375384 8 = true := by decide +kernel
/-- Rows 375392 to 375399. -/
theorem rows076 : run test 375392 8 = true := by decide +kernel
/-- Rows 375400 to 375407. -/
theorem rows077 : run test 375400 8 = true := by decide +kernel
/-- Rows 375408 to 375415. -/
theorem rows078 : run test 375408 8 = true := by decide +kernel
/-- Rows 375416 to 375423. -/
theorem rows079 : run test 375416 8 = true := by decide +kernel
/-- Rows 375424 to 375431. -/
theorem rows080 : run test 375424 8 = true := by decide +kernel
/-- Rows 375432 to 375439. -/
theorem rows081 : run test 375432 8 = true := by decide +kernel
/-- Rows 375440 to 375447. -/
theorem rows082 : run test 375440 8 = true := by decide +kernel
/-- Rows 375448 to 375455. -/
theorem rows083 : run test 375448 8 = true := by decide +kernel
/-- Rows 375456 to 375463. -/
theorem rows084 : run test 375456 8 = true := by decide +kernel
/-- Rows 375464 to 375471. -/
theorem rows085 : run test 375464 8 = true := by decide +kernel
/-- Rows 375472 to 375479. -/
theorem rows086 : run test 375472 8 = true := by decide +kernel
/-- Rows 375480 to 375487. -/
theorem rows087 : run test 375480 8 = true := by decide +kernel
/-- Rows 375488 to 375495. -/
theorem rows088 : run test 375488 8 = true := by decide +kernel
/-- Rows 375496 to 375503. -/
theorem rows089 : run test 375496 8 = true := by decide +kernel
/-- Rows 375504 to 375511. -/
theorem rows090 : run test 375504 8 = true := by decide +kernel
/-- Rows 375512 to 375519. -/
theorem rows091 : run test 375512 8 = true := by decide +kernel
/-- Rows 375520 to 375527. -/
theorem rows092 : run test 375520 8 = true := by decide +kernel
/-- Rows 375528 to 375535. -/
theorem rows093 : run test 375528 8 = true := by decide +kernel
/-- Rows 375536 to 375543. -/
theorem rows094 : run test 375536 8 = true := by decide +kernel
/-- Rows 375544 to 375551. -/
theorem rows095 : run test 375544 8 = true := by decide +kernel
/-- Rows 375552 to 375559. -/
theorem rows096 : run test 375552 8 = true := by decide +kernel
/-- Rows 375560 to 375567. -/
theorem rows097 : run test 375560 8 = true := by decide +kernel
/-- Rows 375568 to 375575. -/
theorem rows098 : run test 375568 8 = true := by decide +kernel
/-- Rows 375576 to 375583. -/
theorem rows099 : run test 375576 8 = true := by decide +kernel
/-- Rows 375584 to 375591. -/
theorem rows100 : run test 375584 8 = true := by decide +kernel
/-- Rows 375592 to 375599. -/
theorem rows101 : run test 375592 8 = true := by decide +kernel
/-- Rows 375600 to 375607. -/
theorem rows102 : run test 375600 8 = true := by decide +kernel
/-- Rows 375608 to 375615. -/
theorem rows103 : run test 375608 8 = true := by decide +kernel
/-- Rows 375616 to 375623. -/
theorem rows104 : run test 375616 8 = true := by decide +kernel
/-- Rows 375624 to 375631. -/
theorem rows105 : run test 375624 8 = true := by decide +kernel
/-- Rows 375632 to 375639. -/
theorem rows106 : run test 375632 8 = true := by decide +kernel
/-- Rows 375640 to 375647. -/
theorem rows107 : run test 375640 8 = true := by decide +kernel
/-- Rows 375648 to 375655. -/
theorem rows108 : run test 375648 8 = true := by decide +kernel
/-- Rows 375656 to 375663. -/
theorem rows109 : run test 375656 8 = true := by decide +kernel
/-- Rows 375664 to 375671. -/
theorem rows110 : run test 375664 8 = true := by decide +kernel
/-- Rows 375672 to 375679. -/
theorem rows111 : run test 375672 8 = true := by decide +kernel
/-- Rows 375680 to 375687. -/
theorem rows112 : run test 375680 8 = true := by decide +kernel
/-- Rows 375688 to 375695. -/
theorem rows113 : run test 375688 8 = true := by decide +kernel
/-- Rows 375696 to 375703. -/
theorem rows114 : run test 375696 8 = true := by decide +kernel
/-- Rows 375704 to 375711. -/
theorem rows115 : run test 375704 8 = true := by decide +kernel
/-- Rows 375712 to 375719. -/
theorem rows116 : run test 375712 8 = true := by decide +kernel
/-- Rows 375720 to 375727. -/
theorem rows117 : run test 375720 8 = true := by decide +kernel
/-- Rows 375728 to 375735. -/
theorem rows118 : run test 375728 8 = true := by decide +kernel
/-- Rows 375736 to 375743. -/
theorem rows119 : run test 375736 8 = true := by decide +kernel
/-- Rows 375744 to 375751. -/
theorem rows120 : run test 375744 8 = true := by decide +kernel
/-- Rows 375752 to 375759. -/
theorem rows121 : run test 375752 8 = true := by decide +kernel
/-- Rows 375760 to 375767. -/
theorem rows122 : run test 375760 8 = true := by decide +kernel
/-- Rows 375768 to 375775. -/
theorem rows123 : run test 375768 8 = true := by decide +kernel
/-- Rows 375776 to 375783. -/
theorem rows124 : run test 375776 8 = true := by decide +kernel
/-- Rows 375784 to 375791. -/
theorem rows125 : run test 375784 8 = true := by decide +kernel
/-- Rows 375792 to 375799. -/
theorem rows126 : run test 375792 8 = true := by decide +kernel
/-- Rows 375800 to 375807. -/
theorem rows127 : run test 375800 8 = true := by decide +kernel

/-- Rows 374784 to 374911 pass. -/
theorem upto0016 : Upto test 374784 128 :=
  Upto.nil (p := test) (a := 374784) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 374784 to 375039 pass. -/
theorem upto0032 : Upto test 374784 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 374784 to 375167 pass. -/
theorem upto0048 : Upto test 374784 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 374784 to 375295 pass. -/
theorem upto0064 : Upto test 374784 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 374784 to 375423 pass. -/
theorem upto0080 : Upto test 374784 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 374784 to 375551 pass. -/
theorem upto0096 : Upto test 374784 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 374784 to 375679 pass. -/
theorem upto0112 : Upto test 374784 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 374784 to 375807 pass. -/
theorem rows : Upto test 374784 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part366

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part197
import Growth1324.Upper.Data.Rows.Outputs.Part202
import Growth1324.Upper.Data.Rows.Outputs.Part203

/-! Rows 375808 to 376831 of the row test, window 367 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part367` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part367
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[337,339,341,354,356,358,359,360,362,363,365,367,381,384,385,387,388,
    390,397,398,402,403,404,405,406,1391,1392,1393,1394,1395,1467,1468,1469,1470,1471],[367],[48,173,174,183,184],
    [5326,15392,15393,15394,15396,15397,15398,15399,15400,15401,15402,15403,15404,15405,15406,15407,15408,15409,15410,
    15830,15831,15832,15833,15834,15835,15836,15837,15838,15839,15840,15841,15842,15843,15844,15845,15846,15847,15848,
    15849,15850,15851,15852,15853,15854,15855,15856,15857,15858,15859],[42,44,45,47,48,49,50,174,183,184],[405,408,
    409,411,412,413,417,419,421,422,423,424,425,426,427,428,429,430,431,432,434,435,436,437,438,439,440,441,442,446,
    448,450,452,454,456,457,458,459,460,461,462,463,464,465,467,468,469,471,1120,1136,1137,1138,1139,1140,1141,1142],
    [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 390 (.fork 362 (.fork 356 (.fork 341 (.fork 339 (.fork 337 (.one 337 Edges.chunk00337)
    (.one 339 Edges.chunk00339)) (.one 341 Edges.chunk00341)) (.fork 354 (.one 354 Edges.chunk00354) (.one 356
    Edges.chunk00356))) (.fork 359 (.fork 358 (.one 358 Edges.chunk00358) (.one 359 Edges.chunk00359)) (.fork 360
    (.one 360 Edges.chunk00360) (.one 362 Edges.chunk00362)))) (.fork 384 (.fork 367 (.fork 365 (.fork 363 (.one 363
    Edges.chunk00363) (.one 365 Edges.chunk00365)) (.one 367 Edges.chunk00367)) (.fork 381 (.one 381
    Edges.chunk00381) (.one 384 Edges.chunk00384))) (.fork 387 (.fork 385 (.one 385 Edges.chunk00385) (.one 387
    Edges.chunk00387)) (.fork 388 (.one 388 Edges.chunk00388) (.one 390 Edges.chunk00390))))) (.fork 1392 (.fork 404
    (.fork 402 (.fork 398 (.fork 397 (.one 397 Edges.chunk00397) (.one 398 Edges.chunk00398)) (.one 402
    Edges.chunk00402)) (.fork 403 (.one 403 Edges.chunk00403) (.one 404 Edges.chunk00404))) (.fork 406 (.fork 405
    (.one 405 Edges.chunk00405) (.one 406 Edges.chunk00406)) (.fork 1391 (.one 1391 Edges.chunk01391) (.one 1392
    Edges.chunk01392)))) (.fork 1467 (.fork 1394 (.fork 1393 (.one 1393 Edges.chunk01393) (.one 1394
    Edges.chunk01394)) (.fork 1395 (.one 1395 Edges.chunk01395) (.one 1467 Edges.chunk01467))) (.fork 1469
    (.fork 1468 (.one 1468 Edges.chunk01468) (.one 1469 Edges.chunk01469)) (.fork 1470 (.one 1470 Edges.chunk01470)
    (.one 1471 Edges.chunk01471))))))
  gauge := ChunkTree.get (.one 367 Gauges.chunk00367)
  start := ChunkTree.get (.fork 174 (.fork 173 (.fork 48 (.one 48 OutputStarts.chunk00048) (.one 173
    OutputStarts.chunk00173)) (.one 174 OutputStarts.chunk00174)) (.fork 183 (.one 183 OutputStarts.chunk00183)
    (.one 184 OutputStarts.chunk00184)))
  out := ChunkTree.get (.fork 15835 (.fork 15404 (.fork 15398 (.fork 15394 (.fork 15392 (.fork 5326 (.one 5326
    Outputs.chunk05326) (.one 15392 Outputs.chunk15392)) (.fork 15393 (.one 15393 Outputs.chunk15393) (.one 15394
    Outputs.chunk15394))) (.fork 15397 (.fork 15396 (.one 15396 Outputs.chunk15396) (.one 15397 Outputs.chunk15397))
    (.one 15398 Outputs.chunk15398))) (.fork 15401 (.fork 15400 (.fork 15399 (.one 15399 Outputs.chunk15399)
    (.one 15400 Outputs.chunk15400)) (.one 15401 Outputs.chunk15401)) (.fork 15403 (.fork 15402 (.one 15402
    Outputs.chunk15402) (.one 15403 Outputs.chunk15403)) (.one 15404 Outputs.chunk15404)))) (.fork 15410 (.fork 15407
    (.fork 15406 (.fork 15405 (.one 15405 Outputs.chunk15405) (.one 15406 Outputs.chunk15406)) (.one 15407
    Outputs.chunk15407)) (.fork 15409 (.fork 15408 (.one 15408 Outputs.chunk15408) (.one 15409 Outputs.chunk15409))
    (.one 15410 Outputs.chunk15410))) (.fork 15832 (.fork 15831 (.fork 15830 (.one 15830 Outputs.chunk15830)
    (.one 15831 Outputs.chunk15831)) (.one 15832 Outputs.chunk15832)) (.fork 15834 (.fork 15833 (.one 15833
    Outputs.chunk15833) (.one 15834 Outputs.chunk15834)) (.one 15835 Outputs.chunk15835))))) (.fork 15847
    (.fork 15841 (.fork 15838 (.fork 15837 (.fork 15836 (.one 15836 Outputs.chunk15836) (.one 15837
    Outputs.chunk15837)) (.one 15838 Outputs.chunk15838)) (.fork 15840 (.fork 15839 (.one 15839 Outputs.chunk15839)
    (.one 15840 Outputs.chunk15840)) (.one 15841 Outputs.chunk15841))) (.fork 15844 (.fork 15843 (.fork 15842
    (.one 15842 Outputs.chunk15842) (.one 15843 Outputs.chunk15843)) (.one 15844 Outputs.chunk15844)) (.fork 15846
    (.fork 15845 (.one 15845 Outputs.chunk15845) (.one 15846 Outputs.chunk15846)) (.one 15847 Outputs.chunk15847))))
    (.fork 15853 (.fork 15850 (.fork 15849 (.fork 15848 (.one 15848 Outputs.chunk15848) (.one 15849
    Outputs.chunk15849)) (.one 15850 Outputs.chunk15850)) (.fork 15852 (.fork 15851 (.one 15851 Outputs.chunk15851)
    (.one 15852 Outputs.chunk15852)) (.one 15853 Outputs.chunk15853))) (.fork 15856 (.fork 15855 (.fork 15854
    (.one 15854 Outputs.chunk15854) (.one 15855 Outputs.chunk15855)) (.one 15856 Outputs.chunk15856)) (.fork 15858
    (.fork 15857 (.one 15857 Outputs.chunk15857) (.one 15858 Outputs.chunk15858)) (.one 15859 Outputs.chunk15859))))))
  cstart := ChunkTree.get (.fork 48 (.fork 45 (.fork 44 (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 44
    CopyStarts.chunk00044)) (.one 45 CopyStarts.chunk00045)) (.fork 47 (.one 47 CopyStarts.chunk00047) (.one 48
    CopyStarts.chunk00048))) (.fork 174 (.fork 50 (.fork 49 (.one 49 CopyStarts.chunk00049) (.one 50
    CopyStarts.chunk00050)) (.one 174 CopyStarts.chunk00174)) (.fork 183 (.one 183 CopyStarts.chunk00183) (.one 184
    CopyStarts.chunk00184))))
  copy := ChunkTree.get (.fork 441 (.fork 426 (.fork 417 (.fork 411 (.fork 408 (.fork 405 (.one 405
    Copies.chunk00405) (.one 408 Copies.chunk00408)) (.fork 409 (.one 409 Copies.chunk00409) (.one 411
    Copies.chunk00411))) (.fork 413 (.fork 412 (.one 412 Copies.chunk00412) (.one 413 Copies.chunk00413)) (.one 417
    Copies.chunk00417))) (.fork 423 (.fork 421 (.fork 419 (.one 419 Copies.chunk00419) (.one 421 Copies.chunk00421))
    (.fork 422 (.one 422 Copies.chunk00422) (.one 423 Copies.chunk00423))) (.fork 425 (.fork 424 (.one 424
    Copies.chunk00424) (.one 425 Copies.chunk00425)) (.one 426 Copies.chunk00426)))) (.fork 434 (.fork 430 (.fork 428
    (.fork 427 (.one 427 Copies.chunk00427) (.one 428 Copies.chunk00428)) (.fork 429 (.one 429 Copies.chunk00429)
    (.one 430 Copies.chunk00430))) (.fork 432 (.fork 431 (.one 431 Copies.chunk00431) (.one 432 Copies.chunk00432))
    (.one 434 Copies.chunk00434))) (.fork 438 (.fork 436 (.fork 435 (.one 435 Copies.chunk00435) (.one 436
    Copies.chunk00436)) (.fork 437 (.one 437 Copies.chunk00437) (.one 438 Copies.chunk00438))) (.fork 440 (.fork 439
    (.one 439 Copies.chunk00439) (.one 440 Copies.chunk00440)) (.one 441 Copies.chunk00441))))) (.fork 463 (.fork 456
    (.fork 450 (.fork 446 (.fork 442 (.one 442 Copies.chunk00442) (.one 446 Copies.chunk00446)) (.fork 448 (.one 448
    Copies.chunk00448) (.one 450 Copies.chunk00450))) (.fork 454 (.fork 452 (.one 452 Copies.chunk00452) (.one 454
    Copies.chunk00454)) (.one 456 Copies.chunk00456))) (.fork 460 (.fork 458 (.fork 457 (.one 457 Copies.chunk00457)
    (.one 458 Copies.chunk00458)) (.fork 459 (.one 459 Copies.chunk00459) (.one 460 Copies.chunk00460))) (.fork 462
    (.fork 461 (.one 461 Copies.chunk00461) (.one 462 Copies.chunk00462)) (.one 463 Copies.chunk00463)))) (.fork 1120
    (.fork 468 (.fork 465 (.fork 464 (.one 464 Copies.chunk00464) (.one 465 Copies.chunk00465)) (.fork 467 (.one 467
    Copies.chunk00467) (.one 468 Copies.chunk00468))) (.fork 471 (.fork 469 (.one 469 Copies.chunk00469) (.one 471
    Copies.chunk00471)) (.one 1120 Copies.chunk01120))) (.fork 1139 (.fork 1137 (.fork 1136 (.one 1136
    Copies.chunk01136) (.one 1137 Copies.chunk01137)) (.fork 1138 (.one 1138 Copies.chunk01138) (.one 1139
    Copies.chunk01139))) (.fork 1141 (.fork 1140 (.one 1140 Copies.chunk01140) (.one 1141 Copies.chunk01141))
    (.one 1142 Copies.chunk01142))))))
  label := ChunkTree.get (.fork 47 (.fork 43 (.fork 41 (.fork 40 (.one 40 Labels.chunk00040) (.one 41
    Labels.chunk00041)) (.fork 42 (.one 42 Labels.chunk00042) (.one 43 Labels.chunk00043))) (.fork 45 (.fork 44
    (.one 44 Labels.chunk00044) (.one 45 Labels.chunk00045)) (.fork 46 (.one 46 Labels.chunk00046) (.one 47
    Labels.chunk00047)))) (.fork 51 (.fork 49 (.fork 48 (.one 48 Labels.chunk00048) (.one 49 Labels.chunk00049))
    (.fork 50 (.one 50 Labels.chunk00050) (.one 51 Labels.chunk00051))) (.fork 53 (.fork 52 (.one 52
    Labels.chunk00052) (.one 53 Labels.chunk00053)) (.fork 54 (.one 54 Labels.chunk00054) (.one 55
    Labels.chunk00055)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 375808 to 375815. -/
theorem rows000 : run test 375808 8 = true := by decide +kernel
/-- Rows 375816 to 375823. -/
theorem rows001 : run test 375816 8 = true := by decide +kernel
/-- Rows 375824 to 375831. -/
theorem rows002 : run test 375824 8 = true := by decide +kernel
/-- Rows 375832 to 375839. -/
theorem rows003 : run test 375832 8 = true := by decide +kernel
/-- Rows 375840 to 375847. -/
theorem rows004 : run test 375840 8 = true := by decide +kernel
/-- Rows 375848 to 375855. -/
theorem rows005 : run test 375848 8 = true := by decide +kernel
/-- Rows 375856 to 375863. -/
theorem rows006 : run test 375856 8 = true := by decide +kernel
/-- Rows 375864 to 375871. -/
theorem rows007 : run test 375864 8 = true := by decide +kernel
/-- Rows 375872 to 375879. -/
theorem rows008 : run test 375872 8 = true := by decide +kernel
/-- Rows 375880 to 375887. -/
theorem rows009 : run test 375880 8 = true := by decide +kernel
/-- Rows 375888 to 375895. -/
theorem rows010 : run test 375888 8 = true := by decide +kernel
/-- Rows 375896 to 375903. -/
theorem rows011 : run test 375896 8 = true := by decide +kernel
/-- Rows 375904 to 375911. -/
theorem rows012 : run test 375904 8 = true := by decide +kernel
/-- Rows 375912 to 375919. -/
theorem rows013 : run test 375912 8 = true := by decide +kernel
/-- Rows 375920 to 375927. -/
theorem rows014 : run test 375920 8 = true := by decide +kernel
/-- Rows 375928 to 375935. -/
theorem rows015 : run test 375928 8 = true := by decide +kernel
/-- Rows 375936 to 375943. -/
theorem rows016 : run test 375936 8 = true := by decide +kernel
/-- Rows 375944 to 375951. -/
theorem rows017 : run test 375944 8 = true := by decide +kernel
/-- Rows 375952 to 375959. -/
theorem rows018 : run test 375952 8 = true := by decide +kernel
/-- Rows 375960 to 375967. -/
theorem rows019 : run test 375960 8 = true := by decide +kernel
/-- Rows 375968 to 375975. -/
theorem rows020 : run test 375968 8 = true := by decide +kernel
/-- Rows 375976 to 375983. -/
theorem rows021 : run test 375976 8 = true := by decide +kernel
/-- Rows 375984 to 375991. -/
theorem rows022 : run test 375984 8 = true := by decide +kernel
/-- Rows 375992 to 375999. -/
theorem rows023 : run test 375992 8 = true := by decide +kernel
/-- Rows 376000 to 376007. -/
theorem rows024 : run test 376000 8 = true := by decide +kernel
/-- Rows 376008 to 376015. -/
theorem rows025 : run test 376008 8 = true := by decide +kernel
/-- Rows 376016 to 376023. -/
theorem rows026 : run test 376016 8 = true := by decide +kernel
/-- Rows 376024 to 376031. -/
theorem rows027 : run test 376024 8 = true := by decide +kernel
/-- Rows 376032 to 376039. -/
theorem rows028 : run test 376032 8 = true := by decide +kernel
/-- Rows 376040 to 376047. -/
theorem rows029 : run test 376040 8 = true := by decide +kernel
/-- Rows 376048 to 376055. -/
theorem rows030 : run test 376048 8 = true := by decide +kernel
/-- Rows 376056 to 376063. -/
theorem rows031 : run test 376056 8 = true := by decide +kernel
/-- Rows 376064 to 376071. -/
theorem rows032 : run test 376064 8 = true := by decide +kernel
/-- Rows 376072 to 376079. -/
theorem rows033 : run test 376072 8 = true := by decide +kernel
/-- Rows 376080 to 376087. -/
theorem rows034 : run test 376080 8 = true := by decide +kernel
/-- Rows 376088 to 376095. -/
theorem rows035 : run test 376088 8 = true := by decide +kernel
/-- Rows 376096 to 376103. -/
theorem rows036 : run test 376096 8 = true := by decide +kernel
/-- Rows 376104 to 376111. -/
theorem rows037 : run test 376104 8 = true := by decide +kernel
/-- Rows 376112 to 376119. -/
theorem rows038 : run test 376112 8 = true := by decide +kernel
/-- Rows 376120 to 376127. -/
theorem rows039 : run test 376120 8 = true := by decide +kernel
/-- Rows 376128 to 376135. -/
theorem rows040 : run test 376128 8 = true := by decide +kernel
/-- Rows 376136 to 376143. -/
theorem rows041 : run test 376136 8 = true := by decide +kernel
/-- Rows 376144 to 376151. -/
theorem rows042 : run test 376144 8 = true := by decide +kernel
/-- Rows 376152 to 376159. -/
theorem rows043 : run test 376152 8 = true := by decide +kernel
/-- Rows 376160 to 376167. -/
theorem rows044 : run test 376160 8 = true := by decide +kernel
/-- Rows 376168 to 376175. -/
theorem rows045 : run test 376168 8 = true := by decide +kernel
/-- Rows 376176 to 376183. -/
theorem rows046 : run test 376176 8 = true := by decide +kernel
/-- Rows 376184 to 376191. -/
theorem rows047 : run test 376184 8 = true := by decide +kernel
/-- Rows 376192 to 376199. -/
theorem rows048 : run test 376192 8 = true := by decide +kernel
/-- Rows 376200 to 376207. -/
theorem rows049 : run test 376200 8 = true := by decide +kernel
/-- Rows 376208 to 376215. -/
theorem rows050 : run test 376208 8 = true := by decide +kernel
/-- Rows 376216 to 376223. -/
theorem rows051 : run test 376216 8 = true := by decide +kernel
/-- Rows 376224 to 376231. -/
theorem rows052 : run test 376224 8 = true := by decide +kernel
/-- Rows 376232 to 376239. -/
theorem rows053 : run test 376232 8 = true := by decide +kernel
/-- Rows 376240 to 376247. -/
theorem rows054 : run test 376240 8 = true := by decide +kernel
/-- Rows 376248 to 376255. -/
theorem rows055 : run test 376248 8 = true := by decide +kernel
/-- Rows 376256 to 376263. -/
theorem rows056 : run test 376256 8 = true := by decide +kernel
/-- Rows 376264 to 376271. -/
theorem rows057 : run test 376264 8 = true := by decide +kernel
/-- Rows 376272 to 376279. -/
theorem rows058 : run test 376272 8 = true := by decide +kernel
/-- Rows 376280 to 376287. -/
theorem rows059 : run test 376280 8 = true := by decide +kernel
/-- Rows 376288 to 376295. -/
theorem rows060 : run test 376288 8 = true := by decide +kernel
/-- Rows 376296 to 376303. -/
theorem rows061 : run test 376296 8 = true := by decide +kernel
/-- Rows 376304 to 376311. -/
theorem rows062 : run test 376304 8 = true := by decide +kernel
/-- Rows 376312 to 376319. -/
theorem rows063 : run test 376312 8 = true := by decide +kernel
/-- Rows 376320 to 376327. -/
theorem rows064 : run test 376320 8 = true := by decide +kernel
/-- Rows 376328 to 376335. -/
theorem rows065 : run test 376328 8 = true := by decide +kernel
/-- Rows 376336 to 376343. -/
theorem rows066 : run test 376336 8 = true := by decide +kernel
/-- Rows 376344 to 376351. -/
theorem rows067 : run test 376344 8 = true := by decide +kernel
/-- Rows 376352 to 376359. -/
theorem rows068 : run test 376352 8 = true := by decide +kernel
/-- Rows 376360 to 376367. -/
theorem rows069 : run test 376360 8 = true := by decide +kernel
/-- Rows 376368 to 376375. -/
theorem rows070 : run test 376368 8 = true := by decide +kernel
/-- Rows 376376 to 376383. -/
theorem rows071 : run test 376376 8 = true := by decide +kernel
/-- Rows 376384 to 376391. -/
theorem rows072 : run test 376384 8 = true := by decide +kernel
/-- Rows 376392 to 376399. -/
theorem rows073 : run test 376392 8 = true := by decide +kernel
/-- Rows 376400 to 376407. -/
theorem rows074 : run test 376400 8 = true := by decide +kernel
/-- Rows 376408 to 376415. -/
theorem rows075 : run test 376408 8 = true := by decide +kernel
/-- Rows 376416 to 376423. -/
theorem rows076 : run test 376416 8 = true := by decide +kernel
/-- Rows 376424 to 376431. -/
theorem rows077 : run test 376424 8 = true := by decide +kernel
/-- Rows 376432 to 376439. -/
theorem rows078 : run test 376432 8 = true := by decide +kernel
/-- Rows 376440 to 376447. -/
theorem rows079 : run test 376440 8 = true := by decide +kernel
/-- Rows 376448 to 376455. -/
theorem rows080 : run test 376448 8 = true := by decide +kernel
/-- Rows 376456 to 376463. -/
theorem rows081 : run test 376456 8 = true := by decide +kernel
/-- Rows 376464 to 376471. -/
theorem rows082 : run test 376464 8 = true := by decide +kernel
/-- Rows 376472 to 376479. -/
theorem rows083 : run test 376472 8 = true := by decide +kernel
/-- Rows 376480 to 376487. -/
theorem rows084 : run test 376480 8 = true := by decide +kernel
/-- Rows 376488 to 376495. -/
theorem rows085 : run test 376488 8 = true := by decide +kernel
/-- Rows 376496 to 376503. -/
theorem rows086 : run test 376496 8 = true := by decide +kernel
/-- Rows 376504 to 376511. -/
theorem rows087 : run test 376504 8 = true := by decide +kernel
/-- Rows 376512 to 376519. -/
theorem rows088 : run test 376512 8 = true := by decide +kernel
/-- Rows 376520 to 376527. -/
theorem rows089 : run test 376520 8 = true := by decide +kernel
/-- Rows 376528 to 376535. -/
theorem rows090 : run test 376528 8 = true := by decide +kernel
/-- Rows 376536 to 376543. -/
theorem rows091 : run test 376536 8 = true := by decide +kernel
/-- Rows 376544 to 376551. -/
theorem rows092 : run test 376544 8 = true := by decide +kernel
/-- Rows 376552 to 376559. -/
theorem rows093 : run test 376552 8 = true := by decide +kernel
/-- Rows 376560 to 376567. -/
theorem rows094 : run test 376560 8 = true := by decide +kernel
/-- Rows 376568 to 376575. -/
theorem rows095 : run test 376568 8 = true := by decide +kernel
/-- Rows 376576 to 376583. -/
theorem rows096 : run test 376576 8 = true := by decide +kernel
/-- Rows 376584 to 376591. -/
theorem rows097 : run test 376584 8 = true := by decide +kernel
/-- Rows 376592 to 376599. -/
theorem rows098 : run test 376592 8 = true := by decide +kernel
/-- Rows 376600 to 376607. -/
theorem rows099 : run test 376600 8 = true := by decide +kernel
/-- Rows 376608 to 376615. -/
theorem rows100 : run test 376608 8 = true := by decide +kernel
/-- Rows 376616 to 376623. -/
theorem rows101 : run test 376616 8 = true := by decide +kernel
/-- Rows 376624 to 376631. -/
theorem rows102 : run test 376624 8 = true := by decide +kernel
/-- Rows 376632 to 376639. -/
theorem rows103 : run test 376632 8 = true := by decide +kernel
/-- Rows 376640 to 376647. -/
theorem rows104 : run test 376640 8 = true := by decide +kernel
/-- Rows 376648 to 376655. -/
theorem rows105 : run test 376648 8 = true := by decide +kernel
/-- Rows 376656 to 376663. -/
theorem rows106 : run test 376656 8 = true := by decide +kernel
/-- Rows 376664 to 376671. -/
theorem rows107 : run test 376664 8 = true := by decide +kernel
/-- Rows 376672 to 376679. -/
theorem rows108 : run test 376672 8 = true := by decide +kernel
/-- Rows 376680 to 376687. -/
theorem rows109 : run test 376680 8 = true := by decide +kernel
/-- Rows 376688 to 376695. -/
theorem rows110 : run test 376688 8 = true := by decide +kernel
/-- Rows 376696 to 376703. -/
theorem rows111 : run test 376696 8 = true := by decide +kernel
/-- Rows 376704 to 376711. -/
theorem rows112 : run test 376704 8 = true := by decide +kernel
/-- Rows 376712 to 376719. -/
theorem rows113 : run test 376712 8 = true := by decide +kernel
/-- Rows 376720 to 376727. -/
theorem rows114 : run test 376720 8 = true := by decide +kernel
/-- Rows 376728 to 376735. -/
theorem rows115 : run test 376728 8 = true := by decide +kernel
/-- Rows 376736 to 376743. -/
theorem rows116 : run test 376736 8 = true := by decide +kernel
/-- Rows 376744 to 376751. -/
theorem rows117 : run test 376744 8 = true := by decide +kernel
/-- Rows 376752 to 376759. -/
theorem rows118 : run test 376752 8 = true := by decide +kernel
/-- Rows 376760 to 376767. -/
theorem rows119 : run test 376760 8 = true := by decide +kernel
/-- Rows 376768 to 376775. -/
theorem rows120 : run test 376768 8 = true := by decide +kernel
/-- Rows 376776 to 376783. -/
theorem rows121 : run test 376776 8 = true := by decide +kernel
/-- Rows 376784 to 376791. -/
theorem rows122 : run test 376784 8 = true := by decide +kernel
/-- Rows 376792 to 376799. -/
theorem rows123 : run test 376792 8 = true := by decide +kernel
/-- Rows 376800 to 376807. -/
theorem rows124 : run test 376800 8 = true := by decide +kernel
/-- Rows 376808 to 376815. -/
theorem rows125 : run test 376808 8 = true := by decide +kernel
/-- Rows 376816 to 376823. -/
theorem rows126 : run test 376816 8 = true := by decide +kernel
/-- Rows 376824 to 376831. -/
theorem rows127 : run test 376824 8 = true := by decide +kernel

/-- Rows 375808 to 375935 pass. -/
theorem upto0016 : Upto test 375808 128 :=
  Upto.nil (p := test) (a := 375808) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 375808 to 376063 pass. -/
theorem upto0032 : Upto test 375808 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 375808 to 376191 pass. -/
theorem upto0048 : Upto test 375808 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 375808 to 376319 pass. -/
theorem upto0064 : Upto test 375808 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 375808 to 376447 pass. -/
theorem upto0080 : Upto test 375808 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 375808 to 376575 pass. -/
theorem upto0096 : Upto test 375808 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 375808 to 376703 pass. -/
theorem upto0112 : Upto test 375808 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 375808 to 376831 pass. -/
theorem rows : Upto test 375808 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part367

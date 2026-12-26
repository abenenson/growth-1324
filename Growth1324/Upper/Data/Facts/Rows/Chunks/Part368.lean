import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part082
import Growth1324.Upper.Data.Rows.Outputs.Part197
import Growth1324.Upper.Data.Rows.Outputs.Part203

/-! Rows 376832 to 377855 of the row test, window 368 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part368` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part368
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[406,407,408,410,411,413,414,415,416,417,418,420,421,423,424,425,428,
    429,431,433,447,450,451,453,454,456,463,464,467,468,469,1395,1396,1397,1398,1471,1472,1473,1474,1475],[368],[51,
    56,174,183,184],[5659,6434,15410,15411,15412,15413,15414,15415,15416,15417,15418,15419,15420,15421,15422,15423,
    15424,15425,15426,15427,15428,15429,15430,15431,15859,15860,15861,15862,15863,15864,15865,15866,15867,15868,15869,
    15870,15871,15872,15873,15874,15875,15876,15877,15878,15879,15880,15881,15882,15883,15884,15885,15886,15887],[50,
    51,52,53,54,55,56,57,58,174,183,184],[472,473,474,475,476,477,478,479,480,482,483,485,486,487,488,490,491,492,493,
    494,495,496,497,498,499,500,501,502,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,520,522,523,524,
    525,526,527,528,529,532,533,534,536,537,538,1120,1142,1143,1144,1145,1146,1147,1148],[55,56,57,58,59,60,61,62,63,
    64,65,66,67],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 433 (.fork 417 (.fork 411 (.fork 408 (.fork 407 (.fork 406 (.one 406 Edges.chunk00406)
    (.one 407 Edges.chunk00407)) (.one 408 Edges.chunk00408)) (.fork 410 (.one 410 Edges.chunk00410) (.one 411
    Edges.chunk00411))) (.fork 415 (.fork 414 (.fork 413 (.one 413 Edges.chunk00413) (.one 414 Edges.chunk00414))
    (.one 415 Edges.chunk00415)) (.fork 416 (.one 416 Edges.chunk00416) (.one 417 Edges.chunk00417)))) (.fork 424
    (.fork 421 (.fork 420 (.fork 418 (.one 418 Edges.chunk00418) (.one 420 Edges.chunk00420)) (.one 421
    Edges.chunk00421)) (.fork 423 (.one 423 Edges.chunk00423) (.one 424 Edges.chunk00424))) (.fork 429 (.fork 428
    (.fork 425 (.one 425 Edges.chunk00425) (.one 428 Edges.chunk00428)) (.one 429 Edges.chunk00429)) (.fork 431
    (.one 431 Edges.chunk00431) (.one 433 Edges.chunk00433))))) (.fork 468 (.fork 454 (.fork 451 (.fork 450
    (.fork 447 (.one 447 Edges.chunk00447) (.one 450 Edges.chunk00450)) (.one 451 Edges.chunk00451)) (.fork 453
    (.one 453 Edges.chunk00453) (.one 454 Edges.chunk00454))) (.fork 464 (.fork 463 (.fork 456 (.one 456
    Edges.chunk00456) (.one 463 Edges.chunk00463)) (.one 464 Edges.chunk00464)) (.fork 467 (.one 467
    Edges.chunk00467) (.one 468 Edges.chunk00468)))) (.fork 1398 (.fork 1396 (.fork 1395 (.fork 469 (.one 469
    Edges.chunk00469) (.one 1395 Edges.chunk01395)) (.one 1396 Edges.chunk01396)) (.fork 1397 (.one 1397
    Edges.chunk01397) (.one 1398 Edges.chunk01398))) (.fork 1473 (.fork 1472 (.fork 1471 (.one 1471 Edges.chunk01471)
    (.one 1472 Edges.chunk01472)) (.one 1473 Edges.chunk01473)) (.fork 1474 (.one 1474 Edges.chunk01474) (.one 1475
    Edges.chunk01475))))))
  gauge := ChunkTree.get (.one 368 Gauges.chunk00368)
  start := ChunkTree.get (.fork 174 (.fork 56 (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 56
    OutputStarts.chunk00056)) (.one 174 OutputStarts.chunk00174)) (.fork 183 (.one 183 OutputStarts.chunk00183)
    (.one 184 OutputStarts.chunk00184)))
  out := ChunkTree.get (.fork 15861 (.fork 15421 (.fork 15414 (.fork 15411 (.fork 6434 (.fork 5659 (.one 5659
    Outputs.chunk05659) (.one 6434 Outputs.chunk06434)) (.fork 15410 (.one 15410 Outputs.chunk15410) (.one 15411
    Outputs.chunk15411))) (.fork 15413 (.fork 15412 (.one 15412 Outputs.chunk15412) (.one 15413 Outputs.chunk15413))
    (.one 15414 Outputs.chunk15414))) (.fork 15418 (.fork 15416 (.fork 15415 (.one 15415 Outputs.chunk15415)
    (.one 15416 Outputs.chunk15416)) (.fork 15417 (.one 15417 Outputs.chunk15417) (.one 15418 Outputs.chunk15418)))
    (.fork 15420 (.fork 15419 (.one 15419 Outputs.chunk15419) (.one 15420 Outputs.chunk15420)) (.one 15421
    Outputs.chunk15421)))) (.fork 15428 (.fork 15425 (.fork 15423 (.fork 15422 (.one 15422 Outputs.chunk15422)
    (.one 15423 Outputs.chunk15423)) (.fork 15424 (.one 15424 Outputs.chunk15424) (.one 15425 Outputs.chunk15425)))
    (.fork 15427 (.fork 15426 (.one 15426 Outputs.chunk15426) (.one 15427 Outputs.chunk15427)) (.one 15428
    Outputs.chunk15428))) (.fork 15431 (.fork 15430 (.fork 15429 (.one 15429 Outputs.chunk15429) (.one 15430
    Outputs.chunk15430)) (.one 15431 Outputs.chunk15431)) (.fork 15860 (.fork 15859 (.one 15859 Outputs.chunk15859)
    (.one 15860 Outputs.chunk15860)) (.one 15861 Outputs.chunk15861))))) (.fork 15874 (.fork 15868 (.fork 15865
    (.fork 15863 (.fork 15862 (.one 15862 Outputs.chunk15862) (.one 15863 Outputs.chunk15863)) (.fork 15864
    (.one 15864 Outputs.chunk15864) (.one 15865 Outputs.chunk15865))) (.fork 15867 (.fork 15866 (.one 15866
    Outputs.chunk15866) (.one 15867 Outputs.chunk15867)) (.one 15868 Outputs.chunk15868))) (.fork 15871 (.fork 15870
    (.fork 15869 (.one 15869 Outputs.chunk15869) (.one 15870 Outputs.chunk15870)) (.one 15871 Outputs.chunk15871))
    (.fork 15873 (.fork 15872 (.one 15872 Outputs.chunk15872) (.one 15873 Outputs.chunk15873)) (.one 15874
    Outputs.chunk15874)))) (.fork 15881 (.fork 15878 (.fork 15876 (.fork 15875 (.one 15875 Outputs.chunk15875)
    (.one 15876 Outputs.chunk15876)) (.fork 15877 (.one 15877 Outputs.chunk15877) (.one 15878 Outputs.chunk15878)))
    (.fork 15880 (.fork 15879 (.one 15879 Outputs.chunk15879) (.one 15880 Outputs.chunk15880)) (.one 15881
    Outputs.chunk15881))) (.fork 15884 (.fork 15883 (.fork 15882 (.one 15882 Outputs.chunk15882) (.one 15883
    Outputs.chunk15883)) (.one 15884 Outputs.chunk15884)) (.fork 15886 (.fork 15885 (.one 15885 Outputs.chunk15885)
    (.one 15886 Outputs.chunk15886)) (.one 15887 Outputs.chunk15887))))))
  cstart := ChunkTree.get (.fork 55 (.fork 52 (.fork 51 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 51
    CopyStarts.chunk00051)) (.one 52 CopyStarts.chunk00052)) (.fork 54 (.fork 53 (.one 53 CopyStarts.chunk00053)
    (.one 54 CopyStarts.chunk00054)) (.one 55 CopyStarts.chunk00055))) (.fork 58 (.fork 57 (.fork 56 (.one 56
    CopyStarts.chunk00056) (.one 57 CopyStarts.chunk00057)) (.one 58 CopyStarts.chunk00058)) (.fork 183 (.fork 174
    (.one 174 CopyStarts.chunk00174) (.one 183 CopyStarts.chunk00183)) (.one 184 CopyStarts.chunk00184))))
  copy := ChunkTree.get (.fork 508 (.fork 491 (.fork 480 (.fork 476 (.fork 474 (.fork 473 (.fork 472 (.one 472
    Copies.chunk00472) (.one 473 Copies.chunk00473)) (.one 474 Copies.chunk00474)) (.fork 475 (.one 475
    Copies.chunk00475) (.one 476 Copies.chunk00476))) (.fork 478 (.fork 477 (.one 477 Copies.chunk00477) (.one 478
    Copies.chunk00478)) (.fork 479 (.one 479 Copies.chunk00479) (.one 480 Copies.chunk00480)))) (.fork 486 (.fork 483
    (.fork 482 (.one 482 Copies.chunk00482) (.one 483 Copies.chunk00483)) (.fork 485 (.one 485 Copies.chunk00485)
    (.one 486 Copies.chunk00486))) (.fork 488 (.fork 487 (.one 487 Copies.chunk00487) (.one 488 Copies.chunk00488))
    (.fork 490 (.one 490 Copies.chunk00490) (.one 491 Copies.chunk00491))))) (.fork 499 (.fork 495 (.fork 493
    (.fork 492 (.one 492 Copies.chunk00492) (.one 493 Copies.chunk00493)) (.fork 494 (.one 494 Copies.chunk00494)
    (.one 495 Copies.chunk00495))) (.fork 497 (.fork 496 (.one 496 Copies.chunk00496) (.one 497 Copies.chunk00497))
    (.fork 498 (.one 498 Copies.chunk00498) (.one 499 Copies.chunk00499)))) (.fork 504 (.fork 501 (.fork 500
    (.one 500 Copies.chunk00500) (.one 501 Copies.chunk00501)) (.fork 502 (.one 502 Copies.chunk00502) (.one 504
    Copies.chunk00504))) (.fork 506 (.fork 505 (.one 505 Copies.chunk00505) (.one 506 Copies.chunk00506)) (.fork 507
    (.one 507 Copies.chunk00507) (.one 508 Copies.chunk00508)))))) (.fork 527 (.fork 517 (.fork 513 (.fork 511
    (.fork 510 (.fork 509 (.one 509 Copies.chunk00509) (.one 510 Copies.chunk00510)) (.one 511 Copies.chunk00511))
    (.fork 512 (.one 512 Copies.chunk00512) (.one 513 Copies.chunk00513))) (.fork 515 (.fork 514 (.one 514
    Copies.chunk00514) (.one 515 Copies.chunk00515)) (.fork 516 (.one 516 Copies.chunk00516) (.one 517
    Copies.chunk00517)))) (.fork 523 (.fork 520 (.fork 518 (.one 518 Copies.chunk00518) (.one 520 Copies.chunk00520))
    (.fork 522 (.one 522 Copies.chunk00522) (.one 523 Copies.chunk00523))) (.fork 525 (.fork 524 (.one 524
    Copies.chunk00524) (.one 525 Copies.chunk00525)) (.fork 526 (.one 526 Copies.chunk00526) (.one 527
    Copies.chunk00527))))) (.fork 538 (.fork 533 (.fork 529 (.fork 528 (.one 528 Copies.chunk00528) (.one 529
    Copies.chunk00529)) (.fork 532 (.one 532 Copies.chunk00532) (.one 533 Copies.chunk00533))) (.fork 536 (.fork 534
    (.one 534 Copies.chunk00534) (.one 536 Copies.chunk00536)) (.fork 537 (.one 537 Copies.chunk00537) (.one 538
    Copies.chunk00538)))) (.fork 1144 (.fork 1142 (.fork 1120 (.one 1120 Copies.chunk01120) (.one 1142
    Copies.chunk01142)) (.fork 1143 (.one 1143 Copies.chunk01143) (.one 1144 Copies.chunk01144))) (.fork 1146
    (.fork 1145 (.one 1145 Copies.chunk01145) (.one 1146 Copies.chunk01146)) (.fork 1147 (.one 1147
    Copies.chunk01147) (.one 1148 Copies.chunk01148)))))))
  label := ChunkTree.get (.fork 61 (.fork 58 (.fork 56 (.fork 55 (.one 55 Labels.chunk00055) (.one 56
    Labels.chunk00056)) (.fork 57 (.one 57 Labels.chunk00057) (.one 58 Labels.chunk00058))) (.fork 60 (.fork 59
    (.one 59 Labels.chunk00059) (.one 60 Labels.chunk00060)) (.one 61 Labels.chunk00061))) (.fork 64 (.fork 63
    (.fork 62 (.one 62 Labels.chunk00062) (.one 63 Labels.chunk00063)) (.one 64 Labels.chunk00064)) (.fork 66
    (.fork 65 (.one 65 Labels.chunk00065) (.one 66 Labels.chunk00066)) (.one 67 Labels.chunk00067))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 376832 to 376839. -/
theorem rows000 : run test 376832 8 = true := by decide +kernel
/-- Rows 376840 to 376847. -/
theorem rows001 : run test 376840 8 = true := by decide +kernel
/-- Rows 376848 to 376855. -/
theorem rows002 : run test 376848 8 = true := by decide +kernel
/-- Rows 376856 to 376863. -/
theorem rows003 : run test 376856 8 = true := by decide +kernel
/-- Rows 376864 to 376871. -/
theorem rows004 : run test 376864 8 = true := by decide +kernel
/-- Rows 376872 to 376879. -/
theorem rows005 : run test 376872 8 = true := by decide +kernel
/-- Rows 376880 to 376887. -/
theorem rows006 : run test 376880 8 = true := by decide +kernel
/-- Rows 376888 to 376895. -/
theorem rows007 : run test 376888 8 = true := by decide +kernel
/-- Rows 376896 to 376903. -/
theorem rows008 : run test 376896 8 = true := by decide +kernel
/-- Rows 376904 to 376911. -/
theorem rows009 : run test 376904 8 = true := by decide +kernel
/-- Rows 376912 to 376919. -/
theorem rows010 : run test 376912 8 = true := by decide +kernel
/-- Rows 376920 to 376927. -/
theorem rows011 : run test 376920 8 = true := by decide +kernel
/-- Rows 376928 to 376935. -/
theorem rows012 : run test 376928 8 = true := by decide +kernel
/-- Rows 376936 to 376943. -/
theorem rows013 : run test 376936 8 = true := by decide +kernel
/-- Rows 376944 to 376951. -/
theorem rows014 : run test 376944 8 = true := by decide +kernel
/-- Rows 376952 to 376959. -/
theorem rows015 : run test 376952 8 = true := by decide +kernel
/-- Rows 376960 to 376967. -/
theorem rows016 : run test 376960 8 = true := by decide +kernel
/-- Rows 376968 to 376975. -/
theorem rows017 : run test 376968 8 = true := by decide +kernel
/-- Rows 376976 to 376983. -/
theorem rows018 : run test 376976 8 = true := by decide +kernel
/-- Rows 376984 to 376991. -/
theorem rows019 : run test 376984 8 = true := by decide +kernel
/-- Rows 376992 to 376999. -/
theorem rows020 : run test 376992 8 = true := by decide +kernel
/-- Rows 377000 to 377007. -/
theorem rows021 : run test 377000 8 = true := by decide +kernel
/-- Rows 377008 to 377015. -/
theorem rows022 : run test 377008 8 = true := by decide +kernel
/-- Rows 377016 to 377023. -/
theorem rows023 : run test 377016 8 = true := by decide +kernel
/-- Rows 377024 to 377031. -/
theorem rows024 : run test 377024 8 = true := by decide +kernel
/-- Rows 377032 to 377039. -/
theorem rows025 : run test 377032 8 = true := by decide +kernel
/-- Rows 377040 to 377047. -/
theorem rows026 : run test 377040 8 = true := by decide +kernel
/-- Rows 377048 to 377055. -/
theorem rows027 : run test 377048 8 = true := by decide +kernel
/-- Rows 377056 to 377063. -/
theorem rows028 : run test 377056 8 = true := by decide +kernel
/-- Rows 377064 to 377071. -/
theorem rows029 : run test 377064 8 = true := by decide +kernel
/-- Rows 377072 to 377079. -/
theorem rows030 : run test 377072 8 = true := by decide +kernel
/-- Rows 377080 to 377087. -/
theorem rows031 : run test 377080 8 = true := by decide +kernel
/-- Rows 377088 to 377095. -/
theorem rows032 : run test 377088 8 = true := by decide +kernel
/-- Rows 377096 to 377103. -/
theorem rows033 : run test 377096 8 = true := by decide +kernel
/-- Rows 377104 to 377111. -/
theorem rows034 : run test 377104 8 = true := by decide +kernel
/-- Rows 377112 to 377119. -/
theorem rows035 : run test 377112 8 = true := by decide +kernel
/-- Rows 377120 to 377127. -/
theorem rows036 : run test 377120 8 = true := by decide +kernel
/-- Rows 377128 to 377135. -/
theorem rows037 : run test 377128 8 = true := by decide +kernel
/-- Rows 377136 to 377143. -/
theorem rows038 : run test 377136 8 = true := by decide +kernel
/-- Rows 377144 to 377151. -/
theorem rows039 : run test 377144 8 = true := by decide +kernel
/-- Rows 377152 to 377159. -/
theorem rows040 : run test 377152 8 = true := by decide +kernel
/-- Rows 377160 to 377167. -/
theorem rows041 : run test 377160 8 = true := by decide +kernel
/-- Rows 377168 to 377175. -/
theorem rows042 : run test 377168 8 = true := by decide +kernel
/-- Rows 377176 to 377183. -/
theorem rows043 : run test 377176 8 = true := by decide +kernel
/-- Rows 377184 to 377191. -/
theorem rows044 : run test 377184 8 = true := by decide +kernel
/-- Rows 377192 to 377199. -/
theorem rows045 : run test 377192 8 = true := by decide +kernel
/-- Rows 377200 to 377207. -/
theorem rows046 : run test 377200 8 = true := by decide +kernel
/-- Rows 377208 to 377215. -/
theorem rows047 : run test 377208 8 = true := by decide +kernel
/-- Rows 377216 to 377223. -/
theorem rows048 : run test 377216 8 = true := by decide +kernel
/-- Rows 377224 to 377231. -/
theorem rows049 : run test 377224 8 = true := by decide +kernel
/-- Rows 377232 to 377239. -/
theorem rows050 : run test 377232 8 = true := by decide +kernel
/-- Rows 377240 to 377247. -/
theorem rows051 : run test 377240 8 = true := by decide +kernel
/-- Rows 377248 to 377255. -/
theorem rows052 : run test 377248 8 = true := by decide +kernel
/-- Rows 377256 to 377263. -/
theorem rows053 : run test 377256 8 = true := by decide +kernel
/-- Rows 377264 to 377271. -/
theorem rows054 : run test 377264 8 = true := by decide +kernel
/-- Rows 377272 to 377279. -/
theorem rows055 : run test 377272 8 = true := by decide +kernel
/-- Rows 377280 to 377287. -/
theorem rows056 : run test 377280 8 = true := by decide +kernel
/-- Rows 377288 to 377295. -/
theorem rows057 : run test 377288 8 = true := by decide +kernel
/-- Rows 377296 to 377303. -/
theorem rows058 : run test 377296 8 = true := by decide +kernel
/-- Rows 377304 to 377311. -/
theorem rows059 : run test 377304 8 = true := by decide +kernel
/-- Rows 377312 to 377319. -/
theorem rows060 : run test 377312 8 = true := by decide +kernel
/-- Rows 377320 to 377327. -/
theorem rows061 : run test 377320 8 = true := by decide +kernel
/-- Rows 377328 to 377335. -/
theorem rows062 : run test 377328 8 = true := by decide +kernel
/-- Rows 377336 to 377343. -/
theorem rows063 : run test 377336 8 = true := by decide +kernel
/-- Rows 377344 to 377351. -/
theorem rows064 : run test 377344 8 = true := by decide +kernel
/-- Rows 377352 to 377359. -/
theorem rows065 : run test 377352 8 = true := by decide +kernel
/-- Rows 377360 to 377367. -/
theorem rows066 : run test 377360 8 = true := by decide +kernel
/-- Rows 377368 to 377375. -/
theorem rows067 : run test 377368 8 = true := by decide +kernel
/-- Rows 377376 to 377383. -/
theorem rows068 : run test 377376 8 = true := by decide +kernel
/-- Rows 377384 to 377391. -/
theorem rows069 : run test 377384 8 = true := by decide +kernel
/-- Rows 377392 to 377399. -/
theorem rows070 : run test 377392 8 = true := by decide +kernel
/-- Rows 377400 to 377407. -/
theorem rows071 : run test 377400 8 = true := by decide +kernel
/-- Rows 377408 to 377415. -/
theorem rows072 : run test 377408 8 = true := by decide +kernel
/-- Rows 377416 to 377423. -/
theorem rows073 : run test 377416 8 = true := by decide +kernel
/-- Rows 377424 to 377431. -/
theorem rows074 : run test 377424 8 = true := by decide +kernel
/-- Rows 377432 to 377439. -/
theorem rows075 : run test 377432 8 = true := by decide +kernel
/-- Rows 377440 to 377447. -/
theorem rows076 : run test 377440 8 = true := by decide +kernel
/-- Rows 377448 to 377455. -/
theorem rows077 : run test 377448 8 = true := by decide +kernel
/-- Rows 377456 to 377463. -/
theorem rows078 : run test 377456 8 = true := by decide +kernel
/-- Rows 377464 to 377471. -/
theorem rows079 : run test 377464 8 = true := by decide +kernel
/-- Rows 377472 to 377479. -/
theorem rows080 : run test 377472 8 = true := by decide +kernel
/-- Rows 377480 to 377487. -/
theorem rows081 : run test 377480 8 = true := by decide +kernel
/-- Rows 377488 to 377495. -/
theorem rows082 : run test 377488 8 = true := by decide +kernel
/-- Rows 377496 to 377503. -/
theorem rows083 : run test 377496 8 = true := by decide +kernel
/-- Rows 377504 to 377511. -/
theorem rows084 : run test 377504 8 = true := by decide +kernel
/-- Rows 377512 to 377519. -/
theorem rows085 : run test 377512 8 = true := by decide +kernel
/-- Rows 377520 to 377527. -/
theorem rows086 : run test 377520 8 = true := by decide +kernel
/-- Rows 377528 to 377535. -/
theorem rows087 : run test 377528 8 = true := by decide +kernel
/-- Rows 377536 to 377543. -/
theorem rows088 : run test 377536 8 = true := by decide +kernel
/-- Rows 377544 to 377551. -/
theorem rows089 : run test 377544 8 = true := by decide +kernel
/-- Rows 377552 to 377559. -/
theorem rows090 : run test 377552 8 = true := by decide +kernel
/-- Rows 377560 to 377567. -/
theorem rows091 : run test 377560 8 = true := by decide +kernel
/-- Rows 377568 to 377575. -/
theorem rows092 : run test 377568 8 = true := by decide +kernel
/-- Rows 377576 to 377583. -/
theorem rows093 : run test 377576 8 = true := by decide +kernel
/-- Rows 377584 to 377591. -/
theorem rows094 : run test 377584 8 = true := by decide +kernel
/-- Rows 377592 to 377599. -/
theorem rows095 : run test 377592 8 = true := by decide +kernel
/-- Rows 377600 to 377607. -/
theorem rows096 : run test 377600 8 = true := by decide +kernel
/-- Rows 377608 to 377615. -/
theorem rows097 : run test 377608 8 = true := by decide +kernel
/-- Rows 377616 to 377623. -/
theorem rows098 : run test 377616 8 = true := by decide +kernel
/-- Rows 377624 to 377631. -/
theorem rows099 : run test 377624 8 = true := by decide +kernel
/-- Rows 377632 to 377639. -/
theorem rows100 : run test 377632 8 = true := by decide +kernel
/-- Rows 377640 to 377647. -/
theorem rows101 : run test 377640 8 = true := by decide +kernel
/-- Rows 377648 to 377655. -/
theorem rows102 : run test 377648 8 = true := by decide +kernel
/-- Rows 377656 to 377663. -/
theorem rows103 : run test 377656 8 = true := by decide +kernel
/-- Rows 377664 to 377671. -/
theorem rows104 : run test 377664 8 = true := by decide +kernel
/-- Rows 377672 to 377679. -/
theorem rows105 : run test 377672 8 = true := by decide +kernel
/-- Rows 377680 to 377687. -/
theorem rows106 : run test 377680 8 = true := by decide +kernel
/-- Rows 377688 to 377695. -/
theorem rows107 : run test 377688 8 = true := by decide +kernel
/-- Rows 377696 to 377703. -/
theorem rows108 : run test 377696 8 = true := by decide +kernel
/-- Rows 377704 to 377711. -/
theorem rows109 : run test 377704 8 = true := by decide +kernel
/-- Rows 377712 to 377719. -/
theorem rows110 : run test 377712 8 = true := by decide +kernel
/-- Rows 377720 to 377727. -/
theorem rows111 : run test 377720 8 = true := by decide +kernel
/-- Rows 377728 to 377735. -/
theorem rows112 : run test 377728 8 = true := by decide +kernel
/-- Rows 377736 to 377743. -/
theorem rows113 : run test 377736 8 = true := by decide +kernel
/-- Rows 377744 to 377751. -/
theorem rows114 : run test 377744 8 = true := by decide +kernel
/-- Rows 377752 to 377759. -/
theorem rows115 : run test 377752 8 = true := by decide +kernel
/-- Rows 377760 to 377767. -/
theorem rows116 : run test 377760 8 = true := by decide +kernel
/-- Rows 377768 to 377775. -/
theorem rows117 : run test 377768 8 = true := by decide +kernel
/-- Rows 377776 to 377783. -/
theorem rows118 : run test 377776 8 = true := by decide +kernel
/-- Rows 377784 to 377791. -/
theorem rows119 : run test 377784 8 = true := by decide +kernel
/-- Rows 377792 to 377799. -/
theorem rows120 : run test 377792 8 = true := by decide +kernel
/-- Rows 377800 to 377807. -/
theorem rows121 : run test 377800 8 = true := by decide +kernel
/-- Rows 377808 to 377815. -/
theorem rows122 : run test 377808 8 = true := by decide +kernel
/-- Rows 377816 to 377823. -/
theorem rows123 : run test 377816 8 = true := by decide +kernel
/-- Rows 377824 to 377831. -/
theorem rows124 : run test 377824 8 = true := by decide +kernel
/-- Rows 377832 to 377839. -/
theorem rows125 : run test 377832 8 = true := by decide +kernel
/-- Rows 377840 to 377847. -/
theorem rows126 : run test 377840 8 = true := by decide +kernel
/-- Rows 377848 to 377855. -/
theorem rows127 : run test 377848 8 = true := by decide +kernel

/-- Rows 376832 to 376959 pass. -/
theorem upto0016 : Upto test 376832 128 :=
  Upto.nil (p := test) (a := 376832) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 376832 to 377087 pass. -/
theorem upto0032 : Upto test 376832 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 376832 to 377215 pass. -/
theorem upto0048 : Upto test 376832 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 376832 to 377343 pass. -/
theorem upto0064 : Upto test 376832 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 376832 to 377471 pass. -/
theorem upto0080 : Upto test 376832 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 376832 to 377599 pass. -/
theorem upto0096 : Upto test 376832 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 376832 to 377727 pass. -/
theorem upto0112 : Upto test 376832 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 376832 to 377855 pass. -/
theorem rows : Upto test 376832 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part368

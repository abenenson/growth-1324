import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part145

/-! Rows 220160 to 221183 of the row test, window 215 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part215` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part215
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[321,324,702,704,856,858,859,860,861,862,863],[215],[40,87,88,107,
    108],[3805,3806,3807,3808,3809,3812,3813,3814,3815,3816,3817,3818,3819,3880,3881,3882,3883,3884,3885,9584,9585,
    9586,9587,9588,9589,9590,9591,9592,9593,9594,9595,9596,9610,9611,9612,9613,9614,9615,11302,11303,11304,11305,
    11306,11307,11308,11309,11310,11311,11312,11313,11314,11329,11331,11332,11333,11344,11345,11346,11347,11348,11349,
    11350,11351,11352,11353,11354,11355,11356,11357,11358,11359,11360,11361,11362,11363,11364,11365,11366,11367,11368,
    11369,11370,11371,11372,11373,11374,11375],[40,87,88,107,108],[371,372,373,669,670,789],[36],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 858 (.fork 702 (.fork 324 (.fork 321 (.one 321 Edges.chunk00321) (.one 324
    Edges.chunk00324)) (.one 702 Edges.chunk00702)) (.fork 856 (.fork 704 (.one 704 Edges.chunk00704) (.one 856
    Edges.chunk00856)) (.one 858 Edges.chunk00858))) (.fork 861 (.fork 860 (.fork 859 (.one 859 Edges.chunk00859)
    (.one 860 Edges.chunk00860)) (.one 861 Edges.chunk00861)) (.fork 862 (.one 862 Edges.chunk00862) (.one 863
    Edges.chunk00863))))
  gauge := ChunkTree.get (.one 215 Gauges.chunk00215)
  start := ChunkTree.get (.fork 88 (.fork 87 (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 87
    OutputStarts.chunk00087)) (.one 88 OutputStarts.chunk00088)) (.fork 107 (.one 107 OutputStarts.chunk00107)
    (.one 108 OutputStarts.chunk00108)))
  out := ChunkTree.get (.fork 11307 (.fork 9586 (.fork 3817 (.fork 3812 (.fork 3807 (.fork 3806 (.fork 3805
    (.one 3805 Outputs.chunk03805) (.one 3806 Outputs.chunk03806)) (.one 3807 Outputs.chunk03807)) (.fork 3809
    (.fork 3808 (.one 3808 Outputs.chunk03808) (.one 3809 Outputs.chunk03809)) (.one 3812 Outputs.chunk03812)))
    (.fork 3815 (.fork 3814 (.fork 3813 (.one 3813 Outputs.chunk03813) (.one 3814 Outputs.chunk03814)) (.one 3815
    Outputs.chunk03815)) (.fork 3816 (.one 3816 Outputs.chunk03816) (.one 3817 Outputs.chunk03817)))) (.fork 3883
    (.fork 3880 (.fork 3819 (.fork 3818 (.one 3818 Outputs.chunk03818) (.one 3819 Outputs.chunk03819)) (.one 3880
    Outputs.chunk03880)) (.fork 3882 (.fork 3881 (.one 3881 Outputs.chunk03881) (.one 3882 Outputs.chunk03882))
    (.one 3883 Outputs.chunk03883))) (.fork 9584 (.fork 3885 (.fork 3884 (.one 3884 Outputs.chunk03884) (.one 3885
    Outputs.chunk03885)) (.one 9584 Outputs.chunk09584)) (.fork 9585 (.one 9585 Outputs.chunk09585) (.one 9586
    Outputs.chunk09586))))) (.fork 9610 (.fork 9592 (.fork 9589 (.fork 9588 (.fork 9587 (.one 9587
    Outputs.chunk09587) (.one 9588 Outputs.chunk09588)) (.one 9589 Outputs.chunk09589)) (.fork 9591 (.fork 9590
    (.one 9590 Outputs.chunk09590) (.one 9591 Outputs.chunk09591)) (.one 9592 Outputs.chunk09592))) (.fork 9595
    (.fork 9594 (.fork 9593 (.one 9593 Outputs.chunk09593) (.one 9594 Outputs.chunk09594)) (.one 9595
    Outputs.chunk09595)) (.fork 9596 (.one 9596 Outputs.chunk09596) (.one 9610 Outputs.chunk09610)))) (.fork 11302
    (.fork 9613 (.fork 9612 (.fork 9611 (.one 9611 Outputs.chunk09611) (.one 9612 Outputs.chunk09612)) (.one 9613
    Outputs.chunk09613)) (.fork 9615 (.fork 9614 (.one 9614 Outputs.chunk09614) (.one 9615 Outputs.chunk09615))
    (.one 11302 Outputs.chunk11302))) (.fork 11305 (.fork 11304 (.fork 11303 (.one 11303 Outputs.chunk11303)
    (.one 11304 Outputs.chunk11304)) (.one 11305 Outputs.chunk11305)) (.fork 11306 (.one 11306 Outputs.chunk11306)
    (.one 11307 Outputs.chunk11307)))))) (.fork 11354 (.fork 11333 (.fork 11313 (.fork 11310 (.fork 11309
    (.fork 11308 (.one 11308 Outputs.chunk11308) (.one 11309 Outputs.chunk11309)) (.one 11310 Outputs.chunk11310))
    (.fork 11312 (.fork 11311 (.one 11311 Outputs.chunk11311) (.one 11312 Outputs.chunk11312)) (.one 11313
    Outputs.chunk11313))) (.fork 11331 (.fork 11329 (.fork 11314 (.one 11314 Outputs.chunk11314) (.one 11329
    Outputs.chunk11329)) (.one 11331 Outputs.chunk11331)) (.fork 11332 (.one 11332 Outputs.chunk11332) (.one 11333
    Outputs.chunk11333)))) (.fork 11349 (.fork 11346 (.fork 11345 (.fork 11344 (.one 11344 Outputs.chunk11344)
    (.one 11345 Outputs.chunk11345)) (.one 11346 Outputs.chunk11346)) (.fork 11348 (.fork 11347 (.one 11347
    Outputs.chunk11347) (.one 11348 Outputs.chunk11348)) (.one 11349 Outputs.chunk11349))) (.fork 11352 (.fork 11351
    (.fork 11350 (.one 11350 Outputs.chunk11350) (.one 11351 Outputs.chunk11351)) (.one 11352 Outputs.chunk11352))
    (.fork 11353 (.one 11353 Outputs.chunk11353) (.one 11354 Outputs.chunk11354))))) (.fork 11365 (.fork 11360
    (.fork 11357 (.fork 11356 (.fork 11355 (.one 11355 Outputs.chunk11355) (.one 11356 Outputs.chunk11356))
    (.one 11357 Outputs.chunk11357)) (.fork 11359 (.fork 11358 (.one 11358 Outputs.chunk11358) (.one 11359
    Outputs.chunk11359)) (.one 11360 Outputs.chunk11360))) (.fork 11363 (.fork 11362 (.fork 11361 (.one 11361
    Outputs.chunk11361) (.one 11362 Outputs.chunk11362)) (.one 11363 Outputs.chunk11363)) (.fork 11364 (.one 11364
    Outputs.chunk11364) (.one 11365 Outputs.chunk11365)))) (.fork 11370 (.fork 11368 (.fork 11367 (.fork 11366
    (.one 11366 Outputs.chunk11366) (.one 11367 Outputs.chunk11367)) (.one 11368 Outputs.chunk11368)) (.fork 11369
    (.one 11369 Outputs.chunk11369) (.one 11370 Outputs.chunk11370))) (.fork 11373 (.fork 11372 (.fork 11371
    (.one 11371 Outputs.chunk11371) (.one 11372 Outputs.chunk11372)) (.one 11373 Outputs.chunk11373)) (.fork 11374
    (.one 11374 Outputs.chunk11374) (.one 11375 Outputs.chunk11375)))))))
  cstart := ChunkTree.get (.fork 88 (.fork 87 (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 87
    CopyStarts.chunk00087)) (.one 88 CopyStarts.chunk00088)) (.fork 107 (.one 107 CopyStarts.chunk00107) (.one 108
    CopyStarts.chunk00108)))
  copy := ChunkTree.get (.fork 373 (.fork 372 (.fork 371 (.one 371 Copies.chunk00371) (.one 372 Copies.chunk00372))
    (.one 373 Copies.chunk00373)) (.fork 670 (.fork 669 (.one 669 Copies.chunk00669) (.one 670 Copies.chunk00670))
    (.one 789 Copies.chunk00789)))
  label := ChunkTree.get (.one 36 Labels.chunk00036)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 220160 to 220167. -/
theorem rows000 : run test 220160 8 = true := by decide +kernel
/-- Rows 220168 to 220175. -/
theorem rows001 : run test 220168 8 = true := by decide +kernel
/-- Rows 220176 to 220183. -/
theorem rows002 : run test 220176 8 = true := by decide +kernel
/-- Rows 220184 to 220191. -/
theorem rows003 : run test 220184 8 = true := by decide +kernel
/-- Rows 220192 to 220199. -/
theorem rows004 : run test 220192 8 = true := by decide +kernel
/-- Rows 220200 to 220207. -/
theorem rows005 : run test 220200 8 = true := by decide +kernel
/-- Rows 220208 to 220215. -/
theorem rows006 : run test 220208 8 = true := by decide +kernel
/-- Rows 220216 to 220223. -/
theorem rows007 : run test 220216 8 = true := by decide +kernel
/-- Rows 220224 to 220231. -/
theorem rows008 : run test 220224 8 = true := by decide +kernel
/-- Rows 220232 to 220239. -/
theorem rows009 : run test 220232 8 = true := by decide +kernel
/-- Rows 220240 to 220247. -/
theorem rows010 : run test 220240 8 = true := by decide +kernel
/-- Rows 220248 to 220255. -/
theorem rows011 : run test 220248 8 = true := by decide +kernel
/-- Rows 220256 to 220263. -/
theorem rows012 : run test 220256 8 = true := by decide +kernel
/-- Rows 220264 to 220271. -/
theorem rows013 : run test 220264 8 = true := by decide +kernel
/-- Rows 220272 to 220279. -/
theorem rows014 : run test 220272 8 = true := by decide +kernel
/-- Rows 220280 to 220287. -/
theorem rows015 : run test 220280 8 = true := by decide +kernel
/-- Rows 220288 to 220295. -/
theorem rows016 : run test 220288 8 = true := by decide +kernel
/-- Rows 220296 to 220303. -/
theorem rows017 : run test 220296 8 = true := by decide +kernel
/-- Rows 220304 to 220311. -/
theorem rows018 : run test 220304 8 = true := by decide +kernel
/-- Rows 220312 to 220319. -/
theorem rows019 : run test 220312 8 = true := by decide +kernel
/-- Rows 220320 to 220327. -/
theorem rows020 : run test 220320 8 = true := by decide +kernel
/-- Rows 220328 to 220335. -/
theorem rows021 : run test 220328 8 = true := by decide +kernel
/-- Rows 220336 to 220343. -/
theorem rows022 : run test 220336 8 = true := by decide +kernel
/-- Rows 220344 to 220351. -/
theorem rows023 : run test 220344 8 = true := by decide +kernel
/-- Rows 220352 to 220359. -/
theorem rows024 : run test 220352 8 = true := by decide +kernel
/-- Rows 220360 to 220367. -/
theorem rows025 : run test 220360 8 = true := by decide +kernel
/-- Rows 220368 to 220375. -/
theorem rows026 : run test 220368 8 = true := by decide +kernel
/-- Rows 220376 to 220383. -/
theorem rows027 : run test 220376 8 = true := by decide +kernel
/-- Rows 220384 to 220391. -/
theorem rows028 : run test 220384 8 = true := by decide +kernel
/-- Rows 220392 to 220399. -/
theorem rows029 : run test 220392 8 = true := by decide +kernel
/-- Rows 220400 to 220407. -/
theorem rows030 : run test 220400 8 = true := by decide +kernel
/-- Rows 220408 to 220415. -/
theorem rows031 : run test 220408 8 = true := by decide +kernel
/-- Rows 220416 to 220423. -/
theorem rows032 : run test 220416 8 = true := by decide +kernel
/-- Rows 220424 to 220431. -/
theorem rows033 : run test 220424 8 = true := by decide +kernel
/-- Rows 220432 to 220439. -/
theorem rows034 : run test 220432 8 = true := by decide +kernel
/-- Rows 220440 to 220447. -/
theorem rows035 : run test 220440 8 = true := by decide +kernel
/-- Rows 220448 to 220455. -/
theorem rows036 : run test 220448 8 = true := by decide +kernel
/-- Rows 220456 to 220463. -/
theorem rows037 : run test 220456 8 = true := by decide +kernel
/-- Rows 220464 to 220471. -/
theorem rows038 : run test 220464 8 = true := by decide +kernel
/-- Rows 220472 to 220479. -/
theorem rows039 : run test 220472 8 = true := by decide +kernel
/-- Rows 220480 to 220487. -/
theorem rows040 : run test 220480 8 = true := by decide +kernel
/-- Rows 220488 to 220495. -/
theorem rows041 : run test 220488 8 = true := by decide +kernel
/-- Rows 220496 to 220503. -/
theorem rows042 : run test 220496 8 = true := by decide +kernel
/-- Rows 220504 to 220511. -/
theorem rows043 : run test 220504 8 = true := by decide +kernel
/-- Rows 220512 to 220519. -/
theorem rows044 : run test 220512 8 = true := by decide +kernel
/-- Rows 220520 to 220527. -/
theorem rows045 : run test 220520 8 = true := by decide +kernel
/-- Rows 220528 to 220535. -/
theorem rows046 : run test 220528 8 = true := by decide +kernel
/-- Rows 220536 to 220543. -/
theorem rows047 : run test 220536 8 = true := by decide +kernel
/-- Rows 220544 to 220551. -/
theorem rows048 : run test 220544 8 = true := by decide +kernel
/-- Rows 220552 to 220559. -/
theorem rows049 : run test 220552 8 = true := by decide +kernel
/-- Rows 220560 to 220567. -/
theorem rows050 : run test 220560 8 = true := by decide +kernel
/-- Rows 220568 to 220575. -/
theorem rows051 : run test 220568 8 = true := by decide +kernel
/-- Rows 220576 to 220583. -/
theorem rows052 : run test 220576 8 = true := by decide +kernel
/-- Rows 220584 to 220591. -/
theorem rows053 : run test 220584 8 = true := by decide +kernel
/-- Rows 220592 to 220599. -/
theorem rows054 : run test 220592 8 = true := by decide +kernel
/-- Rows 220600 to 220607. -/
theorem rows055 : run test 220600 8 = true := by decide +kernel
/-- Rows 220608 to 220615. -/
theorem rows056 : run test 220608 8 = true := by decide +kernel
/-- Rows 220616 to 220623. -/
theorem rows057 : run test 220616 8 = true := by decide +kernel
/-- Rows 220624 to 220631. -/
theorem rows058 : run test 220624 8 = true := by decide +kernel
/-- Rows 220632 to 220639. -/
theorem rows059 : run test 220632 8 = true := by decide +kernel
/-- Rows 220640 to 220647. -/
theorem rows060 : run test 220640 8 = true := by decide +kernel
/-- Rows 220648 to 220655. -/
theorem rows061 : run test 220648 8 = true := by decide +kernel
/-- Rows 220656 to 220663. -/
theorem rows062 : run test 220656 8 = true := by decide +kernel
/-- Rows 220664 to 220671. -/
theorem rows063 : run test 220664 8 = true := by decide +kernel
/-- Rows 220672 to 220679. -/
theorem rows064 : run test 220672 8 = true := by decide +kernel
/-- Rows 220680 to 220687. -/
theorem rows065 : run test 220680 8 = true := by decide +kernel
/-- Rows 220688 to 220695. -/
theorem rows066 : run test 220688 8 = true := by decide +kernel
/-- Rows 220696 to 220703. -/
theorem rows067 : run test 220696 8 = true := by decide +kernel
/-- Rows 220704 to 220711. -/
theorem rows068 : run test 220704 8 = true := by decide +kernel
/-- Rows 220712 to 220719. -/
theorem rows069 : run test 220712 8 = true := by decide +kernel
/-- Rows 220720 to 220727. -/
theorem rows070 : run test 220720 8 = true := by decide +kernel
/-- Rows 220728 to 220735. -/
theorem rows071 : run test 220728 8 = true := by decide +kernel
/-- Rows 220736 to 220743. -/
theorem rows072 : run test 220736 8 = true := by decide +kernel
/-- Rows 220744 to 220751. -/
theorem rows073 : run test 220744 8 = true := by decide +kernel
/-- Rows 220752 to 220759. -/
theorem rows074 : run test 220752 8 = true := by decide +kernel
/-- Rows 220760 to 220767. -/
theorem rows075 : run test 220760 8 = true := by decide +kernel
/-- Rows 220768 to 220775. -/
theorem rows076 : run test 220768 8 = true := by decide +kernel
/-- Rows 220776 to 220783. -/
theorem rows077 : run test 220776 8 = true := by decide +kernel
/-- Rows 220784 to 220791. -/
theorem rows078 : run test 220784 8 = true := by decide +kernel
/-- Rows 220792 to 220799. -/
theorem rows079 : run test 220792 8 = true := by decide +kernel
/-- Rows 220800 to 220807. -/
theorem rows080 : run test 220800 8 = true := by decide +kernel
/-- Rows 220808 to 220815. -/
theorem rows081 : run test 220808 8 = true := by decide +kernel
/-- Rows 220816 to 220823. -/
theorem rows082 : run test 220816 8 = true := by decide +kernel
/-- Rows 220824 to 220831. -/
theorem rows083 : run test 220824 8 = true := by decide +kernel
/-- Rows 220832 to 220839. -/
theorem rows084 : run test 220832 8 = true := by decide +kernel
/-- Rows 220840 to 220847. -/
theorem rows085 : run test 220840 8 = true := by decide +kernel
/-- Rows 220848 to 220855. -/
theorem rows086 : run test 220848 8 = true := by decide +kernel
/-- Rows 220856 to 220863. -/
theorem rows087 : run test 220856 8 = true := by decide +kernel
/-- Rows 220864 to 220871. -/
theorem rows088 : run test 220864 8 = true := by decide +kernel
/-- Rows 220872 to 220879. -/
theorem rows089 : run test 220872 8 = true := by decide +kernel
/-- Rows 220880 to 220887. -/
theorem rows090 : run test 220880 8 = true := by decide +kernel
/-- Rows 220888 to 220895. -/
theorem rows091 : run test 220888 8 = true := by decide +kernel
/-- Rows 220896 to 220903. -/
theorem rows092 : run test 220896 8 = true := by decide +kernel
/-- Rows 220904 to 220911. -/
theorem rows093 : run test 220904 8 = true := by decide +kernel
/-- Rows 220912 to 220919. -/
theorem rows094 : run test 220912 8 = true := by decide +kernel
/-- Rows 220920 to 220927. -/
theorem rows095 : run test 220920 8 = true := by decide +kernel
/-- Rows 220928 to 220935. -/
theorem rows096 : run test 220928 8 = true := by decide +kernel
/-- Rows 220936 to 220943. -/
theorem rows097 : run test 220936 8 = true := by decide +kernel
/-- Rows 220944 to 220951. -/
theorem rows098 : run test 220944 8 = true := by decide +kernel
/-- Rows 220952 to 220959. -/
theorem rows099 : run test 220952 8 = true := by decide +kernel
/-- Rows 220960 to 220967. -/
theorem rows100 : run test 220960 8 = true := by decide +kernel
/-- Rows 220968 to 220975. -/
theorem rows101 : run test 220968 8 = true := by decide +kernel
/-- Rows 220976 to 220983. -/
theorem rows102 : run test 220976 8 = true := by decide +kernel
/-- Rows 220984 to 220991. -/
theorem rows103 : run test 220984 8 = true := by decide +kernel
/-- Rows 220992 to 220999. -/
theorem rows104 : run test 220992 8 = true := by decide +kernel
/-- Rows 221000 to 221007. -/
theorem rows105 : run test 221000 8 = true := by decide +kernel
/-- Rows 221008 to 221015. -/
theorem rows106 : run test 221008 8 = true := by decide +kernel
/-- Rows 221016 to 221023. -/
theorem rows107 : run test 221016 8 = true := by decide +kernel
/-- Rows 221024 to 221031. -/
theorem rows108 : run test 221024 8 = true := by decide +kernel
/-- Rows 221032 to 221039. -/
theorem rows109 : run test 221032 8 = true := by decide +kernel
/-- Rows 221040 to 221047. -/
theorem rows110 : run test 221040 8 = true := by decide +kernel
/-- Rows 221048 to 221055. -/
theorem rows111 : run test 221048 8 = true := by decide +kernel
/-- Rows 221056 to 221063. -/
theorem rows112 : run test 221056 8 = true := by decide +kernel
/-- Rows 221064 to 221071. -/
theorem rows113 : run test 221064 8 = true := by decide +kernel
/-- Rows 221072 to 221079. -/
theorem rows114 : run test 221072 8 = true := by decide +kernel
/-- Rows 221080 to 221087. -/
theorem rows115 : run test 221080 8 = true := by decide +kernel
/-- Rows 221088 to 221095. -/
theorem rows116 : run test 221088 8 = true := by decide +kernel
/-- Rows 221096 to 221103. -/
theorem rows117 : run test 221096 8 = true := by decide +kernel
/-- Rows 221104 to 221111. -/
theorem rows118 : run test 221104 8 = true := by decide +kernel
/-- Rows 221112 to 221119. -/
theorem rows119 : run test 221112 8 = true := by decide +kernel
/-- Rows 221120 to 221127. -/
theorem rows120 : run test 221120 8 = true := by decide +kernel
/-- Rows 221128 to 221135. -/
theorem rows121 : run test 221128 8 = true := by decide +kernel
/-- Rows 221136 to 221143. -/
theorem rows122 : run test 221136 8 = true := by decide +kernel
/-- Rows 221144 to 221151. -/
theorem rows123 : run test 221144 8 = true := by decide +kernel
/-- Rows 221152 to 221159. -/
theorem rows124 : run test 221152 8 = true := by decide +kernel
/-- Rows 221160 to 221167. -/
theorem rows125 : run test 221160 8 = true := by decide +kernel
/-- Rows 221168 to 221175. -/
theorem rows126 : run test 221168 8 = true := by decide +kernel
/-- Rows 221176 to 221183. -/
theorem rows127 : run test 221176 8 = true := by decide +kernel

/-- Rows 220160 to 220287 pass. -/
theorem upto0016 : Upto test 220160 128 :=
  Upto.nil (p := test) (a := 220160) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 220160 to 220415 pass. -/
theorem upto0032 : Upto test 220160 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 220160 to 220543 pass. -/
theorem upto0048 : Upto test 220160 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 220160 to 220671 pass. -/
theorem upto0064 : Upto test 220160 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 220160 to 220799 pass. -/
theorem upto0080 : Upto test 220160 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 220160 to 220927 pass. -/
theorem upto0096 : Upto test 220160 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 220160 to 221055 pass. -/
theorem upto0112 : Upto test 220160 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 220160 to 221183 pass. -/
theorem rows : Upto test 220160 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part215

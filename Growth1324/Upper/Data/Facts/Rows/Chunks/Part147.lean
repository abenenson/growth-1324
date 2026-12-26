import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part059
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part080
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part104
import Growth1324.Upper.Data.Rows.Outputs.Part107
import Growth1324.Upper.Data.Rows.Outputs.Part108

/-! Rows 150528 to 151551 of the row test, window 147 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part147` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part147
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[339,352,353,434,447,448,509,521,522,548,561,577,578,580,581,583,584,
    586,587,588,589,590,591],[147],[42,44,54,55,56,63,65,68,70,72,73,74],[4267,4672,4673,4674,4675,4676,4677,4678,
    4679,4680,4681,4682,4683,4684,4685,4686,4687,4688,4689,6201,6296,6297,6298,6299,6300,6301,6302,6303,6304,6305,
    6306,6307,6308,6309,6310,6311,6312,6313,7445,7540,7541,7544,7545,7547,7548,7549,7550,7551,7552,7553,7554,7555,
    7556,8059,8160,8355,8361,8367,8373,8380,8386,8392,8393,8394,8395,8396,8397,8398,8399,8400,8401,8402,8403,8404,
    8405,8406,8407,8408,8409,8410,8411,8412,8413,8414,8415,8416,8417,8418,8419,8420,8421,8422,8423,8424,8425,8426,
    8427,8428,8429,8430,8431,8432,8433,8434,8435,8436,8437,8438,8439,8440,8441,8442,8443,8444,8445,8446,8447,8448,
    8449,8450,8451,8452,8453,8454,8455,8456,8457,8458],[44,55,65,70,73,74],[409,410,411,517,518,574,586],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 577 (.fork 448 (.fork 353 (.fork 352 (.fork 339 (.one 339 Edges.chunk00339) (.one 352
    Edges.chunk00352)) (.one 353 Edges.chunk00353)) (.fork 447 (.fork 434 (.one 434 Edges.chunk00434) (.one 447
    Edges.chunk00447)) (.one 448 Edges.chunk00448))) (.fork 522 (.fork 521 (.fork 509 (.one 509 Edges.chunk00509)
    (.one 521 Edges.chunk00521)) (.one 522 Edges.chunk00522)) (.fork 561 (.fork 548 (.one 548 Edges.chunk00548)
    (.one 561 Edges.chunk00561)) (.one 577 Edges.chunk00577)))) (.fork 586 (.fork 581 (.fork 580 (.fork 578 (.one 578
    Edges.chunk00578) (.one 580 Edges.chunk00580)) (.one 581 Edges.chunk00581)) (.fork 584 (.fork 583 (.one 583
    Edges.chunk00583) (.one 584 Edges.chunk00584)) (.one 586 Edges.chunk00586))) (.fork 589 (.fork 588 (.fork 587
    (.one 587 Edges.chunk00587) (.one 588 Edges.chunk00588)) (.one 589 Edges.chunk00589)) (.fork 590 (.one 590
    Edges.chunk00590) (.one 591 Edges.chunk00591)))))
  gauge := ChunkTree.get (.one 147 Gauges.chunk00147)
  start := ChunkTree.get (.fork 63 (.fork 54 (.fork 44 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 44
    OutputStarts.chunk00044)) (.one 54 OutputStarts.chunk00054)) (.fork 56 (.fork 55 (.one 55
    OutputStarts.chunk00055) (.one 56 OutputStarts.chunk00056)) (.one 63 OutputStarts.chunk00063))) (.fork 70
    (.fork 68 (.fork 65 (.one 65 OutputStarts.chunk00065) (.one 68 OutputStarts.chunk00068)) (.one 70
    OutputStarts.chunk00070)) (.fork 73 (.fork 72 (.one 72 OutputStarts.chunk00072) (.one 73
    OutputStarts.chunk00073)) (.one 74 OutputStarts.chunk00074))))
  out := ChunkTree.get (.fork 8394 (.fork 6307 (.fork 4686 (.fork 4678 (.fork 4674 (.fork 4672 (.fork 4267 (.one 4267
    Outputs.chunk04267) (.one 4672 Outputs.chunk04672)) (.fork 4673 (.one 4673 Outputs.chunk04673) (.one 4674
    Outputs.chunk04674))) (.fork 4676 (.fork 4675 (.one 4675 Outputs.chunk04675) (.one 4676 Outputs.chunk04676))
    (.fork 4677 (.one 4677 Outputs.chunk04677) (.one 4678 Outputs.chunk04678)))) (.fork 4682 (.fork 4680 (.fork 4679
    (.one 4679 Outputs.chunk04679) (.one 4680 Outputs.chunk04680)) (.fork 4681 (.one 4681 Outputs.chunk04681)
    (.one 4682 Outputs.chunk04682))) (.fork 4684 (.fork 4683 (.one 4683 Outputs.chunk04683) (.one 4684
    Outputs.chunk04684)) (.fork 4685 (.one 4685 Outputs.chunk04685) (.one 4686 Outputs.chunk04686))))) (.fork 6299
    (.fork 6201 (.fork 4688 (.fork 4687 (.one 4687 Outputs.chunk04687) (.one 4688 Outputs.chunk04688)) (.fork 4689
    (.one 4689 Outputs.chunk04689) (.one 6201 Outputs.chunk06201))) (.fork 6297 (.fork 6296 (.one 6296
    Outputs.chunk06296) (.one 6297 Outputs.chunk06297)) (.fork 6298 (.one 6298 Outputs.chunk06298) (.one 6299
    Outputs.chunk06299)))) (.fork 6303 (.fork 6301 (.fork 6300 (.one 6300 Outputs.chunk06300) (.one 6301
    Outputs.chunk06301)) (.fork 6302 (.one 6302 Outputs.chunk06302) (.one 6303 Outputs.chunk06303))) (.fork 6305
    (.fork 6304 (.one 6304 Outputs.chunk06304) (.one 6305 Outputs.chunk06305)) (.fork 6306 (.one 6306
    Outputs.chunk06306) (.one 6307 Outputs.chunk06307)))))) (.fork 7551 (.fork 7540 (.fork 6311 (.fork 6309
    (.fork 6308 (.one 6308 Outputs.chunk06308) (.one 6309 Outputs.chunk06309)) (.fork 6310 (.one 6310
    Outputs.chunk06310) (.one 6311 Outputs.chunk06311))) (.fork 6313 (.fork 6312 (.one 6312 Outputs.chunk06312)
    (.one 6313 Outputs.chunk06313)) (.fork 7445 (.one 7445 Outputs.chunk07445) (.one 7540 Outputs.chunk07540))))
    (.fork 7547 (.fork 7544 (.fork 7541 (.one 7541 Outputs.chunk07541) (.one 7544 Outputs.chunk07544)) (.fork 7545
    (.one 7545 Outputs.chunk07545) (.one 7547 Outputs.chunk07547))) (.fork 7549 (.fork 7548 (.one 7548
    Outputs.chunk07548) (.one 7549 Outputs.chunk07549)) (.fork 7550 (.one 7550 Outputs.chunk07550) (.one 7551
    Outputs.chunk07551))))) (.fork 8355 (.fork 7555 (.fork 7553 (.fork 7552 (.one 7552 Outputs.chunk07552) (.one 7553
    Outputs.chunk07553)) (.fork 7554 (.one 7554 Outputs.chunk07554) (.one 7555 Outputs.chunk07555))) (.fork 8059
    (.fork 7556 (.one 7556 Outputs.chunk07556) (.one 8059 Outputs.chunk08059)) (.fork 8160 (.one 8160
    Outputs.chunk08160) (.one 8355 Outputs.chunk08355)))) (.fork 8380 (.fork 8367 (.fork 8361 (.one 8361
    Outputs.chunk08361) (.one 8367 Outputs.chunk08367)) (.fork 8373 (.one 8373 Outputs.chunk08373) (.one 8380
    Outputs.chunk08380))) (.fork 8392 (.fork 8386 (.one 8386 Outputs.chunk08386) (.one 8392 Outputs.chunk08392))
    (.fork 8393 (.one 8393 Outputs.chunk08393) (.one 8394 Outputs.chunk08394))))))) (.fork 8426 (.fork 8410
    (.fork 8402 (.fork 8398 (.fork 8396 (.fork 8395 (.one 8395 Outputs.chunk08395) (.one 8396 Outputs.chunk08396))
    (.fork 8397 (.one 8397 Outputs.chunk08397) (.one 8398 Outputs.chunk08398))) (.fork 8400 (.fork 8399 (.one 8399
    Outputs.chunk08399) (.one 8400 Outputs.chunk08400)) (.fork 8401 (.one 8401 Outputs.chunk08401) (.one 8402
    Outputs.chunk08402)))) (.fork 8406 (.fork 8404 (.fork 8403 (.one 8403 Outputs.chunk08403) (.one 8404
    Outputs.chunk08404)) (.fork 8405 (.one 8405 Outputs.chunk08405) (.one 8406 Outputs.chunk08406))) (.fork 8408
    (.fork 8407 (.one 8407 Outputs.chunk08407) (.one 8408 Outputs.chunk08408)) (.fork 8409 (.one 8409
    Outputs.chunk08409) (.one 8410 Outputs.chunk08410))))) (.fork 8418 (.fork 8414 (.fork 8412 (.fork 8411 (.one 8411
    Outputs.chunk08411) (.one 8412 Outputs.chunk08412)) (.fork 8413 (.one 8413 Outputs.chunk08413) (.one 8414
    Outputs.chunk08414))) (.fork 8416 (.fork 8415 (.one 8415 Outputs.chunk08415) (.one 8416 Outputs.chunk08416))
    (.fork 8417 (.one 8417 Outputs.chunk08417) (.one 8418 Outputs.chunk08418)))) (.fork 8422 (.fork 8420 (.fork 8419
    (.one 8419 Outputs.chunk08419) (.one 8420 Outputs.chunk08420)) (.fork 8421 (.one 8421 Outputs.chunk08421)
    (.one 8422 Outputs.chunk08422))) (.fork 8424 (.fork 8423 (.one 8423 Outputs.chunk08423) (.one 8424
    Outputs.chunk08424)) (.fork 8425 (.one 8425 Outputs.chunk08425) (.one 8426 Outputs.chunk08426)))))) (.fork 8442
    (.fork 8434 (.fork 8430 (.fork 8428 (.fork 8427 (.one 8427 Outputs.chunk08427) (.one 8428 Outputs.chunk08428))
    (.fork 8429 (.one 8429 Outputs.chunk08429) (.one 8430 Outputs.chunk08430))) (.fork 8432 (.fork 8431 (.one 8431
    Outputs.chunk08431) (.one 8432 Outputs.chunk08432)) (.fork 8433 (.one 8433 Outputs.chunk08433) (.one 8434
    Outputs.chunk08434)))) (.fork 8438 (.fork 8436 (.fork 8435 (.one 8435 Outputs.chunk08435) (.one 8436
    Outputs.chunk08436)) (.fork 8437 (.one 8437 Outputs.chunk08437) (.one 8438 Outputs.chunk08438))) (.fork 8440
    (.fork 8439 (.one 8439 Outputs.chunk08439) (.one 8440 Outputs.chunk08440)) (.fork 8441 (.one 8441
    Outputs.chunk08441) (.one 8442 Outputs.chunk08442))))) (.fork 8450 (.fork 8446 (.fork 8444 (.fork 8443 (.one 8443
    Outputs.chunk08443) (.one 8444 Outputs.chunk08444)) (.fork 8445 (.one 8445 Outputs.chunk08445) (.one 8446
    Outputs.chunk08446))) (.fork 8448 (.fork 8447 (.one 8447 Outputs.chunk08447) (.one 8448 Outputs.chunk08448))
    (.fork 8449 (.one 8449 Outputs.chunk08449) (.one 8450 Outputs.chunk08450)))) (.fork 8454 (.fork 8452 (.fork 8451
    (.one 8451 Outputs.chunk08451) (.one 8452 Outputs.chunk08452)) (.fork 8453 (.one 8453 Outputs.chunk08453)
    (.one 8454 Outputs.chunk08454))) (.fork 8456 (.fork 8455 (.one 8455 Outputs.chunk08455) (.one 8456
    Outputs.chunk08456)) (.fork 8457 (.one 8457 Outputs.chunk08457) (.one 8458 Outputs.chunk08458))))))))
  cstart := ChunkTree.get (.fork 65 (.fork 55 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 55
    CopyStarts.chunk00055)) (.one 65 CopyStarts.chunk00065)) (.fork 73 (.fork 70 (.one 70 CopyStarts.chunk00070)
    (.one 73 CopyStarts.chunk00073)) (.one 74 CopyStarts.chunk00074)))
  copy := ChunkTree.get (.fork 517 (.fork 410 (.fork 409 (.one 409 Copies.chunk00409) (.one 410 Copies.chunk00410))
    (.fork 411 (.one 411 Copies.chunk00411) (.one 517 Copies.chunk00517))) (.fork 574 (.fork 518 (.one 518
    Copies.chunk00518) (.one 574 Copies.chunk00574)) (.one 586 Copies.chunk00586)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 150528 to 150535. -/
theorem rows000 : run test 150528 8 = true := by decide +kernel
/-- Rows 150536 to 150543. -/
theorem rows001 : run test 150536 8 = true := by decide +kernel
/-- Rows 150544 to 150551. -/
theorem rows002 : run test 150544 8 = true := by decide +kernel
/-- Rows 150552 to 150559. -/
theorem rows003 : run test 150552 8 = true := by decide +kernel
/-- Rows 150560 to 150567. -/
theorem rows004 : run test 150560 8 = true := by decide +kernel
/-- Rows 150568 to 150575. -/
theorem rows005 : run test 150568 8 = true := by decide +kernel
/-- Rows 150576 to 150583. -/
theorem rows006 : run test 150576 8 = true := by decide +kernel
/-- Rows 150584 to 150591. -/
theorem rows007 : run test 150584 8 = true := by decide +kernel
/-- Rows 150592 to 150599. -/
theorem rows008 : run test 150592 8 = true := by decide +kernel
/-- Rows 150600 to 150607. -/
theorem rows009 : run test 150600 8 = true := by decide +kernel
/-- Rows 150608 to 150615. -/
theorem rows010 : run test 150608 8 = true := by decide +kernel
/-- Rows 150616 to 150623. -/
theorem rows011 : run test 150616 8 = true := by decide +kernel
/-- Rows 150624 to 150631. -/
theorem rows012 : run test 150624 8 = true := by decide +kernel
/-- Rows 150632 to 150639. -/
theorem rows013 : run test 150632 8 = true := by decide +kernel
/-- Rows 150640 to 150647. -/
theorem rows014 : run test 150640 8 = true := by decide +kernel
/-- Rows 150648 to 150655. -/
theorem rows015 : run test 150648 8 = true := by decide +kernel
/-- Rows 150656 to 150663. -/
theorem rows016 : run test 150656 8 = true := by decide +kernel
/-- Rows 150664 to 150671. -/
theorem rows017 : run test 150664 8 = true := by decide +kernel
/-- Rows 150672 to 150679. -/
theorem rows018 : run test 150672 8 = true := by decide +kernel
/-- Rows 150680 to 150687. -/
theorem rows019 : run test 150680 8 = true := by decide +kernel
/-- Rows 150688 to 150695. -/
theorem rows020 : run test 150688 8 = true := by decide +kernel
/-- Rows 150696 to 150703. -/
theorem rows021 : run test 150696 8 = true := by decide +kernel
/-- Rows 150704 to 150711. -/
theorem rows022 : run test 150704 8 = true := by decide +kernel
/-- Rows 150712 to 150719. -/
theorem rows023 : run test 150712 8 = true := by decide +kernel
/-- Rows 150720 to 150727. -/
theorem rows024 : run test 150720 8 = true := by decide +kernel
/-- Rows 150728 to 150735. -/
theorem rows025 : run test 150728 8 = true := by decide +kernel
/-- Rows 150736 to 150743. -/
theorem rows026 : run test 150736 8 = true := by decide +kernel
/-- Rows 150744 to 150751. -/
theorem rows027 : run test 150744 8 = true := by decide +kernel
/-- Rows 150752 to 150759. -/
theorem rows028 : run test 150752 8 = true := by decide +kernel
/-- Rows 150760 to 150767. -/
theorem rows029 : run test 150760 8 = true := by decide +kernel
/-- Rows 150768 to 150775. -/
theorem rows030 : run test 150768 8 = true := by decide +kernel
/-- Rows 150776 to 150783. -/
theorem rows031 : run test 150776 8 = true := by decide +kernel
/-- Rows 150784 to 150791. -/
theorem rows032 : run test 150784 8 = true := by decide +kernel
/-- Rows 150792 to 150799. -/
theorem rows033 : run test 150792 8 = true := by decide +kernel
/-- Rows 150800 to 150807. -/
theorem rows034 : run test 150800 8 = true := by decide +kernel
/-- Rows 150808 to 150815. -/
theorem rows035 : run test 150808 8 = true := by decide +kernel
/-- Rows 150816 to 150823. -/
theorem rows036 : run test 150816 8 = true := by decide +kernel
/-- Rows 150824 to 150831. -/
theorem rows037 : run test 150824 8 = true := by decide +kernel
/-- Rows 150832 to 150839. -/
theorem rows038 : run test 150832 8 = true := by decide +kernel
/-- Rows 150840 to 150847. -/
theorem rows039 : run test 150840 8 = true := by decide +kernel
/-- Rows 150848 to 150855. -/
theorem rows040 : run test 150848 8 = true := by decide +kernel
/-- Rows 150856 to 150863. -/
theorem rows041 : run test 150856 8 = true := by decide +kernel
/-- Rows 150864 to 150871. -/
theorem rows042 : run test 150864 8 = true := by decide +kernel
/-- Rows 150872 to 150879. -/
theorem rows043 : run test 150872 8 = true := by decide +kernel
/-- Rows 150880 to 150887. -/
theorem rows044 : run test 150880 8 = true := by decide +kernel
/-- Rows 150888 to 150895. -/
theorem rows045 : run test 150888 8 = true := by decide +kernel
/-- Rows 150896 to 150903. -/
theorem rows046 : run test 150896 8 = true := by decide +kernel
/-- Rows 150904 to 150911. -/
theorem rows047 : run test 150904 8 = true := by decide +kernel
/-- Rows 150912 to 150919. -/
theorem rows048 : run test 150912 8 = true := by decide +kernel
/-- Rows 150920 to 150927. -/
theorem rows049 : run test 150920 8 = true := by decide +kernel
/-- Rows 150928 to 150935. -/
theorem rows050 : run test 150928 8 = true := by decide +kernel
/-- Rows 150936 to 150943. -/
theorem rows051 : run test 150936 8 = true := by decide +kernel
/-- Rows 150944 to 150951. -/
theorem rows052 : run test 150944 8 = true := by decide +kernel
/-- Rows 150952 to 150959. -/
theorem rows053 : run test 150952 8 = true := by decide +kernel
/-- Rows 150960 to 150967. -/
theorem rows054 : run test 150960 8 = true := by decide +kernel
/-- Rows 150968 to 150975. -/
theorem rows055 : run test 150968 8 = true := by decide +kernel
/-- Rows 150976 to 150983. -/
theorem rows056 : run test 150976 8 = true := by decide +kernel
/-- Rows 150984 to 150991. -/
theorem rows057 : run test 150984 8 = true := by decide +kernel
/-- Rows 150992 to 150999. -/
theorem rows058 : run test 150992 8 = true := by decide +kernel
/-- Rows 151000 to 151007. -/
theorem rows059 : run test 151000 8 = true := by decide +kernel
/-- Rows 151008 to 151015. -/
theorem rows060 : run test 151008 8 = true := by decide +kernel
/-- Rows 151016 to 151023. -/
theorem rows061 : run test 151016 8 = true := by decide +kernel
/-- Rows 151024 to 151031. -/
theorem rows062 : run test 151024 8 = true := by decide +kernel
/-- Rows 151032 to 151039. -/
theorem rows063 : run test 151032 8 = true := by decide +kernel
/-- Rows 151040 to 151047. -/
theorem rows064 : run test 151040 8 = true := by decide +kernel
/-- Rows 151048 to 151055. -/
theorem rows065 : run test 151048 8 = true := by decide +kernel
/-- Rows 151056 to 151063. -/
theorem rows066 : run test 151056 8 = true := by decide +kernel
/-- Rows 151064 to 151071. -/
theorem rows067 : run test 151064 8 = true := by decide +kernel
/-- Rows 151072 to 151079. -/
theorem rows068 : run test 151072 8 = true := by decide +kernel
/-- Rows 151080 to 151087. -/
theorem rows069 : run test 151080 8 = true := by decide +kernel
/-- Rows 151088 to 151095. -/
theorem rows070 : run test 151088 8 = true := by decide +kernel
/-- Rows 151096 to 151103. -/
theorem rows071 : run test 151096 8 = true := by decide +kernel
/-- Rows 151104 to 151111. -/
theorem rows072 : run test 151104 8 = true := by decide +kernel
/-- Rows 151112 to 151119. -/
theorem rows073 : run test 151112 8 = true := by decide +kernel
/-- Rows 151120 to 151127. -/
theorem rows074 : run test 151120 8 = true := by decide +kernel
/-- Rows 151128 to 151135. -/
theorem rows075 : run test 151128 8 = true := by decide +kernel
/-- Rows 151136 to 151143. -/
theorem rows076 : run test 151136 8 = true := by decide +kernel
/-- Rows 151144 to 151151. -/
theorem rows077 : run test 151144 8 = true := by decide +kernel
/-- Rows 151152 to 151159. -/
theorem rows078 : run test 151152 8 = true := by decide +kernel
/-- Rows 151160 to 151167. -/
theorem rows079 : run test 151160 8 = true := by decide +kernel
/-- Rows 151168 to 151175. -/
theorem rows080 : run test 151168 8 = true := by decide +kernel
/-- Rows 151176 to 151183. -/
theorem rows081 : run test 151176 8 = true := by decide +kernel
/-- Rows 151184 to 151191. -/
theorem rows082 : run test 151184 8 = true := by decide +kernel
/-- Rows 151192 to 151199. -/
theorem rows083 : run test 151192 8 = true := by decide +kernel
/-- Rows 151200 to 151207. -/
theorem rows084 : run test 151200 8 = true := by decide +kernel
/-- Rows 151208 to 151215. -/
theorem rows085 : run test 151208 8 = true := by decide +kernel
/-- Rows 151216 to 151223. -/
theorem rows086 : run test 151216 8 = true := by decide +kernel
/-- Rows 151224 to 151231. -/
theorem rows087 : run test 151224 8 = true := by decide +kernel
/-- Rows 151232 to 151239. -/
theorem rows088 : run test 151232 8 = true := by decide +kernel
/-- Rows 151240 to 151247. -/
theorem rows089 : run test 151240 8 = true := by decide +kernel
/-- Rows 151248 to 151255. -/
theorem rows090 : run test 151248 8 = true := by decide +kernel
/-- Rows 151256 to 151263. -/
theorem rows091 : run test 151256 8 = true := by decide +kernel
/-- Rows 151264 to 151271. -/
theorem rows092 : run test 151264 8 = true := by decide +kernel
/-- Rows 151272 to 151279. -/
theorem rows093 : run test 151272 8 = true := by decide +kernel
/-- Rows 151280 to 151287. -/
theorem rows094 : run test 151280 8 = true := by decide +kernel
/-- Rows 151288 to 151295. -/
theorem rows095 : run test 151288 8 = true := by decide +kernel
/-- Rows 151296 to 151303. -/
theorem rows096 : run test 151296 8 = true := by decide +kernel
/-- Rows 151304 to 151311. -/
theorem rows097 : run test 151304 8 = true := by decide +kernel
/-- Rows 151312 to 151319. -/
theorem rows098 : run test 151312 8 = true := by decide +kernel
/-- Rows 151320 to 151327. -/
theorem rows099 : run test 151320 8 = true := by decide +kernel
/-- Rows 151328 to 151335. -/
theorem rows100 : run test 151328 8 = true := by decide +kernel
/-- Rows 151336 to 151343. -/
theorem rows101 : run test 151336 8 = true := by decide +kernel
/-- Rows 151344 to 151351. -/
theorem rows102 : run test 151344 8 = true := by decide +kernel
/-- Rows 151352 to 151359. -/
theorem rows103 : run test 151352 8 = true := by decide +kernel
/-- Rows 151360 to 151367. -/
theorem rows104 : run test 151360 8 = true := by decide +kernel
/-- Rows 151368 to 151375. -/
theorem rows105 : run test 151368 8 = true := by decide +kernel
/-- Rows 151376 to 151383. -/
theorem rows106 : run test 151376 8 = true := by decide +kernel
/-- Rows 151384 to 151391. -/
theorem rows107 : run test 151384 8 = true := by decide +kernel
/-- Rows 151392 to 151399. -/
theorem rows108 : run test 151392 8 = true := by decide +kernel
/-- Rows 151400 to 151407. -/
theorem rows109 : run test 151400 8 = true := by decide +kernel
/-- Rows 151408 to 151415. -/
theorem rows110 : run test 151408 8 = true := by decide +kernel
/-- Rows 151416 to 151423. -/
theorem rows111 : run test 151416 8 = true := by decide +kernel
/-- Rows 151424 to 151431. -/
theorem rows112 : run test 151424 8 = true := by decide +kernel
/-- Rows 151432 to 151439. -/
theorem rows113 : run test 151432 8 = true := by decide +kernel
/-- Rows 151440 to 151447. -/
theorem rows114 : run test 151440 8 = true := by decide +kernel
/-- Rows 151448 to 151455. -/
theorem rows115 : run test 151448 8 = true := by decide +kernel
/-- Rows 151456 to 151463. -/
theorem rows116 : run test 151456 8 = true := by decide +kernel
/-- Rows 151464 to 151471. -/
theorem rows117 : run test 151464 8 = true := by decide +kernel
/-- Rows 151472 to 151479. -/
theorem rows118 : run test 151472 8 = true := by decide +kernel
/-- Rows 151480 to 151487. -/
theorem rows119 : run test 151480 8 = true := by decide +kernel
/-- Rows 151488 to 151495. -/
theorem rows120 : run test 151488 8 = true := by decide +kernel
/-- Rows 151496 to 151503. -/
theorem rows121 : run test 151496 8 = true := by decide +kernel
/-- Rows 151504 to 151511. -/
theorem rows122 : run test 151504 8 = true := by decide +kernel
/-- Rows 151512 to 151519. -/
theorem rows123 : run test 151512 8 = true := by decide +kernel
/-- Rows 151520 to 151527. -/
theorem rows124 : run test 151520 8 = true := by decide +kernel
/-- Rows 151528 to 151535. -/
theorem rows125 : run test 151528 8 = true := by decide +kernel
/-- Rows 151536 to 151543. -/
theorem rows126 : run test 151536 8 = true := by decide +kernel
/-- Rows 151544 to 151551. -/
theorem rows127 : run test 151544 8 = true := by decide +kernel

/-- Rows 150528 to 150655 pass. -/
theorem upto0016 : Upto test 150528 128 :=
  Upto.nil (p := test) (a := 150528) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 150528 to 150783 pass. -/
theorem upto0032 : Upto test 150528 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 150528 to 150911 pass. -/
theorem upto0048 : Upto test 150528 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 150528 to 151039 pass. -/
theorem upto0064 : Upto test 150528 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 150528 to 151167 pass. -/
theorem upto0080 : Upto test 150528 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 150528 to 151295 pass. -/
theorem upto0096 : Upto test 150528 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 150528 to 151423 pass. -/
theorem upto0112 : Upto test 150528 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 150528 to 151551 pass. -/
theorem rows : Upto test 150528 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part147

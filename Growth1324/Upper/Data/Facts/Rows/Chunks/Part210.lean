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
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part142

/-! Rows 215040 to 216063 of the row test, window 210 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part210` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part210
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[303,304,305,306,694,695,839,840,841,842,843],[210],[37,38,86,104,
    105],[3376,3380,3385,3386,3395,3397,3398,3399,3400,3401,3402,3403,3404,3405,3406,3407,3408,3409,3410,3411,3412,
    3413,3414,3415,3416,3417,3418,3419,3420,3421,3422,3423,3424,3425,3426,3427,3428,3429,3430,3431,3432,3433,3434,
    3435,3436,3437,3438,3439,3440,3441,3442,3443,3444,3445,3446,3459,3464,3465,3469,3470,3471,3472,3473,3474,3475,
    9455,9456,9457,9459,9460,9461,9462,9463,9464,9465,9466,9469,9470,9471,9472,9473,9474,9475,9476,9477,9478,11096,
    11097,11098,11099,11100,11101,11102,11103,11104,11105,11106,11107,11108,11109,11110,11111,11112,11113,11114,11115,
    11116,11117,11118,11119,11120,11121,11122,11123,11124,11125,11126,11127,11128,11129,11130,11131,11132,11133,11134,
    11135,11136,11137,11138,11139,11140,11141,11142,11143,11144,11145],[37,38,86,105],[316,317,318,319,320,322,323,
    324,655,656,657,779,780],[35],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 695 (.fork 305 (.fork 304 (.fork 303 (.one 303 Edges.chunk00303) (.one 304
    Edges.chunk00304)) (.one 305 Edges.chunk00305)) (.fork 694 (.fork 306 (.one 306 Edges.chunk00306) (.one 694
    Edges.chunk00694)) (.one 695 Edges.chunk00695))) (.fork 841 (.fork 840 (.fork 839 (.one 839 Edges.chunk00839)
    (.one 840 Edges.chunk00840)) (.one 841 Edges.chunk00841)) (.fork 842 (.one 842 Edges.chunk00842) (.one 843
    Edges.chunk00843))))
  gauge := ChunkTree.get (.one 210 Gauges.chunk00210)
  start := ChunkTree.get (.fork 86 (.fork 38 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 38
    OutputStarts.chunk00038)) (.one 86 OutputStarts.chunk00086)) (.fork 104 (.one 104 OutputStarts.chunk00104)
    (.one 105 OutputStarts.chunk00105)))
  out := ChunkTree.get (.fork 9457 (.fork 3425 (.fork 3408 (.fork 3400 (.fork 3395 (.fork 3385 (.fork 3380
    (.fork 3376 (.one 3376 Outputs.chunk03376) (.one 3380 Outputs.chunk03380)) (.one 3385 Outputs.chunk03385))
    (.fork 3386 (.one 3386 Outputs.chunk03386) (.one 3395 Outputs.chunk03395))) (.fork 3398 (.fork 3397 (.one 3397
    Outputs.chunk03397) (.one 3398 Outputs.chunk03398)) (.fork 3399 (.one 3399 Outputs.chunk03399) (.one 3400
    Outputs.chunk03400)))) (.fork 3404 (.fork 3402 (.fork 3401 (.one 3401 Outputs.chunk03401) (.one 3402
    Outputs.chunk03402)) (.fork 3403 (.one 3403 Outputs.chunk03403) (.one 3404 Outputs.chunk03404))) (.fork 3406
    (.fork 3405 (.one 3405 Outputs.chunk03405) (.one 3406 Outputs.chunk03406)) (.fork 3407 (.one 3407
    Outputs.chunk03407) (.one 3408 Outputs.chunk03408))))) (.fork 3417 (.fork 3413 (.fork 3411 (.fork 3410
    (.fork 3409 (.one 3409 Outputs.chunk03409) (.one 3410 Outputs.chunk03410)) (.one 3411 Outputs.chunk03411))
    (.fork 3412 (.one 3412 Outputs.chunk03412) (.one 3413 Outputs.chunk03413))) (.fork 3415 (.fork 3414 (.one 3414
    Outputs.chunk03414) (.one 3415 Outputs.chunk03415)) (.fork 3416 (.one 3416 Outputs.chunk03416) (.one 3417
    Outputs.chunk03417)))) (.fork 3421 (.fork 3419 (.fork 3418 (.one 3418 Outputs.chunk03418) (.one 3419
    Outputs.chunk03419)) (.fork 3420 (.one 3420 Outputs.chunk03420) (.one 3421 Outputs.chunk03421))) (.fork 3423
    (.fork 3422 (.one 3422 Outputs.chunk03422) (.one 3423 Outputs.chunk03423)) (.fork 3424 (.one 3424
    Outputs.chunk03424) (.one 3425 Outputs.chunk03425)))))) (.fork 3442 (.fork 3434 (.fork 3430 (.fork 3428
    (.fork 3427 (.fork 3426 (.one 3426 Outputs.chunk03426) (.one 3427 Outputs.chunk03427)) (.one 3428
    Outputs.chunk03428)) (.fork 3429 (.one 3429 Outputs.chunk03429) (.one 3430 Outputs.chunk03430))) (.fork 3432
    (.fork 3431 (.one 3431 Outputs.chunk03431) (.one 3432 Outputs.chunk03432)) (.fork 3433 (.one 3433
    Outputs.chunk03433) (.one 3434 Outputs.chunk03434)))) (.fork 3438 (.fork 3436 (.fork 3435 (.one 3435
    Outputs.chunk03435) (.one 3436 Outputs.chunk03436)) (.fork 3437 (.one 3437 Outputs.chunk03437) (.one 3438
    Outputs.chunk03438))) (.fork 3440 (.fork 3439 (.one 3439 Outputs.chunk03439) (.one 3440 Outputs.chunk03440))
    (.fork 3441 (.one 3441 Outputs.chunk03441) (.one 3442 Outputs.chunk03442))))) (.fork 3470 (.fork 3459 (.fork 3445
    (.fork 3444 (.fork 3443 (.one 3443 Outputs.chunk03443) (.one 3444 Outputs.chunk03444)) (.one 3445
    Outputs.chunk03445)) (.fork 3446 (.one 3446 Outputs.chunk03446) (.one 3459 Outputs.chunk03459))) (.fork 3465
    (.fork 3464 (.one 3464 Outputs.chunk03464) (.one 3465 Outputs.chunk03465)) (.fork 3469 (.one 3469
    Outputs.chunk03469) (.one 3470 Outputs.chunk03470)))) (.fork 3474 (.fork 3472 (.fork 3471 (.one 3471
    Outputs.chunk03471) (.one 3472 Outputs.chunk03472)) (.fork 3473 (.one 3473 Outputs.chunk03473) (.one 3474
    Outputs.chunk03474))) (.fork 9455 (.fork 3475 (.one 3475 Outputs.chunk03475) (.one 9455 Outputs.chunk09455))
    (.fork 9456 (.one 9456 Outputs.chunk09456) (.one 9457 Outputs.chunk09457))))))) (.fork 11111 (.fork 9477
    (.fork 9469 (.fork 9463 (.fork 9461 (.fork 9460 (.fork 9459 (.one 9459 Outputs.chunk09459) (.one 9460
    Outputs.chunk09460)) (.one 9461 Outputs.chunk09461)) (.fork 9462 (.one 9462 Outputs.chunk09462) (.one 9463
    Outputs.chunk09463))) (.fork 9465 (.fork 9464 (.one 9464 Outputs.chunk09464) (.one 9465 Outputs.chunk09465))
    (.fork 9466 (.one 9466 Outputs.chunk09466) (.one 9469 Outputs.chunk09469)))) (.fork 9473 (.fork 9471 (.fork 9470
    (.one 9470 Outputs.chunk09470) (.one 9471 Outputs.chunk09471)) (.fork 9472 (.one 9472 Outputs.chunk09472)
    (.one 9473 Outputs.chunk09473))) (.fork 9475 (.fork 9474 (.one 9474 Outputs.chunk09474) (.one 9475
    Outputs.chunk09475)) (.fork 9476 (.one 9476 Outputs.chunk09476) (.one 9477 Outputs.chunk09477))))) (.fork 11103
    (.fork 11099 (.fork 11097 (.fork 11096 (.fork 9478 (.one 9478 Outputs.chunk09478) (.one 11096
    Outputs.chunk11096)) (.one 11097 Outputs.chunk11097)) (.fork 11098 (.one 11098 Outputs.chunk11098) (.one 11099
    Outputs.chunk11099))) (.fork 11101 (.fork 11100 (.one 11100 Outputs.chunk11100) (.one 11101 Outputs.chunk11101))
    (.fork 11102 (.one 11102 Outputs.chunk11102) (.one 11103 Outputs.chunk11103)))) (.fork 11107 (.fork 11105
    (.fork 11104 (.one 11104 Outputs.chunk11104) (.one 11105 Outputs.chunk11105)) (.fork 11106 (.one 11106
    Outputs.chunk11106) (.one 11107 Outputs.chunk11107))) (.fork 11109 (.fork 11108 (.one 11108 Outputs.chunk11108)
    (.one 11109 Outputs.chunk11109)) (.fork 11110 (.one 11110 Outputs.chunk11110) (.one 11111
    Outputs.chunk11111)))))) (.fork 11128 (.fork 11120 (.fork 11116 (.fork 11114 (.fork 11113 (.fork 11112
    (.one 11112 Outputs.chunk11112) (.one 11113 Outputs.chunk11113)) (.one 11114 Outputs.chunk11114)) (.fork 11115
    (.one 11115 Outputs.chunk11115) (.one 11116 Outputs.chunk11116))) (.fork 11118 (.fork 11117 (.one 11117
    Outputs.chunk11117) (.one 11118 Outputs.chunk11118)) (.fork 11119 (.one 11119 Outputs.chunk11119) (.one 11120
    Outputs.chunk11120)))) (.fork 11124 (.fork 11122 (.fork 11121 (.one 11121 Outputs.chunk11121) (.one 11122
    Outputs.chunk11122)) (.fork 11123 (.one 11123 Outputs.chunk11123) (.one 11124 Outputs.chunk11124))) (.fork 11126
    (.fork 11125 (.one 11125 Outputs.chunk11125) (.one 11126 Outputs.chunk11126)) (.fork 11127 (.one 11127
    Outputs.chunk11127) (.one 11128 Outputs.chunk11128))))) (.fork 11137 (.fork 11133 (.fork 11131 (.fork 11130
    (.fork 11129 (.one 11129 Outputs.chunk11129) (.one 11130 Outputs.chunk11130)) (.one 11131 Outputs.chunk11131))
    (.fork 11132 (.one 11132 Outputs.chunk11132) (.one 11133 Outputs.chunk11133))) (.fork 11135 (.fork 11134
    (.one 11134 Outputs.chunk11134) (.one 11135 Outputs.chunk11135)) (.fork 11136 (.one 11136 Outputs.chunk11136)
    (.one 11137 Outputs.chunk11137)))) (.fork 11141 (.fork 11139 (.fork 11138 (.one 11138 Outputs.chunk11138)
    (.one 11139 Outputs.chunk11139)) (.fork 11140 (.one 11140 Outputs.chunk11140) (.one 11141 Outputs.chunk11141)))
    (.fork 11143 (.fork 11142 (.one 11142 Outputs.chunk11142) (.one 11143 Outputs.chunk11143)) (.fork 11144
    (.one 11144 Outputs.chunk11144) (.one 11145 Outputs.chunk11145))))))))
  cstart := ChunkTree.get (.fork 38 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 38 CopyStarts.chunk00038))
    (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 105 CopyStarts.chunk00105)))
  copy := ChunkTree.get (.fork 323 (.fork 319 (.fork 317 (.fork 316 (.one 316 Copies.chunk00316) (.one 317
    Copies.chunk00317)) (.fork 318 (.one 318 Copies.chunk00318) (.one 319 Copies.chunk00319))) (.fork 322 (.fork 320
    (.one 320 Copies.chunk00320) (.one 322 Copies.chunk00322)) (.one 323 Copies.chunk00323))) (.fork 656 (.fork 655
    (.fork 324 (.one 324 Copies.chunk00324) (.one 655 Copies.chunk00655)) (.one 656 Copies.chunk00656)) (.fork 779
    (.fork 657 (.one 657 Copies.chunk00657) (.one 779 Copies.chunk00779)) (.one 780 Copies.chunk00780))))
  label := ChunkTree.get (.one 35 Labels.chunk00035)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 215040 to 215047. -/
theorem rows000 : run test 215040 8 = true := by decide +kernel
/-- Rows 215048 to 215055. -/
theorem rows001 : run test 215048 8 = true := by decide +kernel
/-- Rows 215056 to 215063. -/
theorem rows002 : run test 215056 8 = true := by decide +kernel
/-- Rows 215064 to 215071. -/
theorem rows003 : run test 215064 8 = true := by decide +kernel
/-- Rows 215072 to 215079. -/
theorem rows004 : run test 215072 8 = true := by decide +kernel
/-- Rows 215080 to 215087. -/
theorem rows005 : run test 215080 8 = true := by decide +kernel
/-- Rows 215088 to 215095. -/
theorem rows006 : run test 215088 8 = true := by decide +kernel
/-- Rows 215096 to 215103. -/
theorem rows007 : run test 215096 8 = true := by decide +kernel
/-- Rows 215104 to 215111. -/
theorem rows008 : run test 215104 8 = true := by decide +kernel
/-- Rows 215112 to 215119. -/
theorem rows009 : run test 215112 8 = true := by decide +kernel
/-- Rows 215120 to 215127. -/
theorem rows010 : run test 215120 8 = true := by decide +kernel
/-- Rows 215128 to 215135. -/
theorem rows011 : run test 215128 8 = true := by decide +kernel
/-- Rows 215136 to 215143. -/
theorem rows012 : run test 215136 8 = true := by decide +kernel
/-- Rows 215144 to 215151. -/
theorem rows013 : run test 215144 8 = true := by decide +kernel
/-- Rows 215152 to 215159. -/
theorem rows014 : run test 215152 8 = true := by decide +kernel
/-- Rows 215160 to 215167. -/
theorem rows015 : run test 215160 8 = true := by decide +kernel
/-- Rows 215168 to 215175. -/
theorem rows016 : run test 215168 8 = true := by decide +kernel
/-- Rows 215176 to 215183. -/
theorem rows017 : run test 215176 8 = true := by decide +kernel
/-- Rows 215184 to 215191. -/
theorem rows018 : run test 215184 8 = true := by decide +kernel
/-- Rows 215192 to 215199. -/
theorem rows019 : run test 215192 8 = true := by decide +kernel
/-- Rows 215200 to 215207. -/
theorem rows020 : run test 215200 8 = true := by decide +kernel
/-- Rows 215208 to 215215. -/
theorem rows021 : run test 215208 8 = true := by decide +kernel
/-- Rows 215216 to 215223. -/
theorem rows022 : run test 215216 8 = true := by decide +kernel
/-- Rows 215224 to 215231. -/
theorem rows023 : run test 215224 8 = true := by decide +kernel
/-- Rows 215232 to 215239. -/
theorem rows024 : run test 215232 8 = true := by decide +kernel
/-- Rows 215240 to 215247. -/
theorem rows025 : run test 215240 8 = true := by decide +kernel
/-- Rows 215248 to 215255. -/
theorem rows026 : run test 215248 8 = true := by decide +kernel
/-- Rows 215256 to 215263. -/
theorem rows027 : run test 215256 8 = true := by decide +kernel
/-- Rows 215264 to 215271. -/
theorem rows028 : run test 215264 8 = true := by decide +kernel
/-- Rows 215272 to 215279. -/
theorem rows029 : run test 215272 8 = true := by decide +kernel
/-- Rows 215280 to 215287. -/
theorem rows030 : run test 215280 8 = true := by decide +kernel
/-- Rows 215288 to 215295. -/
theorem rows031 : run test 215288 8 = true := by decide +kernel
/-- Rows 215296 to 215303. -/
theorem rows032 : run test 215296 8 = true := by decide +kernel
/-- Rows 215304 to 215311. -/
theorem rows033 : run test 215304 8 = true := by decide +kernel
/-- Rows 215312 to 215319. -/
theorem rows034 : run test 215312 8 = true := by decide +kernel
/-- Rows 215320 to 215327. -/
theorem rows035 : run test 215320 8 = true := by decide +kernel
/-- Rows 215328 to 215335. -/
theorem rows036 : run test 215328 8 = true := by decide +kernel
/-- Rows 215336 to 215343. -/
theorem rows037 : run test 215336 8 = true := by decide +kernel
/-- Rows 215344 to 215351. -/
theorem rows038 : run test 215344 8 = true := by decide +kernel
/-- Rows 215352 to 215359. -/
theorem rows039 : run test 215352 8 = true := by decide +kernel
/-- Rows 215360 to 215367. -/
theorem rows040 : run test 215360 8 = true := by decide +kernel
/-- Rows 215368 to 215375. -/
theorem rows041 : run test 215368 8 = true := by decide +kernel
/-- Rows 215376 to 215383. -/
theorem rows042 : run test 215376 8 = true := by decide +kernel
/-- Rows 215384 to 215391. -/
theorem rows043 : run test 215384 8 = true := by decide +kernel
/-- Rows 215392 to 215399. -/
theorem rows044 : run test 215392 8 = true := by decide +kernel
/-- Rows 215400 to 215407. -/
theorem rows045 : run test 215400 8 = true := by decide +kernel
/-- Rows 215408 to 215415. -/
theorem rows046 : run test 215408 8 = true := by decide +kernel
/-- Rows 215416 to 215423. -/
theorem rows047 : run test 215416 8 = true := by decide +kernel
/-- Rows 215424 to 215431. -/
theorem rows048 : run test 215424 8 = true := by decide +kernel
/-- Rows 215432 to 215439. -/
theorem rows049 : run test 215432 8 = true := by decide +kernel
/-- Rows 215440 to 215447. -/
theorem rows050 : run test 215440 8 = true := by decide +kernel
/-- Rows 215448 to 215455. -/
theorem rows051 : run test 215448 8 = true := by decide +kernel
/-- Rows 215456 to 215463. -/
theorem rows052 : run test 215456 8 = true := by decide +kernel
/-- Rows 215464 to 215471. -/
theorem rows053 : run test 215464 8 = true := by decide +kernel
/-- Rows 215472 to 215479. -/
theorem rows054 : run test 215472 8 = true := by decide +kernel
/-- Rows 215480 to 215487. -/
theorem rows055 : run test 215480 8 = true := by decide +kernel
/-- Rows 215488 to 215495. -/
theorem rows056 : run test 215488 8 = true := by decide +kernel
/-- Rows 215496 to 215503. -/
theorem rows057 : run test 215496 8 = true := by decide +kernel
/-- Rows 215504 to 215511. -/
theorem rows058 : run test 215504 8 = true := by decide +kernel
/-- Rows 215512 to 215519. -/
theorem rows059 : run test 215512 8 = true := by decide +kernel
/-- Rows 215520 to 215527. -/
theorem rows060 : run test 215520 8 = true := by decide +kernel
/-- Rows 215528 to 215535. -/
theorem rows061 : run test 215528 8 = true := by decide +kernel
/-- Rows 215536 to 215543. -/
theorem rows062 : run test 215536 8 = true := by decide +kernel
/-- Rows 215544 to 215551. -/
theorem rows063 : run test 215544 8 = true := by decide +kernel
/-- Rows 215552 to 215559. -/
theorem rows064 : run test 215552 8 = true := by decide +kernel
/-- Rows 215560 to 215567. -/
theorem rows065 : run test 215560 8 = true := by decide +kernel
/-- Rows 215568 to 215575. -/
theorem rows066 : run test 215568 8 = true := by decide +kernel
/-- Rows 215576 to 215583. -/
theorem rows067 : run test 215576 8 = true := by decide +kernel
/-- Rows 215584 to 215591. -/
theorem rows068 : run test 215584 8 = true := by decide +kernel
/-- Rows 215592 to 215599. -/
theorem rows069 : run test 215592 8 = true := by decide +kernel
/-- Rows 215600 to 215607. -/
theorem rows070 : run test 215600 8 = true := by decide +kernel
/-- Rows 215608 to 215615. -/
theorem rows071 : run test 215608 8 = true := by decide +kernel
/-- Rows 215616 to 215623. -/
theorem rows072 : run test 215616 8 = true := by decide +kernel
/-- Rows 215624 to 215631. -/
theorem rows073 : run test 215624 8 = true := by decide +kernel
/-- Rows 215632 to 215639. -/
theorem rows074 : run test 215632 8 = true := by decide +kernel
/-- Rows 215640 to 215647. -/
theorem rows075 : run test 215640 8 = true := by decide +kernel
/-- Rows 215648 to 215655. -/
theorem rows076 : run test 215648 8 = true := by decide +kernel
/-- Rows 215656 to 215663. -/
theorem rows077 : run test 215656 8 = true := by decide +kernel
/-- Rows 215664 to 215671. -/
theorem rows078 : run test 215664 8 = true := by decide +kernel
/-- Rows 215672 to 215679. -/
theorem rows079 : run test 215672 8 = true := by decide +kernel
/-- Rows 215680 to 215687. -/
theorem rows080 : run test 215680 8 = true := by decide +kernel
/-- Rows 215688 to 215695. -/
theorem rows081 : run test 215688 8 = true := by decide +kernel
/-- Rows 215696 to 215703. -/
theorem rows082 : run test 215696 8 = true := by decide +kernel
/-- Rows 215704 to 215711. -/
theorem rows083 : run test 215704 8 = true := by decide +kernel
/-- Rows 215712 to 215719. -/
theorem rows084 : run test 215712 8 = true := by decide +kernel
/-- Rows 215720 to 215727. -/
theorem rows085 : run test 215720 8 = true := by decide +kernel
/-- Rows 215728 to 215735. -/
theorem rows086 : run test 215728 8 = true := by decide +kernel
/-- Rows 215736 to 215743. -/
theorem rows087 : run test 215736 8 = true := by decide +kernel
/-- Rows 215744 to 215751. -/
theorem rows088 : run test 215744 8 = true := by decide +kernel
/-- Rows 215752 to 215759. -/
theorem rows089 : run test 215752 8 = true := by decide +kernel
/-- Rows 215760 to 215767. -/
theorem rows090 : run test 215760 8 = true := by decide +kernel
/-- Rows 215768 to 215775. -/
theorem rows091 : run test 215768 8 = true := by decide +kernel
/-- Rows 215776 to 215783. -/
theorem rows092 : run test 215776 8 = true := by decide +kernel
/-- Rows 215784 to 215791. -/
theorem rows093 : run test 215784 8 = true := by decide +kernel
/-- Rows 215792 to 215799. -/
theorem rows094 : run test 215792 8 = true := by decide +kernel
/-- Rows 215800 to 215807. -/
theorem rows095 : run test 215800 8 = true := by decide +kernel
/-- Rows 215808 to 215815. -/
theorem rows096 : run test 215808 8 = true := by decide +kernel
/-- Rows 215816 to 215823. -/
theorem rows097 : run test 215816 8 = true := by decide +kernel
/-- Rows 215824 to 215831. -/
theorem rows098 : run test 215824 8 = true := by decide +kernel
/-- Rows 215832 to 215839. -/
theorem rows099 : run test 215832 8 = true := by decide +kernel
/-- Rows 215840 to 215847. -/
theorem rows100 : run test 215840 8 = true := by decide +kernel
/-- Rows 215848 to 215855. -/
theorem rows101 : run test 215848 8 = true := by decide +kernel
/-- Rows 215856 to 215863. -/
theorem rows102 : run test 215856 8 = true := by decide +kernel
/-- Rows 215864 to 215871. -/
theorem rows103 : run test 215864 8 = true := by decide +kernel
/-- Rows 215872 to 215879. -/
theorem rows104 : run test 215872 8 = true := by decide +kernel
/-- Rows 215880 to 215887. -/
theorem rows105 : run test 215880 8 = true := by decide +kernel
/-- Rows 215888 to 215895. -/
theorem rows106 : run test 215888 8 = true := by decide +kernel
/-- Rows 215896 to 215903. -/
theorem rows107 : run test 215896 8 = true := by decide +kernel
/-- Rows 215904 to 215911. -/
theorem rows108 : run test 215904 8 = true := by decide +kernel
/-- Rows 215912 to 215919. -/
theorem rows109 : run test 215912 8 = true := by decide +kernel
/-- Rows 215920 to 215927. -/
theorem rows110 : run test 215920 8 = true := by decide +kernel
/-- Rows 215928 to 215935. -/
theorem rows111 : run test 215928 8 = true := by decide +kernel
/-- Rows 215936 to 215943. -/
theorem rows112 : run test 215936 8 = true := by decide +kernel
/-- Rows 215944 to 215951. -/
theorem rows113 : run test 215944 8 = true := by decide +kernel
/-- Rows 215952 to 215959. -/
theorem rows114 : run test 215952 8 = true := by decide +kernel
/-- Rows 215960 to 215967. -/
theorem rows115 : run test 215960 8 = true := by decide +kernel
/-- Rows 215968 to 215975. -/
theorem rows116 : run test 215968 8 = true := by decide +kernel
/-- Rows 215976 to 215983. -/
theorem rows117 : run test 215976 8 = true := by decide +kernel
/-- Rows 215984 to 215991. -/
theorem rows118 : run test 215984 8 = true := by decide +kernel
/-- Rows 215992 to 215999. -/
theorem rows119 : run test 215992 8 = true := by decide +kernel
/-- Rows 216000 to 216007. -/
theorem rows120 : run test 216000 8 = true := by decide +kernel
/-- Rows 216008 to 216015. -/
theorem rows121 : run test 216008 8 = true := by decide +kernel
/-- Rows 216016 to 216023. -/
theorem rows122 : run test 216016 8 = true := by decide +kernel
/-- Rows 216024 to 216031. -/
theorem rows123 : run test 216024 8 = true := by decide +kernel
/-- Rows 216032 to 216039. -/
theorem rows124 : run test 216032 8 = true := by decide +kernel
/-- Rows 216040 to 216047. -/
theorem rows125 : run test 216040 8 = true := by decide +kernel
/-- Rows 216048 to 216055. -/
theorem rows126 : run test 216048 8 = true := by decide +kernel
/-- Rows 216056 to 216063. -/
theorem rows127 : run test 216056 8 = true := by decide +kernel

/-- Rows 215040 to 215167 pass. -/
theorem upto0016 : Upto test 215040 128 :=
  Upto.nil (p := test) (a := 215040) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 215040 to 215295 pass. -/
theorem upto0032 : Upto test 215040 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 215040 to 215423 pass. -/
theorem upto0048 : Upto test 215040 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 215040 to 215551 pass. -/
theorem upto0064 : Upto test 215040 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 215040 to 215679 pass. -/
theorem upto0080 : Upto test 215040 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 215040 to 215807 pass. -/
theorem upto0096 : Upto test 215040 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 215040 to 215935 pass. -/
theorem upto0112 : Upto test 215040 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 215040 to 216063 pass. -/
theorem rows : Upto test 215040 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part210

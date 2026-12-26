import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part186

/-! Rows 323584 to 324607 of the row test, window 316 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part316` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part316
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[408,410,411,413,414,415,416,417,1115,1116,1117,1263,1264,1265,1266,
    1267],[316],[51,52,139,157,158],[5585,5586,5587,5588,5650,5659,5680,5696,5697,5699,5700,5703,5704,5706,5707,5710,
    5712,5713,5715,5716,5717,5718,5719,5720,5721,5722,5732,5733,5736,5739,5740,5742,5745,5746,5747,5748,5749,5762,
    5763,13463,13464,13466,13467,13468,13469,13470,13471,13473,13474,13475,13476,13477,13478,13479,13480,13481,13482,
    13483,13484,13485,13486,13487,13488,13490,13491,14544,14546,14548,14549,14550,14551,14552,14553,14554,14555,14556,
    14557,14558,14559,14560,14561,14562,14563,14564,14565,14566,14567,14568,14569,14570,14571,14572,14573,14574,
    14575],[51,52,139,158],[476,478,479,480,482,483,484,485,486,487,488,489,490,491,492,493,495,918,919,920],[70,71],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 417 (.fork 413 (.fork 410 (.fork 408 (.one 408 Edges.chunk00408) (.one 410
    Edges.chunk00410)) (.fork 411 (.one 411 Edges.chunk00411) (.one 413 Edges.chunk00413))) (.fork 415 (.fork 414
    (.one 414 Edges.chunk00414) (.one 415 Edges.chunk00415)) (.fork 416 (.one 416 Edges.chunk00416) (.one 417
    Edges.chunk00417)))) (.fork 1263 (.fork 1116 (.fork 1115 (.one 1115 Edges.chunk01115) (.one 1116
    Edges.chunk01116)) (.fork 1117 (.one 1117 Edges.chunk01117) (.one 1263 Edges.chunk01263))) (.fork 1265
    (.fork 1264 (.one 1264 Edges.chunk01264) (.one 1265 Edges.chunk01265)) (.fork 1266 (.one 1266 Edges.chunk01266)
    (.one 1267 Edges.chunk01267)))))
  gauge := ChunkTree.get (.one 316 Gauges.chunk00316)
  start := ChunkTree.get (.fork 139 (.fork 52 (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 52
    OutputStarts.chunk00052)) (.one 139 OutputStarts.chunk00139)) (.fork 157 (.one 157 OutputStarts.chunk00157)
    (.one 158 OutputStarts.chunk00158)))
  out := ChunkTree.get (.fork 13473 (.fork 5720 (.fork 5703 (.fork 5659 (.fork 5587 (.fork 5586 (.fork 5585
    (.one 5585 Outputs.chunk05585) (.one 5586 Outputs.chunk05586)) (.one 5587 Outputs.chunk05587)) (.fork 5650
    (.fork 5588 (.one 5588 Outputs.chunk05588) (.one 5650 Outputs.chunk05650)) (.one 5659 Outputs.chunk05659)))
    (.fork 5697 (.fork 5696 (.fork 5680 (.one 5680 Outputs.chunk05680) (.one 5696 Outputs.chunk05696)) (.one 5697
    Outputs.chunk05697)) (.fork 5700 (.fork 5699 (.one 5699 Outputs.chunk05699) (.one 5700 Outputs.chunk05700))
    (.one 5703 Outputs.chunk05703)))) (.fork 5713 (.fork 5707 (.fork 5706 (.fork 5704 (.one 5704 Outputs.chunk05704)
    (.one 5706 Outputs.chunk05706)) (.one 5707 Outputs.chunk05707)) (.fork 5712 (.fork 5710 (.one 5710
    Outputs.chunk05710) (.one 5712 Outputs.chunk05712)) (.one 5713 Outputs.chunk05713))) (.fork 5717 (.fork 5716
    (.fork 5715 (.one 5715 Outputs.chunk05715) (.one 5716 Outputs.chunk05716)) (.one 5717 Outputs.chunk05717))
    (.fork 5719 (.fork 5718 (.one 5718 Outputs.chunk05718) (.one 5719 Outputs.chunk05719)) (.one 5720
    Outputs.chunk05720))))) (.fork 5748 (.fork 5739 (.fork 5732 (.fork 5722 (.fork 5721 (.one 5721
    Outputs.chunk05721) (.one 5722 Outputs.chunk05722)) (.one 5732 Outputs.chunk05732)) (.fork 5736 (.fork 5733
    (.one 5733 Outputs.chunk05733) (.one 5736 Outputs.chunk05736)) (.one 5739 Outputs.chunk05739))) (.fork 5745
    (.fork 5742 (.fork 5740 (.one 5740 Outputs.chunk05740) (.one 5742 Outputs.chunk05742)) (.one 5745
    Outputs.chunk05745)) (.fork 5747 (.fork 5746 (.one 5746 Outputs.chunk05746) (.one 5747 Outputs.chunk05747))
    (.one 5748 Outputs.chunk05748)))) (.fork 13466 (.fork 5763 (.fork 5762 (.fork 5749 (.one 5749 Outputs.chunk05749)
    (.one 5762 Outputs.chunk05762)) (.one 5763 Outputs.chunk05763)) (.fork 13464 (.fork 13463 (.one 13463
    Outputs.chunk13463) (.one 13464 Outputs.chunk13464)) (.one 13466 Outputs.chunk13466))) (.fork 13469 (.fork 13468
    (.fork 13467 (.one 13467 Outputs.chunk13467) (.one 13468 Outputs.chunk13468)) (.one 13469 Outputs.chunk13469))
    (.fork 13471 (.fork 13470 (.one 13470 Outputs.chunk13470) (.one 13471 Outputs.chunk13471)) (.one 13473
    Outputs.chunk13473)))))) (.fork 14552 (.fork 13485 (.fork 13479 (.fork 13476 (.fork 13475 (.fork 13474
    (.one 13474 Outputs.chunk13474) (.one 13475 Outputs.chunk13475)) (.one 13476 Outputs.chunk13476)) (.fork 13478
    (.fork 13477 (.one 13477 Outputs.chunk13477) (.one 13478 Outputs.chunk13478)) (.one 13479 Outputs.chunk13479)))
    (.fork 13482 (.fork 13481 (.fork 13480 (.one 13480 Outputs.chunk13480) (.one 13481 Outputs.chunk13481))
    (.one 13482 Outputs.chunk13482)) (.fork 13484 (.fork 13483 (.one 13483 Outputs.chunk13483) (.one 13484
    Outputs.chunk13484)) (.one 13485 Outputs.chunk13485)))) (.fork 14544 (.fork 13488 (.fork 13487 (.fork 13486
    (.one 13486 Outputs.chunk13486) (.one 13487 Outputs.chunk13487)) (.one 13488 Outputs.chunk13488)) (.fork 13491
    (.fork 13490 (.one 13490 Outputs.chunk13490) (.one 13491 Outputs.chunk13491)) (.one 14544 Outputs.chunk14544)))
    (.fork 14549 (.fork 14548 (.fork 14546 (.one 14546 Outputs.chunk14546) (.one 14548 Outputs.chunk14548))
    (.one 14549 Outputs.chunk14549)) (.fork 14551 (.fork 14550 (.one 14550 Outputs.chunk14550) (.one 14551
    Outputs.chunk14551)) (.one 14552 Outputs.chunk14552))))) (.fork 14564 (.fork 14558 (.fork 14555 (.fork 14554
    (.fork 14553 (.one 14553 Outputs.chunk14553) (.one 14554 Outputs.chunk14554)) (.one 14555 Outputs.chunk14555))
    (.fork 14557 (.fork 14556 (.one 14556 Outputs.chunk14556) (.one 14557 Outputs.chunk14557)) (.one 14558
    Outputs.chunk14558))) (.fork 14561 (.fork 14560 (.fork 14559 (.one 14559 Outputs.chunk14559) (.one 14560
    Outputs.chunk14560)) (.one 14561 Outputs.chunk14561)) (.fork 14563 (.fork 14562 (.one 14562 Outputs.chunk14562)
    (.one 14563 Outputs.chunk14563)) (.one 14564 Outputs.chunk14564)))) (.fork 14570 (.fork 14567 (.fork 14566
    (.fork 14565 (.one 14565 Outputs.chunk14565) (.one 14566 Outputs.chunk14566)) (.one 14567 Outputs.chunk14567))
    (.fork 14569 (.fork 14568 (.one 14568 Outputs.chunk14568) (.one 14569 Outputs.chunk14569)) (.one 14570
    Outputs.chunk14570))) (.fork 14573 (.fork 14572 (.fork 14571 (.one 14571 Outputs.chunk14571) (.one 14572
    Outputs.chunk14572)) (.one 14573 Outputs.chunk14573)) (.fork 14574 (.one 14574 Outputs.chunk14574) (.one 14575
    Outputs.chunk14575)))))))
  cstart := ChunkTree.get (.fork 52 (.fork 51 (.one 51 CopyStarts.chunk00051) (.one 52 CopyStarts.chunk00052))
    (.fork 139 (.one 139 CopyStarts.chunk00139) (.one 158 CopyStarts.chunk00158)))
  copy := ChunkTree.get (.fork 487 (.fork 482 (.fork 479 (.fork 478 (.fork 476 (.one 476 Copies.chunk00476) (.one 478
    Copies.chunk00478)) (.one 479 Copies.chunk00479)) (.fork 480 (.one 480 Copies.chunk00480) (.one 482
    Copies.chunk00482))) (.fork 485 (.fork 484 (.fork 483 (.one 483 Copies.chunk00483) (.one 484 Copies.chunk00484))
    (.one 485 Copies.chunk00485)) (.fork 486 (.one 486 Copies.chunk00486) (.one 487 Copies.chunk00487)))) (.fork 492
    (.fork 490 (.fork 489 (.fork 488 (.one 488 Copies.chunk00488) (.one 489 Copies.chunk00489)) (.one 490
    Copies.chunk00490)) (.fork 491 (.one 491 Copies.chunk00491) (.one 492 Copies.chunk00492))) (.fork 918 (.fork 495
    (.fork 493 (.one 493 Copies.chunk00493) (.one 495 Copies.chunk00495)) (.one 918 Copies.chunk00918)) (.fork 919
    (.one 919 Copies.chunk00919) (.one 920 Copies.chunk00920)))))
  label := ChunkTree.get (.fork 70 (.one 70 Labels.chunk00070) (.one 71 Labels.chunk00071))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 323584 to 323591. -/
theorem rows000 : run test 323584 8 = true := by decide +kernel
/-- Rows 323592 to 323599. -/
theorem rows001 : run test 323592 8 = true := by decide +kernel
/-- Rows 323600 to 323607. -/
theorem rows002 : run test 323600 8 = true := by decide +kernel
/-- Rows 323608 to 323615. -/
theorem rows003 : run test 323608 8 = true := by decide +kernel
/-- Rows 323616 to 323623. -/
theorem rows004 : run test 323616 8 = true := by decide +kernel
/-- Rows 323624 to 323631. -/
theorem rows005 : run test 323624 8 = true := by decide +kernel
/-- Rows 323632 to 323639. -/
theorem rows006 : run test 323632 8 = true := by decide +kernel
/-- Rows 323640 to 323647. -/
theorem rows007 : run test 323640 8 = true := by decide +kernel
/-- Rows 323648 to 323655. -/
theorem rows008 : run test 323648 8 = true := by decide +kernel
/-- Rows 323656 to 323663. -/
theorem rows009 : run test 323656 8 = true := by decide +kernel
/-- Rows 323664 to 323671. -/
theorem rows010 : run test 323664 8 = true := by decide +kernel
/-- Rows 323672 to 323679. -/
theorem rows011 : run test 323672 8 = true := by decide +kernel
/-- Rows 323680 to 323687. -/
theorem rows012 : run test 323680 8 = true := by decide +kernel
/-- Rows 323688 to 323695. -/
theorem rows013 : run test 323688 8 = true := by decide +kernel
/-- Rows 323696 to 323703. -/
theorem rows014 : run test 323696 8 = true := by decide +kernel
/-- Rows 323704 to 323711. -/
theorem rows015 : run test 323704 8 = true := by decide +kernel
/-- Rows 323712 to 323719. -/
theorem rows016 : run test 323712 8 = true := by decide +kernel
/-- Rows 323720 to 323727. -/
theorem rows017 : run test 323720 8 = true := by decide +kernel
/-- Rows 323728 to 323735. -/
theorem rows018 : run test 323728 8 = true := by decide +kernel
/-- Rows 323736 to 323743. -/
theorem rows019 : run test 323736 8 = true := by decide +kernel
/-- Rows 323744 to 323751. -/
theorem rows020 : run test 323744 8 = true := by decide +kernel
/-- Rows 323752 to 323759. -/
theorem rows021 : run test 323752 8 = true := by decide +kernel
/-- Rows 323760 to 323767. -/
theorem rows022 : run test 323760 8 = true := by decide +kernel
/-- Rows 323768 to 323775. -/
theorem rows023 : run test 323768 8 = true := by decide +kernel
/-- Rows 323776 to 323783. -/
theorem rows024 : run test 323776 8 = true := by decide +kernel
/-- Rows 323784 to 323791. -/
theorem rows025 : run test 323784 8 = true := by decide +kernel
/-- Rows 323792 to 323799. -/
theorem rows026 : run test 323792 8 = true := by decide +kernel
/-- Rows 323800 to 323807. -/
theorem rows027 : run test 323800 8 = true := by decide +kernel
/-- Rows 323808 to 323815. -/
theorem rows028 : run test 323808 8 = true := by decide +kernel
/-- Rows 323816 to 323823. -/
theorem rows029 : run test 323816 8 = true := by decide +kernel
/-- Rows 323824 to 323831. -/
theorem rows030 : run test 323824 8 = true := by decide +kernel
/-- Rows 323832 to 323839. -/
theorem rows031 : run test 323832 8 = true := by decide +kernel
/-- Rows 323840 to 323847. -/
theorem rows032 : run test 323840 8 = true := by decide +kernel
/-- Rows 323848 to 323855. -/
theorem rows033 : run test 323848 8 = true := by decide +kernel
/-- Rows 323856 to 323863. -/
theorem rows034 : run test 323856 8 = true := by decide +kernel
/-- Rows 323864 to 323871. -/
theorem rows035 : run test 323864 8 = true := by decide +kernel
/-- Rows 323872 to 323879. -/
theorem rows036 : run test 323872 8 = true := by decide +kernel
/-- Rows 323880 to 323887. -/
theorem rows037 : run test 323880 8 = true := by decide +kernel
/-- Rows 323888 to 323895. -/
theorem rows038 : run test 323888 8 = true := by decide +kernel
/-- Rows 323896 to 323903. -/
theorem rows039 : run test 323896 8 = true := by decide +kernel
/-- Rows 323904 to 323911. -/
theorem rows040 : run test 323904 8 = true := by decide +kernel
/-- Rows 323912 to 323919. -/
theorem rows041 : run test 323912 8 = true := by decide +kernel
/-- Rows 323920 to 323927. -/
theorem rows042 : run test 323920 8 = true := by decide +kernel
/-- Rows 323928 to 323935. -/
theorem rows043 : run test 323928 8 = true := by decide +kernel
/-- Rows 323936 to 323943. -/
theorem rows044 : run test 323936 8 = true := by decide +kernel
/-- Rows 323944 to 323951. -/
theorem rows045 : run test 323944 8 = true := by decide +kernel
/-- Rows 323952 to 323959. -/
theorem rows046 : run test 323952 8 = true := by decide +kernel
/-- Rows 323960 to 323967. -/
theorem rows047 : run test 323960 8 = true := by decide +kernel
/-- Rows 323968 to 323975. -/
theorem rows048 : run test 323968 8 = true := by decide +kernel
/-- Rows 323976 to 323983. -/
theorem rows049 : run test 323976 8 = true := by decide +kernel
/-- Rows 323984 to 323991. -/
theorem rows050 : run test 323984 8 = true := by decide +kernel
/-- Rows 323992 to 323999. -/
theorem rows051 : run test 323992 8 = true := by decide +kernel
/-- Rows 324000 to 324007. -/
theorem rows052 : run test 324000 8 = true := by decide +kernel
/-- Rows 324008 to 324015. -/
theorem rows053 : run test 324008 8 = true := by decide +kernel
/-- Rows 324016 to 324023. -/
theorem rows054 : run test 324016 8 = true := by decide +kernel
/-- Rows 324024 to 324031. -/
theorem rows055 : run test 324024 8 = true := by decide +kernel
/-- Rows 324032 to 324039. -/
theorem rows056 : run test 324032 8 = true := by decide +kernel
/-- Rows 324040 to 324047. -/
theorem rows057 : run test 324040 8 = true := by decide +kernel
/-- Rows 324048 to 324055. -/
theorem rows058 : run test 324048 8 = true := by decide +kernel
/-- Rows 324056 to 324063. -/
theorem rows059 : run test 324056 8 = true := by decide +kernel
/-- Rows 324064 to 324071. -/
theorem rows060 : run test 324064 8 = true := by decide +kernel
/-- Rows 324072 to 324079. -/
theorem rows061 : run test 324072 8 = true := by decide +kernel
/-- Rows 324080 to 324087. -/
theorem rows062 : run test 324080 8 = true := by decide +kernel
/-- Rows 324088 to 324095. -/
theorem rows063 : run test 324088 8 = true := by decide +kernel
/-- Rows 324096 to 324103. -/
theorem rows064 : run test 324096 8 = true := by decide +kernel
/-- Rows 324104 to 324111. -/
theorem rows065 : run test 324104 8 = true := by decide +kernel
/-- Rows 324112 to 324119. -/
theorem rows066 : run test 324112 8 = true := by decide +kernel
/-- Rows 324120 to 324127. -/
theorem rows067 : run test 324120 8 = true := by decide +kernel
/-- Rows 324128 to 324135. -/
theorem rows068 : run test 324128 8 = true := by decide +kernel
/-- Rows 324136 to 324143. -/
theorem rows069 : run test 324136 8 = true := by decide +kernel
/-- Rows 324144 to 324151. -/
theorem rows070 : run test 324144 8 = true := by decide +kernel
/-- Rows 324152 to 324159. -/
theorem rows071 : run test 324152 8 = true := by decide +kernel
/-- Rows 324160 to 324167. -/
theorem rows072 : run test 324160 8 = true := by decide +kernel
/-- Rows 324168 to 324175. -/
theorem rows073 : run test 324168 8 = true := by decide +kernel
/-- Rows 324176 to 324183. -/
theorem rows074 : run test 324176 8 = true := by decide +kernel
/-- Rows 324184 to 324191. -/
theorem rows075 : run test 324184 8 = true := by decide +kernel
/-- Rows 324192 to 324199. -/
theorem rows076 : run test 324192 8 = true := by decide +kernel
/-- Rows 324200 to 324207. -/
theorem rows077 : run test 324200 8 = true := by decide +kernel
/-- Rows 324208 to 324215. -/
theorem rows078 : run test 324208 8 = true := by decide +kernel
/-- Rows 324216 to 324223. -/
theorem rows079 : run test 324216 8 = true := by decide +kernel
/-- Rows 324224 to 324231. -/
theorem rows080 : run test 324224 8 = true := by decide +kernel
/-- Rows 324232 to 324239. -/
theorem rows081 : run test 324232 8 = true := by decide +kernel
/-- Rows 324240 to 324247. -/
theorem rows082 : run test 324240 8 = true := by decide +kernel
/-- Rows 324248 to 324255. -/
theorem rows083 : run test 324248 8 = true := by decide +kernel
/-- Rows 324256 to 324263. -/
theorem rows084 : run test 324256 8 = true := by decide +kernel
/-- Rows 324264 to 324271. -/
theorem rows085 : run test 324264 8 = true := by decide +kernel
/-- Rows 324272 to 324279. -/
theorem rows086 : run test 324272 8 = true := by decide +kernel
/-- Rows 324280 to 324287. -/
theorem rows087 : run test 324280 8 = true := by decide +kernel
/-- Rows 324288 to 324295. -/
theorem rows088 : run test 324288 8 = true := by decide +kernel
/-- Rows 324296 to 324303. -/
theorem rows089 : run test 324296 8 = true := by decide +kernel
/-- Rows 324304 to 324311. -/
theorem rows090 : run test 324304 8 = true := by decide +kernel
/-- Rows 324312 to 324319. -/
theorem rows091 : run test 324312 8 = true := by decide +kernel
/-- Rows 324320 to 324327. -/
theorem rows092 : run test 324320 8 = true := by decide +kernel
/-- Rows 324328 to 324335. -/
theorem rows093 : run test 324328 8 = true := by decide +kernel
/-- Rows 324336 to 324343. -/
theorem rows094 : run test 324336 8 = true := by decide +kernel
/-- Rows 324344 to 324351. -/
theorem rows095 : run test 324344 8 = true := by decide +kernel
/-- Rows 324352 to 324359. -/
theorem rows096 : run test 324352 8 = true := by decide +kernel
/-- Rows 324360 to 324367. -/
theorem rows097 : run test 324360 8 = true := by decide +kernel
/-- Rows 324368 to 324375. -/
theorem rows098 : run test 324368 8 = true := by decide +kernel
/-- Rows 324376 to 324383. -/
theorem rows099 : run test 324376 8 = true := by decide +kernel
/-- Rows 324384 to 324391. -/
theorem rows100 : run test 324384 8 = true := by decide +kernel
/-- Rows 324392 to 324399. -/
theorem rows101 : run test 324392 8 = true := by decide +kernel
/-- Rows 324400 to 324407. -/
theorem rows102 : run test 324400 8 = true := by decide +kernel
/-- Rows 324408 to 324415. -/
theorem rows103 : run test 324408 8 = true := by decide +kernel
/-- Rows 324416 to 324423. -/
theorem rows104 : run test 324416 8 = true := by decide +kernel
/-- Rows 324424 to 324431. -/
theorem rows105 : run test 324424 8 = true := by decide +kernel
/-- Rows 324432 to 324439. -/
theorem rows106 : run test 324432 8 = true := by decide +kernel
/-- Rows 324440 to 324447. -/
theorem rows107 : run test 324440 8 = true := by decide +kernel
/-- Rows 324448 to 324455. -/
theorem rows108 : run test 324448 8 = true := by decide +kernel
/-- Rows 324456 to 324463. -/
theorem rows109 : run test 324456 8 = true := by decide +kernel
/-- Rows 324464 to 324471. -/
theorem rows110 : run test 324464 8 = true := by decide +kernel
/-- Rows 324472 to 324479. -/
theorem rows111 : run test 324472 8 = true := by decide +kernel
/-- Rows 324480 to 324487. -/
theorem rows112 : run test 324480 8 = true := by decide +kernel
/-- Rows 324488 to 324495. -/
theorem rows113 : run test 324488 8 = true := by decide +kernel
/-- Rows 324496 to 324503. -/
theorem rows114 : run test 324496 8 = true := by decide +kernel
/-- Rows 324504 to 324511. -/
theorem rows115 : run test 324504 8 = true := by decide +kernel
/-- Rows 324512 to 324519. -/
theorem rows116 : run test 324512 8 = true := by decide +kernel
/-- Rows 324520 to 324527. -/
theorem rows117 : run test 324520 8 = true := by decide +kernel
/-- Rows 324528 to 324535. -/
theorem rows118 : run test 324528 8 = true := by decide +kernel
/-- Rows 324536 to 324543. -/
theorem rows119 : run test 324536 8 = true := by decide +kernel
/-- Rows 324544 to 324551. -/
theorem rows120 : run test 324544 8 = true := by decide +kernel
/-- Rows 324552 to 324559. -/
theorem rows121 : run test 324552 8 = true := by decide +kernel
/-- Rows 324560 to 324567. -/
theorem rows122 : run test 324560 8 = true := by decide +kernel
/-- Rows 324568 to 324575. -/
theorem rows123 : run test 324568 8 = true := by decide +kernel
/-- Rows 324576 to 324583. -/
theorem rows124 : run test 324576 8 = true := by decide +kernel
/-- Rows 324584 to 324591. -/
theorem rows125 : run test 324584 8 = true := by decide +kernel
/-- Rows 324592 to 324599. -/
theorem rows126 : run test 324592 8 = true := by decide +kernel
/-- Rows 324600 to 324607. -/
theorem rows127 : run test 324600 8 = true := by decide +kernel

/-- Rows 323584 to 323711 pass. -/
theorem upto0016 : Upto test 323584 128 :=
  Upto.nil (p := test) (a := 323584) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 323584 to 323839 pass. -/
theorem upto0032 : Upto test 323584 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 323584 to 323967 pass. -/
theorem upto0048 : Upto test 323584 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 323584 to 324095 pass. -/
theorem upto0064 : Upto test 323584 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 323584 to 324223 pass. -/
theorem upto0080 : Upto test 323584 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 323584 to 324351 pass. -/
theorem upto0096 : Upto test 323584 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 323584 to 324479 pass. -/
theorem upto0112 : Upto test 323584 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 323584 to 324607 pass. -/
theorem rows : Upto test 323584 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part316

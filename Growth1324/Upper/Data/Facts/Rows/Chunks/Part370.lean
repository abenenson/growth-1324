import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part198
import Growth1324.Upper.Data.Rows.Outputs.Part203
import Growth1324.Upper.Data.Rows.Outputs.Part204

/-! Rows 378880 to 379903 of the row test, window 370 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part370` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part370
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[637,640,642,649,650,690,691,692,693,694,695,697,698,699,700,1402,
    1404,1405,1406,1480,1481,1482,1483],[370],[80,86,175,185],[8979,9480,9481,15453,15454,15455,15465,15466,15467,
    15468,15469,15470,15471,15472,15473,15474,15475,15476,15911,15912,15913,15914,15915,15916,15917,15918,15919,15920,
    15921,15922,15923,15924,15925,15926,15927,15928,15929,15930,15931,15932,15933,15934,15935,15936,15937,15938,15939,
    15940,15941,15942],[79,80,81,86,87,175,185],[609,610,611,612,613,614,615,646,647,648,649,650,651,652,653,654,655,
    656,657,658,659,660,661,662,663,664,1120,1152,1153,1154,1155,1156,1157,1158,1159,1160],[76,77,78,79,80,81,82,83,
    84,85,86,87,88,89,90,91,92,93],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 697 (.fork 690 (.fork 642 (.fork 640 (.fork 637 (.one 637 Edges.chunk00637) (.one 640
    Edges.chunk00640)) (.one 642 Edges.chunk00642)) (.fork 650 (.fork 649 (.one 649 Edges.chunk00649) (.one 650
    Edges.chunk00650)) (.one 690 Edges.chunk00690))) (.fork 693 (.fork 692 (.fork 691 (.one 691 Edges.chunk00691)
    (.one 692 Edges.chunk00692)) (.one 693 Edges.chunk00693)) (.fork 695 (.fork 694 (.one 694 Edges.chunk00694)
    (.one 695 Edges.chunk00695)) (.one 697 Edges.chunk00697)))) (.fork 1405 (.fork 700 (.fork 699 (.fork 698
    (.one 698 Edges.chunk00698) (.one 699 Edges.chunk00699)) (.one 700 Edges.chunk00700)) (.fork 1404 (.fork 1402
    (.one 1402 Edges.chunk01402) (.one 1404 Edges.chunk01404)) (.one 1405 Edges.chunk01405))) (.fork 1481 (.fork 1480
    (.fork 1406 (.one 1406 Edges.chunk01406) (.one 1480 Edges.chunk01480)) (.one 1481 Edges.chunk01481)) (.fork 1482
    (.one 1482 Edges.chunk01482) (.one 1483 Edges.chunk01483)))))
  gauge := ChunkTree.get (.one 370 Gauges.chunk00370)
  start := ChunkTree.get (.fork 86 (.fork 80 (.one 80 OutputStarts.chunk00080) (.one 86 OutputStarts.chunk00086))
    (.fork 175 (.one 175 OutputStarts.chunk00175) (.one 185 OutputStarts.chunk00185)))
  out := ChunkTree.get (.fork 15917 (.fork 15471 (.fork 15465 (.fork 15453 (.fork 9480 (.fork 8979 (.one 8979
    Outputs.chunk08979) (.one 9480 Outputs.chunk09480)) (.fork 9481 (.one 9481 Outputs.chunk09481) (.one 15453
    Outputs.chunk15453))) (.fork 15455 (.fork 15454 (.one 15454 Outputs.chunk15454) (.one 15455 Outputs.chunk15455))
    (.one 15465 Outputs.chunk15465))) (.fork 15468 (.fork 15467 (.fork 15466 (.one 15466 Outputs.chunk15466)
    (.one 15467 Outputs.chunk15467)) (.one 15468 Outputs.chunk15468)) (.fork 15470 (.fork 15469 (.one 15469
    Outputs.chunk15469) (.one 15470 Outputs.chunk15470)) (.one 15471 Outputs.chunk15471)))) (.fork 15911 (.fork 15474
    (.fork 15473 (.fork 15472 (.one 15472 Outputs.chunk15472) (.one 15473 Outputs.chunk15473)) (.one 15474
    Outputs.chunk15474)) (.fork 15476 (.fork 15475 (.one 15475 Outputs.chunk15475) (.one 15476 Outputs.chunk15476))
    (.one 15911 Outputs.chunk15911))) (.fork 15914 (.fork 15913 (.fork 15912 (.one 15912 Outputs.chunk15912)
    (.one 15913 Outputs.chunk15913)) (.one 15914 Outputs.chunk15914)) (.fork 15916 (.fork 15915 (.one 15915
    Outputs.chunk15915) (.one 15916 Outputs.chunk15916)) (.one 15917 Outputs.chunk15917))))) (.fork 15930
    (.fork 15924 (.fork 15921 (.fork 15919 (.fork 15918 (.one 15918 Outputs.chunk15918) (.one 15919
    Outputs.chunk15919)) (.fork 15920 (.one 15920 Outputs.chunk15920) (.one 15921 Outputs.chunk15921))) (.fork 15923
    (.fork 15922 (.one 15922 Outputs.chunk15922) (.one 15923 Outputs.chunk15923)) (.one 15924 Outputs.chunk15924)))
    (.fork 15927 (.fork 15926 (.fork 15925 (.one 15925 Outputs.chunk15925) (.one 15926 Outputs.chunk15926))
    (.one 15927 Outputs.chunk15927)) (.fork 15929 (.fork 15928 (.one 15928 Outputs.chunk15928) (.one 15929
    Outputs.chunk15929)) (.one 15930 Outputs.chunk15930)))) (.fork 15936 (.fork 15933 (.fork 15932 (.fork 15931
    (.one 15931 Outputs.chunk15931) (.one 15932 Outputs.chunk15932)) (.one 15933 Outputs.chunk15933)) (.fork 15935
    (.fork 15934 (.one 15934 Outputs.chunk15934) (.one 15935 Outputs.chunk15935)) (.one 15936 Outputs.chunk15936)))
    (.fork 15939 (.fork 15938 (.fork 15937 (.one 15937 Outputs.chunk15937) (.one 15938 Outputs.chunk15938))
    (.one 15939 Outputs.chunk15939)) (.fork 15941 (.fork 15940 (.one 15940 Outputs.chunk15940) (.one 15941
    Outputs.chunk15941)) (.one 15942 Outputs.chunk15942))))))
  cstart := ChunkTree.get (.fork 86 (.fork 80 (.fork 79 (.one 79 CopyStarts.chunk00079) (.one 80
    CopyStarts.chunk00080)) (.fork 81 (.one 81 CopyStarts.chunk00081) (.one 86 CopyStarts.chunk00086))) (.fork 175
    (.fork 87 (.one 87 CopyStarts.chunk00087) (.one 175 CopyStarts.chunk00175)) (.one 185 CopyStarts.chunk00185)))
  copy := ChunkTree.get (.fork 656 (.fork 647 (.fork 613 (.fork 611 (.fork 610 (.fork 609 (.one 609
    Copies.chunk00609) (.one 610 Copies.chunk00610)) (.one 611 Copies.chunk00611)) (.fork 612 (.one 612
    Copies.chunk00612) (.one 613 Copies.chunk00613))) (.fork 615 (.fork 614 (.one 614 Copies.chunk00614) (.one 615
    Copies.chunk00615)) (.fork 646 (.one 646 Copies.chunk00646) (.one 647 Copies.chunk00647)))) (.fork 652 (.fork 650
    (.fork 649 (.fork 648 (.one 648 Copies.chunk00648) (.one 649 Copies.chunk00649)) (.one 650 Copies.chunk00650))
    (.fork 651 (.one 651 Copies.chunk00651) (.one 652 Copies.chunk00652))) (.fork 654 (.fork 653 (.one 653
    Copies.chunk00653) (.one 654 Copies.chunk00654)) (.fork 655 (.one 655 Copies.chunk00655) (.one 656
    Copies.chunk00656))))) (.fork 1120 (.fork 661 (.fork 659 (.fork 658 (.fork 657 (.one 657 Copies.chunk00657)
    (.one 658 Copies.chunk00658)) (.one 659 Copies.chunk00659)) (.fork 660 (.one 660 Copies.chunk00660) (.one 661
    Copies.chunk00661))) (.fork 663 (.fork 662 (.one 662 Copies.chunk00662) (.one 663 Copies.chunk00663)) (.fork 664
    (.one 664 Copies.chunk00664) (.one 1120 Copies.chunk01120)))) (.fork 1156 (.fork 1154 (.fork 1153 (.fork 1152
    (.one 1152 Copies.chunk01152) (.one 1153 Copies.chunk01153)) (.one 1154 Copies.chunk01154)) (.fork 1155
    (.one 1155 Copies.chunk01155) (.one 1156 Copies.chunk01156))) (.fork 1158 (.fork 1157 (.one 1157
    Copies.chunk01157) (.one 1158 Copies.chunk01158)) (.fork 1159 (.one 1159 Copies.chunk01159) (.one 1160
    Copies.chunk01160))))))
  label := ChunkTree.get (.fork 84 (.fork 80 (.fork 78 (.fork 77 (.fork 76 (.one 76 Labels.chunk00076) (.one 77
    Labels.chunk00077)) (.one 78 Labels.chunk00078)) (.fork 79 (.one 79 Labels.chunk00079) (.one 80
    Labels.chunk00080))) (.fork 82 (.fork 81 (.one 81 Labels.chunk00081) (.one 82 Labels.chunk00082)) (.fork 83
    (.one 83 Labels.chunk00083) (.one 84 Labels.chunk00084)))) (.fork 89 (.fork 87 (.fork 86 (.fork 85 (.one 85
    Labels.chunk00085) (.one 86 Labels.chunk00086)) (.one 87 Labels.chunk00087)) (.fork 88 (.one 88
    Labels.chunk00088) (.one 89 Labels.chunk00089))) (.fork 91 (.fork 90 (.one 90 Labels.chunk00090) (.one 91
    Labels.chunk00091)) (.fork 92 (.one 92 Labels.chunk00092) (.one 93 Labels.chunk00093)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 378880 to 378887. -/
theorem rows000 : run test 378880 8 = true := by decide +kernel
/-- Rows 378888 to 378895. -/
theorem rows001 : run test 378888 8 = true := by decide +kernel
/-- Rows 378896 to 378903. -/
theorem rows002 : run test 378896 8 = true := by decide +kernel
/-- Rows 378904 to 378911. -/
theorem rows003 : run test 378904 8 = true := by decide +kernel
/-- Rows 378912 to 378919. -/
theorem rows004 : run test 378912 8 = true := by decide +kernel
/-- Rows 378920 to 378927. -/
theorem rows005 : run test 378920 8 = true := by decide +kernel
/-- Rows 378928 to 378935. -/
theorem rows006 : run test 378928 8 = true := by decide +kernel
/-- Rows 378936 to 378943. -/
theorem rows007 : run test 378936 8 = true := by decide +kernel
/-- Rows 378944 to 378951. -/
theorem rows008 : run test 378944 8 = true := by decide +kernel
/-- Rows 378952 to 378959. -/
theorem rows009 : run test 378952 8 = true := by decide +kernel
/-- Rows 378960 to 378967. -/
theorem rows010 : run test 378960 8 = true := by decide +kernel
/-- Rows 378968 to 378975. -/
theorem rows011 : run test 378968 8 = true := by decide +kernel
/-- Rows 378976 to 378983. -/
theorem rows012 : run test 378976 8 = true := by decide +kernel
/-- Rows 378984 to 378991. -/
theorem rows013 : run test 378984 8 = true := by decide +kernel
/-- Rows 378992 to 378999. -/
theorem rows014 : run test 378992 8 = true := by decide +kernel
/-- Rows 379000 to 379007. -/
theorem rows015 : run test 379000 8 = true := by decide +kernel
/-- Rows 379008 to 379015. -/
theorem rows016 : run test 379008 8 = true := by decide +kernel
/-- Rows 379016 to 379023. -/
theorem rows017 : run test 379016 8 = true := by decide +kernel
/-- Rows 379024 to 379031. -/
theorem rows018 : run test 379024 8 = true := by decide +kernel
/-- Rows 379032 to 379039. -/
theorem rows019 : run test 379032 8 = true := by decide +kernel
/-- Rows 379040 to 379047. -/
theorem rows020 : run test 379040 8 = true := by decide +kernel
/-- Rows 379048 to 379055. -/
theorem rows021 : run test 379048 8 = true := by decide +kernel
/-- Rows 379056 to 379063. -/
theorem rows022 : run test 379056 8 = true := by decide +kernel
/-- Rows 379064 to 379071. -/
theorem rows023 : run test 379064 8 = true := by decide +kernel
/-- Rows 379072 to 379079. -/
theorem rows024 : run test 379072 8 = true := by decide +kernel
/-- Rows 379080 to 379087. -/
theorem rows025 : run test 379080 8 = true := by decide +kernel
/-- Rows 379088 to 379095. -/
theorem rows026 : run test 379088 8 = true := by decide +kernel
/-- Rows 379096 to 379103. -/
theorem rows027 : run test 379096 8 = true := by decide +kernel
/-- Rows 379104 to 379111. -/
theorem rows028 : run test 379104 8 = true := by decide +kernel
/-- Rows 379112 to 379119. -/
theorem rows029 : run test 379112 8 = true := by decide +kernel
/-- Rows 379120 to 379127. -/
theorem rows030 : run test 379120 8 = true := by decide +kernel
/-- Rows 379128 to 379135. -/
theorem rows031 : run test 379128 8 = true := by decide +kernel
/-- Rows 379136 to 379143. -/
theorem rows032 : run test 379136 8 = true := by decide +kernel
/-- Rows 379144 to 379151. -/
theorem rows033 : run test 379144 8 = true := by decide +kernel
/-- Rows 379152 to 379159. -/
theorem rows034 : run test 379152 8 = true := by decide +kernel
/-- Rows 379160 to 379167. -/
theorem rows035 : run test 379160 8 = true := by decide +kernel
/-- Rows 379168 to 379175. -/
theorem rows036 : run test 379168 8 = true := by decide +kernel
/-- Rows 379176 to 379183. -/
theorem rows037 : run test 379176 8 = true := by decide +kernel
/-- Rows 379184 to 379191. -/
theorem rows038 : run test 379184 8 = true := by decide +kernel
/-- Rows 379192 to 379199. -/
theorem rows039 : run test 379192 8 = true := by decide +kernel
/-- Rows 379200 to 379207. -/
theorem rows040 : run test 379200 8 = true := by decide +kernel
/-- Rows 379208 to 379215. -/
theorem rows041 : run test 379208 8 = true := by decide +kernel
/-- Rows 379216 to 379223. -/
theorem rows042 : run test 379216 8 = true := by decide +kernel
/-- Rows 379224 to 379231. -/
theorem rows043 : run test 379224 8 = true := by decide +kernel
/-- Rows 379232 to 379239. -/
theorem rows044 : run test 379232 8 = true := by decide +kernel
/-- Rows 379240 to 379247. -/
theorem rows045 : run test 379240 8 = true := by decide +kernel
/-- Rows 379248 to 379255. -/
theorem rows046 : run test 379248 8 = true := by decide +kernel
/-- Rows 379256 to 379263. -/
theorem rows047 : run test 379256 8 = true := by decide +kernel
/-- Rows 379264 to 379271. -/
theorem rows048 : run test 379264 8 = true := by decide +kernel
/-- Rows 379272 to 379279. -/
theorem rows049 : run test 379272 8 = true := by decide +kernel
/-- Rows 379280 to 379287. -/
theorem rows050 : run test 379280 8 = true := by decide +kernel
/-- Rows 379288 to 379295. -/
theorem rows051 : run test 379288 8 = true := by decide +kernel
/-- Rows 379296 to 379303. -/
theorem rows052 : run test 379296 8 = true := by decide +kernel
/-- Rows 379304 to 379311. -/
theorem rows053 : run test 379304 8 = true := by decide +kernel
/-- Rows 379312 to 379319. -/
theorem rows054 : run test 379312 8 = true := by decide +kernel
/-- Rows 379320 to 379327. -/
theorem rows055 : run test 379320 8 = true := by decide +kernel
/-- Rows 379328 to 379335. -/
theorem rows056 : run test 379328 8 = true := by decide +kernel
/-- Rows 379336 to 379343. -/
theorem rows057 : run test 379336 8 = true := by decide +kernel
/-- Rows 379344 to 379351. -/
theorem rows058 : run test 379344 8 = true := by decide +kernel
/-- Rows 379352 to 379359. -/
theorem rows059 : run test 379352 8 = true := by decide +kernel
/-- Rows 379360 to 379367. -/
theorem rows060 : run test 379360 8 = true := by decide +kernel
/-- Rows 379368 to 379375. -/
theorem rows061 : run test 379368 8 = true := by decide +kernel
/-- Rows 379376 to 379383. -/
theorem rows062 : run test 379376 8 = true := by decide +kernel
/-- Rows 379384 to 379391. -/
theorem rows063 : run test 379384 8 = true := by decide +kernel
/-- Rows 379392 to 379399. -/
theorem rows064 : run test 379392 8 = true := by decide +kernel
/-- Rows 379400 to 379407. -/
theorem rows065 : run test 379400 8 = true := by decide +kernel
/-- Rows 379408 to 379415. -/
theorem rows066 : run test 379408 8 = true := by decide +kernel
/-- Rows 379416 to 379423. -/
theorem rows067 : run test 379416 8 = true := by decide +kernel
/-- Rows 379424 to 379431. -/
theorem rows068 : run test 379424 8 = true := by decide +kernel
/-- Rows 379432 to 379439. -/
theorem rows069 : run test 379432 8 = true := by decide +kernel
/-- Rows 379440 to 379447. -/
theorem rows070 : run test 379440 8 = true := by decide +kernel
/-- Rows 379448 to 379455. -/
theorem rows071 : run test 379448 8 = true := by decide +kernel
/-- Rows 379456 to 379463. -/
theorem rows072 : run test 379456 8 = true := by decide +kernel
/-- Rows 379464 to 379471. -/
theorem rows073 : run test 379464 8 = true := by decide +kernel
/-- Rows 379472 to 379479. -/
theorem rows074 : run test 379472 8 = true := by decide +kernel
/-- Rows 379480 to 379487. -/
theorem rows075 : run test 379480 8 = true := by decide +kernel
/-- Rows 379488 to 379495. -/
theorem rows076 : run test 379488 8 = true := by decide +kernel
/-- Rows 379496 to 379503. -/
theorem rows077 : run test 379496 8 = true := by decide +kernel
/-- Rows 379504 to 379511. -/
theorem rows078 : run test 379504 8 = true := by decide +kernel
/-- Rows 379512 to 379519. -/
theorem rows079 : run test 379512 8 = true := by decide +kernel
/-- Rows 379520 to 379527. -/
theorem rows080 : run test 379520 8 = true := by decide +kernel
/-- Rows 379528 to 379535. -/
theorem rows081 : run test 379528 8 = true := by decide +kernel
/-- Rows 379536 to 379543. -/
theorem rows082 : run test 379536 8 = true := by decide +kernel
/-- Rows 379544 to 379551. -/
theorem rows083 : run test 379544 8 = true := by decide +kernel
/-- Rows 379552 to 379559. -/
theorem rows084 : run test 379552 8 = true := by decide +kernel
/-- Rows 379560 to 379567. -/
theorem rows085 : run test 379560 8 = true := by decide +kernel
/-- Rows 379568 to 379575. -/
theorem rows086 : run test 379568 8 = true := by decide +kernel
/-- Rows 379576 to 379583. -/
theorem rows087 : run test 379576 8 = true := by decide +kernel
/-- Rows 379584 to 379591. -/
theorem rows088 : run test 379584 8 = true := by decide +kernel
/-- Rows 379592 to 379599. -/
theorem rows089 : run test 379592 8 = true := by decide +kernel
/-- Rows 379600 to 379607. -/
theorem rows090 : run test 379600 8 = true := by decide +kernel
/-- Rows 379608 to 379615. -/
theorem rows091 : run test 379608 8 = true := by decide +kernel
/-- Rows 379616 to 379623. -/
theorem rows092 : run test 379616 8 = true := by decide +kernel
/-- Rows 379624 to 379631. -/
theorem rows093 : run test 379624 8 = true := by decide +kernel
/-- Rows 379632 to 379639. -/
theorem rows094 : run test 379632 8 = true := by decide +kernel
/-- Rows 379640 to 379647. -/
theorem rows095 : run test 379640 8 = true := by decide +kernel
/-- Rows 379648 to 379655. -/
theorem rows096 : run test 379648 8 = true := by decide +kernel
/-- Rows 379656 to 379663. -/
theorem rows097 : run test 379656 8 = true := by decide +kernel
/-- Rows 379664 to 379671. -/
theorem rows098 : run test 379664 8 = true := by decide +kernel
/-- Rows 379672 to 379679. -/
theorem rows099 : run test 379672 8 = true := by decide +kernel
/-- Rows 379680 to 379687. -/
theorem rows100 : run test 379680 8 = true := by decide +kernel
/-- Rows 379688 to 379695. -/
theorem rows101 : run test 379688 8 = true := by decide +kernel
/-- Rows 379696 to 379703. -/
theorem rows102 : run test 379696 8 = true := by decide +kernel
/-- Rows 379704 to 379711. -/
theorem rows103 : run test 379704 8 = true := by decide +kernel
/-- Rows 379712 to 379719. -/
theorem rows104 : run test 379712 8 = true := by decide +kernel
/-- Rows 379720 to 379727. -/
theorem rows105 : run test 379720 8 = true := by decide +kernel
/-- Rows 379728 to 379735. -/
theorem rows106 : run test 379728 8 = true := by decide +kernel
/-- Rows 379736 to 379743. -/
theorem rows107 : run test 379736 8 = true := by decide +kernel
/-- Rows 379744 to 379751. -/
theorem rows108 : run test 379744 8 = true := by decide +kernel
/-- Rows 379752 to 379759. -/
theorem rows109 : run test 379752 8 = true := by decide +kernel
/-- Rows 379760 to 379767. -/
theorem rows110 : run test 379760 8 = true := by decide +kernel
/-- Rows 379768 to 379775. -/
theorem rows111 : run test 379768 8 = true := by decide +kernel
/-- Rows 379776 to 379783. -/
theorem rows112 : run test 379776 8 = true := by decide +kernel
/-- Rows 379784 to 379791. -/
theorem rows113 : run test 379784 8 = true := by decide +kernel
/-- Rows 379792 to 379799. -/
theorem rows114 : run test 379792 8 = true := by decide +kernel
/-- Rows 379800 to 379807. -/
theorem rows115 : run test 379800 8 = true := by decide +kernel
/-- Rows 379808 to 379815. -/
theorem rows116 : run test 379808 8 = true := by decide +kernel
/-- Rows 379816 to 379823. -/
theorem rows117 : run test 379816 8 = true := by decide +kernel
/-- Rows 379824 to 379831. -/
theorem rows118 : run test 379824 8 = true := by decide +kernel
/-- Rows 379832 to 379839. -/
theorem rows119 : run test 379832 8 = true := by decide +kernel
/-- Rows 379840 to 379847. -/
theorem rows120 : run test 379840 8 = true := by decide +kernel
/-- Rows 379848 to 379855. -/
theorem rows121 : run test 379848 8 = true := by decide +kernel
/-- Rows 379856 to 379863. -/
theorem rows122 : run test 379856 8 = true := by decide +kernel
/-- Rows 379864 to 379871. -/
theorem rows123 : run test 379864 8 = true := by decide +kernel
/-- Rows 379872 to 379879. -/
theorem rows124 : run test 379872 8 = true := by decide +kernel
/-- Rows 379880 to 379887. -/
theorem rows125 : run test 379880 8 = true := by decide +kernel
/-- Rows 379888 to 379895. -/
theorem rows126 : run test 379888 8 = true := by decide +kernel
/-- Rows 379896 to 379903. -/
theorem rows127 : run test 379896 8 = true := by decide +kernel

/-- Rows 378880 to 379007 pass. -/
theorem upto0016 : Upto test 378880 128 :=
  Upto.nil (p := test) (a := 378880) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 378880 to 379135 pass. -/
theorem upto0032 : Upto test 378880 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 378880 to 379263 pass. -/
theorem upto0048 : Upto test 378880 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 378880 to 379391 pass. -/
theorem upto0064 : Upto test 378880 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 378880 to 379519 pass. -/
theorem upto0080 : Upto test 378880 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 378880 to 379647 pass. -/
theorem upto0096 : Upto test 378880 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 378880 to 379775 pass. -/
theorem upto0112 : Upto test 378880 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 378880 to 379903 pass. -/
theorem rows : Upto test 378880 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part370

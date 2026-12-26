import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part158

/-! Rows 247808 to 248831 of the row test, window 242 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part242` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part242
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[469,470,472,761,763,906,907,908,966,967,968,969,970,971],[242],[58,
    59,95,113,120,121],[6600,6601,6602,6603,6604,6605,6606,6607,6608,6609,6610,6663,6664,6665,6666,6667,6668,6669,
    6670,10308,10309,10310,10311,10312,10313,10314,10315,10316,10317,10324,10325,10326,10327,10328,10329,10330,10331,
    10332,11773,11774,11775,11778,11779,11780,11781,11782,11783,11790,11792,11793,11794,11795,11796,11797,12336,12337,
    12338,12339,12340,12341,12342,12343,12344,12345,12346,12347,12348,12349,12350,12351,12352,12353,12354,12355,12356,
    12357,12358,12359,12360,12361,12362,12363,12364,12365,12366],[58,59,95,113,121],[542,543,544,732,733,807,808],
    [40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 907 (.fork 761 (.fork 470 (.fork 469 (.one 469 Edges.chunk00469) (.one 470
    Edges.chunk00470)) (.fork 472 (.one 472 Edges.chunk00472) (.one 761 Edges.chunk00761))) (.fork 906 (.fork 763
    (.one 763 Edges.chunk00763) (.one 906 Edges.chunk00906)) (.one 907 Edges.chunk00907))) (.fork 968 (.fork 966
    (.fork 908 (.one 908 Edges.chunk00908) (.one 966 Edges.chunk00966)) (.fork 967 (.one 967 Edges.chunk00967)
    (.one 968 Edges.chunk00968))) (.fork 970 (.fork 969 (.one 969 Edges.chunk00969) (.one 970 Edges.chunk00970))
    (.one 971 Edges.chunk00971))))
  gauge := ChunkTree.get (.one 242 Gauges.chunk00242)
  start := ChunkTree.get (.fork 95 (.fork 59 (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 59
    OutputStarts.chunk00059)) (.one 95 OutputStarts.chunk00095)) (.fork 120 (.fork 113 (.one 113
    OutputStarts.chunk00113) (.one 120 OutputStarts.chunk00120)) (.one 121 OutputStarts.chunk00121)))
  out := ChunkTree.get (.fork 11779 (.fork 10310 (.fork 6610 (.fork 6605 (.fork 6602 (.fork 6601 (.fork 6600
    (.one 6600 Outputs.chunk06600) (.one 6601 Outputs.chunk06601)) (.one 6602 Outputs.chunk06602)) (.fork 6604
    (.fork 6603 (.one 6603 Outputs.chunk06603) (.one 6604 Outputs.chunk06604)) (.one 6605 Outputs.chunk06605)))
    (.fork 6608 (.fork 6607 (.fork 6606 (.one 6606 Outputs.chunk06606) (.one 6607 Outputs.chunk06607)) (.one 6608
    Outputs.chunk06608)) (.fork 6609 (.one 6609 Outputs.chunk06609) (.one 6610 Outputs.chunk06610)))) (.fork 6668
    (.fork 6665 (.fork 6664 (.fork 6663 (.one 6663 Outputs.chunk06663) (.one 6664 Outputs.chunk06664)) (.one 6665
    Outputs.chunk06665)) (.fork 6667 (.fork 6666 (.one 6666 Outputs.chunk06666) (.one 6667 Outputs.chunk06667))
    (.one 6668 Outputs.chunk06668))) (.fork 10308 (.fork 6670 (.fork 6669 (.one 6669 Outputs.chunk06669) (.one 6670
    Outputs.chunk06670)) (.one 10308 Outputs.chunk10308)) (.fork 10309 (.one 10309 Outputs.chunk10309) (.one 10310
    Outputs.chunk10310))))) (.fork 10327 (.fork 10316 (.fork 10313 (.fork 10312 (.fork 10311 (.one 10311
    Outputs.chunk10311) (.one 10312 Outputs.chunk10312)) (.one 10313 Outputs.chunk10313)) (.fork 10315 (.fork 10314
    (.one 10314 Outputs.chunk10314) (.one 10315 Outputs.chunk10315)) (.one 10316 Outputs.chunk10316))) (.fork 10325
    (.fork 10324 (.fork 10317 (.one 10317 Outputs.chunk10317) (.one 10324 Outputs.chunk10324)) (.one 10325
    Outputs.chunk10325)) (.fork 10326 (.one 10326 Outputs.chunk10326) (.one 10327 Outputs.chunk10327)))) (.fork 10332
    (.fork 10330 (.fork 10329 (.fork 10328 (.one 10328 Outputs.chunk10328) (.one 10329 Outputs.chunk10329))
    (.one 10330 Outputs.chunk10330)) (.fork 10331 (.one 10331 Outputs.chunk10331) (.one 10332 Outputs.chunk10332)))
    (.fork 11775 (.fork 11774 (.fork 11773 (.one 11773 Outputs.chunk11773) (.one 11774 Outputs.chunk11774))
    (.one 11775 Outputs.chunk11775)) (.fork 11778 (.one 11778 Outputs.chunk11778) (.one 11779
    Outputs.chunk11779)))))) (.fork 12345 (.fork 11797 (.fork 11792 (.fork 11782 (.fork 11781 (.fork 11780
    (.one 11780 Outputs.chunk11780) (.one 11781 Outputs.chunk11781)) (.one 11782 Outputs.chunk11782)) (.fork 11790
    (.fork 11783 (.one 11783 Outputs.chunk11783) (.one 11790 Outputs.chunk11790)) (.one 11792 Outputs.chunk11792)))
    (.fork 11795 (.fork 11794 (.fork 11793 (.one 11793 Outputs.chunk11793) (.one 11794 Outputs.chunk11794))
    (.one 11795 Outputs.chunk11795)) (.fork 11796 (.one 11796 Outputs.chunk11796) (.one 11797 Outputs.chunk11797))))
    (.fork 12340 (.fork 12338 (.fork 12337 (.fork 12336 (.one 12336 Outputs.chunk12336) (.one 12337
    Outputs.chunk12337)) (.one 12338 Outputs.chunk12338)) (.fork 12339 (.one 12339 Outputs.chunk12339) (.one 12340
    Outputs.chunk12340))) (.fork 12343 (.fork 12342 (.fork 12341 (.one 12341 Outputs.chunk12341) (.one 12342
    Outputs.chunk12342)) (.one 12343 Outputs.chunk12343)) (.fork 12344 (.one 12344 Outputs.chunk12344) (.one 12345
    Outputs.chunk12345))))) (.fork 12356 (.fork 12351 (.fork 12348 (.fork 12347 (.fork 12346 (.one 12346
    Outputs.chunk12346) (.one 12347 Outputs.chunk12347)) (.one 12348 Outputs.chunk12348)) (.fork 12350 (.fork 12349
    (.one 12349 Outputs.chunk12349) (.one 12350 Outputs.chunk12350)) (.one 12351 Outputs.chunk12351))) (.fork 12354
    (.fork 12353 (.fork 12352 (.one 12352 Outputs.chunk12352) (.one 12353 Outputs.chunk12353)) (.one 12354
    Outputs.chunk12354)) (.fork 12355 (.one 12355 Outputs.chunk12355) (.one 12356 Outputs.chunk12356)))) (.fork 12361
    (.fork 12359 (.fork 12358 (.fork 12357 (.one 12357 Outputs.chunk12357) (.one 12358 Outputs.chunk12358))
    (.one 12359 Outputs.chunk12359)) (.fork 12360 (.one 12360 Outputs.chunk12360) (.one 12361 Outputs.chunk12361)))
    (.fork 12364 (.fork 12363 (.fork 12362 (.one 12362 Outputs.chunk12362) (.one 12363 Outputs.chunk12363))
    (.one 12364 Outputs.chunk12364)) (.fork 12365 (.one 12365 Outputs.chunk12365) (.one 12366
    Outputs.chunk12366)))))))
  cstart := ChunkTree.get (.fork 95 (.fork 59 (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 59
    CopyStarts.chunk00059)) (.one 95 CopyStarts.chunk00095)) (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 121
    CopyStarts.chunk00121)))
  copy := ChunkTree.get (.fork 732 (.fork 543 (.fork 542 (.one 542 Copies.chunk00542) (.one 543 Copies.chunk00543))
    (.fork 544 (.one 544 Copies.chunk00544) (.one 732 Copies.chunk00732))) (.fork 807 (.fork 733 (.one 733
    Copies.chunk00733) (.one 807 Copies.chunk00807)) (.one 808 Copies.chunk00808)))
  label := ChunkTree.get (.one 40 Labels.chunk00040)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 247808 to 247815. -/
theorem rows000 : run test 247808 8 = true := by decide +kernel
/-- Rows 247816 to 247823. -/
theorem rows001 : run test 247816 8 = true := by decide +kernel
/-- Rows 247824 to 247831. -/
theorem rows002 : run test 247824 8 = true := by decide +kernel
/-- Rows 247832 to 247839. -/
theorem rows003 : run test 247832 8 = true := by decide +kernel
/-- Rows 247840 to 247847. -/
theorem rows004 : run test 247840 8 = true := by decide +kernel
/-- Rows 247848 to 247855. -/
theorem rows005 : run test 247848 8 = true := by decide +kernel
/-- Rows 247856 to 247863. -/
theorem rows006 : run test 247856 8 = true := by decide +kernel
/-- Rows 247864 to 247871. -/
theorem rows007 : run test 247864 8 = true := by decide +kernel
/-- Rows 247872 to 247879. -/
theorem rows008 : run test 247872 8 = true := by decide +kernel
/-- Rows 247880 to 247887. -/
theorem rows009 : run test 247880 8 = true := by decide +kernel
/-- Rows 247888 to 247895. -/
theorem rows010 : run test 247888 8 = true := by decide +kernel
/-- Rows 247896 to 247903. -/
theorem rows011 : run test 247896 8 = true := by decide +kernel
/-- Rows 247904 to 247911. -/
theorem rows012 : run test 247904 8 = true := by decide +kernel
/-- Rows 247912 to 247919. -/
theorem rows013 : run test 247912 8 = true := by decide +kernel
/-- Rows 247920 to 247927. -/
theorem rows014 : run test 247920 8 = true := by decide +kernel
/-- Rows 247928 to 247935. -/
theorem rows015 : run test 247928 8 = true := by decide +kernel
/-- Rows 247936 to 247943. -/
theorem rows016 : run test 247936 8 = true := by decide +kernel
/-- Rows 247944 to 247951. -/
theorem rows017 : run test 247944 8 = true := by decide +kernel
/-- Rows 247952 to 247959. -/
theorem rows018 : run test 247952 8 = true := by decide +kernel
/-- Rows 247960 to 247967. -/
theorem rows019 : run test 247960 8 = true := by decide +kernel
/-- Rows 247968 to 247975. -/
theorem rows020 : run test 247968 8 = true := by decide +kernel
/-- Rows 247976 to 247983. -/
theorem rows021 : run test 247976 8 = true := by decide +kernel
/-- Rows 247984 to 247991. -/
theorem rows022 : run test 247984 8 = true := by decide +kernel
/-- Rows 247992 to 247999. -/
theorem rows023 : run test 247992 8 = true := by decide +kernel
/-- Rows 248000 to 248007. -/
theorem rows024 : run test 248000 8 = true := by decide +kernel
/-- Rows 248008 to 248015. -/
theorem rows025 : run test 248008 8 = true := by decide +kernel
/-- Rows 248016 to 248023. -/
theorem rows026 : run test 248016 8 = true := by decide +kernel
/-- Rows 248024 to 248031. -/
theorem rows027 : run test 248024 8 = true := by decide +kernel
/-- Rows 248032 to 248039. -/
theorem rows028 : run test 248032 8 = true := by decide +kernel
/-- Rows 248040 to 248047. -/
theorem rows029 : run test 248040 8 = true := by decide +kernel
/-- Rows 248048 to 248055. -/
theorem rows030 : run test 248048 8 = true := by decide +kernel
/-- Rows 248056 to 248063. -/
theorem rows031 : run test 248056 8 = true := by decide +kernel
/-- Rows 248064 to 248071. -/
theorem rows032 : run test 248064 8 = true := by decide +kernel
/-- Rows 248072 to 248079. -/
theorem rows033 : run test 248072 8 = true := by decide +kernel
/-- Rows 248080 to 248087. -/
theorem rows034 : run test 248080 8 = true := by decide +kernel
/-- Rows 248088 to 248095. -/
theorem rows035 : run test 248088 8 = true := by decide +kernel
/-- Rows 248096 to 248103. -/
theorem rows036 : run test 248096 8 = true := by decide +kernel
/-- Rows 248104 to 248111. -/
theorem rows037 : run test 248104 8 = true := by decide +kernel
/-- Rows 248112 to 248119. -/
theorem rows038 : run test 248112 8 = true := by decide +kernel
/-- Rows 248120 to 248127. -/
theorem rows039 : run test 248120 8 = true := by decide +kernel
/-- Rows 248128 to 248135. -/
theorem rows040 : run test 248128 8 = true := by decide +kernel
/-- Rows 248136 to 248143. -/
theorem rows041 : run test 248136 8 = true := by decide +kernel
/-- Rows 248144 to 248151. -/
theorem rows042 : run test 248144 8 = true := by decide +kernel
/-- Rows 248152 to 248159. -/
theorem rows043 : run test 248152 8 = true := by decide +kernel
/-- Rows 248160 to 248167. -/
theorem rows044 : run test 248160 8 = true := by decide +kernel
/-- Rows 248168 to 248175. -/
theorem rows045 : run test 248168 8 = true := by decide +kernel
/-- Rows 248176 to 248183. -/
theorem rows046 : run test 248176 8 = true := by decide +kernel
/-- Rows 248184 to 248191. -/
theorem rows047 : run test 248184 8 = true := by decide +kernel
/-- Rows 248192 to 248199. -/
theorem rows048 : run test 248192 8 = true := by decide +kernel
/-- Rows 248200 to 248207. -/
theorem rows049 : run test 248200 8 = true := by decide +kernel
/-- Rows 248208 to 248215. -/
theorem rows050 : run test 248208 8 = true := by decide +kernel
/-- Rows 248216 to 248223. -/
theorem rows051 : run test 248216 8 = true := by decide +kernel
/-- Rows 248224 to 248231. -/
theorem rows052 : run test 248224 8 = true := by decide +kernel
/-- Rows 248232 to 248239. -/
theorem rows053 : run test 248232 8 = true := by decide +kernel
/-- Rows 248240 to 248247. -/
theorem rows054 : run test 248240 8 = true := by decide +kernel
/-- Rows 248248 to 248255. -/
theorem rows055 : run test 248248 8 = true := by decide +kernel
/-- Rows 248256 to 248263. -/
theorem rows056 : run test 248256 8 = true := by decide +kernel
/-- Rows 248264 to 248271. -/
theorem rows057 : run test 248264 8 = true := by decide +kernel
/-- Rows 248272 to 248279. -/
theorem rows058 : run test 248272 8 = true := by decide +kernel
/-- Rows 248280 to 248287. -/
theorem rows059 : run test 248280 8 = true := by decide +kernel
/-- Rows 248288 to 248295. -/
theorem rows060 : run test 248288 8 = true := by decide +kernel
/-- Rows 248296 to 248303. -/
theorem rows061 : run test 248296 8 = true := by decide +kernel
/-- Rows 248304 to 248311. -/
theorem rows062 : run test 248304 8 = true := by decide +kernel
/-- Rows 248312 to 248319. -/
theorem rows063 : run test 248312 8 = true := by decide +kernel
/-- Rows 248320 to 248327. -/
theorem rows064 : run test 248320 8 = true := by decide +kernel
/-- Rows 248328 to 248335. -/
theorem rows065 : run test 248328 8 = true := by decide +kernel
/-- Rows 248336 to 248343. -/
theorem rows066 : run test 248336 8 = true := by decide +kernel
/-- Rows 248344 to 248351. -/
theorem rows067 : run test 248344 8 = true := by decide +kernel
/-- Rows 248352 to 248359. -/
theorem rows068 : run test 248352 8 = true := by decide +kernel
/-- Rows 248360 to 248367. -/
theorem rows069 : run test 248360 8 = true := by decide +kernel
/-- Rows 248368 to 248375. -/
theorem rows070 : run test 248368 8 = true := by decide +kernel
/-- Rows 248376 to 248383. -/
theorem rows071 : run test 248376 8 = true := by decide +kernel
/-- Rows 248384 to 248391. -/
theorem rows072 : run test 248384 8 = true := by decide +kernel
/-- Rows 248392 to 248399. -/
theorem rows073 : run test 248392 8 = true := by decide +kernel
/-- Rows 248400 to 248407. -/
theorem rows074 : run test 248400 8 = true := by decide +kernel
/-- Rows 248408 to 248415. -/
theorem rows075 : run test 248408 8 = true := by decide +kernel
/-- Rows 248416 to 248423. -/
theorem rows076 : run test 248416 8 = true := by decide +kernel
/-- Rows 248424 to 248431. -/
theorem rows077 : run test 248424 8 = true := by decide +kernel
/-- Rows 248432 to 248439. -/
theorem rows078 : run test 248432 8 = true := by decide +kernel
/-- Rows 248440 to 248447. -/
theorem rows079 : run test 248440 8 = true := by decide +kernel
/-- Rows 248448 to 248455. -/
theorem rows080 : run test 248448 8 = true := by decide +kernel
/-- Rows 248456 to 248463. -/
theorem rows081 : run test 248456 8 = true := by decide +kernel
/-- Rows 248464 to 248471. -/
theorem rows082 : run test 248464 8 = true := by decide +kernel
/-- Rows 248472 to 248479. -/
theorem rows083 : run test 248472 8 = true := by decide +kernel
/-- Rows 248480 to 248487. -/
theorem rows084 : run test 248480 8 = true := by decide +kernel
/-- Rows 248488 to 248495. -/
theorem rows085 : run test 248488 8 = true := by decide +kernel
/-- Rows 248496 to 248503. -/
theorem rows086 : run test 248496 8 = true := by decide +kernel
/-- Rows 248504 to 248511. -/
theorem rows087 : run test 248504 8 = true := by decide +kernel
/-- Rows 248512 to 248519. -/
theorem rows088 : run test 248512 8 = true := by decide +kernel
/-- Rows 248520 to 248527. -/
theorem rows089 : run test 248520 8 = true := by decide +kernel
/-- Rows 248528 to 248535. -/
theorem rows090 : run test 248528 8 = true := by decide +kernel
/-- Rows 248536 to 248543. -/
theorem rows091 : run test 248536 8 = true := by decide +kernel
/-- Rows 248544 to 248551. -/
theorem rows092 : run test 248544 8 = true := by decide +kernel
/-- Rows 248552 to 248559. -/
theorem rows093 : run test 248552 8 = true := by decide +kernel
/-- Rows 248560 to 248567. -/
theorem rows094 : run test 248560 8 = true := by decide +kernel
/-- Rows 248568 to 248575. -/
theorem rows095 : run test 248568 8 = true := by decide +kernel
/-- Rows 248576 to 248583. -/
theorem rows096 : run test 248576 8 = true := by decide +kernel
/-- Rows 248584 to 248591. -/
theorem rows097 : run test 248584 8 = true := by decide +kernel
/-- Rows 248592 to 248599. -/
theorem rows098 : run test 248592 8 = true := by decide +kernel
/-- Rows 248600 to 248607. -/
theorem rows099 : run test 248600 8 = true := by decide +kernel
/-- Rows 248608 to 248615. -/
theorem rows100 : run test 248608 8 = true := by decide +kernel
/-- Rows 248616 to 248623. -/
theorem rows101 : run test 248616 8 = true := by decide +kernel
/-- Rows 248624 to 248631. -/
theorem rows102 : run test 248624 8 = true := by decide +kernel
/-- Rows 248632 to 248639. -/
theorem rows103 : run test 248632 8 = true := by decide +kernel
/-- Rows 248640 to 248647. -/
theorem rows104 : run test 248640 8 = true := by decide +kernel
/-- Rows 248648 to 248655. -/
theorem rows105 : run test 248648 8 = true := by decide +kernel
/-- Rows 248656 to 248663. -/
theorem rows106 : run test 248656 8 = true := by decide +kernel
/-- Rows 248664 to 248671. -/
theorem rows107 : run test 248664 8 = true := by decide +kernel
/-- Rows 248672 to 248679. -/
theorem rows108 : run test 248672 8 = true := by decide +kernel
/-- Rows 248680 to 248687. -/
theorem rows109 : run test 248680 8 = true := by decide +kernel
/-- Rows 248688 to 248695. -/
theorem rows110 : run test 248688 8 = true := by decide +kernel
/-- Rows 248696 to 248703. -/
theorem rows111 : run test 248696 8 = true := by decide +kernel
/-- Rows 248704 to 248711. -/
theorem rows112 : run test 248704 8 = true := by decide +kernel
/-- Rows 248712 to 248719. -/
theorem rows113 : run test 248712 8 = true := by decide +kernel
/-- Rows 248720 to 248727. -/
theorem rows114 : run test 248720 8 = true := by decide +kernel
/-- Rows 248728 to 248735. -/
theorem rows115 : run test 248728 8 = true := by decide +kernel
/-- Rows 248736 to 248743. -/
theorem rows116 : run test 248736 8 = true := by decide +kernel
/-- Rows 248744 to 248751. -/
theorem rows117 : run test 248744 8 = true := by decide +kernel
/-- Rows 248752 to 248759. -/
theorem rows118 : run test 248752 8 = true := by decide +kernel
/-- Rows 248760 to 248767. -/
theorem rows119 : run test 248760 8 = true := by decide +kernel
/-- Rows 248768 to 248775. -/
theorem rows120 : run test 248768 8 = true := by decide +kernel
/-- Rows 248776 to 248783. -/
theorem rows121 : run test 248776 8 = true := by decide +kernel
/-- Rows 248784 to 248791. -/
theorem rows122 : run test 248784 8 = true := by decide +kernel
/-- Rows 248792 to 248799. -/
theorem rows123 : run test 248792 8 = true := by decide +kernel
/-- Rows 248800 to 248807. -/
theorem rows124 : run test 248800 8 = true := by decide +kernel
/-- Rows 248808 to 248815. -/
theorem rows125 : run test 248808 8 = true := by decide +kernel
/-- Rows 248816 to 248823. -/
theorem rows126 : run test 248816 8 = true := by decide +kernel
/-- Rows 248824 to 248831. -/
theorem rows127 : run test 248824 8 = true := by decide +kernel

/-- Rows 247808 to 247935 pass. -/
theorem upto0016 : Upto test 247808 128 :=
  Upto.nil (p := test) (a := 247808) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 247808 to 248063 pass. -/
theorem upto0032 : Upto test 247808 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 247808 to 248191 pass. -/
theorem upto0048 : Upto test 247808 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 247808 to 248319 pass. -/
theorem upto0064 : Upto test 247808 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 247808 to 248447 pass. -/
theorem upto0080 : Upto test 247808 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 247808 to 248575 pass. -/
theorem upto0096 : Upto test 247808 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 247808 to 248703 pass. -/
theorem upto0112 : Upto test 247808 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 247808 to 248831 pass. -/
theorem rows : Upto test 247808 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part242

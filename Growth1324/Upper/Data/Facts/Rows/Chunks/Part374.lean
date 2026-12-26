import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part195
import Growth1324.Upper.Data.Rows.Outputs.Part199
import Growth1324.Upper.Data.Rows.Outputs.Part200
import Growth1324.Upper.Data.Rows.Outputs.Part201
import Growth1324.Upper.Data.Rows.Outputs.Part205

/-! Rows 382976 to 383999 of the row test, window 374 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part374` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part374
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1095,1096,1097,1098,1099,1100,1101,1103,1104,1105,1106,1107,1108,
    1112,1372,1373,1374,1375,1376,1377,1378,1425,1426,1427,1428,1429,1447,1448,1449,1450,1451,1496,1497,1498,1499],
    [374],[136,137,138,171,172,178,180,181,187],[13275,13296,13337,13338,13391,15219,15239,15260,15283,15584,15585,
    15586,15587,15588,15589,15590,15591,15592,15593,15594,15595,15596,15597,15598,15599,15600,15601,15602,15603,15604,
    15605,15606,15706,15707,15708,15709,15710,15711,15712,15713,15714,15715,15716,15717,15718,15719,15720,15721,15722,
    15723,15724,15727,15728,15729,16004,16005,16006,16007,16008,16009,16010,16011,16012,16013,16014,16015,16016,16017,
    16018,16019,16020],[136,137,138,139,171,172,187],[899,900,901,902,903,904,905,906,907,908,909,910,911,912,914,915,
    1090,1091,1092,1093,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1375 (.fork 1104 (.fork 1099 (.fork 1097 (.fork 1096 (.fork 1095 (.one 1095
    Edges.chunk01095) (.one 1096 Edges.chunk01096)) (.one 1097 Edges.chunk01097)) (.fork 1098 (.one 1098
    Edges.chunk01098) (.one 1099 Edges.chunk01099))) (.fork 1101 (.fork 1100 (.one 1100 Edges.chunk01100) (.one 1101
    Edges.chunk01101)) (.fork 1103 (.one 1103 Edges.chunk01103) (.one 1104 Edges.chunk01104)))) (.fork 1112
    (.fork 1107 (.fork 1106 (.fork 1105 (.one 1105 Edges.chunk01105) (.one 1106 Edges.chunk01106)) (.one 1107
    Edges.chunk01107)) (.fork 1108 (.one 1108 Edges.chunk01108) (.one 1112 Edges.chunk01112))) (.fork 1373
    (.fork 1372 (.one 1372 Edges.chunk01372) (.one 1373 Edges.chunk01373)) (.fork 1374 (.one 1374 Edges.chunk01374)
    (.one 1375 Edges.chunk01375))))) (.fork 1447 (.fork 1426 (.fork 1378 (.fork 1377 (.fork 1376 (.one 1376
    Edges.chunk01376) (.one 1377 Edges.chunk01377)) (.one 1378 Edges.chunk01378)) (.fork 1425 (.one 1425
    Edges.chunk01425) (.one 1426 Edges.chunk01426))) (.fork 1428 (.fork 1427 (.one 1427 Edges.chunk01427) (.one 1428
    Edges.chunk01428)) (.fork 1429 (.one 1429 Edges.chunk01429) (.one 1447 Edges.chunk01447)))) (.fork 1451
    (.fork 1449 (.fork 1448 (.one 1448 Edges.chunk01448) (.one 1449 Edges.chunk01449)) (.fork 1450 (.one 1450
    Edges.chunk01450) (.one 1451 Edges.chunk01451))) (.fork 1497 (.fork 1496 (.one 1496 Edges.chunk01496) (.one 1497
    Edges.chunk01497)) (.fork 1498 (.one 1498 Edges.chunk01498) (.one 1499 Edges.chunk01499))))))
  gauge := ChunkTree.get (.one 374 Gauges.chunk00374)
  start := ChunkTree.get (.fork 172 (.fork 138 (.fork 137 (.fork 136 (.one 136 OutputStarts.chunk00136) (.one 137
    OutputStarts.chunk00137)) (.one 138 OutputStarts.chunk00138)) (.fork 171 (.one 171 OutputStarts.chunk00171)
    (.one 172 OutputStarts.chunk00172))) (.fork 180 (.fork 178 (.one 178 OutputStarts.chunk00178) (.one 180
    OutputStarts.chunk00180)) (.fork 181 (.one 181 OutputStarts.chunk00181) (.one 187 OutputStarts.chunk00187))))
  out := ChunkTree.get (.fork 15709 (.fork 15592 (.fork 15283 (.fork 13391 (.fork 13337 (.fork 13296 (.fork 13275
    (.one 13275 Outputs.chunk13275) (.one 13296 Outputs.chunk13296)) (.one 13337 Outputs.chunk13337)) (.fork 13338
    (.one 13338 Outputs.chunk13338) (.one 13391 Outputs.chunk13391))) (.fork 15239 (.fork 15219 (.one 15219
    Outputs.chunk15219) (.one 15239 Outputs.chunk15239)) (.fork 15260 (.one 15260 Outputs.chunk15260) (.one 15283
    Outputs.chunk15283)))) (.fork 15588 (.fork 15586 (.fork 15585 (.fork 15584 (.one 15584 Outputs.chunk15584)
    (.one 15585 Outputs.chunk15585)) (.one 15586 Outputs.chunk15586)) (.fork 15587 (.one 15587 Outputs.chunk15587)
    (.one 15588 Outputs.chunk15588))) (.fork 15590 (.fork 15589 (.one 15589 Outputs.chunk15589) (.one 15590
    Outputs.chunk15590)) (.fork 15591 (.one 15591 Outputs.chunk15591) (.one 15592 Outputs.chunk15592)))))
    (.fork 15601 (.fork 15597 (.fork 15595 (.fork 15594 (.fork 15593 (.one 15593 Outputs.chunk15593) (.one 15594
    Outputs.chunk15594)) (.one 15595 Outputs.chunk15595)) (.fork 15596 (.one 15596 Outputs.chunk15596) (.one 15597
    Outputs.chunk15597))) (.fork 15599 (.fork 15598 (.one 15598 Outputs.chunk15598) (.one 15599 Outputs.chunk15599))
    (.fork 15600 (.one 15600 Outputs.chunk15600) (.one 15601 Outputs.chunk15601)))) (.fork 15606 (.fork 15604
    (.fork 15603 (.fork 15602 (.one 15602 Outputs.chunk15602) (.one 15603 Outputs.chunk15603)) (.one 15604
    Outputs.chunk15604)) (.fork 15605 (.one 15605 Outputs.chunk15605) (.one 15606 Outputs.chunk15606))) (.fork 15707
    (.fork 15706 (.one 15706 Outputs.chunk15706) (.one 15707 Outputs.chunk15707)) (.fork 15708 (.one 15708
    Outputs.chunk15708) (.one 15709 Outputs.chunk15709)))))) (.fork 15729 (.fork 15718 (.fork 15714 (.fork 15712
    (.fork 15711 (.fork 15710 (.one 15710 Outputs.chunk15710) (.one 15711 Outputs.chunk15711)) (.one 15712
    Outputs.chunk15712)) (.fork 15713 (.one 15713 Outputs.chunk15713) (.one 15714 Outputs.chunk15714))) (.fork 15716
    (.fork 15715 (.one 15715 Outputs.chunk15715) (.one 15716 Outputs.chunk15716)) (.fork 15717 (.one 15717
    Outputs.chunk15717) (.one 15718 Outputs.chunk15718)))) (.fork 15723 (.fork 15721 (.fork 15720 (.fork 15719
    (.one 15719 Outputs.chunk15719) (.one 15720 Outputs.chunk15720)) (.one 15721 Outputs.chunk15721)) (.fork 15722
    (.one 15722 Outputs.chunk15722) (.one 15723 Outputs.chunk15723))) (.fork 15727 (.fork 15724 (.one 15724
    Outputs.chunk15724) (.one 15727 Outputs.chunk15727)) (.fork 15728 (.one 15728 Outputs.chunk15728) (.one 15729
    Outputs.chunk15729))))) (.fork 16012 (.fork 16008 (.fork 16006 (.fork 16005 (.fork 16004 (.one 16004
    Outputs.chunk16004) (.one 16005 Outputs.chunk16005)) (.one 16006 Outputs.chunk16006)) (.fork 16007 (.one 16007
    Outputs.chunk16007) (.one 16008 Outputs.chunk16008))) (.fork 16010 (.fork 16009 (.one 16009 Outputs.chunk16009)
    (.one 16010 Outputs.chunk16010)) (.fork 16011 (.one 16011 Outputs.chunk16011) (.one 16012 Outputs.chunk16012))))
    (.fork 16016 (.fork 16014 (.fork 16013 (.one 16013 Outputs.chunk16013) (.one 16014 Outputs.chunk16014))
    (.fork 16015 (.one 16015 Outputs.chunk16015) (.one 16016 Outputs.chunk16016))) (.fork 16018 (.fork 16017
    (.one 16017 Outputs.chunk16017) (.one 16018 Outputs.chunk16018)) (.fork 16019 (.one 16019 Outputs.chunk16019)
    (.one 16020 Outputs.chunk16020)))))))
  cstart := ChunkTree.get (.fork 139 (.fork 137 (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 137
    CopyStarts.chunk00137)) (.fork 138 (.one 138 CopyStarts.chunk00138) (.one 139 CopyStarts.chunk00139))) (.fork 172
    (.fork 171 (.one 171 CopyStarts.chunk00171) (.one 172 CopyStarts.chunk00172)) (.one 187 CopyStarts.chunk00187)))
  copy := ChunkTree.get (.fork 1091 (.fork 907 (.fork 903 (.fork 901 (.fork 900 (.fork 899 (.one 899
    Copies.chunk00899) (.one 900 Copies.chunk00900)) (.one 901 Copies.chunk00901)) (.fork 902 (.one 902
    Copies.chunk00902) (.one 903 Copies.chunk00903))) (.fork 905 (.fork 904 (.one 904 Copies.chunk00904) (.one 905
    Copies.chunk00905)) (.fork 906 (.one 906 Copies.chunk00906) (.one 907 Copies.chunk00907)))) (.fork 912 (.fork 910
    (.fork 909 (.fork 908 (.one 908 Copies.chunk00908) (.one 909 Copies.chunk00909)) (.one 910 Copies.chunk00910))
    (.fork 911 (.one 911 Copies.chunk00911) (.one 912 Copies.chunk00912))) (.fork 915 (.fork 914 (.one 914
    Copies.chunk00914) (.one 915 Copies.chunk00915)) (.fork 1090 (.one 1090 Copies.chunk01090) (.one 1091
    Copies.chunk01091))))) (.fork 1100 (.fork 1096 (.fork 1094 (.fork 1093 (.fork 1092 (.one 1092 Copies.chunk01092)
    (.one 1093 Copies.chunk01093)) (.one 1094 Copies.chunk01094)) (.fork 1095 (.one 1095 Copies.chunk01095)
    (.one 1096 Copies.chunk01096))) (.fork 1098 (.fork 1097 (.one 1097 Copies.chunk01097) (.one 1098
    Copies.chunk01098)) (.fork 1099 (.one 1099 Copies.chunk01099) (.one 1100 Copies.chunk01100)))) (.fork 1105
    (.fork 1103 (.fork 1102 (.fork 1101 (.one 1101 Copies.chunk01101) (.one 1102 Copies.chunk01102)) (.one 1103
    Copies.chunk01103)) (.fork 1104 (.one 1104 Copies.chunk01104) (.one 1105 Copies.chunk01105))) (.fork 1107
    (.fork 1106 (.one 1106 Copies.chunk01106) (.one 1107 Copies.chunk01107)) (.fork 1108 (.one 1108
    Copies.chunk01108) (.one 1109 Copies.chunk01109))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 382976 to 382983. -/
theorem rows000 : run test 382976 8 = true := by decide +kernel
/-- Rows 382984 to 382991. -/
theorem rows001 : run test 382984 8 = true := by decide +kernel
/-- Rows 382992 to 382999. -/
theorem rows002 : run test 382992 8 = true := by decide +kernel
/-- Rows 383000 to 383007. -/
theorem rows003 : run test 383000 8 = true := by decide +kernel
/-- Rows 383008 to 383015. -/
theorem rows004 : run test 383008 8 = true := by decide +kernel
/-- Rows 383016 to 383023. -/
theorem rows005 : run test 383016 8 = true := by decide +kernel
/-- Rows 383024 to 383031. -/
theorem rows006 : run test 383024 8 = true := by decide +kernel
/-- Rows 383032 to 383039. -/
theorem rows007 : run test 383032 8 = true := by decide +kernel
/-- Rows 383040 to 383047. -/
theorem rows008 : run test 383040 8 = true := by decide +kernel
/-- Rows 383048 to 383055. -/
theorem rows009 : run test 383048 8 = true := by decide +kernel
/-- Rows 383056 to 383063. -/
theorem rows010 : run test 383056 8 = true := by decide +kernel
/-- Rows 383064 to 383071. -/
theorem rows011 : run test 383064 8 = true := by decide +kernel
/-- Rows 383072 to 383079. -/
theorem rows012 : run test 383072 8 = true := by decide +kernel
/-- Rows 383080 to 383087. -/
theorem rows013 : run test 383080 8 = true := by decide +kernel
/-- Rows 383088 to 383095. -/
theorem rows014 : run test 383088 8 = true := by decide +kernel
/-- Rows 383096 to 383103. -/
theorem rows015 : run test 383096 8 = true := by decide +kernel
/-- Rows 383104 to 383111. -/
theorem rows016 : run test 383104 8 = true := by decide +kernel
/-- Rows 383112 to 383119. -/
theorem rows017 : run test 383112 8 = true := by decide +kernel
/-- Rows 383120 to 383127. -/
theorem rows018 : run test 383120 8 = true := by decide +kernel
/-- Rows 383128 to 383135. -/
theorem rows019 : run test 383128 8 = true := by decide +kernel
/-- Rows 383136 to 383143. -/
theorem rows020 : run test 383136 8 = true := by decide +kernel
/-- Rows 383144 to 383151. -/
theorem rows021 : run test 383144 8 = true := by decide +kernel
/-- Rows 383152 to 383159. -/
theorem rows022 : run test 383152 8 = true := by decide +kernel
/-- Rows 383160 to 383167. -/
theorem rows023 : run test 383160 8 = true := by decide +kernel
/-- Rows 383168 to 383175. -/
theorem rows024 : run test 383168 8 = true := by decide +kernel
/-- Rows 383176 to 383183. -/
theorem rows025 : run test 383176 8 = true := by decide +kernel
/-- Rows 383184 to 383191. -/
theorem rows026 : run test 383184 8 = true := by decide +kernel
/-- Rows 383192 to 383199. -/
theorem rows027 : run test 383192 8 = true := by decide +kernel
/-- Rows 383200 to 383207. -/
theorem rows028 : run test 383200 8 = true := by decide +kernel
/-- Rows 383208 to 383215. -/
theorem rows029 : run test 383208 8 = true := by decide +kernel
/-- Rows 383216 to 383223. -/
theorem rows030 : run test 383216 8 = true := by decide +kernel
/-- Rows 383224 to 383231. -/
theorem rows031 : run test 383224 8 = true := by decide +kernel
/-- Rows 383232 to 383239. -/
theorem rows032 : run test 383232 8 = true := by decide +kernel
/-- Rows 383240 to 383247. -/
theorem rows033 : run test 383240 8 = true := by decide +kernel
/-- Rows 383248 to 383255. -/
theorem rows034 : run test 383248 8 = true := by decide +kernel
/-- Rows 383256 to 383263. -/
theorem rows035 : run test 383256 8 = true := by decide +kernel
/-- Rows 383264 to 383271. -/
theorem rows036 : run test 383264 8 = true := by decide +kernel
/-- Rows 383272 to 383279. -/
theorem rows037 : run test 383272 8 = true := by decide +kernel
/-- Rows 383280 to 383287. -/
theorem rows038 : run test 383280 8 = true := by decide +kernel
/-- Rows 383288 to 383295. -/
theorem rows039 : run test 383288 8 = true := by decide +kernel
/-- Rows 383296 to 383303. -/
theorem rows040 : run test 383296 8 = true := by decide +kernel
/-- Rows 383304 to 383311. -/
theorem rows041 : run test 383304 8 = true := by decide +kernel
/-- Rows 383312 to 383319. -/
theorem rows042 : run test 383312 8 = true := by decide +kernel
/-- Rows 383320 to 383327. -/
theorem rows043 : run test 383320 8 = true := by decide +kernel
/-- Rows 383328 to 383335. -/
theorem rows044 : run test 383328 8 = true := by decide +kernel
/-- Rows 383336 to 383343. -/
theorem rows045 : run test 383336 8 = true := by decide +kernel
/-- Rows 383344 to 383351. -/
theorem rows046 : run test 383344 8 = true := by decide +kernel
/-- Rows 383352 to 383359. -/
theorem rows047 : run test 383352 8 = true := by decide +kernel
/-- Rows 383360 to 383367. -/
theorem rows048 : run test 383360 8 = true := by decide +kernel
/-- Rows 383368 to 383375. -/
theorem rows049 : run test 383368 8 = true := by decide +kernel
/-- Rows 383376 to 383383. -/
theorem rows050 : run test 383376 8 = true := by decide +kernel
/-- Rows 383384 to 383391. -/
theorem rows051 : run test 383384 8 = true := by decide +kernel
/-- Rows 383392 to 383399. -/
theorem rows052 : run test 383392 8 = true := by decide +kernel
/-- Rows 383400 to 383407. -/
theorem rows053 : run test 383400 8 = true := by decide +kernel
/-- Rows 383408 to 383415. -/
theorem rows054 : run test 383408 8 = true := by decide +kernel
/-- Rows 383416 to 383423. -/
theorem rows055 : run test 383416 8 = true := by decide +kernel
/-- Rows 383424 to 383431. -/
theorem rows056 : run test 383424 8 = true := by decide +kernel
/-- Rows 383432 to 383439. -/
theorem rows057 : run test 383432 8 = true := by decide +kernel
/-- Rows 383440 to 383447. -/
theorem rows058 : run test 383440 8 = true := by decide +kernel
/-- Rows 383448 to 383455. -/
theorem rows059 : run test 383448 8 = true := by decide +kernel
/-- Rows 383456 to 383463. -/
theorem rows060 : run test 383456 8 = true := by decide +kernel
/-- Rows 383464 to 383471. -/
theorem rows061 : run test 383464 8 = true := by decide +kernel
/-- Rows 383472 to 383479. -/
theorem rows062 : run test 383472 8 = true := by decide +kernel
/-- Rows 383480 to 383487. -/
theorem rows063 : run test 383480 8 = true := by decide +kernel
/-- Rows 383488 to 383495. -/
theorem rows064 : run test 383488 8 = true := by decide +kernel
/-- Rows 383496 to 383503. -/
theorem rows065 : run test 383496 8 = true := by decide +kernel
/-- Rows 383504 to 383511. -/
theorem rows066 : run test 383504 8 = true := by decide +kernel
/-- Rows 383512 to 383519. -/
theorem rows067 : run test 383512 8 = true := by decide +kernel
/-- Rows 383520 to 383527. -/
theorem rows068 : run test 383520 8 = true := by decide +kernel
/-- Rows 383528 to 383535. -/
theorem rows069 : run test 383528 8 = true := by decide +kernel
/-- Rows 383536 to 383543. -/
theorem rows070 : run test 383536 8 = true := by decide +kernel
/-- Rows 383544 to 383551. -/
theorem rows071 : run test 383544 8 = true := by decide +kernel
/-- Rows 383552 to 383559. -/
theorem rows072 : run test 383552 8 = true := by decide +kernel
/-- Rows 383560 to 383567. -/
theorem rows073 : run test 383560 8 = true := by decide +kernel
/-- Rows 383568 to 383575. -/
theorem rows074 : run test 383568 8 = true := by decide +kernel
/-- Rows 383576 to 383583. -/
theorem rows075 : run test 383576 8 = true := by decide +kernel
/-- Rows 383584 to 383591. -/
theorem rows076 : run test 383584 8 = true := by decide +kernel
/-- Rows 383592 to 383599. -/
theorem rows077 : run test 383592 8 = true := by decide +kernel
/-- Rows 383600 to 383607. -/
theorem rows078 : run test 383600 8 = true := by decide +kernel
/-- Rows 383608 to 383615. -/
theorem rows079 : run test 383608 8 = true := by decide +kernel
/-- Rows 383616 to 383623. -/
theorem rows080 : run test 383616 8 = true := by decide +kernel
/-- Rows 383624 to 383631. -/
theorem rows081 : run test 383624 8 = true := by decide +kernel
/-- Rows 383632 to 383639. -/
theorem rows082 : run test 383632 8 = true := by decide +kernel
/-- Rows 383640 to 383647. -/
theorem rows083 : run test 383640 8 = true := by decide +kernel
/-- Rows 383648 to 383655. -/
theorem rows084 : run test 383648 8 = true := by decide +kernel
/-- Rows 383656 to 383663. -/
theorem rows085 : run test 383656 8 = true := by decide +kernel
/-- Rows 383664 to 383671. -/
theorem rows086 : run test 383664 8 = true := by decide +kernel
/-- Rows 383672 to 383679. -/
theorem rows087 : run test 383672 8 = true := by decide +kernel
/-- Rows 383680 to 383687. -/
theorem rows088 : run test 383680 8 = true := by decide +kernel
/-- Rows 383688 to 383695. -/
theorem rows089 : run test 383688 8 = true := by decide +kernel
/-- Rows 383696 to 383703. -/
theorem rows090 : run test 383696 8 = true := by decide +kernel
/-- Rows 383704 to 383711. -/
theorem rows091 : run test 383704 8 = true := by decide +kernel
/-- Rows 383712 to 383719. -/
theorem rows092 : run test 383712 8 = true := by decide +kernel
/-- Rows 383720 to 383727. -/
theorem rows093 : run test 383720 8 = true := by decide +kernel
/-- Rows 383728 to 383735. -/
theorem rows094 : run test 383728 8 = true := by decide +kernel
/-- Rows 383736 to 383743. -/
theorem rows095 : run test 383736 8 = true := by decide +kernel
/-- Rows 383744 to 383751. -/
theorem rows096 : run test 383744 8 = true := by decide +kernel
/-- Rows 383752 to 383759. -/
theorem rows097 : run test 383752 8 = true := by decide +kernel
/-- Rows 383760 to 383767. -/
theorem rows098 : run test 383760 8 = true := by decide +kernel
/-- Rows 383768 to 383775. -/
theorem rows099 : run test 383768 8 = true := by decide +kernel
/-- Rows 383776 to 383783. -/
theorem rows100 : run test 383776 8 = true := by decide +kernel
/-- Rows 383784 to 383791. -/
theorem rows101 : run test 383784 8 = true := by decide +kernel
/-- Rows 383792 to 383799. -/
theorem rows102 : run test 383792 8 = true := by decide +kernel
/-- Rows 383800 to 383807. -/
theorem rows103 : run test 383800 8 = true := by decide +kernel
/-- Rows 383808 to 383815. -/
theorem rows104 : run test 383808 8 = true := by decide +kernel
/-- Rows 383816 to 383823. -/
theorem rows105 : run test 383816 8 = true := by decide +kernel
/-- Rows 383824 to 383831. -/
theorem rows106 : run test 383824 8 = true := by decide +kernel
/-- Rows 383832 to 383839. -/
theorem rows107 : run test 383832 8 = true := by decide +kernel
/-- Rows 383840 to 383847. -/
theorem rows108 : run test 383840 8 = true := by decide +kernel
/-- Rows 383848 to 383855. -/
theorem rows109 : run test 383848 8 = true := by decide +kernel
/-- Rows 383856 to 383863. -/
theorem rows110 : run test 383856 8 = true := by decide +kernel
/-- Rows 383864 to 383871. -/
theorem rows111 : run test 383864 8 = true := by decide +kernel
/-- Rows 383872 to 383879. -/
theorem rows112 : run test 383872 8 = true := by decide +kernel
/-- Rows 383880 to 383887. -/
theorem rows113 : run test 383880 8 = true := by decide +kernel
/-- Rows 383888 to 383895. -/
theorem rows114 : run test 383888 8 = true := by decide +kernel
/-- Rows 383896 to 383903. -/
theorem rows115 : run test 383896 8 = true := by decide +kernel
/-- Rows 383904 to 383911. -/
theorem rows116 : run test 383904 8 = true := by decide +kernel
/-- Rows 383912 to 383919. -/
theorem rows117 : run test 383912 8 = true := by decide +kernel
/-- Rows 383920 to 383927. -/
theorem rows118 : run test 383920 8 = true := by decide +kernel
/-- Rows 383928 to 383935. -/
theorem rows119 : run test 383928 8 = true := by decide +kernel
/-- Rows 383936 to 383943. -/
theorem rows120 : run test 383936 8 = true := by decide +kernel
/-- Rows 383944 to 383951. -/
theorem rows121 : run test 383944 8 = true := by decide +kernel
/-- Rows 383952 to 383959. -/
theorem rows122 : run test 383952 8 = true := by decide +kernel
/-- Rows 383960 to 383967. -/
theorem rows123 : run test 383960 8 = true := by decide +kernel
/-- Rows 383968 to 383975. -/
theorem rows124 : run test 383968 8 = true := by decide +kernel
/-- Rows 383976 to 383983. -/
theorem rows125 : run test 383976 8 = true := by decide +kernel
/-- Rows 383984 to 383991. -/
theorem rows126 : run test 383984 8 = true := by decide +kernel
/-- Rows 383992 to 383999. -/
theorem rows127 : run test 383992 8 = true := by decide +kernel

/-- Rows 382976 to 383103 pass. -/
theorem upto0016 : Upto test 382976 128 :=
  Upto.nil (p := test) (a := 382976) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 382976 to 383231 pass. -/
theorem upto0032 : Upto test 382976 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 382976 to 383359 pass. -/
theorem upto0048 : Upto test 382976 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 382976 to 383487 pass. -/
theorem upto0064 : Upto test 382976 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 382976 to 383615 pass. -/
theorem upto0080 : Upto test 382976 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 382976 to 383743 pass. -/
theorem upto0096 : Upto test 382976 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 382976 to 383871 pass. -/
theorem upto0112 : Upto test 382976 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 382976 to 383999 pass. -/
theorem rows : Upto test 382976 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part374

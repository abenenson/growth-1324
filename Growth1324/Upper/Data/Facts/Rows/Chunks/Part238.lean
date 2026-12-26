import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156

/-! Rows 243712 to 244735 of the row test, window 238 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part238` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part238
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[431,450,748,755,928,935,951,952,953,954,955],[238],[53,56,93,94,116,
    118,119],[6087,6088,6089,6090,6091,6092,6362,6363,6364,6365,6366,6367,6369,6370,6371,6372,6373,6374,6375,6376,
    10180,10181,10182,10183,10184,10229,10230,10231,10232,10233,10234,10235,10236,10237,10238,10239,10240,10241,10242,
    12034,12035,12081,12082,12083,12084,12085,12087,12090,12091,12092,12093,12094,12208,12209,12210,12211,12212,12213,
    12214,12215,12216,12217,12218,12219,12220,12221,12222,12223,12224,12225,12226,12227,12228,12229,12230,12231,
    12232],[53,56,94,116,119],[515,516,521,724,824,826,827],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 935 (.fork 748 (.fork 450 (.fork 431 (.one 431 Edges.chunk00431) (.one 450
    Edges.chunk00450)) (.one 748 Edges.chunk00748)) (.fork 928 (.fork 755 (.one 755 Edges.chunk00755) (.one 928
    Edges.chunk00928)) (.one 935 Edges.chunk00935))) (.fork 953 (.fork 952 (.fork 951 (.one 951 Edges.chunk00951)
    (.one 952 Edges.chunk00952)) (.one 953 Edges.chunk00953)) (.fork 954 (.one 954 Edges.chunk00954) (.one 955
    Edges.chunk00955))))
  gauge := ChunkTree.get (.one 238 Gauges.chunk00238)
  start := ChunkTree.get (.fork 94 (.fork 56 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 56
    OutputStarts.chunk00056)) (.fork 93 (.one 93 OutputStarts.chunk00093) (.one 94 OutputStarts.chunk00094)))
    (.fork 118 (.fork 116 (.one 116 OutputStarts.chunk00116) (.one 118 OutputStarts.chunk00118)) (.one 119
    OutputStarts.chunk00119)))
  out := ChunkTree.get (.fork 10242 (.fork 6376 (.fork 6365 (.fork 6091 (.fork 6089 (.fork 6088 (.fork 6087
    (.one 6087 Outputs.chunk06087) (.one 6088 Outputs.chunk06088)) (.one 6089 Outputs.chunk06089)) (.fork 6090
    (.one 6090 Outputs.chunk06090) (.one 6091 Outputs.chunk06091))) (.fork 6363 (.fork 6362 (.fork 6092 (.one 6092
    Outputs.chunk06092) (.one 6362 Outputs.chunk06362)) (.one 6363 Outputs.chunk06363)) (.fork 6364 (.one 6364
    Outputs.chunk06364) (.one 6365 Outputs.chunk06365)))) (.fork 6371 (.fork 6369 (.fork 6367 (.fork 6366 (.one 6366
    Outputs.chunk06366) (.one 6367 Outputs.chunk06367)) (.one 6369 Outputs.chunk06369)) (.fork 6370 (.one 6370
    Outputs.chunk06370) (.one 6371 Outputs.chunk06371))) (.fork 6374 (.fork 6373 (.fork 6372 (.one 6372
    Outputs.chunk06372) (.one 6373 Outputs.chunk06373)) (.one 6374 Outputs.chunk06374)) (.fork 6375 (.one 6375
    Outputs.chunk06375) (.one 6376 Outputs.chunk06376))))) (.fork 10233 (.fork 10184 (.fork 10182 (.fork 10181
    (.fork 10180 (.one 10180 Outputs.chunk10180) (.one 10181 Outputs.chunk10181)) (.one 10182 Outputs.chunk10182))
    (.fork 10183 (.one 10183 Outputs.chunk10183) (.one 10184 Outputs.chunk10184))) (.fork 10231 (.fork 10230
    (.fork 10229 (.one 10229 Outputs.chunk10229) (.one 10230 Outputs.chunk10230)) (.one 10231 Outputs.chunk10231))
    (.fork 10232 (.one 10232 Outputs.chunk10232) (.one 10233 Outputs.chunk10233)))) (.fork 10238 (.fork 10236
    (.fork 10235 (.fork 10234 (.one 10234 Outputs.chunk10234) (.one 10235 Outputs.chunk10235)) (.one 10236
    Outputs.chunk10236)) (.fork 10237 (.one 10237 Outputs.chunk10237) (.one 10238 Outputs.chunk10238))) (.fork 10240
    (.fork 10239 (.one 10239 Outputs.chunk10239) (.one 10240 Outputs.chunk10240)) (.fork 10241 (.one 10241
    Outputs.chunk10241) (.one 10242 Outputs.chunk10242)))))) (.fork 12213 (.fork 12091 (.fork 12083 (.fork 12081
    (.fork 12035 (.fork 12034 (.one 12034 Outputs.chunk12034) (.one 12035 Outputs.chunk12035)) (.one 12081
    Outputs.chunk12081)) (.fork 12082 (.one 12082 Outputs.chunk12082) (.one 12083 Outputs.chunk12083))) (.fork 12087
    (.fork 12085 (.fork 12084 (.one 12084 Outputs.chunk12084) (.one 12085 Outputs.chunk12085)) (.one 12087
    Outputs.chunk12087)) (.fork 12090 (.one 12090 Outputs.chunk12090) (.one 12091 Outputs.chunk12091)))) (.fork 12209
    (.fork 12094 (.fork 12093 (.fork 12092 (.one 12092 Outputs.chunk12092) (.one 12093 Outputs.chunk12093))
    (.one 12094 Outputs.chunk12094)) (.fork 12208 (.one 12208 Outputs.chunk12208) (.one 12209 Outputs.chunk12209)))
    (.fork 12211 (.fork 12210 (.one 12210 Outputs.chunk12210) (.one 12211 Outputs.chunk12211)) (.fork 12212
    (.one 12212 Outputs.chunk12212) (.one 12213 Outputs.chunk12213))))) (.fork 12223 (.fork 12218 (.fork 12216
    (.fork 12215 (.fork 12214 (.one 12214 Outputs.chunk12214) (.one 12215 Outputs.chunk12215)) (.one 12216
    Outputs.chunk12216)) (.fork 12217 (.one 12217 Outputs.chunk12217) (.one 12218 Outputs.chunk12218))) (.fork 12221
    (.fork 12220 (.fork 12219 (.one 12219 Outputs.chunk12219) (.one 12220 Outputs.chunk12220)) (.one 12221
    Outputs.chunk12221)) (.fork 12222 (.one 12222 Outputs.chunk12222) (.one 12223 Outputs.chunk12223)))) (.fork 12228
    (.fork 12226 (.fork 12225 (.fork 12224 (.one 12224 Outputs.chunk12224) (.one 12225 Outputs.chunk12225))
    (.one 12226 Outputs.chunk12226)) (.fork 12227 (.one 12227 Outputs.chunk12227) (.one 12228 Outputs.chunk12228)))
    (.fork 12230 (.fork 12229 (.one 12229 Outputs.chunk12229) (.one 12230 Outputs.chunk12230)) (.fork 12231
    (.one 12231 Outputs.chunk12231) (.one 12232 Outputs.chunk12232)))))))
  cstart := ChunkTree.get (.fork 94 (.fork 56 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 56
    CopyStarts.chunk00056)) (.one 94 CopyStarts.chunk00094)) (.fork 116 (.one 116 CopyStarts.chunk00116) (.one 119
    CopyStarts.chunk00119)))
  copy := ChunkTree.get (.fork 724 (.fork 516 (.fork 515 (.one 515 Copies.chunk00515) (.one 516 Copies.chunk00516))
    (.fork 521 (.one 521 Copies.chunk00521) (.one 724 Copies.chunk00724))) (.fork 826 (.fork 824 (.one 824
    Copies.chunk00824) (.one 826 Copies.chunk00826)) (.one 827 Copies.chunk00827)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 243712 to 243719. -/
theorem rows000 : run test 243712 8 = true := by decide +kernel
/-- Rows 243720 to 243727. -/
theorem rows001 : run test 243720 8 = true := by decide +kernel
/-- Rows 243728 to 243735. -/
theorem rows002 : run test 243728 8 = true := by decide +kernel
/-- Rows 243736 to 243743. -/
theorem rows003 : run test 243736 8 = true := by decide +kernel
/-- Rows 243744 to 243751. -/
theorem rows004 : run test 243744 8 = true := by decide +kernel
/-- Rows 243752 to 243759. -/
theorem rows005 : run test 243752 8 = true := by decide +kernel
/-- Rows 243760 to 243767. -/
theorem rows006 : run test 243760 8 = true := by decide +kernel
/-- Rows 243768 to 243775. -/
theorem rows007 : run test 243768 8 = true := by decide +kernel
/-- Rows 243776 to 243783. -/
theorem rows008 : run test 243776 8 = true := by decide +kernel
/-- Rows 243784 to 243791. -/
theorem rows009 : run test 243784 8 = true := by decide +kernel
/-- Rows 243792 to 243799. -/
theorem rows010 : run test 243792 8 = true := by decide +kernel
/-- Rows 243800 to 243807. -/
theorem rows011 : run test 243800 8 = true := by decide +kernel
/-- Rows 243808 to 243815. -/
theorem rows012 : run test 243808 8 = true := by decide +kernel
/-- Rows 243816 to 243823. -/
theorem rows013 : run test 243816 8 = true := by decide +kernel
/-- Rows 243824 to 243831. -/
theorem rows014 : run test 243824 8 = true := by decide +kernel
/-- Rows 243832 to 243839. -/
theorem rows015 : run test 243832 8 = true := by decide +kernel
/-- Rows 243840 to 243847. -/
theorem rows016 : run test 243840 8 = true := by decide +kernel
/-- Rows 243848 to 243855. -/
theorem rows017 : run test 243848 8 = true := by decide +kernel
/-- Rows 243856 to 243863. -/
theorem rows018 : run test 243856 8 = true := by decide +kernel
/-- Rows 243864 to 243871. -/
theorem rows019 : run test 243864 8 = true := by decide +kernel
/-- Rows 243872 to 243879. -/
theorem rows020 : run test 243872 8 = true := by decide +kernel
/-- Rows 243880 to 243887. -/
theorem rows021 : run test 243880 8 = true := by decide +kernel
/-- Rows 243888 to 243895. -/
theorem rows022 : run test 243888 8 = true := by decide +kernel
/-- Rows 243896 to 243903. -/
theorem rows023 : run test 243896 8 = true := by decide +kernel
/-- Rows 243904 to 243911. -/
theorem rows024 : run test 243904 8 = true := by decide +kernel
/-- Rows 243912 to 243919. -/
theorem rows025 : run test 243912 8 = true := by decide +kernel
/-- Rows 243920 to 243927. -/
theorem rows026 : run test 243920 8 = true := by decide +kernel
/-- Rows 243928 to 243935. -/
theorem rows027 : run test 243928 8 = true := by decide +kernel
/-- Rows 243936 to 243943. -/
theorem rows028 : run test 243936 8 = true := by decide +kernel
/-- Rows 243944 to 243951. -/
theorem rows029 : run test 243944 8 = true := by decide +kernel
/-- Rows 243952 to 243959. -/
theorem rows030 : run test 243952 8 = true := by decide +kernel
/-- Rows 243960 to 243967. -/
theorem rows031 : run test 243960 8 = true := by decide +kernel
/-- Rows 243968 to 243975. -/
theorem rows032 : run test 243968 8 = true := by decide +kernel
/-- Rows 243976 to 243983. -/
theorem rows033 : run test 243976 8 = true := by decide +kernel
/-- Rows 243984 to 243991. -/
theorem rows034 : run test 243984 8 = true := by decide +kernel
/-- Rows 243992 to 243999. -/
theorem rows035 : run test 243992 8 = true := by decide +kernel
/-- Rows 244000 to 244007. -/
theorem rows036 : run test 244000 8 = true := by decide +kernel
/-- Rows 244008 to 244015. -/
theorem rows037 : run test 244008 8 = true := by decide +kernel
/-- Rows 244016 to 244023. -/
theorem rows038 : run test 244016 8 = true := by decide +kernel
/-- Rows 244024 to 244031. -/
theorem rows039 : run test 244024 8 = true := by decide +kernel
/-- Rows 244032 to 244039. -/
theorem rows040 : run test 244032 8 = true := by decide +kernel
/-- Rows 244040 to 244047. -/
theorem rows041 : run test 244040 8 = true := by decide +kernel
/-- Rows 244048 to 244055. -/
theorem rows042 : run test 244048 8 = true := by decide +kernel
/-- Rows 244056 to 244063. -/
theorem rows043 : run test 244056 8 = true := by decide +kernel
/-- Rows 244064 to 244071. -/
theorem rows044 : run test 244064 8 = true := by decide +kernel
/-- Rows 244072 to 244079. -/
theorem rows045 : run test 244072 8 = true := by decide +kernel
/-- Rows 244080 to 244087. -/
theorem rows046 : run test 244080 8 = true := by decide +kernel
/-- Rows 244088 to 244095. -/
theorem rows047 : run test 244088 8 = true := by decide +kernel
/-- Rows 244096 to 244103. -/
theorem rows048 : run test 244096 8 = true := by decide +kernel
/-- Rows 244104 to 244111. -/
theorem rows049 : run test 244104 8 = true := by decide +kernel
/-- Rows 244112 to 244119. -/
theorem rows050 : run test 244112 8 = true := by decide +kernel
/-- Rows 244120 to 244127. -/
theorem rows051 : run test 244120 8 = true := by decide +kernel
/-- Rows 244128 to 244135. -/
theorem rows052 : run test 244128 8 = true := by decide +kernel
/-- Rows 244136 to 244143. -/
theorem rows053 : run test 244136 8 = true := by decide +kernel
/-- Rows 244144 to 244151. -/
theorem rows054 : run test 244144 8 = true := by decide +kernel
/-- Rows 244152 to 244159. -/
theorem rows055 : run test 244152 8 = true := by decide +kernel
/-- Rows 244160 to 244167. -/
theorem rows056 : run test 244160 8 = true := by decide +kernel
/-- Rows 244168 to 244175. -/
theorem rows057 : run test 244168 8 = true := by decide +kernel
/-- Rows 244176 to 244183. -/
theorem rows058 : run test 244176 8 = true := by decide +kernel
/-- Rows 244184 to 244191. -/
theorem rows059 : run test 244184 8 = true := by decide +kernel
/-- Rows 244192 to 244199. -/
theorem rows060 : run test 244192 8 = true := by decide +kernel
/-- Rows 244200 to 244207. -/
theorem rows061 : run test 244200 8 = true := by decide +kernel
/-- Rows 244208 to 244215. -/
theorem rows062 : run test 244208 8 = true := by decide +kernel
/-- Rows 244216 to 244223. -/
theorem rows063 : run test 244216 8 = true := by decide +kernel
/-- Rows 244224 to 244231. -/
theorem rows064 : run test 244224 8 = true := by decide +kernel
/-- Rows 244232 to 244239. -/
theorem rows065 : run test 244232 8 = true := by decide +kernel
/-- Rows 244240 to 244247. -/
theorem rows066 : run test 244240 8 = true := by decide +kernel
/-- Rows 244248 to 244255. -/
theorem rows067 : run test 244248 8 = true := by decide +kernel
/-- Rows 244256 to 244263. -/
theorem rows068 : run test 244256 8 = true := by decide +kernel
/-- Rows 244264 to 244271. -/
theorem rows069 : run test 244264 8 = true := by decide +kernel
/-- Rows 244272 to 244279. -/
theorem rows070 : run test 244272 8 = true := by decide +kernel
/-- Rows 244280 to 244287. -/
theorem rows071 : run test 244280 8 = true := by decide +kernel
/-- Rows 244288 to 244295. -/
theorem rows072 : run test 244288 8 = true := by decide +kernel
/-- Rows 244296 to 244303. -/
theorem rows073 : run test 244296 8 = true := by decide +kernel
/-- Rows 244304 to 244311. -/
theorem rows074 : run test 244304 8 = true := by decide +kernel
/-- Rows 244312 to 244319. -/
theorem rows075 : run test 244312 8 = true := by decide +kernel
/-- Rows 244320 to 244327. -/
theorem rows076 : run test 244320 8 = true := by decide +kernel
/-- Rows 244328 to 244335. -/
theorem rows077 : run test 244328 8 = true := by decide +kernel
/-- Rows 244336 to 244343. -/
theorem rows078 : run test 244336 8 = true := by decide +kernel
/-- Rows 244344 to 244351. -/
theorem rows079 : run test 244344 8 = true := by decide +kernel
/-- Rows 244352 to 244359. -/
theorem rows080 : run test 244352 8 = true := by decide +kernel
/-- Rows 244360 to 244367. -/
theorem rows081 : run test 244360 8 = true := by decide +kernel
/-- Rows 244368 to 244375. -/
theorem rows082 : run test 244368 8 = true := by decide +kernel
/-- Rows 244376 to 244383. -/
theorem rows083 : run test 244376 8 = true := by decide +kernel
/-- Rows 244384 to 244391. -/
theorem rows084 : run test 244384 8 = true := by decide +kernel
/-- Rows 244392 to 244399. -/
theorem rows085 : run test 244392 8 = true := by decide +kernel
/-- Rows 244400 to 244407. -/
theorem rows086 : run test 244400 8 = true := by decide +kernel
/-- Rows 244408 to 244415. -/
theorem rows087 : run test 244408 8 = true := by decide +kernel
/-- Rows 244416 to 244423. -/
theorem rows088 : run test 244416 8 = true := by decide +kernel
/-- Rows 244424 to 244431. -/
theorem rows089 : run test 244424 8 = true := by decide +kernel
/-- Rows 244432 to 244439. -/
theorem rows090 : run test 244432 8 = true := by decide +kernel
/-- Rows 244440 to 244447. -/
theorem rows091 : run test 244440 8 = true := by decide +kernel
/-- Rows 244448 to 244455. -/
theorem rows092 : run test 244448 8 = true := by decide +kernel
/-- Rows 244456 to 244463. -/
theorem rows093 : run test 244456 8 = true := by decide +kernel
/-- Rows 244464 to 244471. -/
theorem rows094 : run test 244464 8 = true := by decide +kernel
/-- Rows 244472 to 244479. -/
theorem rows095 : run test 244472 8 = true := by decide +kernel
/-- Rows 244480 to 244487. -/
theorem rows096 : run test 244480 8 = true := by decide +kernel
/-- Rows 244488 to 244495. -/
theorem rows097 : run test 244488 8 = true := by decide +kernel
/-- Rows 244496 to 244503. -/
theorem rows098 : run test 244496 8 = true := by decide +kernel
/-- Rows 244504 to 244511. -/
theorem rows099 : run test 244504 8 = true := by decide +kernel
/-- Rows 244512 to 244519. -/
theorem rows100 : run test 244512 8 = true := by decide +kernel
/-- Rows 244520 to 244527. -/
theorem rows101 : run test 244520 8 = true := by decide +kernel
/-- Rows 244528 to 244535. -/
theorem rows102 : run test 244528 8 = true := by decide +kernel
/-- Rows 244536 to 244543. -/
theorem rows103 : run test 244536 8 = true := by decide +kernel
/-- Rows 244544 to 244551. -/
theorem rows104 : run test 244544 8 = true := by decide +kernel
/-- Rows 244552 to 244559. -/
theorem rows105 : run test 244552 8 = true := by decide +kernel
/-- Rows 244560 to 244567. -/
theorem rows106 : run test 244560 8 = true := by decide +kernel
/-- Rows 244568 to 244575. -/
theorem rows107 : run test 244568 8 = true := by decide +kernel
/-- Rows 244576 to 244583. -/
theorem rows108 : run test 244576 8 = true := by decide +kernel
/-- Rows 244584 to 244591. -/
theorem rows109 : run test 244584 8 = true := by decide +kernel
/-- Rows 244592 to 244599. -/
theorem rows110 : run test 244592 8 = true := by decide +kernel
/-- Rows 244600 to 244607. -/
theorem rows111 : run test 244600 8 = true := by decide +kernel
/-- Rows 244608 to 244615. -/
theorem rows112 : run test 244608 8 = true := by decide +kernel
/-- Rows 244616 to 244623. -/
theorem rows113 : run test 244616 8 = true := by decide +kernel
/-- Rows 244624 to 244631. -/
theorem rows114 : run test 244624 8 = true := by decide +kernel
/-- Rows 244632 to 244639. -/
theorem rows115 : run test 244632 8 = true := by decide +kernel
/-- Rows 244640 to 244647. -/
theorem rows116 : run test 244640 8 = true := by decide +kernel
/-- Rows 244648 to 244655. -/
theorem rows117 : run test 244648 8 = true := by decide +kernel
/-- Rows 244656 to 244663. -/
theorem rows118 : run test 244656 8 = true := by decide +kernel
/-- Rows 244664 to 244671. -/
theorem rows119 : run test 244664 8 = true := by decide +kernel
/-- Rows 244672 to 244679. -/
theorem rows120 : run test 244672 8 = true := by decide +kernel
/-- Rows 244680 to 244687. -/
theorem rows121 : run test 244680 8 = true := by decide +kernel
/-- Rows 244688 to 244695. -/
theorem rows122 : run test 244688 8 = true := by decide +kernel
/-- Rows 244696 to 244703. -/
theorem rows123 : run test 244696 8 = true := by decide +kernel
/-- Rows 244704 to 244711. -/
theorem rows124 : run test 244704 8 = true := by decide +kernel
/-- Rows 244712 to 244719. -/
theorem rows125 : run test 244712 8 = true := by decide +kernel
/-- Rows 244720 to 244727. -/
theorem rows126 : run test 244720 8 = true := by decide +kernel
/-- Rows 244728 to 244735. -/
theorem rows127 : run test 244728 8 = true := by decide +kernel

/-- Rows 243712 to 243839 pass. -/
theorem upto0016 : Upto test 243712 128 :=
  Upto.nil (p := test) (a := 243712) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 243712 to 243967 pass. -/
theorem upto0032 : Upto test 243712 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 243712 to 244095 pass. -/
theorem upto0048 : Upto test 243712 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 243712 to 244223 pass. -/
theorem upto0064 : Upto test 243712 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 243712 to 244351 pass. -/
theorem upto0080 : Upto test 243712 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 243712 to 244479 pass. -/
theorem upto0096 : Upto test 243712 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 243712 to 244607 pass. -/
theorem upto0112 : Upto test 243712 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 243712 to 244735 pass. -/
theorem rows : Upto test 243712 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part238

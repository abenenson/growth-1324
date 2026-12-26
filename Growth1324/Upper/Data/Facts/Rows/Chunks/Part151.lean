import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part055
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part109

/-! Rows 154624 to 155647 of the row test, window 151 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part151` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part151
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[340,435,436,509,510,549,603,604,605,606,607],[151],[42,54,63,68,75,
    76],[4284,4285,4286,4287,4288,4289,4290,4291,4292,4293,4294,4295,4296,4297,4298,4299,4300,4301,4302,4303,6217,
    6218,6219,6220,6221,6222,6223,6224,6225,6226,6227,6228,6229,6230,6231,6232,6233,6234,6235,7461,7462,7463,7464,
    7465,7466,7467,7468,7469,7470,7471,7472,7473,7475,7476,7477,7478,7479,8081,8088,8506,8507,8508,8509,8510,8511,
    8512,8513,8514,8515,8516,8517,8518,8519,8520,8521,8522],[75,76],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 549 (.fork 436 (.fork 435 (.fork 340 (.one 340 Edges.chunk00340) (.one 435
    Edges.chunk00435)) (.one 436 Edges.chunk00436)) (.fork 510 (.fork 509 (.one 509 Edges.chunk00509) (.one 510
    Edges.chunk00510)) (.one 549 Edges.chunk00549))) (.fork 605 (.fork 604 (.fork 603 (.one 603 Edges.chunk00603)
    (.one 604 Edges.chunk00604)) (.one 605 Edges.chunk00605)) (.fork 606 (.one 606 Edges.chunk00606) (.one 607
    Edges.chunk00607))))
  gauge := ChunkTree.get (.one 151 Gauges.chunk00151)
  start := ChunkTree.get (.fork 63 (.fork 54 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 54
    OutputStarts.chunk00054)) (.one 63 OutputStarts.chunk00063)) (.fork 75 (.fork 68 (.one 68
    OutputStarts.chunk00068) (.one 75 OutputStarts.chunk00075)) (.one 76 OutputStarts.chunk00076)))
  out := ChunkTree.get (.fork 6234 (.fork 4302 (.fork 4293 (.fork 4288 (.fork 4286 (.fork 4285 (.fork 4284 (.one 4284
    Outputs.chunk04284) (.one 4285 Outputs.chunk04285)) (.one 4286 Outputs.chunk04286)) (.fork 4287 (.one 4287
    Outputs.chunk04287) (.one 4288 Outputs.chunk04288))) (.fork 4291 (.fork 4290 (.fork 4289 (.one 4289
    Outputs.chunk04289) (.one 4290 Outputs.chunk04290)) (.one 4291 Outputs.chunk04291)) (.fork 4292 (.one 4292
    Outputs.chunk04292) (.one 4293 Outputs.chunk04293)))) (.fork 4298 (.fork 4296 (.fork 4295 (.fork 4294 (.one 4294
    Outputs.chunk04294) (.one 4295 Outputs.chunk04295)) (.one 4296 Outputs.chunk04296)) (.fork 4297 (.one 4297
    Outputs.chunk04297) (.one 4298 Outputs.chunk04298))) (.fork 4300 (.fork 4299 (.one 4299 Outputs.chunk04299)
    (.one 4300 Outputs.chunk04300)) (.fork 4301 (.one 4301 Outputs.chunk04301) (.one 4302 Outputs.chunk04302)))))
    (.fork 6225 (.fork 6220 (.fork 6218 (.fork 6217 (.fork 4303 (.one 4303 Outputs.chunk04303) (.one 6217
    Outputs.chunk06217)) (.one 6218 Outputs.chunk06218)) (.fork 6219 (.one 6219 Outputs.chunk06219) (.one 6220
    Outputs.chunk06220))) (.fork 6223 (.fork 6222 (.fork 6221 (.one 6221 Outputs.chunk06221) (.one 6222
    Outputs.chunk06222)) (.one 6223 Outputs.chunk06223)) (.fork 6224 (.one 6224 Outputs.chunk06224) (.one 6225
    Outputs.chunk06225)))) (.fork 6230 (.fork 6228 (.fork 6227 (.fork 6226 (.one 6226 Outputs.chunk06226) (.one 6227
    Outputs.chunk06227)) (.one 6228 Outputs.chunk06228)) (.fork 6229 (.one 6229 Outputs.chunk06229) (.one 6230
    Outputs.chunk06230))) (.fork 6232 (.fork 6231 (.one 6231 Outputs.chunk06231) (.one 6232 Outputs.chunk06232))
    (.fork 6233 (.one 6233 Outputs.chunk06233) (.one 6234 Outputs.chunk06234)))))) (.fork 7479 (.fork 7469
    (.fork 7464 (.fork 7462 (.fork 7461 (.fork 6235 (.one 6235 Outputs.chunk06235) (.one 7461 Outputs.chunk07461))
    (.one 7462 Outputs.chunk07462)) (.fork 7463 (.one 7463 Outputs.chunk07463) (.one 7464 Outputs.chunk07464)))
    (.fork 7467 (.fork 7466 (.fork 7465 (.one 7465 Outputs.chunk07465) (.one 7466 Outputs.chunk07466)) (.one 7467
    Outputs.chunk07467)) (.fork 7468 (.one 7468 Outputs.chunk07468) (.one 7469 Outputs.chunk07469)))) (.fork 7475
    (.fork 7472 (.fork 7471 (.fork 7470 (.one 7470 Outputs.chunk07470) (.one 7471 Outputs.chunk07471)) (.one 7472
    Outputs.chunk07472)) (.fork 7473 (.one 7473 Outputs.chunk07473) (.one 7475 Outputs.chunk07475))) (.fork 7477
    (.fork 7476 (.one 7476 Outputs.chunk07476) (.one 7477 Outputs.chunk07477)) (.fork 7478 (.one 7478
    Outputs.chunk07478) (.one 7479 Outputs.chunk07479))))) (.fork 8513 (.fork 8508 (.fork 8506 (.fork 8088
    (.fork 8081 (.one 8081 Outputs.chunk08081) (.one 8088 Outputs.chunk08088)) (.one 8506 Outputs.chunk08506))
    (.fork 8507 (.one 8507 Outputs.chunk08507) (.one 8508 Outputs.chunk08508))) (.fork 8511 (.fork 8510 (.fork 8509
    (.one 8509 Outputs.chunk08509) (.one 8510 Outputs.chunk08510)) (.one 8511 Outputs.chunk08511)) (.fork 8512
    (.one 8512 Outputs.chunk08512) (.one 8513 Outputs.chunk08513)))) (.fork 8518 (.fork 8516 (.fork 8515 (.fork 8514
    (.one 8514 Outputs.chunk08514) (.one 8515 Outputs.chunk08515)) (.one 8516 Outputs.chunk08516)) (.fork 8517
    (.one 8517 Outputs.chunk08517) (.one 8518 Outputs.chunk08518))) (.fork 8520 (.fork 8519 (.one 8519
    Outputs.chunk08519) (.one 8520 Outputs.chunk08520)) (.fork 8521 (.one 8521 Outputs.chunk08521) (.one 8522
    Outputs.chunk08522)))))))
  cstart := ChunkTree.get (.fork 75 (.one 75 CopyStarts.chunk00075) (.one 76 CopyStarts.chunk00076))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 154624 to 154631. -/
theorem rows000 : run test 154624 8 = true := by decide +kernel
/-- Rows 154632 to 154639. -/
theorem rows001 : run test 154632 8 = true := by decide +kernel
/-- Rows 154640 to 154647. -/
theorem rows002 : run test 154640 8 = true := by decide +kernel
/-- Rows 154648 to 154655. -/
theorem rows003 : run test 154648 8 = true := by decide +kernel
/-- Rows 154656 to 154663. -/
theorem rows004 : run test 154656 8 = true := by decide +kernel
/-- Rows 154664 to 154671. -/
theorem rows005 : run test 154664 8 = true := by decide +kernel
/-- Rows 154672 to 154679. -/
theorem rows006 : run test 154672 8 = true := by decide +kernel
/-- Rows 154680 to 154687. -/
theorem rows007 : run test 154680 8 = true := by decide +kernel
/-- Rows 154688 to 154695. -/
theorem rows008 : run test 154688 8 = true := by decide +kernel
/-- Rows 154696 to 154703. -/
theorem rows009 : run test 154696 8 = true := by decide +kernel
/-- Rows 154704 to 154711. -/
theorem rows010 : run test 154704 8 = true := by decide +kernel
/-- Rows 154712 to 154719. -/
theorem rows011 : run test 154712 8 = true := by decide +kernel
/-- Rows 154720 to 154727. -/
theorem rows012 : run test 154720 8 = true := by decide +kernel
/-- Rows 154728 to 154735. -/
theorem rows013 : run test 154728 8 = true := by decide +kernel
/-- Rows 154736 to 154743. -/
theorem rows014 : run test 154736 8 = true := by decide +kernel
/-- Rows 154744 to 154751. -/
theorem rows015 : run test 154744 8 = true := by decide +kernel
/-- Rows 154752 to 154759. -/
theorem rows016 : run test 154752 8 = true := by decide +kernel
/-- Rows 154760 to 154767. -/
theorem rows017 : run test 154760 8 = true := by decide +kernel
/-- Rows 154768 to 154775. -/
theorem rows018 : run test 154768 8 = true := by decide +kernel
/-- Rows 154776 to 154783. -/
theorem rows019 : run test 154776 8 = true := by decide +kernel
/-- Rows 154784 to 154791. -/
theorem rows020 : run test 154784 8 = true := by decide +kernel
/-- Rows 154792 to 154799. -/
theorem rows021 : run test 154792 8 = true := by decide +kernel
/-- Rows 154800 to 154807. -/
theorem rows022 : run test 154800 8 = true := by decide +kernel
/-- Rows 154808 to 154815. -/
theorem rows023 : run test 154808 8 = true := by decide +kernel
/-- Rows 154816 to 154823. -/
theorem rows024 : run test 154816 8 = true := by decide +kernel
/-- Rows 154824 to 154831. -/
theorem rows025 : run test 154824 8 = true := by decide +kernel
/-- Rows 154832 to 154839. -/
theorem rows026 : run test 154832 8 = true := by decide +kernel
/-- Rows 154840 to 154847. -/
theorem rows027 : run test 154840 8 = true := by decide +kernel
/-- Rows 154848 to 154855. -/
theorem rows028 : run test 154848 8 = true := by decide +kernel
/-- Rows 154856 to 154863. -/
theorem rows029 : run test 154856 8 = true := by decide +kernel
/-- Rows 154864 to 154871. -/
theorem rows030 : run test 154864 8 = true := by decide +kernel
/-- Rows 154872 to 154879. -/
theorem rows031 : run test 154872 8 = true := by decide +kernel
/-- Rows 154880 to 154887. -/
theorem rows032 : run test 154880 8 = true := by decide +kernel
/-- Rows 154888 to 154895. -/
theorem rows033 : run test 154888 8 = true := by decide +kernel
/-- Rows 154896 to 154903. -/
theorem rows034 : run test 154896 8 = true := by decide +kernel
/-- Rows 154904 to 154911. -/
theorem rows035 : run test 154904 8 = true := by decide +kernel
/-- Rows 154912 to 154919. -/
theorem rows036 : run test 154912 8 = true := by decide +kernel
/-- Rows 154920 to 154927. -/
theorem rows037 : run test 154920 8 = true := by decide +kernel
/-- Rows 154928 to 154935. -/
theorem rows038 : run test 154928 8 = true := by decide +kernel
/-- Rows 154936 to 154943. -/
theorem rows039 : run test 154936 8 = true := by decide +kernel
/-- Rows 154944 to 154951. -/
theorem rows040 : run test 154944 8 = true := by decide +kernel
/-- Rows 154952 to 154959. -/
theorem rows041 : run test 154952 8 = true := by decide +kernel
/-- Rows 154960 to 154967. -/
theorem rows042 : run test 154960 8 = true := by decide +kernel
/-- Rows 154968 to 154975. -/
theorem rows043 : run test 154968 8 = true := by decide +kernel
/-- Rows 154976 to 154983. -/
theorem rows044 : run test 154976 8 = true := by decide +kernel
/-- Rows 154984 to 154991. -/
theorem rows045 : run test 154984 8 = true := by decide +kernel
/-- Rows 154992 to 154999. -/
theorem rows046 : run test 154992 8 = true := by decide +kernel
/-- Rows 155000 to 155007. -/
theorem rows047 : run test 155000 8 = true := by decide +kernel
/-- Rows 155008 to 155015. -/
theorem rows048 : run test 155008 8 = true := by decide +kernel
/-- Rows 155016 to 155023. -/
theorem rows049 : run test 155016 8 = true := by decide +kernel
/-- Rows 155024 to 155031. -/
theorem rows050 : run test 155024 8 = true := by decide +kernel
/-- Rows 155032 to 155039. -/
theorem rows051 : run test 155032 8 = true := by decide +kernel
/-- Rows 155040 to 155047. -/
theorem rows052 : run test 155040 8 = true := by decide +kernel
/-- Rows 155048 to 155055. -/
theorem rows053 : run test 155048 8 = true := by decide +kernel
/-- Rows 155056 to 155063. -/
theorem rows054 : run test 155056 8 = true := by decide +kernel
/-- Rows 155064 to 155071. -/
theorem rows055 : run test 155064 8 = true := by decide +kernel
/-- Rows 155072 to 155079. -/
theorem rows056 : run test 155072 8 = true := by decide +kernel
/-- Rows 155080 to 155087. -/
theorem rows057 : run test 155080 8 = true := by decide +kernel
/-- Rows 155088 to 155095. -/
theorem rows058 : run test 155088 8 = true := by decide +kernel
/-- Rows 155096 to 155103. -/
theorem rows059 : run test 155096 8 = true := by decide +kernel
/-- Rows 155104 to 155111. -/
theorem rows060 : run test 155104 8 = true := by decide +kernel
/-- Rows 155112 to 155119. -/
theorem rows061 : run test 155112 8 = true := by decide +kernel
/-- Rows 155120 to 155127. -/
theorem rows062 : run test 155120 8 = true := by decide +kernel
/-- Rows 155128 to 155135. -/
theorem rows063 : run test 155128 8 = true := by decide +kernel
/-- Rows 155136 to 155143. -/
theorem rows064 : run test 155136 8 = true := by decide +kernel
/-- Rows 155144 to 155151. -/
theorem rows065 : run test 155144 8 = true := by decide +kernel
/-- Rows 155152 to 155159. -/
theorem rows066 : run test 155152 8 = true := by decide +kernel
/-- Rows 155160 to 155167. -/
theorem rows067 : run test 155160 8 = true := by decide +kernel
/-- Rows 155168 to 155175. -/
theorem rows068 : run test 155168 8 = true := by decide +kernel
/-- Rows 155176 to 155183. -/
theorem rows069 : run test 155176 8 = true := by decide +kernel
/-- Rows 155184 to 155191. -/
theorem rows070 : run test 155184 8 = true := by decide +kernel
/-- Rows 155192 to 155199. -/
theorem rows071 : run test 155192 8 = true := by decide +kernel
/-- Rows 155200 to 155207. -/
theorem rows072 : run test 155200 8 = true := by decide +kernel
/-- Rows 155208 to 155215. -/
theorem rows073 : run test 155208 8 = true := by decide +kernel
/-- Rows 155216 to 155223. -/
theorem rows074 : run test 155216 8 = true := by decide +kernel
/-- Rows 155224 to 155231. -/
theorem rows075 : run test 155224 8 = true := by decide +kernel
/-- Rows 155232 to 155239. -/
theorem rows076 : run test 155232 8 = true := by decide +kernel
/-- Rows 155240 to 155247. -/
theorem rows077 : run test 155240 8 = true := by decide +kernel
/-- Rows 155248 to 155255. -/
theorem rows078 : run test 155248 8 = true := by decide +kernel
/-- Rows 155256 to 155263. -/
theorem rows079 : run test 155256 8 = true := by decide +kernel
/-- Rows 155264 to 155271. -/
theorem rows080 : run test 155264 8 = true := by decide +kernel
/-- Rows 155272 to 155279. -/
theorem rows081 : run test 155272 8 = true := by decide +kernel
/-- Rows 155280 to 155287. -/
theorem rows082 : run test 155280 8 = true := by decide +kernel
/-- Rows 155288 to 155295. -/
theorem rows083 : run test 155288 8 = true := by decide +kernel
/-- Rows 155296 to 155303. -/
theorem rows084 : run test 155296 8 = true := by decide +kernel
/-- Rows 155304 to 155311. -/
theorem rows085 : run test 155304 8 = true := by decide +kernel
/-- Rows 155312 to 155319. -/
theorem rows086 : run test 155312 8 = true := by decide +kernel
/-- Rows 155320 to 155327. -/
theorem rows087 : run test 155320 8 = true := by decide +kernel
/-- Rows 155328 to 155335. -/
theorem rows088 : run test 155328 8 = true := by decide +kernel
/-- Rows 155336 to 155343. -/
theorem rows089 : run test 155336 8 = true := by decide +kernel
/-- Rows 155344 to 155351. -/
theorem rows090 : run test 155344 8 = true := by decide +kernel
/-- Rows 155352 to 155359. -/
theorem rows091 : run test 155352 8 = true := by decide +kernel
/-- Rows 155360 to 155367. -/
theorem rows092 : run test 155360 8 = true := by decide +kernel
/-- Rows 155368 to 155375. -/
theorem rows093 : run test 155368 8 = true := by decide +kernel
/-- Rows 155376 to 155383. -/
theorem rows094 : run test 155376 8 = true := by decide +kernel
/-- Rows 155384 to 155391. -/
theorem rows095 : run test 155384 8 = true := by decide +kernel
/-- Rows 155392 to 155399. -/
theorem rows096 : run test 155392 8 = true := by decide +kernel
/-- Rows 155400 to 155407. -/
theorem rows097 : run test 155400 8 = true := by decide +kernel
/-- Rows 155408 to 155415. -/
theorem rows098 : run test 155408 8 = true := by decide +kernel
/-- Rows 155416 to 155423. -/
theorem rows099 : run test 155416 8 = true := by decide +kernel
/-- Rows 155424 to 155431. -/
theorem rows100 : run test 155424 8 = true := by decide +kernel
/-- Rows 155432 to 155439. -/
theorem rows101 : run test 155432 8 = true := by decide +kernel
/-- Rows 155440 to 155447. -/
theorem rows102 : run test 155440 8 = true := by decide +kernel
/-- Rows 155448 to 155455. -/
theorem rows103 : run test 155448 8 = true := by decide +kernel
/-- Rows 155456 to 155463. -/
theorem rows104 : run test 155456 8 = true := by decide +kernel
/-- Rows 155464 to 155471. -/
theorem rows105 : run test 155464 8 = true := by decide +kernel
/-- Rows 155472 to 155479. -/
theorem rows106 : run test 155472 8 = true := by decide +kernel
/-- Rows 155480 to 155487. -/
theorem rows107 : run test 155480 8 = true := by decide +kernel
/-- Rows 155488 to 155495. -/
theorem rows108 : run test 155488 8 = true := by decide +kernel
/-- Rows 155496 to 155503. -/
theorem rows109 : run test 155496 8 = true := by decide +kernel
/-- Rows 155504 to 155511. -/
theorem rows110 : run test 155504 8 = true := by decide +kernel
/-- Rows 155512 to 155519. -/
theorem rows111 : run test 155512 8 = true := by decide +kernel
/-- Rows 155520 to 155527. -/
theorem rows112 : run test 155520 8 = true := by decide +kernel
/-- Rows 155528 to 155535. -/
theorem rows113 : run test 155528 8 = true := by decide +kernel
/-- Rows 155536 to 155543. -/
theorem rows114 : run test 155536 8 = true := by decide +kernel
/-- Rows 155544 to 155551. -/
theorem rows115 : run test 155544 8 = true := by decide +kernel
/-- Rows 155552 to 155559. -/
theorem rows116 : run test 155552 8 = true := by decide +kernel
/-- Rows 155560 to 155567. -/
theorem rows117 : run test 155560 8 = true := by decide +kernel
/-- Rows 155568 to 155575. -/
theorem rows118 : run test 155568 8 = true := by decide +kernel
/-- Rows 155576 to 155583. -/
theorem rows119 : run test 155576 8 = true := by decide +kernel
/-- Rows 155584 to 155591. -/
theorem rows120 : run test 155584 8 = true := by decide +kernel
/-- Rows 155592 to 155599. -/
theorem rows121 : run test 155592 8 = true := by decide +kernel
/-- Rows 155600 to 155607. -/
theorem rows122 : run test 155600 8 = true := by decide +kernel
/-- Rows 155608 to 155615. -/
theorem rows123 : run test 155608 8 = true := by decide +kernel
/-- Rows 155616 to 155623. -/
theorem rows124 : run test 155616 8 = true := by decide +kernel
/-- Rows 155624 to 155631. -/
theorem rows125 : run test 155624 8 = true := by decide +kernel
/-- Rows 155632 to 155639. -/
theorem rows126 : run test 155632 8 = true := by decide +kernel
/-- Rows 155640 to 155647. -/
theorem rows127 : run test 155640 8 = true := by decide +kernel

/-- Rows 154624 to 154751 pass. -/
theorem upto0016 : Upto test 154624 128 :=
  Upto.nil (p := test) (a := 154624) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 154624 to 154879 pass. -/
theorem upto0032 : Upto test 154624 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 154624 to 155007 pass. -/
theorem upto0048 : Upto test 154624 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 154624 to 155135 pass. -/
theorem upto0064 : Upto test 154624 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 154624 to 155263 pass. -/
theorem upto0080 : Upto test 154624 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 154624 to 155391 pass. -/
theorem upto0096 : Upto test 154624 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 154624 to 155519 pass. -/
theorem upto0112 : Upto test 154624 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 154624 to 155647 pass. -/
theorem rows : Upto test 154624 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part151

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part107

/-! Rows 148480 to 149503 of the row test, window 145 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part145` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part145
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[338,339,433,434,507,508,547,578,579,580,581,582,583],[145],[42,54,63,
    68,72,73],[4231,4232,4233,4234,4235,4236,4237,4238,4239,4240,4241,4242,4243,4244,4245,4246,4247,4248,4249,6164,
    6165,6166,6167,6168,6169,6170,6171,6172,6173,6174,6175,6176,6177,6178,6179,6180,6181,6182,6183,7408,7409,7410,
    7411,7412,7413,7414,7415,7416,7417,7418,7419,7420,7421,7422,7423,7424,7425,8024,8031,8038,8362,8363,8364,8365,
    8366,8367,8368,8369,8370,8371,8372,8373,8374,8375,8376,8377,8378,8379,8380,8381,8382],[72,73],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 547 (.fork 434 (.fork 339 (.fork 338 (.one 338 Edges.chunk00338) (.one 339
    Edges.chunk00339)) (.fork 433 (.one 433 Edges.chunk00433) (.one 434 Edges.chunk00434))) (.fork 508 (.fork 507
    (.one 507 Edges.chunk00507) (.one 508 Edges.chunk00508)) (.one 547 Edges.chunk00547))) (.fork 580 (.fork 579
    (.fork 578 (.one 578 Edges.chunk00578) (.one 579 Edges.chunk00579)) (.one 580 Edges.chunk00580)) (.fork 582
    (.fork 581 (.one 581 Edges.chunk00581) (.one 582 Edges.chunk00582)) (.one 583 Edges.chunk00583))))
  gauge := ChunkTree.get (.one 145 Gauges.chunk00145)
  start := ChunkTree.get (.fork 63 (.fork 54 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 54
    OutputStarts.chunk00054)) (.one 63 OutputStarts.chunk00063)) (.fork 72 (.fork 68 (.one 68
    OutputStarts.chunk00068) (.one 72 OutputStarts.chunk00072)) (.one 73 OutputStarts.chunk00073)))
  out := ChunkTree.get (.fork 7409 (.fork 6165 (.fork 4241 (.fork 4236 (.fork 4233 (.fork 4232 (.fork 4231 (.one 4231
    Outputs.chunk04231) (.one 4232 Outputs.chunk04232)) (.one 4233 Outputs.chunk04233)) (.fork 4235 (.fork 4234
    (.one 4234 Outputs.chunk04234) (.one 4235 Outputs.chunk04235)) (.one 4236 Outputs.chunk04236))) (.fork 4239
    (.fork 4238 (.fork 4237 (.one 4237 Outputs.chunk04237) (.one 4238 Outputs.chunk04238)) (.one 4239
    Outputs.chunk04239)) (.fork 4240 (.one 4240 Outputs.chunk04240) (.one 4241 Outputs.chunk04241)))) (.fork 4246
    (.fork 4244 (.fork 4243 (.fork 4242 (.one 4242 Outputs.chunk04242) (.one 4243 Outputs.chunk04243)) (.one 4244
    Outputs.chunk04244)) (.fork 4245 (.one 4245 Outputs.chunk04245) (.one 4246 Outputs.chunk04246))) (.fork 4249
    (.fork 4248 (.fork 4247 (.one 4247 Outputs.chunk04247) (.one 4248 Outputs.chunk04248)) (.one 4249
    Outputs.chunk04249)) (.fork 6164 (.one 6164 Outputs.chunk06164) (.one 6165 Outputs.chunk06165))))) (.fork 6175
    (.fork 6170 (.fork 6168 (.fork 6167 (.fork 6166 (.one 6166 Outputs.chunk06166) (.one 6167 Outputs.chunk06167))
    (.one 6168 Outputs.chunk06168)) (.fork 6169 (.one 6169 Outputs.chunk06169) (.one 6170 Outputs.chunk06170)))
    (.fork 6173 (.fork 6172 (.fork 6171 (.one 6171 Outputs.chunk06171) (.one 6172 Outputs.chunk06172)) (.one 6173
    Outputs.chunk06173)) (.fork 6174 (.one 6174 Outputs.chunk06174) (.one 6175 Outputs.chunk06175)))) (.fork 6180
    (.fork 6178 (.fork 6177 (.fork 6176 (.one 6176 Outputs.chunk06176) (.one 6177 Outputs.chunk06177)) (.one 6178
    Outputs.chunk06178)) (.fork 6179 (.one 6179 Outputs.chunk06179) (.one 6180 Outputs.chunk06180))) (.fork 6183
    (.fork 6182 (.fork 6181 (.one 6181 Outputs.chunk06181) (.one 6182 Outputs.chunk06182)) (.one 6183
    Outputs.chunk06183)) (.fork 7408 (.one 7408 Outputs.chunk07408) (.one 7409 Outputs.chunk07409)))))) (.fork 8362
    (.fork 7419 (.fork 7414 (.fork 7412 (.fork 7411 (.fork 7410 (.one 7410 Outputs.chunk07410) (.one 7411
    Outputs.chunk07411)) (.one 7412 Outputs.chunk07412)) (.fork 7413 (.one 7413 Outputs.chunk07413) (.one 7414
    Outputs.chunk07414))) (.fork 7417 (.fork 7416 (.fork 7415 (.one 7415 Outputs.chunk07415) (.one 7416
    Outputs.chunk07416)) (.one 7417 Outputs.chunk07417)) (.fork 7418 (.one 7418 Outputs.chunk07418) (.one 7419
    Outputs.chunk07419)))) (.fork 7424 (.fork 7422 (.fork 7421 (.fork 7420 (.one 7420 Outputs.chunk07420) (.one 7421
    Outputs.chunk07421)) (.one 7422 Outputs.chunk07422)) (.fork 7423 (.one 7423 Outputs.chunk07423) (.one 7424
    Outputs.chunk07424))) (.fork 8031 (.fork 8024 (.fork 7425 (.one 7425 Outputs.chunk07425) (.one 8024
    Outputs.chunk08024)) (.one 8031 Outputs.chunk08031)) (.fork 8038 (.one 8038 Outputs.chunk08038) (.one 8362
    Outputs.chunk08362))))) (.fork 8372 (.fork 8367 (.fork 8365 (.fork 8364 (.fork 8363 (.one 8363
    Outputs.chunk08363) (.one 8364 Outputs.chunk08364)) (.one 8365 Outputs.chunk08365)) (.fork 8366 (.one 8366
    Outputs.chunk08366) (.one 8367 Outputs.chunk08367))) (.fork 8370 (.fork 8369 (.fork 8368 (.one 8368
    Outputs.chunk08368) (.one 8369 Outputs.chunk08369)) (.one 8370 Outputs.chunk08370)) (.fork 8371 (.one 8371
    Outputs.chunk08371) (.one 8372 Outputs.chunk08372)))) (.fork 8377 (.fork 8375 (.fork 8374 (.fork 8373 (.one 8373
    Outputs.chunk08373) (.one 8374 Outputs.chunk08374)) (.one 8375 Outputs.chunk08375)) (.fork 8376 (.one 8376
    Outputs.chunk08376) (.one 8377 Outputs.chunk08377))) (.fork 8380 (.fork 8379 (.fork 8378 (.one 8378
    Outputs.chunk08378) (.one 8379 Outputs.chunk08379)) (.one 8380 Outputs.chunk08380)) (.fork 8381 (.one 8381
    Outputs.chunk08381) (.one 8382 Outputs.chunk08382)))))))
  cstart := ChunkTree.get (.fork 72 (.one 72 CopyStarts.chunk00072) (.one 73 CopyStarts.chunk00073))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 148480 to 148487. -/
theorem rows000 : run test 148480 8 = true := by decide +kernel
/-- Rows 148488 to 148495. -/
theorem rows001 : run test 148488 8 = true := by decide +kernel
/-- Rows 148496 to 148503. -/
theorem rows002 : run test 148496 8 = true := by decide +kernel
/-- Rows 148504 to 148511. -/
theorem rows003 : run test 148504 8 = true := by decide +kernel
/-- Rows 148512 to 148519. -/
theorem rows004 : run test 148512 8 = true := by decide +kernel
/-- Rows 148520 to 148527. -/
theorem rows005 : run test 148520 8 = true := by decide +kernel
/-- Rows 148528 to 148535. -/
theorem rows006 : run test 148528 8 = true := by decide +kernel
/-- Rows 148536 to 148543. -/
theorem rows007 : run test 148536 8 = true := by decide +kernel
/-- Rows 148544 to 148551. -/
theorem rows008 : run test 148544 8 = true := by decide +kernel
/-- Rows 148552 to 148559. -/
theorem rows009 : run test 148552 8 = true := by decide +kernel
/-- Rows 148560 to 148567. -/
theorem rows010 : run test 148560 8 = true := by decide +kernel
/-- Rows 148568 to 148575. -/
theorem rows011 : run test 148568 8 = true := by decide +kernel
/-- Rows 148576 to 148583. -/
theorem rows012 : run test 148576 8 = true := by decide +kernel
/-- Rows 148584 to 148591. -/
theorem rows013 : run test 148584 8 = true := by decide +kernel
/-- Rows 148592 to 148599. -/
theorem rows014 : run test 148592 8 = true := by decide +kernel
/-- Rows 148600 to 148607. -/
theorem rows015 : run test 148600 8 = true := by decide +kernel
/-- Rows 148608 to 148615. -/
theorem rows016 : run test 148608 8 = true := by decide +kernel
/-- Rows 148616 to 148623. -/
theorem rows017 : run test 148616 8 = true := by decide +kernel
/-- Rows 148624 to 148631. -/
theorem rows018 : run test 148624 8 = true := by decide +kernel
/-- Rows 148632 to 148639. -/
theorem rows019 : run test 148632 8 = true := by decide +kernel
/-- Rows 148640 to 148647. -/
theorem rows020 : run test 148640 8 = true := by decide +kernel
/-- Rows 148648 to 148655. -/
theorem rows021 : run test 148648 8 = true := by decide +kernel
/-- Rows 148656 to 148663. -/
theorem rows022 : run test 148656 8 = true := by decide +kernel
/-- Rows 148664 to 148671. -/
theorem rows023 : run test 148664 8 = true := by decide +kernel
/-- Rows 148672 to 148679. -/
theorem rows024 : run test 148672 8 = true := by decide +kernel
/-- Rows 148680 to 148687. -/
theorem rows025 : run test 148680 8 = true := by decide +kernel
/-- Rows 148688 to 148695. -/
theorem rows026 : run test 148688 8 = true := by decide +kernel
/-- Rows 148696 to 148703. -/
theorem rows027 : run test 148696 8 = true := by decide +kernel
/-- Rows 148704 to 148711. -/
theorem rows028 : run test 148704 8 = true := by decide +kernel
/-- Rows 148712 to 148719. -/
theorem rows029 : run test 148712 8 = true := by decide +kernel
/-- Rows 148720 to 148727. -/
theorem rows030 : run test 148720 8 = true := by decide +kernel
/-- Rows 148728 to 148735. -/
theorem rows031 : run test 148728 8 = true := by decide +kernel
/-- Rows 148736 to 148743. -/
theorem rows032 : run test 148736 8 = true := by decide +kernel
/-- Rows 148744 to 148751. -/
theorem rows033 : run test 148744 8 = true := by decide +kernel
/-- Rows 148752 to 148759. -/
theorem rows034 : run test 148752 8 = true := by decide +kernel
/-- Rows 148760 to 148767. -/
theorem rows035 : run test 148760 8 = true := by decide +kernel
/-- Rows 148768 to 148775. -/
theorem rows036 : run test 148768 8 = true := by decide +kernel
/-- Rows 148776 to 148783. -/
theorem rows037 : run test 148776 8 = true := by decide +kernel
/-- Rows 148784 to 148791. -/
theorem rows038 : run test 148784 8 = true := by decide +kernel
/-- Rows 148792 to 148799. -/
theorem rows039 : run test 148792 8 = true := by decide +kernel
/-- Rows 148800 to 148807. -/
theorem rows040 : run test 148800 8 = true := by decide +kernel
/-- Rows 148808 to 148815. -/
theorem rows041 : run test 148808 8 = true := by decide +kernel
/-- Rows 148816 to 148823. -/
theorem rows042 : run test 148816 8 = true := by decide +kernel
/-- Rows 148824 to 148831. -/
theorem rows043 : run test 148824 8 = true := by decide +kernel
/-- Rows 148832 to 148839. -/
theorem rows044 : run test 148832 8 = true := by decide +kernel
/-- Rows 148840 to 148847. -/
theorem rows045 : run test 148840 8 = true := by decide +kernel
/-- Rows 148848 to 148855. -/
theorem rows046 : run test 148848 8 = true := by decide +kernel
/-- Rows 148856 to 148863. -/
theorem rows047 : run test 148856 8 = true := by decide +kernel
/-- Rows 148864 to 148871. -/
theorem rows048 : run test 148864 8 = true := by decide +kernel
/-- Rows 148872 to 148879. -/
theorem rows049 : run test 148872 8 = true := by decide +kernel
/-- Rows 148880 to 148887. -/
theorem rows050 : run test 148880 8 = true := by decide +kernel
/-- Rows 148888 to 148895. -/
theorem rows051 : run test 148888 8 = true := by decide +kernel
/-- Rows 148896 to 148903. -/
theorem rows052 : run test 148896 8 = true := by decide +kernel
/-- Rows 148904 to 148911. -/
theorem rows053 : run test 148904 8 = true := by decide +kernel
/-- Rows 148912 to 148919. -/
theorem rows054 : run test 148912 8 = true := by decide +kernel
/-- Rows 148920 to 148927. -/
theorem rows055 : run test 148920 8 = true := by decide +kernel
/-- Rows 148928 to 148935. -/
theorem rows056 : run test 148928 8 = true := by decide +kernel
/-- Rows 148936 to 148943. -/
theorem rows057 : run test 148936 8 = true := by decide +kernel
/-- Rows 148944 to 148951. -/
theorem rows058 : run test 148944 8 = true := by decide +kernel
/-- Rows 148952 to 148959. -/
theorem rows059 : run test 148952 8 = true := by decide +kernel
/-- Rows 148960 to 148967. -/
theorem rows060 : run test 148960 8 = true := by decide +kernel
/-- Rows 148968 to 148975. -/
theorem rows061 : run test 148968 8 = true := by decide +kernel
/-- Rows 148976 to 148983. -/
theorem rows062 : run test 148976 8 = true := by decide +kernel
/-- Rows 148984 to 148991. -/
theorem rows063 : run test 148984 8 = true := by decide +kernel
/-- Rows 148992 to 148999. -/
theorem rows064 : run test 148992 8 = true := by decide +kernel
/-- Rows 149000 to 149007. -/
theorem rows065 : run test 149000 8 = true := by decide +kernel
/-- Rows 149008 to 149015. -/
theorem rows066 : run test 149008 8 = true := by decide +kernel
/-- Rows 149016 to 149023. -/
theorem rows067 : run test 149016 8 = true := by decide +kernel
/-- Rows 149024 to 149031. -/
theorem rows068 : run test 149024 8 = true := by decide +kernel
/-- Rows 149032 to 149039. -/
theorem rows069 : run test 149032 8 = true := by decide +kernel
/-- Rows 149040 to 149047. -/
theorem rows070 : run test 149040 8 = true := by decide +kernel
/-- Rows 149048 to 149055. -/
theorem rows071 : run test 149048 8 = true := by decide +kernel
/-- Rows 149056 to 149063. -/
theorem rows072 : run test 149056 8 = true := by decide +kernel
/-- Rows 149064 to 149071. -/
theorem rows073 : run test 149064 8 = true := by decide +kernel
/-- Rows 149072 to 149079. -/
theorem rows074 : run test 149072 8 = true := by decide +kernel
/-- Rows 149080 to 149087. -/
theorem rows075 : run test 149080 8 = true := by decide +kernel
/-- Rows 149088 to 149095. -/
theorem rows076 : run test 149088 8 = true := by decide +kernel
/-- Rows 149096 to 149103. -/
theorem rows077 : run test 149096 8 = true := by decide +kernel
/-- Rows 149104 to 149111. -/
theorem rows078 : run test 149104 8 = true := by decide +kernel
/-- Rows 149112 to 149119. -/
theorem rows079 : run test 149112 8 = true := by decide +kernel
/-- Rows 149120 to 149127. -/
theorem rows080 : run test 149120 8 = true := by decide +kernel
/-- Rows 149128 to 149135. -/
theorem rows081 : run test 149128 8 = true := by decide +kernel
/-- Rows 149136 to 149143. -/
theorem rows082 : run test 149136 8 = true := by decide +kernel
/-- Rows 149144 to 149151. -/
theorem rows083 : run test 149144 8 = true := by decide +kernel
/-- Rows 149152 to 149159. -/
theorem rows084 : run test 149152 8 = true := by decide +kernel
/-- Rows 149160 to 149167. -/
theorem rows085 : run test 149160 8 = true := by decide +kernel
/-- Rows 149168 to 149175. -/
theorem rows086 : run test 149168 8 = true := by decide +kernel
/-- Rows 149176 to 149183. -/
theorem rows087 : run test 149176 8 = true := by decide +kernel
/-- Rows 149184 to 149191. -/
theorem rows088 : run test 149184 8 = true := by decide +kernel
/-- Rows 149192 to 149199. -/
theorem rows089 : run test 149192 8 = true := by decide +kernel
/-- Rows 149200 to 149207. -/
theorem rows090 : run test 149200 8 = true := by decide +kernel
/-- Rows 149208 to 149215. -/
theorem rows091 : run test 149208 8 = true := by decide +kernel
/-- Rows 149216 to 149223. -/
theorem rows092 : run test 149216 8 = true := by decide +kernel
/-- Rows 149224 to 149231. -/
theorem rows093 : run test 149224 8 = true := by decide +kernel
/-- Rows 149232 to 149239. -/
theorem rows094 : run test 149232 8 = true := by decide +kernel
/-- Rows 149240 to 149247. -/
theorem rows095 : run test 149240 8 = true := by decide +kernel
/-- Rows 149248 to 149255. -/
theorem rows096 : run test 149248 8 = true := by decide +kernel
/-- Rows 149256 to 149263. -/
theorem rows097 : run test 149256 8 = true := by decide +kernel
/-- Rows 149264 to 149271. -/
theorem rows098 : run test 149264 8 = true := by decide +kernel
/-- Rows 149272 to 149279. -/
theorem rows099 : run test 149272 8 = true := by decide +kernel
/-- Rows 149280 to 149287. -/
theorem rows100 : run test 149280 8 = true := by decide +kernel
/-- Rows 149288 to 149295. -/
theorem rows101 : run test 149288 8 = true := by decide +kernel
/-- Rows 149296 to 149303. -/
theorem rows102 : run test 149296 8 = true := by decide +kernel
/-- Rows 149304 to 149311. -/
theorem rows103 : run test 149304 8 = true := by decide +kernel
/-- Rows 149312 to 149319. -/
theorem rows104 : run test 149312 8 = true := by decide +kernel
/-- Rows 149320 to 149327. -/
theorem rows105 : run test 149320 8 = true := by decide +kernel
/-- Rows 149328 to 149335. -/
theorem rows106 : run test 149328 8 = true := by decide +kernel
/-- Rows 149336 to 149343. -/
theorem rows107 : run test 149336 8 = true := by decide +kernel
/-- Rows 149344 to 149351. -/
theorem rows108 : run test 149344 8 = true := by decide +kernel
/-- Rows 149352 to 149359. -/
theorem rows109 : run test 149352 8 = true := by decide +kernel
/-- Rows 149360 to 149367. -/
theorem rows110 : run test 149360 8 = true := by decide +kernel
/-- Rows 149368 to 149375. -/
theorem rows111 : run test 149368 8 = true := by decide +kernel
/-- Rows 149376 to 149383. -/
theorem rows112 : run test 149376 8 = true := by decide +kernel
/-- Rows 149384 to 149391. -/
theorem rows113 : run test 149384 8 = true := by decide +kernel
/-- Rows 149392 to 149399. -/
theorem rows114 : run test 149392 8 = true := by decide +kernel
/-- Rows 149400 to 149407. -/
theorem rows115 : run test 149400 8 = true := by decide +kernel
/-- Rows 149408 to 149415. -/
theorem rows116 : run test 149408 8 = true := by decide +kernel
/-- Rows 149416 to 149423. -/
theorem rows117 : run test 149416 8 = true := by decide +kernel
/-- Rows 149424 to 149431. -/
theorem rows118 : run test 149424 8 = true := by decide +kernel
/-- Rows 149432 to 149439. -/
theorem rows119 : run test 149432 8 = true := by decide +kernel
/-- Rows 149440 to 149447. -/
theorem rows120 : run test 149440 8 = true := by decide +kernel
/-- Rows 149448 to 149455. -/
theorem rows121 : run test 149448 8 = true := by decide +kernel
/-- Rows 149456 to 149463. -/
theorem rows122 : run test 149456 8 = true := by decide +kernel
/-- Rows 149464 to 149471. -/
theorem rows123 : run test 149464 8 = true := by decide +kernel
/-- Rows 149472 to 149479. -/
theorem rows124 : run test 149472 8 = true := by decide +kernel
/-- Rows 149480 to 149487. -/
theorem rows125 : run test 149480 8 = true := by decide +kernel
/-- Rows 149488 to 149495. -/
theorem rows126 : run test 149488 8 = true := by decide +kernel
/-- Rows 149496 to 149503. -/
theorem rows127 : run test 149496 8 = true := by decide +kernel

/-- Rows 148480 to 148607 pass. -/
theorem upto0016 : Upto test 148480 128 :=
  Upto.nil (p := test) (a := 148480) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 148480 to 148735 pass. -/
theorem upto0032 : Upto test 148480 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 148480 to 148863 pass. -/
theorem upto0048 : Upto test 148480 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 148480 to 148991 pass. -/
theorem upto0064 : Upto test 148480 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 148480 to 149119 pass. -/
theorem upto0080 : Upto test 148480 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 148480 to 149247 pass. -/
theorem upto0096 : Upto test 148480 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 148480 to 149375 pass. -/
theorem upto0112 : Upto test 148480 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 148480 to 149503 pass. -/
theorem rows : Upto test 148480 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part145

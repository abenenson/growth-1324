import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part107
import Growth1324.Upper.Data.Rows.Outputs.Part110
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part117
import Growth1324.Upper.Data.Rows.Outputs.Part118

/-! Rows 171008 to 172031 of the row test, window 167 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part167` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part167
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[563,564,588,613,614,615,642,643,646,650,659,667,668,669,670,671],
    [167],[70,73,76,80,81,82,83,84],[8211,8212,8213,8214,8215,8216,8217,8218,8219,8220,8221,8222,8223,8224,8225,8226,
    8227,8228,8229,8230,8231,8232,8233,8234,8235,8236,8237,8238,8239,8240,8241,8242,8243,8244,8245,8246,8247,8248,
    8249,8250,8251,8252,8253,8254,8255,8256,8257,8258,8259,8260,8398,8399,8400,8401,8402,8403,8404,8405,8406,8407,
    8408,8409,8410,8411,8412,8413,8414,8415,8416,8417,8418,8419,8420,8421,8594,8595,8596,8597,8598,8599,8600,8601,
    8602,8603,8604,8605,8606,8607,8608,8609,8610,8611,8612,8613,8614,8615,8616,8617,8618,8619,8620,8621,8622,8623,
    8624,8625,8626,8627,8628,8629,8630,8631,8632,8633,8634,8635,8636,8637,8638,8639,8640,8641,8642,8643,8644,8645,
    8646,8647,8648,8649,8650,9010,9011,9012,9013,9014,9015,9038,9064,9066,9067,9068,9069,9070,9071,9139,9192,9193,
    9194,9195,9196,9197,9198,9199,9200,9201,9202,9203,9204,9205,9206,9207,9208,9209,9210,9211,9212,9213,9214],[76,80,
    81,83,84],[588,613,615],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 643 (.fork 613 (.fork 564 (.fork 563 (.one 563 Edges.chunk00563) (.one 564
    Edges.chunk00564)) (.fork 588 (.one 588 Edges.chunk00588) (.one 613 Edges.chunk00613))) (.fork 615 (.fork 614
    (.one 614 Edges.chunk00614) (.one 615 Edges.chunk00615)) (.fork 642 (.one 642 Edges.chunk00642) (.one 643
    Edges.chunk00643)))) (.fork 667 (.fork 650 (.fork 646 (.one 646 Edges.chunk00646) (.one 650 Edges.chunk00650))
    (.fork 659 (.one 659 Edges.chunk00659) (.one 667 Edges.chunk00667))) (.fork 669 (.fork 668 (.one 668
    Edges.chunk00668) (.one 669 Edges.chunk00669)) (.fork 670 (.one 670 Edges.chunk00670) (.one 671
    Edges.chunk00671)))))
  gauge := ChunkTree.get (.one 167 Gauges.chunk00167)
  start := ChunkTree.get (.fork 80 (.fork 73 (.fork 70 (.one 70 OutputStarts.chunk00070) (.one 73
    OutputStarts.chunk00073)) (.fork 76 (.one 76 OutputStarts.chunk00076) (.one 80 OutputStarts.chunk00080)))
    (.fork 82 (.fork 81 (.one 81 OutputStarts.chunk00081) (.one 82 OutputStarts.chunk00082)) (.fork 83 (.one 83
    OutputStarts.chunk00083) (.one 84 OutputStarts.chunk00084))))
  out := ChunkTree.get (.fork 8604 (.fork 8253 (.fork 8232 (.fork 8221 (.fork 8216 (.fork 8213 (.fork 8212
    (.fork 8211 (.one 8211 Outputs.chunk08211) (.one 8212 Outputs.chunk08212)) (.one 8213 Outputs.chunk08213))
    (.fork 8215 (.fork 8214 (.one 8214 Outputs.chunk08214) (.one 8215 Outputs.chunk08215)) (.one 8216
    Outputs.chunk08216))) (.fork 8219 (.fork 8218 (.fork 8217 (.one 8217 Outputs.chunk08217) (.one 8218
    Outputs.chunk08218)) (.one 8219 Outputs.chunk08219)) (.fork 8220 (.one 8220 Outputs.chunk08220) (.one 8221
    Outputs.chunk08221)))) (.fork 8227 (.fork 8224 (.fork 8223 (.fork 8222 (.one 8222 Outputs.chunk08222) (.one 8223
    Outputs.chunk08223)) (.one 8224 Outputs.chunk08224)) (.fork 8226 (.fork 8225 (.one 8225 Outputs.chunk08225)
    (.one 8226 Outputs.chunk08226)) (.one 8227 Outputs.chunk08227))) (.fork 8230 (.fork 8229 (.fork 8228 (.one 8228
    Outputs.chunk08228) (.one 8229 Outputs.chunk08229)) (.one 8230 Outputs.chunk08230)) (.fork 8231 (.one 8231
    Outputs.chunk08231) (.one 8232 Outputs.chunk08232))))) (.fork 8243 (.fork 8238 (.fork 8235 (.fork 8234
    (.fork 8233 (.one 8233 Outputs.chunk08233) (.one 8234 Outputs.chunk08234)) (.one 8235 Outputs.chunk08235))
    (.fork 8237 (.fork 8236 (.one 8236 Outputs.chunk08236) (.one 8237 Outputs.chunk08237)) (.one 8238
    Outputs.chunk08238))) (.fork 8241 (.fork 8240 (.fork 8239 (.one 8239 Outputs.chunk08239) (.one 8240
    Outputs.chunk08240)) (.one 8241 Outputs.chunk08241)) (.fork 8242 (.one 8242 Outputs.chunk08242) (.one 8243
    Outputs.chunk08243)))) (.fork 8248 (.fork 8246 (.fork 8245 (.fork 8244 (.one 8244 Outputs.chunk08244) (.one 8245
    Outputs.chunk08245)) (.one 8246 Outputs.chunk08246)) (.fork 8247 (.one 8247 Outputs.chunk08247) (.one 8248
    Outputs.chunk08248))) (.fork 8251 (.fork 8250 (.fork 8249 (.one 8249 Outputs.chunk08249) (.one 8250
    Outputs.chunk08250)) (.one 8251 Outputs.chunk08251)) (.fork 8252 (.one 8252 Outputs.chunk08252) (.one 8253
    Outputs.chunk08253)))))) (.fork 8411 (.fork 8401 (.fork 8259 (.fork 8256 (.fork 8255 (.fork 8254 (.one 8254
    Outputs.chunk08254) (.one 8255 Outputs.chunk08255)) (.one 8256 Outputs.chunk08256)) (.fork 8258 (.fork 8257
    (.one 8257 Outputs.chunk08257) (.one 8258 Outputs.chunk08258)) (.one 8259 Outputs.chunk08259))) (.fork 8399
    (.fork 8398 (.fork 8260 (.one 8260 Outputs.chunk08260) (.one 8398 Outputs.chunk08398)) (.one 8399
    Outputs.chunk08399)) (.fork 8400 (.one 8400 Outputs.chunk08400) (.one 8401 Outputs.chunk08401)))) (.fork 8406
    (.fork 8404 (.fork 8403 (.fork 8402 (.one 8402 Outputs.chunk08402) (.one 8403 Outputs.chunk08403)) (.one 8404
    Outputs.chunk08404)) (.fork 8405 (.one 8405 Outputs.chunk08405) (.one 8406 Outputs.chunk08406))) (.fork 8409
    (.fork 8408 (.fork 8407 (.one 8407 Outputs.chunk08407) (.one 8408 Outputs.chunk08408)) (.one 8409
    Outputs.chunk08409)) (.fork 8410 (.one 8410 Outputs.chunk08410) (.one 8411 Outputs.chunk08411))))) (.fork 8594
    (.fork 8417 (.fork 8414 (.fork 8413 (.fork 8412 (.one 8412 Outputs.chunk08412) (.one 8413 Outputs.chunk08413))
    (.one 8414 Outputs.chunk08414)) (.fork 8416 (.fork 8415 (.one 8415 Outputs.chunk08415) (.one 8416
    Outputs.chunk08416)) (.one 8417 Outputs.chunk08417))) (.fork 8420 (.fork 8419 (.fork 8418 (.one 8418
    Outputs.chunk08418) (.one 8419 Outputs.chunk08419)) (.one 8420 Outputs.chunk08420)) (.fork 8421 (.one 8421
    Outputs.chunk08421) (.one 8594 Outputs.chunk08594)))) (.fork 8599 (.fork 8597 (.fork 8596 (.fork 8595 (.one 8595
    Outputs.chunk08595) (.one 8596 Outputs.chunk08596)) (.one 8597 Outputs.chunk08597)) (.fork 8598 (.one 8598
    Outputs.chunk08598) (.one 8599 Outputs.chunk08599))) (.fork 8602 (.fork 8601 (.fork 8600 (.one 8600
    Outputs.chunk08600) (.one 8601 Outputs.chunk08601)) (.one 8602 Outputs.chunk08602)) (.fork 8603 (.one 8603
    Outputs.chunk08603) (.one 8604 Outputs.chunk08604))))))) (.fork 8646 (.fork 8625 (.fork 8615 (.fork 8610
    (.fork 8607 (.fork 8606 (.fork 8605 (.one 8605 Outputs.chunk08605) (.one 8606 Outputs.chunk08606)) (.one 8607
    Outputs.chunk08607)) (.fork 8609 (.fork 8608 (.one 8608 Outputs.chunk08608) (.one 8609 Outputs.chunk08609))
    (.one 8610 Outputs.chunk08610))) (.fork 8613 (.fork 8612 (.fork 8611 (.one 8611 Outputs.chunk08611) (.one 8612
    Outputs.chunk08612)) (.one 8613 Outputs.chunk08613)) (.fork 8614 (.one 8614 Outputs.chunk08614) (.one 8615
    Outputs.chunk08615)))) (.fork 8620 (.fork 8618 (.fork 8617 (.fork 8616 (.one 8616 Outputs.chunk08616) (.one 8617
    Outputs.chunk08617)) (.one 8618 Outputs.chunk08618)) (.fork 8619 (.one 8619 Outputs.chunk08619) (.one 8620
    Outputs.chunk08620))) (.fork 8623 (.fork 8622 (.fork 8621 (.one 8621 Outputs.chunk08621) (.one 8622
    Outputs.chunk08622)) (.one 8623 Outputs.chunk08623)) (.fork 8624 (.one 8624 Outputs.chunk08624) (.one 8625
    Outputs.chunk08625))))) (.fork 8636 (.fork 8631 (.fork 8628 (.fork 8627 (.fork 8626 (.one 8626
    Outputs.chunk08626) (.one 8627 Outputs.chunk08627)) (.one 8628 Outputs.chunk08628)) (.fork 8630 (.fork 8629
    (.one 8629 Outputs.chunk08629) (.one 8630 Outputs.chunk08630)) (.one 8631 Outputs.chunk08631))) (.fork 8634
    (.fork 8633 (.fork 8632 (.one 8632 Outputs.chunk08632) (.one 8633 Outputs.chunk08633)) (.one 8634
    Outputs.chunk08634)) (.fork 8635 (.one 8635 Outputs.chunk08635) (.one 8636 Outputs.chunk08636)))) (.fork 8641
    (.fork 8639 (.fork 8638 (.fork 8637 (.one 8637 Outputs.chunk08637) (.one 8638 Outputs.chunk08638)) (.one 8639
    Outputs.chunk08639)) (.fork 8640 (.one 8640 Outputs.chunk08640) (.one 8641 Outputs.chunk08641))) (.fork 8644
    (.fork 8643 (.fork 8642 (.one 8642 Outputs.chunk08642) (.one 8643 Outputs.chunk08643)) (.one 8644
    Outputs.chunk08644)) (.fork 8645 (.one 8645 Outputs.chunk08645) (.one 8646 Outputs.chunk08646)))))) (.fork 9193
    (.fork 9038 (.fork 9011 (.fork 8649 (.fork 8648 (.fork 8647 (.one 8647 Outputs.chunk08647) (.one 8648
    Outputs.chunk08648)) (.one 8649 Outputs.chunk08649)) (.fork 9010 (.fork 8650 (.one 8650 Outputs.chunk08650)
    (.one 9010 Outputs.chunk09010)) (.one 9011 Outputs.chunk09011))) (.fork 9014 (.fork 9013 (.fork 9012 (.one 9012
    Outputs.chunk09012) (.one 9013 Outputs.chunk09013)) (.one 9014 Outputs.chunk09014)) (.fork 9015 (.one 9015
    Outputs.chunk09015) (.one 9038 Outputs.chunk09038)))) (.fork 9069 (.fork 9067 (.fork 9066 (.fork 9064 (.one 9064
    Outputs.chunk09064) (.one 9066 Outputs.chunk09066)) (.one 9067 Outputs.chunk09067)) (.fork 9068 (.one 9068
    Outputs.chunk09068) (.one 9069 Outputs.chunk09069))) (.fork 9139 (.fork 9071 (.fork 9070 (.one 9070
    Outputs.chunk09070) (.one 9071 Outputs.chunk09071)) (.one 9139 Outputs.chunk09139)) (.fork 9192 (.one 9192
    Outputs.chunk09192) (.one 9193 Outputs.chunk09193))))) (.fork 9204 (.fork 9199 (.fork 9196 (.fork 9195
    (.fork 9194 (.one 9194 Outputs.chunk09194) (.one 9195 Outputs.chunk09195)) (.one 9196 Outputs.chunk09196))
    (.fork 9198 (.fork 9197 (.one 9197 Outputs.chunk09197) (.one 9198 Outputs.chunk09198)) (.one 9199
    Outputs.chunk09199))) (.fork 9202 (.fork 9201 (.fork 9200 (.one 9200 Outputs.chunk09200) (.one 9201
    Outputs.chunk09201)) (.one 9202 Outputs.chunk09202)) (.fork 9203 (.one 9203 Outputs.chunk09203) (.one 9204
    Outputs.chunk09204)))) (.fork 9209 (.fork 9207 (.fork 9206 (.fork 9205 (.one 9205 Outputs.chunk09205) (.one 9206
    Outputs.chunk09206)) (.one 9207 Outputs.chunk09207)) (.fork 9208 (.one 9208 Outputs.chunk09208) (.one 9209
    Outputs.chunk09209))) (.fork 9212 (.fork 9211 (.fork 9210 (.one 9210 Outputs.chunk09210) (.one 9211
    Outputs.chunk09211)) (.one 9212 Outputs.chunk09212)) (.fork 9213 (.one 9213 Outputs.chunk09213) (.one 9214
    Outputs.chunk09214))))))))
  cstart := ChunkTree.get (.fork 81 (.fork 80 (.fork 76 (.one 76 CopyStarts.chunk00076) (.one 80
    CopyStarts.chunk00080)) (.one 81 CopyStarts.chunk00081)) (.fork 83 (.one 83 CopyStarts.chunk00083) (.one 84
    CopyStarts.chunk00084)))
  copy := ChunkTree.get (.fork 613 (.fork 588 (.one 588 Copies.chunk00588) (.one 613 Copies.chunk00613)) (.one 615
    Copies.chunk00615))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 171008 to 171015. -/
theorem rows000 : run test 171008 8 = true := by decide +kernel
/-- Rows 171016 to 171023. -/
theorem rows001 : run test 171016 8 = true := by decide +kernel
/-- Rows 171024 to 171031. -/
theorem rows002 : run test 171024 8 = true := by decide +kernel
/-- Rows 171032 to 171039. -/
theorem rows003 : run test 171032 8 = true := by decide +kernel
/-- Rows 171040 to 171047. -/
theorem rows004 : run test 171040 8 = true := by decide +kernel
/-- Rows 171048 to 171055. -/
theorem rows005 : run test 171048 8 = true := by decide +kernel
/-- Rows 171056 to 171063. -/
theorem rows006 : run test 171056 8 = true := by decide +kernel
/-- Rows 171064 to 171071. -/
theorem rows007 : run test 171064 8 = true := by decide +kernel
/-- Rows 171072 to 171079. -/
theorem rows008 : run test 171072 8 = true := by decide +kernel
/-- Rows 171080 to 171087. -/
theorem rows009 : run test 171080 8 = true := by decide +kernel
/-- Rows 171088 to 171095. -/
theorem rows010 : run test 171088 8 = true := by decide +kernel
/-- Rows 171096 to 171103. -/
theorem rows011 : run test 171096 8 = true := by decide +kernel
/-- Rows 171104 to 171111. -/
theorem rows012 : run test 171104 8 = true := by decide +kernel
/-- Rows 171112 to 171119. -/
theorem rows013 : run test 171112 8 = true := by decide +kernel
/-- Rows 171120 to 171127. -/
theorem rows014 : run test 171120 8 = true := by decide +kernel
/-- Rows 171128 to 171135. -/
theorem rows015 : run test 171128 8 = true := by decide +kernel
/-- Rows 171136 to 171143. -/
theorem rows016 : run test 171136 8 = true := by decide +kernel
/-- Rows 171144 to 171151. -/
theorem rows017 : run test 171144 8 = true := by decide +kernel
/-- Rows 171152 to 171159. -/
theorem rows018 : run test 171152 8 = true := by decide +kernel
/-- Rows 171160 to 171167. -/
theorem rows019 : run test 171160 8 = true := by decide +kernel
/-- Rows 171168 to 171175. -/
theorem rows020 : run test 171168 8 = true := by decide +kernel
/-- Rows 171176 to 171183. -/
theorem rows021 : run test 171176 8 = true := by decide +kernel
/-- Rows 171184 to 171191. -/
theorem rows022 : run test 171184 8 = true := by decide +kernel
/-- Rows 171192 to 171199. -/
theorem rows023 : run test 171192 8 = true := by decide +kernel
/-- Rows 171200 to 171207. -/
theorem rows024 : run test 171200 8 = true := by decide +kernel
/-- Rows 171208 to 171215. -/
theorem rows025 : run test 171208 8 = true := by decide +kernel
/-- Rows 171216 to 171223. -/
theorem rows026 : run test 171216 8 = true := by decide +kernel
/-- Rows 171224 to 171231. -/
theorem rows027 : run test 171224 8 = true := by decide +kernel
/-- Rows 171232 to 171239. -/
theorem rows028 : run test 171232 8 = true := by decide +kernel
/-- Rows 171240 to 171247. -/
theorem rows029 : run test 171240 8 = true := by decide +kernel
/-- Rows 171248 to 171255. -/
theorem rows030 : run test 171248 8 = true := by decide +kernel
/-- Rows 171256 to 171263. -/
theorem rows031 : run test 171256 8 = true := by decide +kernel
/-- Rows 171264 to 171271. -/
theorem rows032 : run test 171264 8 = true := by decide +kernel
/-- Rows 171272 to 171279. -/
theorem rows033 : run test 171272 8 = true := by decide +kernel
/-- Rows 171280 to 171287. -/
theorem rows034 : run test 171280 8 = true := by decide +kernel
/-- Rows 171288 to 171295. -/
theorem rows035 : run test 171288 8 = true := by decide +kernel
/-- Rows 171296 to 171303. -/
theorem rows036 : run test 171296 8 = true := by decide +kernel
/-- Rows 171304 to 171311. -/
theorem rows037 : run test 171304 8 = true := by decide +kernel
/-- Rows 171312 to 171319. -/
theorem rows038 : run test 171312 8 = true := by decide +kernel
/-- Rows 171320 to 171327. -/
theorem rows039 : run test 171320 8 = true := by decide +kernel
/-- Rows 171328 to 171335. -/
theorem rows040 : run test 171328 8 = true := by decide +kernel
/-- Rows 171336 to 171343. -/
theorem rows041 : run test 171336 8 = true := by decide +kernel
/-- Rows 171344 to 171351. -/
theorem rows042 : run test 171344 8 = true := by decide +kernel
/-- Rows 171352 to 171359. -/
theorem rows043 : run test 171352 8 = true := by decide +kernel
/-- Rows 171360 to 171367. -/
theorem rows044 : run test 171360 8 = true := by decide +kernel
/-- Rows 171368 to 171375. -/
theorem rows045 : run test 171368 8 = true := by decide +kernel
/-- Rows 171376 to 171383. -/
theorem rows046 : run test 171376 8 = true := by decide +kernel
/-- Rows 171384 to 171391. -/
theorem rows047 : run test 171384 8 = true := by decide +kernel
/-- Rows 171392 to 171399. -/
theorem rows048 : run test 171392 8 = true := by decide +kernel
/-- Rows 171400 to 171407. -/
theorem rows049 : run test 171400 8 = true := by decide +kernel
/-- Rows 171408 to 171415. -/
theorem rows050 : run test 171408 8 = true := by decide +kernel
/-- Rows 171416 to 171423. -/
theorem rows051 : run test 171416 8 = true := by decide +kernel
/-- Rows 171424 to 171431. -/
theorem rows052 : run test 171424 8 = true := by decide +kernel
/-- Rows 171432 to 171439. -/
theorem rows053 : run test 171432 8 = true := by decide +kernel
/-- Rows 171440 to 171447. -/
theorem rows054 : run test 171440 8 = true := by decide +kernel
/-- Rows 171448 to 171455. -/
theorem rows055 : run test 171448 8 = true := by decide +kernel
/-- Rows 171456 to 171463. -/
theorem rows056 : run test 171456 8 = true := by decide +kernel
/-- Rows 171464 to 171471. -/
theorem rows057 : run test 171464 8 = true := by decide +kernel
/-- Rows 171472 to 171479. -/
theorem rows058 : run test 171472 8 = true := by decide +kernel
/-- Rows 171480 to 171487. -/
theorem rows059 : run test 171480 8 = true := by decide +kernel
/-- Rows 171488 to 171495. -/
theorem rows060 : run test 171488 8 = true := by decide +kernel
/-- Rows 171496 to 171503. -/
theorem rows061 : run test 171496 8 = true := by decide +kernel
/-- Rows 171504 to 171511. -/
theorem rows062 : run test 171504 8 = true := by decide +kernel
/-- Rows 171512 to 171519. -/
theorem rows063 : run test 171512 8 = true := by decide +kernel
/-- Rows 171520 to 171527. -/
theorem rows064 : run test 171520 8 = true := by decide +kernel
/-- Rows 171528 to 171535. -/
theorem rows065 : run test 171528 8 = true := by decide +kernel
/-- Rows 171536 to 171543. -/
theorem rows066 : run test 171536 8 = true := by decide +kernel
/-- Rows 171544 to 171551. -/
theorem rows067 : run test 171544 8 = true := by decide +kernel
/-- Rows 171552 to 171559. -/
theorem rows068 : run test 171552 8 = true := by decide +kernel
/-- Rows 171560 to 171567. -/
theorem rows069 : run test 171560 8 = true := by decide +kernel
/-- Rows 171568 to 171575. -/
theorem rows070 : run test 171568 8 = true := by decide +kernel
/-- Rows 171576 to 171583. -/
theorem rows071 : run test 171576 8 = true := by decide +kernel
/-- Rows 171584 to 171591. -/
theorem rows072 : run test 171584 8 = true := by decide +kernel
/-- Rows 171592 to 171599. -/
theorem rows073 : run test 171592 8 = true := by decide +kernel
/-- Rows 171600 to 171607. -/
theorem rows074 : run test 171600 8 = true := by decide +kernel
/-- Rows 171608 to 171615. -/
theorem rows075 : run test 171608 8 = true := by decide +kernel
/-- Rows 171616 to 171623. -/
theorem rows076 : run test 171616 8 = true := by decide +kernel
/-- Rows 171624 to 171631. -/
theorem rows077 : run test 171624 8 = true := by decide +kernel
/-- Rows 171632 to 171639. -/
theorem rows078 : run test 171632 8 = true := by decide +kernel
/-- Rows 171640 to 171647. -/
theorem rows079 : run test 171640 8 = true := by decide +kernel
/-- Rows 171648 to 171655. -/
theorem rows080 : run test 171648 8 = true := by decide +kernel
/-- Rows 171656 to 171663. -/
theorem rows081 : run test 171656 8 = true := by decide +kernel
/-- Rows 171664 to 171671. -/
theorem rows082 : run test 171664 8 = true := by decide +kernel
/-- Rows 171672 to 171679. -/
theorem rows083 : run test 171672 8 = true := by decide +kernel
/-- Rows 171680 to 171687. -/
theorem rows084 : run test 171680 8 = true := by decide +kernel
/-- Rows 171688 to 171695. -/
theorem rows085 : run test 171688 8 = true := by decide +kernel
/-- Rows 171696 to 171703. -/
theorem rows086 : run test 171696 8 = true := by decide +kernel
/-- Rows 171704 to 171711. -/
theorem rows087 : run test 171704 8 = true := by decide +kernel
/-- Rows 171712 to 171719. -/
theorem rows088 : run test 171712 8 = true := by decide +kernel
/-- Rows 171720 to 171727. -/
theorem rows089 : run test 171720 8 = true := by decide +kernel
/-- Rows 171728 to 171735. -/
theorem rows090 : run test 171728 8 = true := by decide +kernel
/-- Rows 171736 to 171743. -/
theorem rows091 : run test 171736 8 = true := by decide +kernel
/-- Rows 171744 to 171751. -/
theorem rows092 : run test 171744 8 = true := by decide +kernel
/-- Rows 171752 to 171759. -/
theorem rows093 : run test 171752 8 = true := by decide +kernel
/-- Rows 171760 to 171767. -/
theorem rows094 : run test 171760 8 = true := by decide +kernel
/-- Rows 171768 to 171775. -/
theorem rows095 : run test 171768 8 = true := by decide +kernel
/-- Rows 171776 to 171783. -/
theorem rows096 : run test 171776 8 = true := by decide +kernel
/-- Rows 171784 to 171791. -/
theorem rows097 : run test 171784 8 = true := by decide +kernel
/-- Rows 171792 to 171799. -/
theorem rows098 : run test 171792 8 = true := by decide +kernel
/-- Rows 171800 to 171807. -/
theorem rows099 : run test 171800 8 = true := by decide +kernel
/-- Rows 171808 to 171815. -/
theorem rows100 : run test 171808 8 = true := by decide +kernel
/-- Rows 171816 to 171823. -/
theorem rows101 : run test 171816 8 = true := by decide +kernel
/-- Rows 171824 to 171831. -/
theorem rows102 : run test 171824 8 = true := by decide +kernel
/-- Rows 171832 to 171839. -/
theorem rows103 : run test 171832 8 = true := by decide +kernel
/-- Rows 171840 to 171847. -/
theorem rows104 : run test 171840 8 = true := by decide +kernel
/-- Rows 171848 to 171855. -/
theorem rows105 : run test 171848 8 = true := by decide +kernel
/-- Rows 171856 to 171863. -/
theorem rows106 : run test 171856 8 = true := by decide +kernel
/-- Rows 171864 to 171871. -/
theorem rows107 : run test 171864 8 = true := by decide +kernel
/-- Rows 171872 to 171879. -/
theorem rows108 : run test 171872 8 = true := by decide +kernel
/-- Rows 171880 to 171887. -/
theorem rows109 : run test 171880 8 = true := by decide +kernel
/-- Rows 171888 to 171895. -/
theorem rows110 : run test 171888 8 = true := by decide +kernel
/-- Rows 171896 to 171903. -/
theorem rows111 : run test 171896 8 = true := by decide +kernel
/-- Rows 171904 to 171911. -/
theorem rows112 : run test 171904 8 = true := by decide +kernel
/-- Rows 171912 to 171919. -/
theorem rows113 : run test 171912 8 = true := by decide +kernel
/-- Rows 171920 to 171927. -/
theorem rows114 : run test 171920 8 = true := by decide +kernel
/-- Rows 171928 to 171935. -/
theorem rows115 : run test 171928 8 = true := by decide +kernel
/-- Rows 171936 to 171943. -/
theorem rows116 : run test 171936 8 = true := by decide +kernel
/-- Rows 171944 to 171951. -/
theorem rows117 : run test 171944 8 = true := by decide +kernel
/-- Rows 171952 to 171959. -/
theorem rows118 : run test 171952 8 = true := by decide +kernel
/-- Rows 171960 to 171967. -/
theorem rows119 : run test 171960 8 = true := by decide +kernel
/-- Rows 171968 to 171975. -/
theorem rows120 : run test 171968 8 = true := by decide +kernel
/-- Rows 171976 to 171983. -/
theorem rows121 : run test 171976 8 = true := by decide +kernel
/-- Rows 171984 to 171991. -/
theorem rows122 : run test 171984 8 = true := by decide +kernel
/-- Rows 171992 to 171999. -/
theorem rows123 : run test 171992 8 = true := by decide +kernel
/-- Rows 172000 to 172007. -/
theorem rows124 : run test 172000 8 = true := by decide +kernel
/-- Rows 172008 to 172015. -/
theorem rows125 : run test 172008 8 = true := by decide +kernel
/-- Rows 172016 to 172023. -/
theorem rows126 : run test 172016 8 = true := by decide +kernel
/-- Rows 172024 to 172031. -/
theorem rows127 : run test 172024 8 = true := by decide +kernel

/-- Rows 171008 to 171135 pass. -/
theorem upto0016 : Upto test 171008 128 :=
  Upto.nil (p := test) (a := 171008) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 171008 to 171263 pass. -/
theorem upto0032 : Upto test 171008 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 171008 to 171391 pass. -/
theorem upto0048 : Upto test 171008 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 171008 to 171519 pass. -/
theorem upto0064 : Upto test 171008 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 171008 to 171647 pass. -/
theorem upto0080 : Upto test 171008 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 171008 to 171775 pass. -/
theorem upto0096 : Upto test 171008 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 171008 to 171903 pass. -/
theorem upto0112 : Upto test 171008 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 171008 to 172031 pass. -/
theorem rows : Upto test 171008 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part167

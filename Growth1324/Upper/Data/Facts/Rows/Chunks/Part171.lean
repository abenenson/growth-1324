import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part117
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part119

/-! Rows 175104 to 176127 of the row test, window 171 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part171` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part171
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[642,643,644,646,650,652,654,655,656,659,661,662,663,666,667,668,674,
    675,681,682,683,684,685,686,687],[171],[80,81,82,83,84,85,86],[9011,9012,9013,9014,9015,9022,9023,9024,9025,9026,
    9027,9028,9029,9035,9036,9037,9038,9039,9040,9041,9042,9072,9073,9074,9075,9076,9077,9078,9079,9085,9086,9087,
    9088,9089,9090,9091,9092,9099,9100,9101,9102,9103,9104,9105,9106,9112,9113,9114,9115,9116,9117,9118,9119,9132,
    9133,9134,9135,9136,9137,9138,9139,9145,9146,9147,9148,9149,9150,9151,9152,9159,9160,9161,9162,9163,9164,9165,
    9178,9179,9180,9181,9182,9183,9184,9185,9192,9193,9194,9195,9196,9197,9198,9224,9225,9226,9227,9228,9229,9230,
    9231,9232,9233,9234,9235,9236,9237,9238,9239,9240,9241,9242,9243,9244,9245,9246,9247,9248,9249,9250,9251,9252,
    9253,9254,9255,9256,9257,9258,9259,9260,9261,9262,9263,9264,9265,9299,9301,9303,9305,9308,9310,9312,9314,9316,
    9317,9318,9319,9320,9321,9322,9323,9324,9325,9326,9327,9328,9329,9330,9331,9332,9333,9334,9335,9336,9337,9338,
    9339,9340,9341],[80,81,82,83,84,85,86],[613,615,616,617,618,619,620,621,626,627],[0],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 663 (.fork 654 (.fork 646 (.fork 643 (.fork 642 (.one 642 Edges.chunk00642) (.one 643
    Edges.chunk00643)) (.fork 644 (.one 644 Edges.chunk00644) (.one 646 Edges.chunk00646))) (.fork 652 (.fork 650
    (.one 650 Edges.chunk00650) (.one 652 Edges.chunk00652)) (.one 654 Edges.chunk00654))) (.fork 659 (.fork 656
    (.fork 655 (.one 655 Edges.chunk00655) (.one 656 Edges.chunk00656)) (.one 659 Edges.chunk00659)) (.fork 662
    (.fork 661 (.one 661 Edges.chunk00661) (.one 662 Edges.chunk00662)) (.one 663 Edges.chunk00663)))) (.fork 681
    (.fork 668 (.fork 667 (.fork 666 (.one 666 Edges.chunk00666) (.one 667 Edges.chunk00667)) (.one 668
    Edges.chunk00668)) (.fork 675 (.fork 674 (.one 674 Edges.chunk00674) (.one 675 Edges.chunk00675)) (.one 681
    Edges.chunk00681))) (.fork 684 (.fork 683 (.fork 682 (.one 682 Edges.chunk00682) (.one 683 Edges.chunk00683))
    (.one 684 Edges.chunk00684)) (.fork 686 (.fork 685 (.one 685 Edges.chunk00685) (.one 686 Edges.chunk00686))
    (.one 687 Edges.chunk00687)))))
  gauge := ChunkTree.get (.one 171 Gauges.chunk00171)
  start := ChunkTree.get (.fork 83 (.fork 81 (.fork 80 (.one 80 OutputStarts.chunk00080) (.one 81
    OutputStarts.chunk00081)) (.fork 82 (.one 82 OutputStarts.chunk00082) (.one 83 OutputStarts.chunk00083)))
    (.fork 85 (.fork 84 (.one 84 OutputStarts.chunk00084) (.one 85 OutputStarts.chunk00085)) (.one 86
    OutputStarts.chunk00086)))
  out := ChunkTree.get (.fork 9185 (.fork 9103 (.fork 9042 (.fork 9027 (.fork 9022 (.fork 9013 (.fork 9012
    (.fork 9011 (.one 9011 Outputs.chunk09011) (.one 9012 Outputs.chunk09012)) (.one 9013 Outputs.chunk09013))
    (.fork 9015 (.fork 9014 (.one 9014 Outputs.chunk09014) (.one 9015 Outputs.chunk09015)) (.one 9022
    Outputs.chunk09022))) (.fork 9025 (.fork 9024 (.fork 9023 (.one 9023 Outputs.chunk09023) (.one 9024
    Outputs.chunk09024)) (.one 9025 Outputs.chunk09025)) (.fork 9026 (.one 9026 Outputs.chunk09026) (.one 9027
    Outputs.chunk09027)))) (.fork 9037 (.fork 9035 (.fork 9029 (.fork 9028 (.one 9028 Outputs.chunk09028) (.one 9029
    Outputs.chunk09029)) (.one 9035 Outputs.chunk09035)) (.fork 9036 (.one 9036 Outputs.chunk09036) (.one 9037
    Outputs.chunk09037))) (.fork 9040 (.fork 9039 (.fork 9038 (.one 9038 Outputs.chunk09038) (.one 9039
    Outputs.chunk09039)) (.one 9040 Outputs.chunk09040)) (.fork 9041 (.one 9041 Outputs.chunk09041) (.one 9042
    Outputs.chunk09042))))) (.fork 9087 (.fork 9077 (.fork 9074 (.fork 9073 (.fork 9072 (.one 9072
    Outputs.chunk09072) (.one 9073 Outputs.chunk09073)) (.one 9074 Outputs.chunk09074)) (.fork 9076 (.fork 9075
    (.one 9075 Outputs.chunk09075) (.one 9076 Outputs.chunk09076)) (.one 9077 Outputs.chunk09077))) (.fork 9085
    (.fork 9079 (.fork 9078 (.one 9078 Outputs.chunk09078) (.one 9079 Outputs.chunk09079)) (.one 9085
    Outputs.chunk09085)) (.fork 9086 (.one 9086 Outputs.chunk09086) (.one 9087 Outputs.chunk09087)))) (.fork 9092
    (.fork 9090 (.fork 9089 (.fork 9088 (.one 9088 Outputs.chunk09088) (.one 9089 Outputs.chunk09089)) (.one 9090
    Outputs.chunk09090)) (.fork 9091 (.one 9091 Outputs.chunk09091) (.one 9092 Outputs.chunk09092))) (.fork 9101
    (.fork 9100 (.fork 9099 (.one 9099 Outputs.chunk09099) (.one 9100 Outputs.chunk09100)) (.one 9101
    Outputs.chunk09101)) (.fork 9102 (.one 9102 Outputs.chunk09102) (.one 9103 Outputs.chunk09103)))))) (.fork 9146
    (.fork 9119 (.fork 9114 (.fork 9106 (.fork 9105 (.fork 9104 (.one 9104 Outputs.chunk09104) (.one 9105
    Outputs.chunk09105)) (.one 9106 Outputs.chunk09106)) (.fork 9113 (.fork 9112 (.one 9112 Outputs.chunk09112)
    (.one 9113 Outputs.chunk09113)) (.one 9114 Outputs.chunk09114))) (.fork 9117 (.fork 9116 (.fork 9115 (.one 9115
    Outputs.chunk09115) (.one 9116 Outputs.chunk09116)) (.one 9117 Outputs.chunk09117)) (.fork 9118 (.one 9118
    Outputs.chunk09118) (.one 9119 Outputs.chunk09119)))) (.fork 9136 (.fork 9134 (.fork 9133 (.fork 9132 (.one 9132
    Outputs.chunk09132) (.one 9133 Outputs.chunk09133)) (.one 9134 Outputs.chunk09134)) (.fork 9135 (.one 9135
    Outputs.chunk09135) (.one 9136 Outputs.chunk09136))) (.fork 9139 (.fork 9138 (.fork 9137 (.one 9137
    Outputs.chunk09137) (.one 9138 Outputs.chunk09138)) (.one 9139 Outputs.chunk09139)) (.fork 9145 (.one 9145
    Outputs.chunk09145) (.one 9146 Outputs.chunk09146))))) (.fork 9163 (.fork 9152 (.fork 9149 (.fork 9148
    (.fork 9147 (.one 9147 Outputs.chunk09147) (.one 9148 Outputs.chunk09148)) (.one 9149 Outputs.chunk09149))
    (.fork 9151 (.fork 9150 (.one 9150 Outputs.chunk09150) (.one 9151 Outputs.chunk09151)) (.one 9152
    Outputs.chunk09152))) (.fork 9161 (.fork 9160 (.fork 9159 (.one 9159 Outputs.chunk09159) (.one 9160
    Outputs.chunk09160)) (.one 9161 Outputs.chunk09161)) (.fork 9162 (.one 9162 Outputs.chunk09162) (.one 9163
    Outputs.chunk09163)))) (.fork 9180 (.fork 9178 (.fork 9165 (.fork 9164 (.one 9164 Outputs.chunk09164) (.one 9165
    Outputs.chunk09165)) (.one 9178 Outputs.chunk09178)) (.fork 9179 (.one 9179 Outputs.chunk09179) (.one 9180
    Outputs.chunk09180))) (.fork 9183 (.fork 9182 (.fork 9181 (.one 9181 Outputs.chunk09181) (.one 9182
    Outputs.chunk09182)) (.one 9183 Outputs.chunk09183)) (.fork 9184 (.one 9184 Outputs.chunk09184) (.one 9185
    Outputs.chunk09185))))))) (.fork 9258 (.fork 9237 (.fork 9227 (.fork 9197 (.fork 9194 (.fork 9193 (.fork 9192
    (.one 9192 Outputs.chunk09192) (.one 9193 Outputs.chunk09193)) (.one 9194 Outputs.chunk09194)) (.fork 9196
    (.fork 9195 (.one 9195 Outputs.chunk09195) (.one 9196 Outputs.chunk09196)) (.one 9197 Outputs.chunk09197)))
    (.fork 9225 (.fork 9224 (.fork 9198 (.one 9198 Outputs.chunk09198) (.one 9224 Outputs.chunk09224)) (.one 9225
    Outputs.chunk09225)) (.fork 9226 (.one 9226 Outputs.chunk09226) (.one 9227 Outputs.chunk09227)))) (.fork 9232
    (.fork 9230 (.fork 9229 (.fork 9228 (.one 9228 Outputs.chunk09228) (.one 9229 Outputs.chunk09229)) (.one 9230
    Outputs.chunk09230)) (.fork 9231 (.one 9231 Outputs.chunk09231) (.one 9232 Outputs.chunk09232))) (.fork 9235
    (.fork 9234 (.fork 9233 (.one 9233 Outputs.chunk09233) (.one 9234 Outputs.chunk09234)) (.one 9235
    Outputs.chunk09235)) (.fork 9236 (.one 9236 Outputs.chunk09236) (.one 9237 Outputs.chunk09237))))) (.fork 9248
    (.fork 9243 (.fork 9240 (.fork 9239 (.fork 9238 (.one 9238 Outputs.chunk09238) (.one 9239 Outputs.chunk09239))
    (.one 9240 Outputs.chunk09240)) (.fork 9242 (.fork 9241 (.one 9241 Outputs.chunk09241) (.one 9242
    Outputs.chunk09242)) (.one 9243 Outputs.chunk09243))) (.fork 9246 (.fork 9245 (.fork 9244 (.one 9244
    Outputs.chunk09244) (.one 9245 Outputs.chunk09245)) (.one 9246 Outputs.chunk09246)) (.fork 9247 (.one 9247
    Outputs.chunk09247) (.one 9248 Outputs.chunk09248)))) (.fork 9253 (.fork 9251 (.fork 9250 (.fork 9249 (.one 9249
    Outputs.chunk09249) (.one 9250 Outputs.chunk09250)) (.one 9251 Outputs.chunk09251)) (.fork 9252 (.one 9252
    Outputs.chunk09252) (.one 9253 Outputs.chunk09253))) (.fork 9256 (.fork 9255 (.fork 9254 (.one 9254
    Outputs.chunk09254) (.one 9255 Outputs.chunk09255)) (.one 9256 Outputs.chunk09256)) (.fork 9257 (.one 9257
    Outputs.chunk09257) (.one 9258 Outputs.chunk09258)))))) (.fork 9321 (.fork 9305 (.fork 9264 (.fork 9261
    (.fork 9260 (.fork 9259 (.one 9259 Outputs.chunk09259) (.one 9260 Outputs.chunk09260)) (.one 9261
    Outputs.chunk09261)) (.fork 9263 (.fork 9262 (.one 9262 Outputs.chunk09262) (.one 9263 Outputs.chunk09263))
    (.one 9264 Outputs.chunk09264))) (.fork 9301 (.fork 9299 (.fork 9265 (.one 9265 Outputs.chunk09265) (.one 9299
    Outputs.chunk09299)) (.one 9301 Outputs.chunk09301)) (.fork 9303 (.one 9303 Outputs.chunk09303) (.one 9305
    Outputs.chunk09305)))) (.fork 9316 (.fork 9312 (.fork 9310 (.fork 9308 (.one 9308 Outputs.chunk09308) (.one 9310
    Outputs.chunk09310)) (.one 9312 Outputs.chunk09312)) (.fork 9314 (.one 9314 Outputs.chunk09314) (.one 9316
    Outputs.chunk09316))) (.fork 9319 (.fork 9318 (.fork 9317 (.one 9317 Outputs.chunk09317) (.one 9318
    Outputs.chunk09318)) (.one 9319 Outputs.chunk09319)) (.fork 9320 (.one 9320 Outputs.chunk09320) (.one 9321
    Outputs.chunk09321))))) (.fork 9331 (.fork 9326 (.fork 9324 (.fork 9323 (.fork 9322 (.one 9322
    Outputs.chunk09322) (.one 9323 Outputs.chunk09323)) (.one 9324 Outputs.chunk09324)) (.fork 9325 (.one 9325
    Outputs.chunk09325) (.one 9326 Outputs.chunk09326))) (.fork 9329 (.fork 9328 (.fork 9327 (.one 9327
    Outputs.chunk09327) (.one 9328 Outputs.chunk09328)) (.one 9329 Outputs.chunk09329)) (.fork 9330 (.one 9330
    Outputs.chunk09330) (.one 9331 Outputs.chunk09331)))) (.fork 9336 (.fork 9334 (.fork 9333 (.fork 9332 (.one 9332
    Outputs.chunk09332) (.one 9333 Outputs.chunk09333)) (.one 9334 Outputs.chunk09334)) (.fork 9335 (.one 9335
    Outputs.chunk09335) (.one 9336 Outputs.chunk09336))) (.fork 9339 (.fork 9338 (.fork 9337 (.one 9337
    Outputs.chunk09337) (.one 9338 Outputs.chunk09338)) (.one 9339 Outputs.chunk09339)) (.fork 9340 (.one 9340
    Outputs.chunk09340) (.one 9341 Outputs.chunk09341))))))))
  cstart := ChunkTree.get (.fork 83 (.fork 81 (.fork 80 (.one 80 CopyStarts.chunk00080) (.one 81
    CopyStarts.chunk00081)) (.fork 82 (.one 82 CopyStarts.chunk00082) (.one 83 CopyStarts.chunk00083))) (.fork 85
    (.fork 84 (.one 84 CopyStarts.chunk00084) (.one 85 CopyStarts.chunk00085)) (.one 86 CopyStarts.chunk00086)))
  copy := ChunkTree.get (.fork 618 (.fork 616 (.fork 615 (.fork 613 (.one 613 Copies.chunk00613) (.one 615
    Copies.chunk00615)) (.one 616 Copies.chunk00616)) (.fork 617 (.one 617 Copies.chunk00617) (.one 618
    Copies.chunk00618))) (.fork 621 (.fork 620 (.fork 619 (.one 619 Copies.chunk00619) (.one 620 Copies.chunk00620))
    (.one 621 Copies.chunk00621)) (.fork 626 (.one 626 Copies.chunk00626) (.one 627 Copies.chunk00627))))
  label := ChunkTree.get (.one 0 Labels.chunk00000)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 175104 to 175111. -/
theorem rows000 : run test 175104 8 = true := by decide +kernel
/-- Rows 175112 to 175119. -/
theorem rows001 : run test 175112 8 = true := by decide +kernel
/-- Rows 175120 to 175127. -/
theorem rows002 : run test 175120 8 = true := by decide +kernel
/-- Rows 175128 to 175135. -/
theorem rows003 : run test 175128 8 = true := by decide +kernel
/-- Rows 175136 to 175143. -/
theorem rows004 : run test 175136 8 = true := by decide +kernel
/-- Rows 175144 to 175151. -/
theorem rows005 : run test 175144 8 = true := by decide +kernel
/-- Rows 175152 to 175159. -/
theorem rows006 : run test 175152 8 = true := by decide +kernel
/-- Rows 175160 to 175167. -/
theorem rows007 : run test 175160 8 = true := by decide +kernel
/-- Rows 175168 to 175175. -/
theorem rows008 : run test 175168 8 = true := by decide +kernel
/-- Rows 175176 to 175183. -/
theorem rows009 : run test 175176 8 = true := by decide +kernel
/-- Rows 175184 to 175191. -/
theorem rows010 : run test 175184 8 = true := by decide +kernel
/-- Rows 175192 to 175199. -/
theorem rows011 : run test 175192 8 = true := by decide +kernel
/-- Rows 175200 to 175207. -/
theorem rows012 : run test 175200 8 = true := by decide +kernel
/-- Rows 175208 to 175215. -/
theorem rows013 : run test 175208 8 = true := by decide +kernel
/-- Rows 175216 to 175223. -/
theorem rows014 : run test 175216 8 = true := by decide +kernel
/-- Rows 175224 to 175231. -/
theorem rows015 : run test 175224 8 = true := by decide +kernel
/-- Rows 175232 to 175239. -/
theorem rows016 : run test 175232 8 = true := by decide +kernel
/-- Rows 175240 to 175247. -/
theorem rows017 : run test 175240 8 = true := by decide +kernel
/-- Rows 175248 to 175255. -/
theorem rows018 : run test 175248 8 = true := by decide +kernel
/-- Rows 175256 to 175263. -/
theorem rows019 : run test 175256 8 = true := by decide +kernel
/-- Rows 175264 to 175271. -/
theorem rows020 : run test 175264 8 = true := by decide +kernel
/-- Rows 175272 to 175279. -/
theorem rows021 : run test 175272 8 = true := by decide +kernel
/-- Rows 175280 to 175287. -/
theorem rows022 : run test 175280 8 = true := by decide +kernel
/-- Rows 175288 to 175295. -/
theorem rows023 : run test 175288 8 = true := by decide +kernel
/-- Rows 175296 to 175303. -/
theorem rows024 : run test 175296 8 = true := by decide +kernel
/-- Rows 175304 to 175311. -/
theorem rows025 : run test 175304 8 = true := by decide +kernel
/-- Rows 175312 to 175319. -/
theorem rows026 : run test 175312 8 = true := by decide +kernel
/-- Rows 175320 to 175327. -/
theorem rows027 : run test 175320 8 = true := by decide +kernel
/-- Rows 175328 to 175335. -/
theorem rows028 : run test 175328 8 = true := by decide +kernel
/-- Rows 175336 to 175343. -/
theorem rows029 : run test 175336 8 = true := by decide +kernel
/-- Rows 175344 to 175351. -/
theorem rows030 : run test 175344 8 = true := by decide +kernel
/-- Rows 175352 to 175359. -/
theorem rows031 : run test 175352 8 = true := by decide +kernel
/-- Rows 175360 to 175367. -/
theorem rows032 : run test 175360 8 = true := by decide +kernel
/-- Rows 175368 to 175375. -/
theorem rows033 : run test 175368 8 = true := by decide +kernel
/-- Rows 175376 to 175383. -/
theorem rows034 : run test 175376 8 = true := by decide +kernel
/-- Rows 175384 to 175391. -/
theorem rows035 : run test 175384 8 = true := by decide +kernel
/-- Rows 175392 to 175399. -/
theorem rows036 : run test 175392 8 = true := by decide +kernel
/-- Rows 175400 to 175407. -/
theorem rows037 : run test 175400 8 = true := by decide +kernel
/-- Rows 175408 to 175415. -/
theorem rows038 : run test 175408 8 = true := by decide +kernel
/-- Rows 175416 to 175423. -/
theorem rows039 : run test 175416 8 = true := by decide +kernel
/-- Rows 175424 to 175431. -/
theorem rows040 : run test 175424 8 = true := by decide +kernel
/-- Rows 175432 to 175439. -/
theorem rows041 : run test 175432 8 = true := by decide +kernel
/-- Rows 175440 to 175447. -/
theorem rows042 : run test 175440 8 = true := by decide +kernel
/-- Rows 175448 to 175455. -/
theorem rows043 : run test 175448 8 = true := by decide +kernel
/-- Rows 175456 to 175463. -/
theorem rows044 : run test 175456 8 = true := by decide +kernel
/-- Rows 175464 to 175471. -/
theorem rows045 : run test 175464 8 = true := by decide +kernel
/-- Rows 175472 to 175479. -/
theorem rows046 : run test 175472 8 = true := by decide +kernel
/-- Rows 175480 to 175487. -/
theorem rows047 : run test 175480 8 = true := by decide +kernel
/-- Rows 175488 to 175495. -/
theorem rows048 : run test 175488 8 = true := by decide +kernel
/-- Rows 175496 to 175503. -/
theorem rows049 : run test 175496 8 = true := by decide +kernel
/-- Rows 175504 to 175511. -/
theorem rows050 : run test 175504 8 = true := by decide +kernel
/-- Rows 175512 to 175519. -/
theorem rows051 : run test 175512 8 = true := by decide +kernel
/-- Rows 175520 to 175527. -/
theorem rows052 : run test 175520 8 = true := by decide +kernel
/-- Rows 175528 to 175535. -/
theorem rows053 : run test 175528 8 = true := by decide +kernel
/-- Rows 175536 to 175543. -/
theorem rows054 : run test 175536 8 = true := by decide +kernel
/-- Rows 175544 to 175551. -/
theorem rows055 : run test 175544 8 = true := by decide +kernel
/-- Rows 175552 to 175559. -/
theorem rows056 : run test 175552 8 = true := by decide +kernel
/-- Rows 175560 to 175567. -/
theorem rows057 : run test 175560 8 = true := by decide +kernel
/-- Rows 175568 to 175575. -/
theorem rows058 : run test 175568 8 = true := by decide +kernel
/-- Rows 175576 to 175583. -/
theorem rows059 : run test 175576 8 = true := by decide +kernel
/-- Rows 175584 to 175591. -/
theorem rows060 : run test 175584 8 = true := by decide +kernel
/-- Rows 175592 to 175599. -/
theorem rows061 : run test 175592 8 = true := by decide +kernel
/-- Rows 175600 to 175607. -/
theorem rows062 : run test 175600 8 = true := by decide +kernel
/-- Rows 175608 to 175615. -/
theorem rows063 : run test 175608 8 = true := by decide +kernel
/-- Rows 175616 to 175623. -/
theorem rows064 : run test 175616 8 = true := by decide +kernel
/-- Rows 175624 to 175631. -/
theorem rows065 : run test 175624 8 = true := by decide +kernel
/-- Rows 175632 to 175639. -/
theorem rows066 : run test 175632 8 = true := by decide +kernel
/-- Rows 175640 to 175647. -/
theorem rows067 : run test 175640 8 = true := by decide +kernel
/-- Rows 175648 to 175655. -/
theorem rows068 : run test 175648 8 = true := by decide +kernel
/-- Rows 175656 to 175663. -/
theorem rows069 : run test 175656 8 = true := by decide +kernel
/-- Rows 175664 to 175671. -/
theorem rows070 : run test 175664 8 = true := by decide +kernel
/-- Rows 175672 to 175679. -/
theorem rows071 : run test 175672 8 = true := by decide +kernel
/-- Rows 175680 to 175687. -/
theorem rows072 : run test 175680 8 = true := by decide +kernel
/-- Rows 175688 to 175695. -/
theorem rows073 : run test 175688 8 = true := by decide +kernel
/-- Rows 175696 to 175703. -/
theorem rows074 : run test 175696 8 = true := by decide +kernel
/-- Rows 175704 to 175711. -/
theorem rows075 : run test 175704 8 = true := by decide +kernel
/-- Rows 175712 to 175719. -/
theorem rows076 : run test 175712 8 = true := by decide +kernel
/-- Rows 175720 to 175727. -/
theorem rows077 : run test 175720 8 = true := by decide +kernel
/-- Rows 175728 to 175735. -/
theorem rows078 : run test 175728 8 = true := by decide +kernel
/-- Rows 175736 to 175743. -/
theorem rows079 : run test 175736 8 = true := by decide +kernel
/-- Rows 175744 to 175751. -/
theorem rows080 : run test 175744 8 = true := by decide +kernel
/-- Rows 175752 to 175759. -/
theorem rows081 : run test 175752 8 = true := by decide +kernel
/-- Rows 175760 to 175767. -/
theorem rows082 : run test 175760 8 = true := by decide +kernel
/-- Rows 175768 to 175775. -/
theorem rows083 : run test 175768 8 = true := by decide +kernel
/-- Rows 175776 to 175783. -/
theorem rows084 : run test 175776 8 = true := by decide +kernel
/-- Rows 175784 to 175791. -/
theorem rows085 : run test 175784 8 = true := by decide +kernel
/-- Rows 175792 to 175799. -/
theorem rows086 : run test 175792 8 = true := by decide +kernel
/-- Rows 175800 to 175807. -/
theorem rows087 : run test 175800 8 = true := by decide +kernel
/-- Rows 175808 to 175815. -/
theorem rows088 : run test 175808 8 = true := by decide +kernel
/-- Rows 175816 to 175823. -/
theorem rows089 : run test 175816 8 = true := by decide +kernel
/-- Rows 175824 to 175831. -/
theorem rows090 : run test 175824 8 = true := by decide +kernel
/-- Rows 175832 to 175839. -/
theorem rows091 : run test 175832 8 = true := by decide +kernel
/-- Rows 175840 to 175847. -/
theorem rows092 : run test 175840 8 = true := by decide +kernel
/-- Rows 175848 to 175855. -/
theorem rows093 : run test 175848 8 = true := by decide +kernel
/-- Rows 175856 to 175863. -/
theorem rows094 : run test 175856 8 = true := by decide +kernel
/-- Rows 175864 to 175871. -/
theorem rows095 : run test 175864 8 = true := by decide +kernel
/-- Rows 175872 to 175879. -/
theorem rows096 : run test 175872 8 = true := by decide +kernel
/-- Rows 175880 to 175887. -/
theorem rows097 : run test 175880 8 = true := by decide +kernel
/-- Rows 175888 to 175895. -/
theorem rows098 : run test 175888 8 = true := by decide +kernel
/-- Rows 175896 to 175903. -/
theorem rows099 : run test 175896 8 = true := by decide +kernel
/-- Rows 175904 to 175911. -/
theorem rows100 : run test 175904 8 = true := by decide +kernel
/-- Rows 175912 to 175919. -/
theorem rows101 : run test 175912 8 = true := by decide +kernel
/-- Rows 175920 to 175927. -/
theorem rows102 : run test 175920 8 = true := by decide +kernel
/-- Rows 175928 to 175935. -/
theorem rows103 : run test 175928 8 = true := by decide +kernel
/-- Rows 175936 to 175943. -/
theorem rows104 : run test 175936 8 = true := by decide +kernel
/-- Rows 175944 to 175951. -/
theorem rows105 : run test 175944 8 = true := by decide +kernel
/-- Rows 175952 to 175959. -/
theorem rows106 : run test 175952 8 = true := by decide +kernel
/-- Rows 175960 to 175967. -/
theorem rows107 : run test 175960 8 = true := by decide +kernel
/-- Rows 175968 to 175975. -/
theorem rows108 : run test 175968 8 = true := by decide +kernel
/-- Rows 175976 to 175983. -/
theorem rows109 : run test 175976 8 = true := by decide +kernel
/-- Rows 175984 to 175991. -/
theorem rows110 : run test 175984 8 = true := by decide +kernel
/-- Rows 175992 to 175999. -/
theorem rows111 : run test 175992 8 = true := by decide +kernel
/-- Rows 176000 to 176007. -/
theorem rows112 : run test 176000 8 = true := by decide +kernel
/-- Rows 176008 to 176015. -/
theorem rows113 : run test 176008 8 = true := by decide +kernel
/-- Rows 176016 to 176023. -/
theorem rows114 : run test 176016 8 = true := by decide +kernel
/-- Rows 176024 to 176031. -/
theorem rows115 : run test 176024 8 = true := by decide +kernel
/-- Rows 176032 to 176039. -/
theorem rows116 : run test 176032 8 = true := by decide +kernel
/-- Rows 176040 to 176047. -/
theorem rows117 : run test 176040 8 = true := by decide +kernel
/-- Rows 176048 to 176055. -/
theorem rows118 : run test 176048 8 = true := by decide +kernel
/-- Rows 176056 to 176063. -/
theorem rows119 : run test 176056 8 = true := by decide +kernel
/-- Rows 176064 to 176071. -/
theorem rows120 : run test 176064 8 = true := by decide +kernel
/-- Rows 176072 to 176079. -/
theorem rows121 : run test 176072 8 = true := by decide +kernel
/-- Rows 176080 to 176087. -/
theorem rows122 : run test 176080 8 = true := by decide +kernel
/-- Rows 176088 to 176095. -/
theorem rows123 : run test 176088 8 = true := by decide +kernel
/-- Rows 176096 to 176103. -/
theorem rows124 : run test 176096 8 = true := by decide +kernel
/-- Rows 176104 to 176111. -/
theorem rows125 : run test 176104 8 = true := by decide +kernel
/-- Rows 176112 to 176119. -/
theorem rows126 : run test 176112 8 = true := by decide +kernel
/-- Rows 176120 to 176127. -/
theorem rows127 : run test 176120 8 = true := by decide +kernel

/-- Rows 175104 to 175231 pass. -/
theorem upto0016 : Upto test 175104 128 :=
  Upto.nil (p := test) (a := 175104) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 175104 to 175359 pass. -/
theorem upto0032 : Upto test 175104 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 175104 to 175487 pass. -/
theorem upto0048 : Upto test 175104 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 175104 to 175615 pass. -/
theorem upto0064 : Upto test 175104 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 175104 to 175743 pass. -/
theorem upto0080 : Upto test 175104 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 175104 to 175871 pass. -/
theorem upto0096 : Upto test 175104 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 175104 to 175999 pass. -/
theorem upto0112 : Upto test 175104 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 175104 to 176127 pass. -/
theorem rows : Upto test 175104 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part171

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part117
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part175

/-! Rows 292864 to 293887 of the row test, window 286 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part286` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part286
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[650,652,654,655,656,659,661,662,663,666,667,668,674,675,687,688,689,
    1131,1132,1133,1134,1135,1136,1140,1141,1142,1143,1144,1145,1146,1147],[286],[81,82,83,84,85,86,141,142,143],
    [9072,9073,9074,9075,9076,9077,9078,9079,9085,9086,9087,9088,9089,9090,9091,9092,9099,9100,9101,9102,9103,9104,
    9105,9106,9112,9113,9114,9115,9116,9117,9118,9119,9132,9133,9134,9135,9136,9137,9138,9139,9145,9146,9147,9148,
    9149,9150,9151,9152,9159,9160,9161,9162,9163,9164,9165,9178,9179,9180,9181,9182,9183,9184,9185,9192,9193,9194,
    9195,9196,9197,9198,9224,9225,9226,9227,9228,9229,9230,9231,9232,9233,9234,9235,9236,9237,9238,9239,9240,9241,
    9242,9243,9244,9245,9246,9247,9248,9249,9250,9251,9252,9253,9254,9255,9256,9257,9258,9259,9260,9261,9262,9263,
    9264,9265,9339,9340,9342,9343,9345,9346,9349,9350,9352,9353,9356,9359,9360,9362,9363,9366,9367,13613,13615,13617,
    13619,13621,13622,13623,13624,13625,13626,13628,13630,13634,13635,13636,13637,13638,13639,13640,13642,13643,13644,
    13646,13648,13649,13650,13675,13677,13679,13680,13683,13685,13687,13690,13692,13695,13696,13697,13698,13699,13700,
    13701,13702,13703,13704,13705,13706,13707,13708,13709,13710,13711,13712,13713,13714,13715,13716,13717,13718,13719,
    13720,13721,13722,13723,13724,13725],[82,84,85,86,141,142,143],[616,617,618,619,620,627,628,629,630,631,632,633,
    634,635,636,637,638,934,935,936,937,938,944,945],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 688 (.fork 662 (.fork 655 (.fork 652 (.fork 650 (.one 650 Edges.chunk00650) (.one 652
    Edges.chunk00652)) (.fork 654 (.one 654 Edges.chunk00654) (.one 655 Edges.chunk00655))) (.fork 659 (.fork 656
    (.one 656 Edges.chunk00656) (.one 659 Edges.chunk00659)) (.fork 661 (.one 661 Edges.chunk00661) (.one 662
    Edges.chunk00662)))) (.fork 668 (.fork 666 (.fork 663 (.one 663 Edges.chunk00663) (.one 666 Edges.chunk00666))
    (.fork 667 (.one 667 Edges.chunk00667) (.one 668 Edges.chunk00668))) (.fork 675 (.fork 674 (.one 674
    Edges.chunk00674) (.one 675 Edges.chunk00675)) (.fork 687 (.one 687 Edges.chunk00687) (.one 688
    Edges.chunk00688))))) (.fork 1140 (.fork 1133 (.fork 1131 (.fork 689 (.one 689 Edges.chunk00689) (.one 1131
    Edges.chunk01131)) (.fork 1132 (.one 1132 Edges.chunk01132) (.one 1133 Edges.chunk01133))) (.fork 1135
    (.fork 1134 (.one 1134 Edges.chunk01134) (.one 1135 Edges.chunk01135)) (.fork 1136 (.one 1136 Edges.chunk01136)
    (.one 1140 Edges.chunk01140)))) (.fork 1144 (.fork 1142 (.fork 1141 (.one 1141 Edges.chunk01141) (.one 1142
    Edges.chunk01142)) (.fork 1143 (.one 1143 Edges.chunk01143) (.one 1144 Edges.chunk01144))) (.fork 1146
    (.fork 1145 (.one 1145 Edges.chunk01145) (.one 1146 Edges.chunk01146)) (.one 1147 Edges.chunk01147)))))
  gauge := ChunkTree.get (.one 286 Gauges.chunk00286)
  start := ChunkTree.get (.fork 85 (.fork 83 (.fork 82 (.fork 81 (.one 81 OutputStarts.chunk00081) (.one 82
    OutputStarts.chunk00082)) (.one 83 OutputStarts.chunk00083)) (.fork 84 (.one 84 OutputStarts.chunk00084) (.one 85
    OutputStarts.chunk00085))) (.fork 141 (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 141
    OutputStarts.chunk00141)) (.fork 142 (.one 142 OutputStarts.chunk00142) (.one 143 OutputStarts.chunk00143))))
  out := ChunkTree.get (.fork 9251 (.fork 9159 (.fork 9112 (.fork 9089 (.fork 9078 (.fork 9075 (.fork 9073
    (.fork 9072 (.one 9072 Outputs.chunk09072) (.one 9073 Outputs.chunk09073)) (.fork 9074 (.one 9074
    Outputs.chunk09074) (.one 9075 Outputs.chunk09075))) (.fork 9077 (.fork 9076 (.one 9076 Outputs.chunk09076)
    (.one 9077 Outputs.chunk09077)) (.one 9078 Outputs.chunk09078))) (.fork 9086 (.fork 9085 (.fork 9079 (.one 9079
    Outputs.chunk09079) (.one 9085 Outputs.chunk09085)) (.one 9086 Outputs.chunk09086)) (.fork 9088 (.fork 9087
    (.one 9087 Outputs.chunk09087) (.one 9088 Outputs.chunk09088)) (.one 9089 Outputs.chunk09089)))) (.fork 9101
    (.fork 9092 (.fork 9091 (.fork 9090 (.one 9090 Outputs.chunk09090) (.one 9091 Outputs.chunk09091)) (.one 9092
    Outputs.chunk09092)) (.fork 9100 (.fork 9099 (.one 9099 Outputs.chunk09099) (.one 9100 Outputs.chunk09100))
    (.one 9101 Outputs.chunk09101))) (.fork 9104 (.fork 9103 (.fork 9102 (.one 9102 Outputs.chunk09102) (.one 9103
    Outputs.chunk09103)) (.one 9104 Outputs.chunk09104)) (.fork 9106 (.fork 9105 (.one 9105 Outputs.chunk09105)
    (.one 9106 Outputs.chunk09106)) (.one 9112 Outputs.chunk09112))))) (.fork 9136 (.fork 9118 (.fork 9115
    (.fork 9114 (.fork 9113 (.one 9113 Outputs.chunk09113) (.one 9114 Outputs.chunk09114)) (.one 9115
    Outputs.chunk09115)) (.fork 9117 (.fork 9116 (.one 9116 Outputs.chunk09116) (.one 9117 Outputs.chunk09117))
    (.one 9118 Outputs.chunk09118))) (.fork 9133 (.fork 9132 (.fork 9119 (.one 9119 Outputs.chunk09119) (.one 9132
    Outputs.chunk09132)) (.one 9133 Outputs.chunk09133)) (.fork 9135 (.fork 9134 (.one 9134 Outputs.chunk09134)
    (.one 9135 Outputs.chunk09135)) (.one 9136 Outputs.chunk09136)))) (.fork 9147 (.fork 9139 (.fork 9138 (.fork 9137
    (.one 9137 Outputs.chunk09137) (.one 9138 Outputs.chunk09138)) (.one 9139 Outputs.chunk09139)) (.fork 9146
    (.fork 9145 (.one 9145 Outputs.chunk09145) (.one 9146 Outputs.chunk09146)) (.one 9147 Outputs.chunk09147)))
    (.fork 9150 (.fork 9149 (.fork 9148 (.one 9148 Outputs.chunk09148) (.one 9149 Outputs.chunk09149)) (.one 9150
    Outputs.chunk09150)) (.fork 9152 (.fork 9151 (.one 9151 Outputs.chunk09151) (.one 9152 Outputs.chunk09152))
    (.one 9159 Outputs.chunk09159)))))) (.fork 9227 (.fork 9184 (.fork 9178 (.fork 9163 (.fork 9161 (.fork 9160
    (.one 9160 Outputs.chunk09160) (.one 9161 Outputs.chunk09161)) (.fork 9162 (.one 9162 Outputs.chunk09162)
    (.one 9163 Outputs.chunk09163))) (.fork 9165 (.fork 9164 (.one 9164 Outputs.chunk09164) (.one 9165
    Outputs.chunk09165)) (.one 9178 Outputs.chunk09178))) (.fork 9181 (.fork 9180 (.fork 9179 (.one 9179
    Outputs.chunk09179) (.one 9180 Outputs.chunk09180)) (.one 9181 Outputs.chunk09181)) (.fork 9183 (.fork 9182
    (.one 9182 Outputs.chunk09182) (.one 9183 Outputs.chunk09183)) (.one 9184 Outputs.chunk09184)))) (.fork 9196
    (.fork 9193 (.fork 9192 (.fork 9185 (.one 9185 Outputs.chunk09185) (.one 9192 Outputs.chunk09192)) (.one 9193
    Outputs.chunk09193)) (.fork 9195 (.fork 9194 (.one 9194 Outputs.chunk09194) (.one 9195 Outputs.chunk09195))
    (.one 9196 Outputs.chunk09196))) (.fork 9224 (.fork 9198 (.fork 9197 (.one 9197 Outputs.chunk09197) (.one 9198
    Outputs.chunk09198)) (.one 9224 Outputs.chunk09224)) (.fork 9226 (.fork 9225 (.one 9225 Outputs.chunk09225)
    (.one 9226 Outputs.chunk09226)) (.one 9227 Outputs.chunk09227))))) (.fork 9239 (.fork 9233 (.fork 9230
    (.fork 9229 (.fork 9228 (.one 9228 Outputs.chunk09228) (.one 9229 Outputs.chunk09229)) (.one 9230
    Outputs.chunk09230)) (.fork 9232 (.fork 9231 (.one 9231 Outputs.chunk09231) (.one 9232 Outputs.chunk09232))
    (.one 9233 Outputs.chunk09233))) (.fork 9236 (.fork 9235 (.fork 9234 (.one 9234 Outputs.chunk09234) (.one 9235
    Outputs.chunk09235)) (.one 9236 Outputs.chunk09236)) (.fork 9238 (.fork 9237 (.one 9237 Outputs.chunk09237)
    (.one 9238 Outputs.chunk09238)) (.one 9239 Outputs.chunk09239)))) (.fork 9245 (.fork 9242 (.fork 9241 (.fork 9240
    (.one 9240 Outputs.chunk09240) (.one 9241 Outputs.chunk09241)) (.one 9242 Outputs.chunk09242)) (.fork 9244
    (.fork 9243 (.one 9243 Outputs.chunk09243) (.one 9244 Outputs.chunk09244)) (.one 9245 Outputs.chunk09245)))
    (.fork 9248 (.fork 9247 (.fork 9246 (.one 9246 Outputs.chunk09246) (.one 9247 Outputs.chunk09247)) (.one 9248
    Outputs.chunk09248)) (.fork 9250 (.fork 9249 (.one 9249 Outputs.chunk09249) (.one 9250 Outputs.chunk09250))
    (.one 9251 Outputs.chunk09251))))))) (.fork 13639 (.fork 9356 (.fork 9264 (.fork 9258 (.fork 9255 (.fork 9253
    (.fork 9252 (.one 9252 Outputs.chunk09252) (.one 9253 Outputs.chunk09253)) (.fork 9254 (.one 9254
    Outputs.chunk09254) (.one 9255 Outputs.chunk09255))) (.fork 9257 (.fork 9256 (.one 9256 Outputs.chunk09256)
    (.one 9257 Outputs.chunk09257)) (.one 9258 Outputs.chunk09258))) (.fork 9261 (.fork 9260 (.fork 9259 (.one 9259
    Outputs.chunk09259) (.one 9260 Outputs.chunk09260)) (.one 9261 Outputs.chunk09261)) (.fork 9263 (.fork 9262
    (.one 9262 Outputs.chunk09262) (.one 9263 Outputs.chunk09263)) (.one 9264 Outputs.chunk09264)))) (.fork 9345
    (.fork 9340 (.fork 9339 (.fork 9265 (.one 9265 Outputs.chunk09265) (.one 9339 Outputs.chunk09339)) (.one 9340
    Outputs.chunk09340)) (.fork 9343 (.fork 9342 (.one 9342 Outputs.chunk09342) (.one 9343 Outputs.chunk09343))
    (.one 9345 Outputs.chunk09345))) (.fork 9350 (.fork 9349 (.fork 9346 (.one 9346 Outputs.chunk09346) (.one 9349
    Outputs.chunk09349)) (.one 9350 Outputs.chunk09350)) (.fork 9353 (.fork 9352 (.one 9352 Outputs.chunk09352)
    (.one 9353 Outputs.chunk09353)) (.one 9356 Outputs.chunk09356))))) (.fork 13622 (.fork 9367 (.fork 9362
    (.fork 9360 (.fork 9359 (.one 9359 Outputs.chunk09359) (.one 9360 Outputs.chunk09360)) (.one 9362
    Outputs.chunk09362)) (.fork 9366 (.fork 9363 (.one 9363 Outputs.chunk09363) (.one 9366 Outputs.chunk09366))
    (.one 9367 Outputs.chunk09367))) (.fork 13617 (.fork 13615 (.fork 13613 (.one 13613 Outputs.chunk13613)
    (.one 13615 Outputs.chunk13615)) (.one 13617 Outputs.chunk13617)) (.fork 13621 (.fork 13619 (.one 13619
    Outputs.chunk13619) (.one 13621 Outputs.chunk13621)) (.one 13622 Outputs.chunk13622)))) (.fork 13630 (.fork 13625
    (.fork 13624 (.fork 13623 (.one 13623 Outputs.chunk13623) (.one 13624 Outputs.chunk13624)) (.one 13625
    Outputs.chunk13625)) (.fork 13628 (.fork 13626 (.one 13626 Outputs.chunk13626) (.one 13628 Outputs.chunk13628))
    (.one 13630 Outputs.chunk13630))) (.fork 13636 (.fork 13635 (.fork 13634 (.one 13634 Outputs.chunk13634)
    (.one 13635 Outputs.chunk13635)) (.one 13636 Outputs.chunk13636)) (.fork 13638 (.fork 13637 (.one 13637
    Outputs.chunk13637) (.one 13638 Outputs.chunk13638)) (.one 13639 Outputs.chunk13639)))))) (.fork 13701
    (.fork 13680 (.fork 13648 (.fork 13643 (.fork 13642 (.fork 13640 (.one 13640 Outputs.chunk13640) (.one 13642
    Outputs.chunk13642)) (.one 13643 Outputs.chunk13643)) (.fork 13646 (.fork 13644 (.one 13644 Outputs.chunk13644)
    (.one 13646 Outputs.chunk13646)) (.one 13648 Outputs.chunk13648))) (.fork 13675 (.fork 13650 (.fork 13649
    (.one 13649 Outputs.chunk13649) (.one 13650 Outputs.chunk13650)) (.one 13675 Outputs.chunk13675)) (.fork 13679
    (.fork 13677 (.one 13677 Outputs.chunk13677) (.one 13679 Outputs.chunk13679)) (.one 13680 Outputs.chunk13680))))
    (.fork 13695 (.fork 13687 (.fork 13685 (.fork 13683 (.one 13683 Outputs.chunk13683) (.one 13685
    Outputs.chunk13685)) (.one 13687 Outputs.chunk13687)) (.fork 13692 (.fork 13690 (.one 13690 Outputs.chunk13690)
    (.one 13692 Outputs.chunk13692)) (.one 13695 Outputs.chunk13695))) (.fork 13698 (.fork 13697 (.fork 13696
    (.one 13696 Outputs.chunk13696) (.one 13697 Outputs.chunk13697)) (.one 13698 Outputs.chunk13698)) (.fork 13700
    (.fork 13699 (.one 13699 Outputs.chunk13699) (.one 13700 Outputs.chunk13700)) (.one 13701 Outputs.chunk13701)))))
    (.fork 13713 (.fork 13707 (.fork 13704 (.fork 13703 (.fork 13702 (.one 13702 Outputs.chunk13702) (.one 13703
    Outputs.chunk13703)) (.one 13704 Outputs.chunk13704)) (.fork 13706 (.fork 13705 (.one 13705 Outputs.chunk13705)
    (.one 13706 Outputs.chunk13706)) (.one 13707 Outputs.chunk13707))) (.fork 13710 (.fork 13709 (.fork 13708
    (.one 13708 Outputs.chunk13708) (.one 13709 Outputs.chunk13709)) (.one 13710 Outputs.chunk13710)) (.fork 13712
    (.fork 13711 (.one 13711 Outputs.chunk13711) (.one 13712 Outputs.chunk13712)) (.one 13713 Outputs.chunk13713))))
    (.fork 13719 (.fork 13716 (.fork 13715 (.fork 13714 (.one 13714 Outputs.chunk13714) (.one 13715
    Outputs.chunk13715)) (.one 13716 Outputs.chunk13716)) (.fork 13718 (.fork 13717 (.one 13717 Outputs.chunk13717)
    (.one 13718 Outputs.chunk13718)) (.one 13719 Outputs.chunk13719))) (.fork 13722 (.fork 13721 (.fork 13720
    (.one 13720 Outputs.chunk13720) (.one 13721 Outputs.chunk13721)) (.one 13722 Outputs.chunk13722)) (.fork 13724
    (.fork 13723 (.one 13723 Outputs.chunk13723) (.one 13724 Outputs.chunk13724)) (.one 13725
    Outputs.chunk13725))))))))
  cstart := ChunkTree.get (.fork 86 (.fork 84 (.fork 82 (.one 82 CopyStarts.chunk00082) (.one 84
    CopyStarts.chunk00084)) (.fork 85 (.one 85 CopyStarts.chunk00085) (.one 86 CopyStarts.chunk00086))) (.fork 142
    (.fork 141 (.one 141 CopyStarts.chunk00141) (.one 142 CopyStarts.chunk00142)) (.one 143 CopyStarts.chunk00143)))
  copy := ChunkTree.get (.fork 633 (.fork 627 (.fork 618 (.fork 617 (.fork 616 (.one 616 Copies.chunk00616) (.one 617
    Copies.chunk00617)) (.one 618 Copies.chunk00618)) (.fork 620 (.fork 619 (.one 619 Copies.chunk00619) (.one 620
    Copies.chunk00620)) (.one 627 Copies.chunk00627))) (.fork 630 (.fork 629 (.fork 628 (.one 628 Copies.chunk00628)
    (.one 629 Copies.chunk00629)) (.one 630 Copies.chunk00630)) (.fork 632 (.fork 631 (.one 631 Copies.chunk00631)
    (.one 632 Copies.chunk00632)) (.one 633 Copies.chunk00633)))) (.fork 934 (.fork 636 (.fork 635 (.fork 634
    (.one 634 Copies.chunk00634) (.one 635 Copies.chunk00635)) (.one 636 Copies.chunk00636)) (.fork 638 (.fork 637
    (.one 637 Copies.chunk00637) (.one 638 Copies.chunk00638)) (.one 934 Copies.chunk00934))) (.fork 937 (.fork 936
    (.fork 935 (.one 935 Copies.chunk00935) (.one 936 Copies.chunk00936)) (.one 937 Copies.chunk00937)) (.fork 944
    (.fork 938 (.one 938 Copies.chunk00938) (.one 944 Copies.chunk00944)) (.one 945 Copies.chunk00945)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 292864 to 292871. -/
theorem rows000 : run test 292864 8 = true := by decide +kernel
/-- Rows 292872 to 292879. -/
theorem rows001 : run test 292872 8 = true := by decide +kernel
/-- Rows 292880 to 292887. -/
theorem rows002 : run test 292880 8 = true := by decide +kernel
/-- Rows 292888 to 292895. -/
theorem rows003 : run test 292888 8 = true := by decide +kernel
/-- Rows 292896 to 292903. -/
theorem rows004 : run test 292896 8 = true := by decide +kernel
/-- Rows 292904 to 292911. -/
theorem rows005 : run test 292904 8 = true := by decide +kernel
/-- Rows 292912 to 292919. -/
theorem rows006 : run test 292912 8 = true := by decide +kernel
/-- Rows 292920 to 292927. -/
theorem rows007 : run test 292920 8 = true := by decide +kernel
/-- Rows 292928 to 292935. -/
theorem rows008 : run test 292928 8 = true := by decide +kernel
/-- Rows 292936 to 292943. -/
theorem rows009 : run test 292936 8 = true := by decide +kernel
/-- Rows 292944 to 292951. -/
theorem rows010 : run test 292944 8 = true := by decide +kernel
/-- Rows 292952 to 292959. -/
theorem rows011 : run test 292952 8 = true := by decide +kernel
/-- Rows 292960 to 292967. -/
theorem rows012 : run test 292960 8 = true := by decide +kernel
/-- Rows 292968 to 292975. -/
theorem rows013 : run test 292968 8 = true := by decide +kernel
/-- Rows 292976 to 292983. -/
theorem rows014 : run test 292976 8 = true := by decide +kernel
/-- Rows 292984 to 292991. -/
theorem rows015 : run test 292984 8 = true := by decide +kernel
/-- Rows 292992 to 292999. -/
theorem rows016 : run test 292992 8 = true := by decide +kernel
/-- Rows 293000 to 293007. -/
theorem rows017 : run test 293000 8 = true := by decide +kernel
/-- Rows 293008 to 293015. -/
theorem rows018 : run test 293008 8 = true := by decide +kernel
/-- Rows 293016 to 293023. -/
theorem rows019 : run test 293016 8 = true := by decide +kernel
/-- Rows 293024 to 293031. -/
theorem rows020 : run test 293024 8 = true := by decide +kernel
/-- Rows 293032 to 293039. -/
theorem rows021 : run test 293032 8 = true := by decide +kernel
/-- Rows 293040 to 293047. -/
theorem rows022 : run test 293040 8 = true := by decide +kernel
/-- Rows 293048 to 293055. -/
theorem rows023 : run test 293048 8 = true := by decide +kernel
/-- Rows 293056 to 293063. -/
theorem rows024 : run test 293056 8 = true := by decide +kernel
/-- Rows 293064 to 293071. -/
theorem rows025 : run test 293064 8 = true := by decide +kernel
/-- Rows 293072 to 293079. -/
theorem rows026 : run test 293072 8 = true := by decide +kernel
/-- Rows 293080 to 293087. -/
theorem rows027 : run test 293080 8 = true := by decide +kernel
/-- Rows 293088 to 293095. -/
theorem rows028 : run test 293088 8 = true := by decide +kernel
/-- Rows 293096 to 293103. -/
theorem rows029 : run test 293096 8 = true := by decide +kernel
/-- Rows 293104 to 293111. -/
theorem rows030 : run test 293104 8 = true := by decide +kernel
/-- Rows 293112 to 293119. -/
theorem rows031 : run test 293112 8 = true := by decide +kernel
/-- Rows 293120 to 293127. -/
theorem rows032 : run test 293120 8 = true := by decide +kernel
/-- Rows 293128 to 293135. -/
theorem rows033 : run test 293128 8 = true := by decide +kernel
/-- Rows 293136 to 293143. -/
theorem rows034 : run test 293136 8 = true := by decide +kernel
/-- Rows 293144 to 293151. -/
theorem rows035 : run test 293144 8 = true := by decide +kernel
/-- Rows 293152 to 293159. -/
theorem rows036 : run test 293152 8 = true := by decide +kernel
/-- Rows 293160 to 293167. -/
theorem rows037 : run test 293160 8 = true := by decide +kernel
/-- Rows 293168 to 293175. -/
theorem rows038 : run test 293168 8 = true := by decide +kernel
/-- Rows 293176 to 293183. -/
theorem rows039 : run test 293176 8 = true := by decide +kernel
/-- Rows 293184 to 293191. -/
theorem rows040 : run test 293184 8 = true := by decide +kernel
/-- Rows 293192 to 293199. -/
theorem rows041 : run test 293192 8 = true := by decide +kernel
/-- Rows 293200 to 293207. -/
theorem rows042 : run test 293200 8 = true := by decide +kernel
/-- Rows 293208 to 293215. -/
theorem rows043 : run test 293208 8 = true := by decide +kernel
/-- Rows 293216 to 293223. -/
theorem rows044 : run test 293216 8 = true := by decide +kernel
/-- Rows 293224 to 293231. -/
theorem rows045 : run test 293224 8 = true := by decide +kernel
/-- Rows 293232 to 293239. -/
theorem rows046 : run test 293232 8 = true := by decide +kernel
/-- Rows 293240 to 293247. -/
theorem rows047 : run test 293240 8 = true := by decide +kernel
/-- Rows 293248 to 293255. -/
theorem rows048 : run test 293248 8 = true := by decide +kernel
/-- Rows 293256 to 293263. -/
theorem rows049 : run test 293256 8 = true := by decide +kernel
/-- Rows 293264 to 293271. -/
theorem rows050 : run test 293264 8 = true := by decide +kernel
/-- Rows 293272 to 293279. -/
theorem rows051 : run test 293272 8 = true := by decide +kernel
/-- Rows 293280 to 293287. -/
theorem rows052 : run test 293280 8 = true := by decide +kernel
/-- Rows 293288 to 293295. -/
theorem rows053 : run test 293288 8 = true := by decide +kernel
/-- Rows 293296 to 293303. -/
theorem rows054 : run test 293296 8 = true := by decide +kernel
/-- Rows 293304 to 293311. -/
theorem rows055 : run test 293304 8 = true := by decide +kernel
/-- Rows 293312 to 293319. -/
theorem rows056 : run test 293312 8 = true := by decide +kernel
/-- Rows 293320 to 293327. -/
theorem rows057 : run test 293320 8 = true := by decide +kernel
/-- Rows 293328 to 293335. -/
theorem rows058 : run test 293328 8 = true := by decide +kernel
/-- Rows 293336 to 293343. -/
theorem rows059 : run test 293336 8 = true := by decide +kernel
/-- Rows 293344 to 293351. -/
theorem rows060 : run test 293344 8 = true := by decide +kernel
/-- Rows 293352 to 293359. -/
theorem rows061 : run test 293352 8 = true := by decide +kernel
/-- Rows 293360 to 293367. -/
theorem rows062 : run test 293360 8 = true := by decide +kernel
/-- Rows 293368 to 293375. -/
theorem rows063 : run test 293368 8 = true := by decide +kernel
/-- Rows 293376 to 293383. -/
theorem rows064 : run test 293376 8 = true := by decide +kernel
/-- Rows 293384 to 293391. -/
theorem rows065 : run test 293384 8 = true := by decide +kernel
/-- Rows 293392 to 293399. -/
theorem rows066 : run test 293392 8 = true := by decide +kernel
/-- Rows 293400 to 293407. -/
theorem rows067 : run test 293400 8 = true := by decide +kernel
/-- Rows 293408 to 293415. -/
theorem rows068 : run test 293408 8 = true := by decide +kernel
/-- Rows 293416 to 293423. -/
theorem rows069 : run test 293416 8 = true := by decide +kernel
/-- Rows 293424 to 293431. -/
theorem rows070 : run test 293424 8 = true := by decide +kernel
/-- Rows 293432 to 293439. -/
theorem rows071 : run test 293432 8 = true := by decide +kernel
/-- Rows 293440 to 293447. -/
theorem rows072 : run test 293440 8 = true := by decide +kernel
/-- Rows 293448 to 293455. -/
theorem rows073 : run test 293448 8 = true := by decide +kernel
/-- Rows 293456 to 293463. -/
theorem rows074 : run test 293456 8 = true := by decide +kernel
/-- Rows 293464 to 293471. -/
theorem rows075 : run test 293464 8 = true := by decide +kernel
/-- Rows 293472 to 293479. -/
theorem rows076 : run test 293472 8 = true := by decide +kernel
/-- Rows 293480 to 293487. -/
theorem rows077 : run test 293480 8 = true := by decide +kernel
/-- Rows 293488 to 293495. -/
theorem rows078 : run test 293488 8 = true := by decide +kernel
/-- Rows 293496 to 293503. -/
theorem rows079 : run test 293496 8 = true := by decide +kernel
/-- Rows 293504 to 293511. -/
theorem rows080 : run test 293504 8 = true := by decide +kernel
/-- Rows 293512 to 293519. -/
theorem rows081 : run test 293512 8 = true := by decide +kernel
/-- Rows 293520 to 293527. -/
theorem rows082 : run test 293520 8 = true := by decide +kernel
/-- Rows 293528 to 293535. -/
theorem rows083 : run test 293528 8 = true := by decide +kernel
/-- Rows 293536 to 293543. -/
theorem rows084 : run test 293536 8 = true := by decide +kernel
/-- Rows 293544 to 293551. -/
theorem rows085 : run test 293544 8 = true := by decide +kernel
/-- Rows 293552 to 293559. -/
theorem rows086 : run test 293552 8 = true := by decide +kernel
/-- Rows 293560 to 293567. -/
theorem rows087 : run test 293560 8 = true := by decide +kernel
/-- Rows 293568 to 293575. -/
theorem rows088 : run test 293568 8 = true := by decide +kernel
/-- Rows 293576 to 293583. -/
theorem rows089 : run test 293576 8 = true := by decide +kernel
/-- Rows 293584 to 293591. -/
theorem rows090 : run test 293584 8 = true := by decide +kernel
/-- Rows 293592 to 293599. -/
theorem rows091 : run test 293592 8 = true := by decide +kernel
/-- Rows 293600 to 293607. -/
theorem rows092 : run test 293600 8 = true := by decide +kernel
/-- Rows 293608 to 293615. -/
theorem rows093 : run test 293608 8 = true := by decide +kernel
/-- Rows 293616 to 293623. -/
theorem rows094 : run test 293616 8 = true := by decide +kernel
/-- Rows 293624 to 293631. -/
theorem rows095 : run test 293624 8 = true := by decide +kernel
/-- Rows 293632 to 293639. -/
theorem rows096 : run test 293632 8 = true := by decide +kernel
/-- Rows 293640 to 293647. -/
theorem rows097 : run test 293640 8 = true := by decide +kernel
/-- Rows 293648 to 293655. -/
theorem rows098 : run test 293648 8 = true := by decide +kernel
/-- Rows 293656 to 293663. -/
theorem rows099 : run test 293656 8 = true := by decide +kernel
/-- Rows 293664 to 293671. -/
theorem rows100 : run test 293664 8 = true := by decide +kernel
/-- Rows 293672 to 293679. -/
theorem rows101 : run test 293672 8 = true := by decide +kernel
/-- Rows 293680 to 293687. -/
theorem rows102 : run test 293680 8 = true := by decide +kernel
/-- Rows 293688 to 293695. -/
theorem rows103 : run test 293688 8 = true := by decide +kernel
/-- Rows 293696 to 293703. -/
theorem rows104 : run test 293696 8 = true := by decide +kernel
/-- Rows 293704 to 293711. -/
theorem rows105 : run test 293704 8 = true := by decide +kernel
/-- Rows 293712 to 293719. -/
theorem rows106 : run test 293712 8 = true := by decide +kernel
/-- Rows 293720 to 293727. -/
theorem rows107 : run test 293720 8 = true := by decide +kernel
/-- Rows 293728 to 293735. -/
theorem rows108 : run test 293728 8 = true := by decide +kernel
/-- Rows 293736 to 293743. -/
theorem rows109 : run test 293736 8 = true := by decide +kernel
/-- Rows 293744 to 293751. -/
theorem rows110 : run test 293744 8 = true := by decide +kernel
/-- Rows 293752 to 293759. -/
theorem rows111 : run test 293752 8 = true := by decide +kernel
/-- Rows 293760 to 293767. -/
theorem rows112 : run test 293760 8 = true := by decide +kernel
/-- Rows 293768 to 293775. -/
theorem rows113 : run test 293768 8 = true := by decide +kernel
/-- Rows 293776 to 293783. -/
theorem rows114 : run test 293776 8 = true := by decide +kernel
/-- Rows 293784 to 293791. -/
theorem rows115 : run test 293784 8 = true := by decide +kernel
/-- Rows 293792 to 293799. -/
theorem rows116 : run test 293792 8 = true := by decide +kernel
/-- Rows 293800 to 293807. -/
theorem rows117 : run test 293800 8 = true := by decide +kernel
/-- Rows 293808 to 293815. -/
theorem rows118 : run test 293808 8 = true := by decide +kernel
/-- Rows 293816 to 293823. -/
theorem rows119 : run test 293816 8 = true := by decide +kernel
/-- Rows 293824 to 293831. -/
theorem rows120 : run test 293824 8 = true := by decide +kernel
/-- Rows 293832 to 293839. -/
theorem rows121 : run test 293832 8 = true := by decide +kernel
/-- Rows 293840 to 293847. -/
theorem rows122 : run test 293840 8 = true := by decide +kernel
/-- Rows 293848 to 293855. -/
theorem rows123 : run test 293848 8 = true := by decide +kernel
/-- Rows 293856 to 293863. -/
theorem rows124 : run test 293856 8 = true := by decide +kernel
/-- Rows 293864 to 293871. -/
theorem rows125 : run test 293864 8 = true := by decide +kernel
/-- Rows 293872 to 293879. -/
theorem rows126 : run test 293872 8 = true := by decide +kernel
/-- Rows 293880 to 293887. -/
theorem rows127 : run test 293880 8 = true := by decide +kernel

/-- Rows 292864 to 292991 pass. -/
theorem upto0016 : Upto test 292864 128 :=
  Upto.nil (p := test) (a := 292864) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 292864 to 293119 pass. -/
theorem upto0032 : Upto test 292864 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 292864 to 293247 pass. -/
theorem upto0048 : Upto test 292864 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 292864 to 293375 pass. -/
theorem upto0064 : Upto test 292864 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 292864 to 293503 pass. -/
theorem upto0080 : Upto test 292864 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 292864 to 293631 pass. -/
theorem upto0096 : Upto test 292864 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 292864 to 293759 pass. -/
theorem upto0112 : Upto test 292864 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 292864 to 293887 pass. -/
theorem rows : Upto test 292864 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part286

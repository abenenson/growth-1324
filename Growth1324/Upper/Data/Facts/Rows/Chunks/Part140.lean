import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part104
import Growth1324.Upper.Data.Rows.Outputs.Part105

/-! Rows 143360 to 144383 of the row test, window 140 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part140` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part140
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[334,335,336,430,431,504,505,548,549,550,551,553,554,556,558,559,560,
    561,562,563],[140],[41,42,53,63,68,69,70],[4125,4126,4127,4128,4129,4130,4142,4143,4144,4145,4146,4147,4148,4149,
    4150,4153,4154,4155,4156,4157,6070,6071,6072,6073,6074,6075,6078,6079,6080,6081,6082,6083,6084,6085,6087,6088,
    6089,6090,6091,7314,7315,7316,7317,7318,7319,7322,7323,7327,7328,7329,7332,8059,8074,8081,8088,8095,8102,8109,
    8110,8116,8122,8128,8135,8141,8147,8148,8149,8150,8151,8152,8153,8154,8155,8156,8157,8158,8159,8160,8161,8162,
    8163,8164,8165,8166,8167,8168,8169,8170,8171,8172,8173,8174,8175,8176,8177,8178,8179,8180,8181,8182,8183,8184,
    8185,8186,8187,8188,8189,8190,8191,8192,8193,8194,8195,8196,8197,8198,8199,8200,8201,8202,8203,8204,8205,8206,
    8207,8208,8209,8210,8211,8212,8213,8214,8215,8216,8217,8218,8219,8220,8221,8222,8223,8224,8225,8226,8227,8228,
    8229,8230,8231,8232,8233,8234,8235,8236,8237,8238,8239,8240,8241,8242],[41,42,53,63,68,70],[401,402,403,404,515,
    570,571,584,586],[18],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 550 (.fork 431 (.fork 336 (.fork 335 (.fork 334 (.one 334 Edges.chunk00334) (.one 335
    Edges.chunk00335)) (.one 336 Edges.chunk00336)) (.fork 430 (.one 430 Edges.chunk00430) (.one 431
    Edges.chunk00431))) (.fork 548 (.fork 505 (.fork 504 (.one 504 Edges.chunk00504) (.one 505 Edges.chunk00505))
    (.one 548 Edges.chunk00548)) (.fork 549 (.one 549 Edges.chunk00549) (.one 550 Edges.chunk00550)))) (.fork 558
    (.fork 554 (.fork 553 (.fork 551 (.one 551 Edges.chunk00551) (.one 553 Edges.chunk00553)) (.one 554
    Edges.chunk00554)) (.fork 556 (.one 556 Edges.chunk00556) (.one 558 Edges.chunk00558))) (.fork 561 (.fork 560
    (.fork 559 (.one 559 Edges.chunk00559) (.one 560 Edges.chunk00560)) (.one 561 Edges.chunk00561)) (.fork 562
    (.one 562 Edges.chunk00562) (.one 563 Edges.chunk00563)))))
  gauge := ChunkTree.get (.one 140 Gauges.chunk00140)
  start := ChunkTree.get (.fork 63 (.fork 42 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 42
    OutputStarts.chunk00042)) (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 63 OutputStarts.chunk00063)))
    (.fork 69 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 69 OutputStarts.chunk00069)) (.one 70
    OutputStarts.chunk00070)))
  out := ChunkTree.get (.fork 8162 (.fork 7314 (.fork 4157 (.fork 4145 (.fork 4129 (.fork 4127 (.fork 4126
    (.fork 4125 (.one 4125 Outputs.chunk04125) (.one 4126 Outputs.chunk04126)) (.one 4127 Outputs.chunk04127))
    (.fork 4128 (.one 4128 Outputs.chunk04128) (.one 4129 Outputs.chunk04129))) (.fork 4143 (.fork 4142 (.fork 4130
    (.one 4130 Outputs.chunk04130) (.one 4142 Outputs.chunk04142)) (.one 4143 Outputs.chunk04143)) (.fork 4144
    (.one 4144 Outputs.chunk04144) (.one 4145 Outputs.chunk04145)))) (.fork 4150 (.fork 4148 (.fork 4147 (.fork 4146
    (.one 4146 Outputs.chunk04146) (.one 4147 Outputs.chunk04147)) (.one 4148 Outputs.chunk04148)) (.fork 4149
    (.one 4149 Outputs.chunk04149) (.one 4150 Outputs.chunk04150))) (.fork 4155 (.fork 4154 (.fork 4153 (.one 4153
    Outputs.chunk04153) (.one 4154 Outputs.chunk04154)) (.one 4155 Outputs.chunk04155)) (.fork 4156 (.one 4156
    Outputs.chunk04156) (.one 4157 Outputs.chunk04157))))) (.fork 6081 (.fork 6074 (.fork 6072 (.fork 6071
    (.fork 6070 (.one 6070 Outputs.chunk06070) (.one 6071 Outputs.chunk06071)) (.one 6072 Outputs.chunk06072))
    (.fork 6073 (.one 6073 Outputs.chunk06073) (.one 6074 Outputs.chunk06074))) (.fork 6079 (.fork 6078 (.fork 6075
    (.one 6075 Outputs.chunk06075) (.one 6078 Outputs.chunk06078)) (.one 6079 Outputs.chunk06079)) (.fork 6080
    (.one 6080 Outputs.chunk06080) (.one 6081 Outputs.chunk06081)))) (.fork 6087 (.fork 6084 (.fork 6083 (.fork 6082
    (.one 6082 Outputs.chunk06082) (.one 6083 Outputs.chunk06083)) (.one 6084 Outputs.chunk06084)) (.fork 6085
    (.one 6085 Outputs.chunk06085) (.one 6087 Outputs.chunk06087))) (.fork 6090 (.fork 6089 (.fork 6088 (.one 6088
    Outputs.chunk06088) (.one 6089 Outputs.chunk06089)) (.one 6090 Outputs.chunk06090)) (.fork 6091 (.one 6091
    Outputs.chunk06091) (.one 7314 Outputs.chunk07314)))))) (.fork 8116 (.fork 7329 (.fork 7319 (.fork 7317
    (.fork 7316 (.fork 7315 (.one 7315 Outputs.chunk07315) (.one 7316 Outputs.chunk07316)) (.one 7317
    Outputs.chunk07317)) (.fork 7318 (.one 7318 Outputs.chunk07318) (.one 7319 Outputs.chunk07319))) (.fork 7327
    (.fork 7323 (.fork 7322 (.one 7322 Outputs.chunk07322) (.one 7323 Outputs.chunk07323)) (.one 7327
    Outputs.chunk07327)) (.fork 7328 (.one 7328 Outputs.chunk07328) (.one 7329 Outputs.chunk07329)))) (.fork 8088
    (.fork 8074 (.fork 8059 (.fork 7332 (.one 7332 Outputs.chunk07332) (.one 8059 Outputs.chunk08059)) (.one 8074
    Outputs.chunk08074)) (.fork 8081 (.one 8081 Outputs.chunk08081) (.one 8088 Outputs.chunk08088))) (.fork 8109
    (.fork 8102 (.fork 8095 (.one 8095 Outputs.chunk08095) (.one 8102 Outputs.chunk08102)) (.one 8109
    Outputs.chunk08109)) (.fork 8110 (.one 8110 Outputs.chunk08110) (.one 8116 Outputs.chunk08116))))) (.fork 8152
    (.fork 8147 (.fork 8135 (.fork 8128 (.fork 8122 (.one 8122 Outputs.chunk08122) (.one 8128 Outputs.chunk08128))
    (.one 8135 Outputs.chunk08135)) (.fork 8141 (.one 8141 Outputs.chunk08141) (.one 8147 Outputs.chunk08147)))
    (.fork 8150 (.fork 8149 (.fork 8148 (.one 8148 Outputs.chunk08148) (.one 8149 Outputs.chunk08149)) (.one 8150
    Outputs.chunk08150)) (.fork 8151 (.one 8151 Outputs.chunk08151) (.one 8152 Outputs.chunk08152)))) (.fork 8157
    (.fork 8155 (.fork 8154 (.fork 8153 (.one 8153 Outputs.chunk08153) (.one 8154 Outputs.chunk08154)) (.one 8155
    Outputs.chunk08155)) (.fork 8156 (.one 8156 Outputs.chunk08156) (.one 8157 Outputs.chunk08157))) (.fork 8160
    (.fork 8159 (.fork 8158 (.one 8158 Outputs.chunk08158) (.one 8159 Outputs.chunk08159)) (.one 8160
    Outputs.chunk08160)) (.fork 8161 (.one 8161 Outputs.chunk08161) (.one 8162 Outputs.chunk08162))))))) (.fork 8202
    (.fork 8182 (.fork 8172 (.fork 8167 (.fork 8165 (.fork 8164 (.fork 8163 (.one 8163 Outputs.chunk08163) (.one 8164
    Outputs.chunk08164)) (.one 8165 Outputs.chunk08165)) (.fork 8166 (.one 8166 Outputs.chunk08166) (.one 8167
    Outputs.chunk08167))) (.fork 8170 (.fork 8169 (.fork 8168 (.one 8168 Outputs.chunk08168) (.one 8169
    Outputs.chunk08169)) (.one 8170 Outputs.chunk08170)) (.fork 8171 (.one 8171 Outputs.chunk08171) (.one 8172
    Outputs.chunk08172)))) (.fork 8177 (.fork 8175 (.fork 8174 (.fork 8173 (.one 8173 Outputs.chunk08173) (.one 8174
    Outputs.chunk08174)) (.one 8175 Outputs.chunk08175)) (.fork 8176 (.one 8176 Outputs.chunk08176) (.one 8177
    Outputs.chunk08177))) (.fork 8180 (.fork 8179 (.fork 8178 (.one 8178 Outputs.chunk08178) (.one 8179
    Outputs.chunk08179)) (.one 8180 Outputs.chunk08180)) (.fork 8181 (.one 8181 Outputs.chunk08181) (.one 8182
    Outputs.chunk08182))))) (.fork 8192 (.fork 8187 (.fork 8185 (.fork 8184 (.fork 8183 (.one 8183
    Outputs.chunk08183) (.one 8184 Outputs.chunk08184)) (.one 8185 Outputs.chunk08185)) (.fork 8186 (.one 8186
    Outputs.chunk08186) (.one 8187 Outputs.chunk08187))) (.fork 8190 (.fork 8189 (.fork 8188 (.one 8188
    Outputs.chunk08188) (.one 8189 Outputs.chunk08189)) (.one 8190 Outputs.chunk08190)) (.fork 8191 (.one 8191
    Outputs.chunk08191) (.one 8192 Outputs.chunk08192)))) (.fork 8197 (.fork 8195 (.fork 8194 (.fork 8193 (.one 8193
    Outputs.chunk08193) (.one 8194 Outputs.chunk08194)) (.one 8195 Outputs.chunk08195)) (.fork 8196 (.one 8196
    Outputs.chunk08196) (.one 8197 Outputs.chunk08197))) (.fork 8200 (.fork 8199 (.fork 8198 (.one 8198
    Outputs.chunk08198) (.one 8199 Outputs.chunk08199)) (.one 8200 Outputs.chunk08200)) (.fork 8201 (.one 8201
    Outputs.chunk08201) (.one 8202 Outputs.chunk08202)))))) (.fork 8222 (.fork 8212 (.fork 8207 (.fork 8205
    (.fork 8204 (.fork 8203 (.one 8203 Outputs.chunk08203) (.one 8204 Outputs.chunk08204)) (.one 8205
    Outputs.chunk08205)) (.fork 8206 (.one 8206 Outputs.chunk08206) (.one 8207 Outputs.chunk08207))) (.fork 8210
    (.fork 8209 (.fork 8208 (.one 8208 Outputs.chunk08208) (.one 8209 Outputs.chunk08209)) (.one 8210
    Outputs.chunk08210)) (.fork 8211 (.one 8211 Outputs.chunk08211) (.one 8212 Outputs.chunk08212)))) (.fork 8217
    (.fork 8215 (.fork 8214 (.fork 8213 (.one 8213 Outputs.chunk08213) (.one 8214 Outputs.chunk08214)) (.one 8215
    Outputs.chunk08215)) (.fork 8216 (.one 8216 Outputs.chunk08216) (.one 8217 Outputs.chunk08217))) (.fork 8220
    (.fork 8219 (.fork 8218 (.one 8218 Outputs.chunk08218) (.one 8219 Outputs.chunk08219)) (.one 8220
    Outputs.chunk08220)) (.fork 8221 (.one 8221 Outputs.chunk08221) (.one 8222 Outputs.chunk08222))))) (.fork 8232
    (.fork 8227 (.fork 8225 (.fork 8224 (.fork 8223 (.one 8223 Outputs.chunk08223) (.one 8224 Outputs.chunk08224))
    (.one 8225 Outputs.chunk08225)) (.fork 8226 (.one 8226 Outputs.chunk08226) (.one 8227 Outputs.chunk08227)))
    (.fork 8230 (.fork 8229 (.fork 8228 (.one 8228 Outputs.chunk08228) (.one 8229 Outputs.chunk08229)) (.one 8230
    Outputs.chunk08230)) (.fork 8231 (.one 8231 Outputs.chunk08231) (.one 8232 Outputs.chunk08232)))) (.fork 8237
    (.fork 8235 (.fork 8234 (.fork 8233 (.one 8233 Outputs.chunk08233) (.one 8234 Outputs.chunk08234)) (.one 8235
    Outputs.chunk08235)) (.fork 8236 (.one 8236 Outputs.chunk08236) (.one 8237 Outputs.chunk08237))) (.fork 8240
    (.fork 8239 (.fork 8238 (.one 8238 Outputs.chunk08238) (.one 8239 Outputs.chunk08239)) (.one 8240
    Outputs.chunk08240)) (.fork 8241 (.one 8241 Outputs.chunk08241) (.one 8242 Outputs.chunk08242))))))))
  cstart := ChunkTree.get (.fork 53 (.fork 42 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 42
    CopyStarts.chunk00042)) (.one 53 CopyStarts.chunk00053)) (.fork 68 (.fork 63 (.one 63 CopyStarts.chunk00063)
    (.one 68 CopyStarts.chunk00068)) (.one 70 CopyStarts.chunk00070)))
  copy := ChunkTree.get (.fork 515 (.fork 403 (.fork 402 (.fork 401 (.one 401 Copies.chunk00401) (.one 402
    Copies.chunk00402)) (.one 403 Copies.chunk00403)) (.fork 404 (.one 404 Copies.chunk00404) (.one 515
    Copies.chunk00515))) (.fork 571 (.fork 570 (.one 570 Copies.chunk00570) (.one 571 Copies.chunk00571)) (.fork 584
    (.one 584 Copies.chunk00584) (.one 586 Copies.chunk00586))))
  label := ChunkTree.get (.one 18 Labels.chunk00018)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 143360 to 143367. -/
theorem rows000 : run test 143360 8 = true := by decide +kernel
/-- Rows 143368 to 143375. -/
theorem rows001 : run test 143368 8 = true := by decide +kernel
/-- Rows 143376 to 143383. -/
theorem rows002 : run test 143376 8 = true := by decide +kernel
/-- Rows 143384 to 143391. -/
theorem rows003 : run test 143384 8 = true := by decide +kernel
/-- Rows 143392 to 143399. -/
theorem rows004 : run test 143392 8 = true := by decide +kernel
/-- Rows 143400 to 143407. -/
theorem rows005 : run test 143400 8 = true := by decide +kernel
/-- Rows 143408 to 143415. -/
theorem rows006 : run test 143408 8 = true := by decide +kernel
/-- Rows 143416 to 143423. -/
theorem rows007 : run test 143416 8 = true := by decide +kernel
/-- Rows 143424 to 143431. -/
theorem rows008 : run test 143424 8 = true := by decide +kernel
/-- Rows 143432 to 143439. -/
theorem rows009 : run test 143432 8 = true := by decide +kernel
/-- Rows 143440 to 143447. -/
theorem rows010 : run test 143440 8 = true := by decide +kernel
/-- Rows 143448 to 143455. -/
theorem rows011 : run test 143448 8 = true := by decide +kernel
/-- Rows 143456 to 143463. -/
theorem rows012 : run test 143456 8 = true := by decide +kernel
/-- Rows 143464 to 143471. -/
theorem rows013 : run test 143464 8 = true := by decide +kernel
/-- Rows 143472 to 143479. -/
theorem rows014 : run test 143472 8 = true := by decide +kernel
/-- Rows 143480 to 143487. -/
theorem rows015 : run test 143480 8 = true := by decide +kernel
/-- Rows 143488 to 143495. -/
theorem rows016 : run test 143488 8 = true := by decide +kernel
/-- Rows 143496 to 143503. -/
theorem rows017 : run test 143496 8 = true := by decide +kernel
/-- Rows 143504 to 143511. -/
theorem rows018 : run test 143504 8 = true := by decide +kernel
/-- Rows 143512 to 143519. -/
theorem rows019 : run test 143512 8 = true := by decide +kernel
/-- Rows 143520 to 143527. -/
theorem rows020 : run test 143520 8 = true := by decide +kernel
/-- Rows 143528 to 143535. -/
theorem rows021 : run test 143528 8 = true := by decide +kernel
/-- Rows 143536 to 143543. -/
theorem rows022 : run test 143536 8 = true := by decide +kernel
/-- Rows 143544 to 143551. -/
theorem rows023 : run test 143544 8 = true := by decide +kernel
/-- Rows 143552 to 143559. -/
theorem rows024 : run test 143552 8 = true := by decide +kernel
/-- Rows 143560 to 143567. -/
theorem rows025 : run test 143560 8 = true := by decide +kernel
/-- Rows 143568 to 143575. -/
theorem rows026 : run test 143568 8 = true := by decide +kernel
/-- Rows 143576 to 143583. -/
theorem rows027 : run test 143576 8 = true := by decide +kernel
/-- Rows 143584 to 143591. -/
theorem rows028 : run test 143584 8 = true := by decide +kernel
/-- Rows 143592 to 143599. -/
theorem rows029 : run test 143592 8 = true := by decide +kernel
/-- Rows 143600 to 143607. -/
theorem rows030 : run test 143600 8 = true := by decide +kernel
/-- Rows 143608 to 143615. -/
theorem rows031 : run test 143608 8 = true := by decide +kernel
/-- Rows 143616 to 143623. -/
theorem rows032 : run test 143616 8 = true := by decide +kernel
/-- Rows 143624 to 143631. -/
theorem rows033 : run test 143624 8 = true := by decide +kernel
/-- Rows 143632 to 143639. -/
theorem rows034 : run test 143632 8 = true := by decide +kernel
/-- Rows 143640 to 143647. -/
theorem rows035 : run test 143640 8 = true := by decide +kernel
/-- Rows 143648 to 143655. -/
theorem rows036 : run test 143648 8 = true := by decide +kernel
/-- Rows 143656 to 143663. -/
theorem rows037 : run test 143656 8 = true := by decide +kernel
/-- Rows 143664 to 143671. -/
theorem rows038 : run test 143664 8 = true := by decide +kernel
/-- Rows 143672 to 143679. -/
theorem rows039 : run test 143672 8 = true := by decide +kernel
/-- Rows 143680 to 143687. -/
theorem rows040 : run test 143680 8 = true := by decide +kernel
/-- Rows 143688 to 143695. -/
theorem rows041 : run test 143688 8 = true := by decide +kernel
/-- Rows 143696 to 143703. -/
theorem rows042 : run test 143696 8 = true := by decide +kernel
/-- Rows 143704 to 143711. -/
theorem rows043 : run test 143704 8 = true := by decide +kernel
/-- Rows 143712 to 143719. -/
theorem rows044 : run test 143712 8 = true := by decide +kernel
/-- Rows 143720 to 143727. -/
theorem rows045 : run test 143720 8 = true := by decide +kernel
/-- Rows 143728 to 143735. -/
theorem rows046 : run test 143728 8 = true := by decide +kernel
/-- Rows 143736 to 143743. -/
theorem rows047 : run test 143736 8 = true := by decide +kernel
/-- Rows 143744 to 143751. -/
theorem rows048 : run test 143744 8 = true := by decide +kernel
/-- Rows 143752 to 143759. -/
theorem rows049 : run test 143752 8 = true := by decide +kernel
/-- Rows 143760 to 143767. -/
theorem rows050 : run test 143760 8 = true := by decide +kernel
/-- Rows 143768 to 143775. -/
theorem rows051 : run test 143768 8 = true := by decide +kernel
/-- Rows 143776 to 143783. -/
theorem rows052 : run test 143776 8 = true := by decide +kernel
/-- Rows 143784 to 143791. -/
theorem rows053 : run test 143784 8 = true := by decide +kernel
/-- Rows 143792 to 143799. -/
theorem rows054 : run test 143792 8 = true := by decide +kernel
/-- Rows 143800 to 143807. -/
theorem rows055 : run test 143800 8 = true := by decide +kernel
/-- Rows 143808 to 143815. -/
theorem rows056 : run test 143808 8 = true := by decide +kernel
/-- Rows 143816 to 143823. -/
theorem rows057 : run test 143816 8 = true := by decide +kernel
/-- Rows 143824 to 143831. -/
theorem rows058 : run test 143824 8 = true := by decide +kernel
/-- Rows 143832 to 143839. -/
theorem rows059 : run test 143832 8 = true := by decide +kernel
/-- Rows 143840 to 143847. -/
theorem rows060 : run test 143840 8 = true := by decide +kernel
/-- Rows 143848 to 143855. -/
theorem rows061 : run test 143848 8 = true := by decide +kernel
/-- Rows 143856 to 143863. -/
theorem rows062 : run test 143856 8 = true := by decide +kernel
/-- Rows 143864 to 143871. -/
theorem rows063 : run test 143864 8 = true := by decide +kernel
/-- Rows 143872 to 143879. -/
theorem rows064 : run test 143872 8 = true := by decide +kernel
/-- Rows 143880 to 143887. -/
theorem rows065 : run test 143880 8 = true := by decide +kernel
/-- Rows 143888 to 143895. -/
theorem rows066 : run test 143888 8 = true := by decide +kernel
/-- Rows 143896 to 143903. -/
theorem rows067 : run test 143896 8 = true := by decide +kernel
/-- Rows 143904 to 143911. -/
theorem rows068 : run test 143904 8 = true := by decide +kernel
/-- Rows 143912 to 143919. -/
theorem rows069 : run test 143912 8 = true := by decide +kernel
/-- Rows 143920 to 143927. -/
theorem rows070 : run test 143920 8 = true := by decide +kernel
/-- Rows 143928 to 143935. -/
theorem rows071 : run test 143928 8 = true := by decide +kernel
/-- Rows 143936 to 143943. -/
theorem rows072 : run test 143936 8 = true := by decide +kernel
/-- Rows 143944 to 143951. -/
theorem rows073 : run test 143944 8 = true := by decide +kernel
/-- Rows 143952 to 143959. -/
theorem rows074 : run test 143952 8 = true := by decide +kernel
/-- Rows 143960 to 143967. -/
theorem rows075 : run test 143960 8 = true := by decide +kernel
/-- Rows 143968 to 143975. -/
theorem rows076 : run test 143968 8 = true := by decide +kernel
/-- Rows 143976 to 143983. -/
theorem rows077 : run test 143976 8 = true := by decide +kernel
/-- Rows 143984 to 143991. -/
theorem rows078 : run test 143984 8 = true := by decide +kernel
/-- Rows 143992 to 143999. -/
theorem rows079 : run test 143992 8 = true := by decide +kernel
/-- Rows 144000 to 144007. -/
theorem rows080 : run test 144000 8 = true := by decide +kernel
/-- Rows 144008 to 144015. -/
theorem rows081 : run test 144008 8 = true := by decide +kernel
/-- Rows 144016 to 144023. -/
theorem rows082 : run test 144016 8 = true := by decide +kernel
/-- Rows 144024 to 144031. -/
theorem rows083 : run test 144024 8 = true := by decide +kernel
/-- Rows 144032 to 144039. -/
theorem rows084 : run test 144032 8 = true := by decide +kernel
/-- Rows 144040 to 144047. -/
theorem rows085 : run test 144040 8 = true := by decide +kernel
/-- Rows 144048 to 144055. -/
theorem rows086 : run test 144048 8 = true := by decide +kernel
/-- Rows 144056 to 144063. -/
theorem rows087 : run test 144056 8 = true := by decide +kernel
/-- Rows 144064 to 144071. -/
theorem rows088 : run test 144064 8 = true := by decide +kernel
/-- Rows 144072 to 144079. -/
theorem rows089 : run test 144072 8 = true := by decide +kernel
/-- Rows 144080 to 144087. -/
theorem rows090 : run test 144080 8 = true := by decide +kernel
/-- Rows 144088 to 144095. -/
theorem rows091 : run test 144088 8 = true := by decide +kernel
/-- Rows 144096 to 144103. -/
theorem rows092 : run test 144096 8 = true := by decide +kernel
/-- Rows 144104 to 144111. -/
theorem rows093 : run test 144104 8 = true := by decide +kernel
/-- Rows 144112 to 144119. -/
theorem rows094 : run test 144112 8 = true := by decide +kernel
/-- Rows 144120 to 144127. -/
theorem rows095 : run test 144120 8 = true := by decide +kernel
/-- Rows 144128 to 144135. -/
theorem rows096 : run test 144128 8 = true := by decide +kernel
/-- Rows 144136 to 144143. -/
theorem rows097 : run test 144136 8 = true := by decide +kernel
/-- Rows 144144 to 144151. -/
theorem rows098 : run test 144144 8 = true := by decide +kernel
/-- Rows 144152 to 144159. -/
theorem rows099 : run test 144152 8 = true := by decide +kernel
/-- Rows 144160 to 144167. -/
theorem rows100 : run test 144160 8 = true := by decide +kernel
/-- Rows 144168 to 144175. -/
theorem rows101 : run test 144168 8 = true := by decide +kernel
/-- Rows 144176 to 144183. -/
theorem rows102 : run test 144176 8 = true := by decide +kernel
/-- Rows 144184 to 144191. -/
theorem rows103 : run test 144184 8 = true := by decide +kernel
/-- Rows 144192 to 144199. -/
theorem rows104 : run test 144192 8 = true := by decide +kernel
/-- Rows 144200 to 144207. -/
theorem rows105 : run test 144200 8 = true := by decide +kernel
/-- Rows 144208 to 144215. -/
theorem rows106 : run test 144208 8 = true := by decide +kernel
/-- Rows 144216 to 144223. -/
theorem rows107 : run test 144216 8 = true := by decide +kernel
/-- Rows 144224 to 144231. -/
theorem rows108 : run test 144224 8 = true := by decide +kernel
/-- Rows 144232 to 144239. -/
theorem rows109 : run test 144232 8 = true := by decide +kernel
/-- Rows 144240 to 144247. -/
theorem rows110 : run test 144240 8 = true := by decide +kernel
/-- Rows 144248 to 144255. -/
theorem rows111 : run test 144248 8 = true := by decide +kernel
/-- Rows 144256 to 144263. -/
theorem rows112 : run test 144256 8 = true := by decide +kernel
/-- Rows 144264 to 144271. -/
theorem rows113 : run test 144264 8 = true := by decide +kernel
/-- Rows 144272 to 144279. -/
theorem rows114 : run test 144272 8 = true := by decide +kernel
/-- Rows 144280 to 144287. -/
theorem rows115 : run test 144280 8 = true := by decide +kernel
/-- Rows 144288 to 144295. -/
theorem rows116 : run test 144288 8 = true := by decide +kernel
/-- Rows 144296 to 144303. -/
theorem rows117 : run test 144296 8 = true := by decide +kernel
/-- Rows 144304 to 144311. -/
theorem rows118 : run test 144304 8 = true := by decide +kernel
/-- Rows 144312 to 144319. -/
theorem rows119 : run test 144312 8 = true := by decide +kernel
/-- Rows 144320 to 144327. -/
theorem rows120 : run test 144320 8 = true := by decide +kernel
/-- Rows 144328 to 144335. -/
theorem rows121 : run test 144328 8 = true := by decide +kernel
/-- Rows 144336 to 144343. -/
theorem rows122 : run test 144336 8 = true := by decide +kernel
/-- Rows 144344 to 144351. -/
theorem rows123 : run test 144344 8 = true := by decide +kernel
/-- Rows 144352 to 144359. -/
theorem rows124 : run test 144352 8 = true := by decide +kernel
/-- Rows 144360 to 144367. -/
theorem rows125 : run test 144360 8 = true := by decide +kernel
/-- Rows 144368 to 144375. -/
theorem rows126 : run test 144368 8 = true := by decide +kernel
/-- Rows 144376 to 144383. -/
theorem rows127 : run test 144376 8 = true := by decide +kernel

/-- Rows 143360 to 143487 pass. -/
theorem upto0016 : Upto test 143360 128 :=
  Upto.nil (p := test) (a := 143360) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 143360 to 143615 pass. -/
theorem upto0032 : Upto test 143360 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 143360 to 143743 pass. -/
theorem upto0048 : Upto test 143360 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 143360 to 143871 pass. -/
theorem upto0064 : Upto test 143360 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 143360 to 143999 pass. -/
theorem upto0080 : Upto test 143360 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 143360 to 144127 pass. -/
theorem upto0096 : Upto test 143360 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 143360 to 144255 pass. -/
theorem upto0112 : Upto test 143360 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 143360 to 144383 pass. -/
theorem rows : Upto test 143360 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part140

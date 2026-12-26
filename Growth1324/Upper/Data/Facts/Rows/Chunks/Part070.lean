import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part039

/-! Rows 71680 to 72703 of the row test, window 70 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part070` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part070
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[13,14,15,16,68,69,279,280,281,282,283],[70],[1,8,34,35],[420,2195,
    2196,2197,2198,2199,2200,2201,2202,2203,2204,2205,2206,2207,2208,2209,2210,2211,3069,3070,3071,3072,3073,3074,
    3075,3076,3077,3078,3079,3080,3081,3082,3083,3084,3085],[1,2,8,35],[109,110,111,112,113,114,115,116,117,118,119,
    120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,
    148,149,150,151,152,153,154,155,156,157,240,241,242,243],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 69 (.fork 15 (.fork 14 (.fork 13 (.one 13 Edges.chunk00013) (.one 14
    Edges.chunk00014)) (.one 15 Edges.chunk00015)) (.fork 68 (.fork 16 (.one 16 Edges.chunk00016) (.one 68
    Edges.chunk00068)) (.one 69 Edges.chunk00069))) (.fork 281 (.fork 280 (.fork 279 (.one 279 Edges.chunk00279)
    (.one 280 Edges.chunk00280)) (.one 281 Edges.chunk00281)) (.fork 282 (.one 282 Edges.chunk00282) (.one 283
    Edges.chunk00283))))
  gauge := ChunkTree.get (.one 70 Gauges.chunk00070)
  start := ChunkTree.get (.fork 8 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 8 OutputStarts.chunk00008))
    (.fork 34 (.one 34 OutputStarts.chunk00034) (.one 35 OutputStarts.chunk00035)))
  out := ChunkTree.get (.fork 2211 (.fork 2202 (.fork 2198 (.fork 2196 (.fork 2195 (.fork 420 (.one 420
    Outputs.chunk00420) (.one 2195 Outputs.chunk02195)) (.one 2196 Outputs.chunk02196)) (.fork 2197 (.one 2197
    Outputs.chunk02197) (.one 2198 Outputs.chunk02198))) (.fork 2200 (.fork 2199 (.one 2199 Outputs.chunk02199)
    (.one 2200 Outputs.chunk02200)) (.fork 2201 (.one 2201 Outputs.chunk02201) (.one 2202 Outputs.chunk02202))))
    (.fork 2207 (.fork 2205 (.fork 2204 (.fork 2203 (.one 2203 Outputs.chunk02203) (.one 2204 Outputs.chunk02204))
    (.one 2205 Outputs.chunk02205)) (.fork 2206 (.one 2206 Outputs.chunk02206) (.one 2207 Outputs.chunk02207)))
    (.fork 2209 (.fork 2208 (.one 2208 Outputs.chunk02208) (.one 2209 Outputs.chunk02209)) (.fork 2210 (.one 2210
    Outputs.chunk02210) (.one 2211 Outputs.chunk02211))))) (.fork 3077 (.fork 3073 (.fork 3071 (.fork 3070
    (.fork 3069 (.one 3069 Outputs.chunk03069) (.one 3070 Outputs.chunk03070)) (.one 3071 Outputs.chunk03071))
    (.fork 3072 (.one 3072 Outputs.chunk03072) (.one 3073 Outputs.chunk03073))) (.fork 3075 (.fork 3074 (.one 3074
    Outputs.chunk03074) (.one 3075 Outputs.chunk03075)) (.fork 3076 (.one 3076 Outputs.chunk03076) (.one 3077
    Outputs.chunk03077)))) (.fork 3081 (.fork 3079 (.fork 3078 (.one 3078 Outputs.chunk03078) (.one 3079
    Outputs.chunk03079)) (.fork 3080 (.one 3080 Outputs.chunk03080) (.one 3081 Outputs.chunk03081))) (.fork 3083
    (.fork 3082 (.one 3082 Outputs.chunk03082) (.one 3083 Outputs.chunk03083)) (.fork 3084 (.one 3084
    Outputs.chunk03084) (.one 3085 Outputs.chunk03085))))))
  cstart := ChunkTree.get (.fork 2 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 2 CopyStarts.chunk00002)) (.fork 8
    (.one 8 CopyStarts.chunk00008) (.one 35 CopyStarts.chunk00035)))
  copy := ChunkTree.get (.fork 135 (.fork 122 (.fork 115 (.fork 112 (.fork 110 (.fork 109 (.one 109
    Copies.chunk00109) (.one 110 Copies.chunk00110)) (.fork 111 (.one 111 Copies.chunk00111) (.one 112
    Copies.chunk00112))) (.fork 114 (.fork 113 (.one 113 Copies.chunk00113) (.one 114 Copies.chunk00114)) (.one 115
    Copies.chunk00115))) (.fork 119 (.fork 117 (.fork 116 (.one 116 Copies.chunk00116) (.one 117 Copies.chunk00117))
    (.fork 118 (.one 118 Copies.chunk00118) (.one 119 Copies.chunk00119))) (.fork 121 (.fork 120 (.one 120
    Copies.chunk00120) (.one 121 Copies.chunk00121)) (.one 122 Copies.chunk00122)))) (.fork 129 (.fork 126 (.fork 124
    (.fork 123 (.one 123 Copies.chunk00123) (.one 124 Copies.chunk00124)) (.fork 125 (.one 125 Copies.chunk00125)
    (.one 126 Copies.chunk00126))) (.fork 128 (.fork 127 (.one 127 Copies.chunk00127) (.one 128 Copies.chunk00128))
    (.one 129 Copies.chunk00129))) (.fork 132 (.fork 131 (.fork 130 (.one 130 Copies.chunk00130) (.one 131
    Copies.chunk00131)) (.one 132 Copies.chunk00132)) (.fork 134 (.fork 133 (.one 133 Copies.chunk00133) (.one 134
    Copies.chunk00134)) (.one 135 Copies.chunk00135))))) (.fork 148 (.fork 142 (.fork 139 (.fork 137 (.fork 136
    (.one 136 Copies.chunk00136) (.one 137 Copies.chunk00137)) (.fork 138 (.one 138 Copies.chunk00138) (.one 139
    Copies.chunk00139))) (.fork 141 (.fork 140 (.one 140 Copies.chunk00140) (.one 141 Copies.chunk00141)) (.one 142
    Copies.chunk00142))) (.fork 145 (.fork 144 (.fork 143 (.one 143 Copies.chunk00143) (.one 144 Copies.chunk00144))
    (.one 145 Copies.chunk00145)) (.fork 147 (.fork 146 (.one 146 Copies.chunk00146) (.one 147 Copies.chunk00147))
    (.one 148 Copies.chunk00148)))) (.fork 155 (.fork 152 (.fork 150 (.fork 149 (.one 149 Copies.chunk00149)
    (.one 150 Copies.chunk00150)) (.fork 151 (.one 151 Copies.chunk00151) (.one 152 Copies.chunk00152))) (.fork 154
    (.fork 153 (.one 153 Copies.chunk00153) (.one 154 Copies.chunk00154)) (.one 155 Copies.chunk00155))) (.fork 240
    (.fork 157 (.fork 156 (.one 156 Copies.chunk00156) (.one 157 Copies.chunk00157)) (.one 240 Copies.chunk00240))
    (.fork 242 (.fork 241 (.one 241 Copies.chunk00241) (.one 242 Copies.chunk00242)) (.one 243 Copies.chunk00243))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 71680 to 71687. -/
theorem rows000 : run test 71680 8 = true := by decide +kernel
/-- Rows 71688 to 71695. -/
theorem rows001 : run test 71688 8 = true := by decide +kernel
/-- Rows 71696 to 71703. -/
theorem rows002 : run test 71696 8 = true := by decide +kernel
/-- Rows 71704 to 71711. -/
theorem rows003 : run test 71704 8 = true := by decide +kernel
/-- Rows 71712 to 71719. -/
theorem rows004 : run test 71712 8 = true := by decide +kernel
/-- Rows 71720 to 71727. -/
theorem rows005 : run test 71720 8 = true := by decide +kernel
/-- Rows 71728 to 71735. -/
theorem rows006 : run test 71728 8 = true := by decide +kernel
/-- Rows 71736 to 71743. -/
theorem rows007 : run test 71736 8 = true := by decide +kernel
/-- Rows 71744 to 71751. -/
theorem rows008 : run test 71744 8 = true := by decide +kernel
/-- Rows 71752 to 71759. -/
theorem rows009 : run test 71752 8 = true := by decide +kernel
/-- Rows 71760 to 71767. -/
theorem rows010 : run test 71760 8 = true := by decide +kernel
/-- Rows 71768 to 71775. -/
theorem rows011 : run test 71768 8 = true := by decide +kernel
/-- Rows 71776 to 71783. -/
theorem rows012 : run test 71776 8 = true := by decide +kernel
/-- Rows 71784 to 71791. -/
theorem rows013 : run test 71784 8 = true := by decide +kernel
/-- Rows 71792 to 71799. -/
theorem rows014 : run test 71792 8 = true := by decide +kernel
/-- Rows 71800 to 71807. -/
theorem rows015 : run test 71800 8 = true := by decide +kernel
/-- Rows 71808 to 71815. -/
theorem rows016 : run test 71808 8 = true := by decide +kernel
/-- Rows 71816 to 71823. -/
theorem rows017 : run test 71816 8 = true := by decide +kernel
/-- Rows 71824 to 71831. -/
theorem rows018 : run test 71824 8 = true := by decide +kernel
/-- Rows 71832 to 71839. -/
theorem rows019 : run test 71832 8 = true := by decide +kernel
/-- Rows 71840 to 71847. -/
theorem rows020 : run test 71840 8 = true := by decide +kernel
/-- Rows 71848 to 71855. -/
theorem rows021 : run test 71848 8 = true := by decide +kernel
/-- Rows 71856 to 71863. -/
theorem rows022 : run test 71856 8 = true := by decide +kernel
/-- Rows 71864 to 71871. -/
theorem rows023 : run test 71864 8 = true := by decide +kernel
/-- Rows 71872 to 71879. -/
theorem rows024 : run test 71872 8 = true := by decide +kernel
/-- Rows 71880 to 71887. -/
theorem rows025 : run test 71880 8 = true := by decide +kernel
/-- Rows 71888 to 71895. -/
theorem rows026 : run test 71888 8 = true := by decide +kernel
/-- Rows 71896 to 71903. -/
theorem rows027 : run test 71896 8 = true := by decide +kernel
/-- Rows 71904 to 71911. -/
theorem rows028 : run test 71904 8 = true := by decide +kernel
/-- Rows 71912 to 71919. -/
theorem rows029 : run test 71912 8 = true := by decide +kernel
/-- Rows 71920 to 71927. -/
theorem rows030 : run test 71920 8 = true := by decide +kernel
/-- Rows 71928 to 71935. -/
theorem rows031 : run test 71928 8 = true := by decide +kernel
/-- Rows 71936 to 71943. -/
theorem rows032 : run test 71936 8 = true := by decide +kernel
/-- Rows 71944 to 71951. -/
theorem rows033 : run test 71944 8 = true := by decide +kernel
/-- Rows 71952 to 71959. -/
theorem rows034 : run test 71952 8 = true := by decide +kernel
/-- Rows 71960 to 71967. -/
theorem rows035 : run test 71960 8 = true := by decide +kernel
/-- Rows 71968 to 71975. -/
theorem rows036 : run test 71968 8 = true := by decide +kernel
/-- Rows 71976 to 71983. -/
theorem rows037 : run test 71976 8 = true := by decide +kernel
/-- Rows 71984 to 71991. -/
theorem rows038 : run test 71984 8 = true := by decide +kernel
/-- Rows 71992 to 71999. -/
theorem rows039 : run test 71992 8 = true := by decide +kernel
/-- Rows 72000 to 72007. -/
theorem rows040 : run test 72000 8 = true := by decide +kernel
/-- Rows 72008 to 72015. -/
theorem rows041 : run test 72008 8 = true := by decide +kernel
/-- Rows 72016 to 72023. -/
theorem rows042 : run test 72016 8 = true := by decide +kernel
/-- Rows 72024 to 72031. -/
theorem rows043 : run test 72024 8 = true := by decide +kernel
/-- Rows 72032 to 72039. -/
theorem rows044 : run test 72032 8 = true := by decide +kernel
/-- Rows 72040 to 72047. -/
theorem rows045 : run test 72040 8 = true := by decide +kernel
/-- Rows 72048 to 72055. -/
theorem rows046 : run test 72048 8 = true := by decide +kernel
/-- Rows 72056 to 72063. -/
theorem rows047 : run test 72056 8 = true := by decide +kernel
/-- Rows 72064 to 72071. -/
theorem rows048 : run test 72064 8 = true := by decide +kernel
/-- Rows 72072 to 72079. -/
theorem rows049 : run test 72072 8 = true := by decide +kernel
/-- Rows 72080 to 72087. -/
theorem rows050 : run test 72080 8 = true := by decide +kernel
/-- Rows 72088 to 72095. -/
theorem rows051 : run test 72088 8 = true := by decide +kernel
/-- Rows 72096 to 72103. -/
theorem rows052 : run test 72096 8 = true := by decide +kernel
/-- Rows 72104 to 72111. -/
theorem rows053 : run test 72104 8 = true := by decide +kernel
/-- Rows 72112 to 72119. -/
theorem rows054 : run test 72112 8 = true := by decide +kernel
/-- Rows 72120 to 72127. -/
theorem rows055 : run test 72120 8 = true := by decide +kernel
/-- Rows 72128 to 72135. -/
theorem rows056 : run test 72128 8 = true := by decide +kernel
/-- Rows 72136 to 72143. -/
theorem rows057 : run test 72136 8 = true := by decide +kernel
/-- Rows 72144 to 72151. -/
theorem rows058 : run test 72144 8 = true := by decide +kernel
/-- Rows 72152 to 72159. -/
theorem rows059 : run test 72152 8 = true := by decide +kernel
/-- Rows 72160 to 72167. -/
theorem rows060 : run test 72160 8 = true := by decide +kernel
/-- Rows 72168 to 72175. -/
theorem rows061 : run test 72168 8 = true := by decide +kernel
/-- Rows 72176 to 72183. -/
theorem rows062 : run test 72176 8 = true := by decide +kernel
/-- Rows 72184 to 72191. -/
theorem rows063 : run test 72184 8 = true := by decide +kernel
/-- Rows 72192 to 72199. -/
theorem rows064 : run test 72192 8 = true := by decide +kernel
/-- Rows 72200 to 72207. -/
theorem rows065 : run test 72200 8 = true := by decide +kernel
/-- Rows 72208 to 72215. -/
theorem rows066 : run test 72208 8 = true := by decide +kernel
/-- Rows 72216 to 72223. -/
theorem rows067 : run test 72216 8 = true := by decide +kernel
/-- Rows 72224 to 72231. -/
theorem rows068 : run test 72224 8 = true := by decide +kernel
/-- Rows 72232 to 72239. -/
theorem rows069 : run test 72232 8 = true := by decide +kernel
/-- Rows 72240 to 72247. -/
theorem rows070 : run test 72240 8 = true := by decide +kernel
/-- Rows 72248 to 72255. -/
theorem rows071 : run test 72248 8 = true := by decide +kernel
/-- Rows 72256 to 72263. -/
theorem rows072 : run test 72256 8 = true := by decide +kernel
/-- Rows 72264 to 72271. -/
theorem rows073 : run test 72264 8 = true := by decide +kernel
/-- Rows 72272 to 72279. -/
theorem rows074 : run test 72272 8 = true := by decide +kernel
/-- Rows 72280 to 72287. -/
theorem rows075 : run test 72280 8 = true := by decide +kernel
/-- Rows 72288 to 72295. -/
theorem rows076 : run test 72288 8 = true := by decide +kernel
/-- Rows 72296 to 72303. -/
theorem rows077 : run test 72296 8 = true := by decide +kernel
/-- Rows 72304 to 72311. -/
theorem rows078 : run test 72304 8 = true := by decide +kernel
/-- Rows 72312 to 72319. -/
theorem rows079 : run test 72312 8 = true := by decide +kernel
/-- Rows 72320 to 72327. -/
theorem rows080 : run test 72320 8 = true := by decide +kernel
/-- Rows 72328 to 72335. -/
theorem rows081 : run test 72328 8 = true := by decide +kernel
/-- Rows 72336 to 72343. -/
theorem rows082 : run test 72336 8 = true := by decide +kernel
/-- Rows 72344 to 72351. -/
theorem rows083 : run test 72344 8 = true := by decide +kernel
/-- Rows 72352 to 72359. -/
theorem rows084 : run test 72352 8 = true := by decide +kernel
/-- Rows 72360 to 72367. -/
theorem rows085 : run test 72360 8 = true := by decide +kernel
/-- Rows 72368 to 72375. -/
theorem rows086 : run test 72368 8 = true := by decide +kernel
/-- Rows 72376 to 72383. -/
theorem rows087 : run test 72376 8 = true := by decide +kernel
/-- Rows 72384 to 72391. -/
theorem rows088 : run test 72384 8 = true := by decide +kernel
/-- Rows 72392 to 72399. -/
theorem rows089 : run test 72392 8 = true := by decide +kernel
/-- Rows 72400 to 72407. -/
theorem rows090 : run test 72400 8 = true := by decide +kernel
/-- Rows 72408 to 72415. -/
theorem rows091 : run test 72408 8 = true := by decide +kernel
/-- Rows 72416 to 72423. -/
theorem rows092 : run test 72416 8 = true := by decide +kernel
/-- Rows 72424 to 72431. -/
theorem rows093 : run test 72424 8 = true := by decide +kernel
/-- Rows 72432 to 72439. -/
theorem rows094 : run test 72432 8 = true := by decide +kernel
/-- Rows 72440 to 72447. -/
theorem rows095 : run test 72440 8 = true := by decide +kernel
/-- Rows 72448 to 72455. -/
theorem rows096 : run test 72448 8 = true := by decide +kernel
/-- Rows 72456 to 72463. -/
theorem rows097 : run test 72456 8 = true := by decide +kernel
/-- Rows 72464 to 72471. -/
theorem rows098 : run test 72464 8 = true := by decide +kernel
/-- Rows 72472 to 72479. -/
theorem rows099 : run test 72472 8 = true := by decide +kernel
/-- Rows 72480 to 72487. -/
theorem rows100 : run test 72480 8 = true := by decide +kernel
/-- Rows 72488 to 72495. -/
theorem rows101 : run test 72488 8 = true := by decide +kernel
/-- Rows 72496 to 72503. -/
theorem rows102 : run test 72496 8 = true := by decide +kernel
/-- Rows 72504 to 72511. -/
theorem rows103 : run test 72504 8 = true := by decide +kernel
/-- Rows 72512 to 72519. -/
theorem rows104 : run test 72512 8 = true := by decide +kernel
/-- Rows 72520 to 72527. -/
theorem rows105 : run test 72520 8 = true := by decide +kernel
/-- Rows 72528 to 72535. -/
theorem rows106 : run test 72528 8 = true := by decide +kernel
/-- Rows 72536 to 72543. -/
theorem rows107 : run test 72536 8 = true := by decide +kernel
/-- Rows 72544 to 72551. -/
theorem rows108 : run test 72544 8 = true := by decide +kernel
/-- Rows 72552 to 72559. -/
theorem rows109 : run test 72552 8 = true := by decide +kernel
/-- Rows 72560 to 72567. -/
theorem rows110 : run test 72560 8 = true := by decide +kernel
/-- Rows 72568 to 72575. -/
theorem rows111 : run test 72568 8 = true := by decide +kernel
/-- Rows 72576 to 72583. -/
theorem rows112 : run test 72576 8 = true := by decide +kernel
/-- Rows 72584 to 72591. -/
theorem rows113 : run test 72584 8 = true := by decide +kernel
/-- Rows 72592 to 72599. -/
theorem rows114 : run test 72592 8 = true := by decide +kernel
/-- Rows 72600 to 72607. -/
theorem rows115 : run test 72600 8 = true := by decide +kernel
/-- Rows 72608 to 72615. -/
theorem rows116 : run test 72608 8 = true := by decide +kernel
/-- Rows 72616 to 72623. -/
theorem rows117 : run test 72616 8 = true := by decide +kernel
/-- Rows 72624 to 72631. -/
theorem rows118 : run test 72624 8 = true := by decide +kernel
/-- Rows 72632 to 72639. -/
theorem rows119 : run test 72632 8 = true := by decide +kernel
/-- Rows 72640 to 72647. -/
theorem rows120 : run test 72640 8 = true := by decide +kernel
/-- Rows 72648 to 72655. -/
theorem rows121 : run test 72648 8 = true := by decide +kernel
/-- Rows 72656 to 72663. -/
theorem rows122 : run test 72656 8 = true := by decide +kernel
/-- Rows 72664 to 72671. -/
theorem rows123 : run test 72664 8 = true := by decide +kernel
/-- Rows 72672 to 72679. -/
theorem rows124 : run test 72672 8 = true := by decide +kernel
/-- Rows 72680 to 72687. -/
theorem rows125 : run test 72680 8 = true := by decide +kernel
/-- Rows 72688 to 72695. -/
theorem rows126 : run test 72688 8 = true := by decide +kernel
/-- Rows 72696 to 72703. -/
theorem rows127 : run test 72696 8 = true := by decide +kernel

/-- Rows 71680 to 71807 pass. -/
theorem upto0016 : Upto test 71680 128 :=
  Upto.nil (p := test) (a := 71680) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 71680 to 71935 pass. -/
theorem upto0032 : Upto test 71680 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 71680 to 72063 pass. -/
theorem upto0048 : Upto test 71680 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 71680 to 72191 pass. -/
theorem upto0064 : Upto test 71680 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 71680 to 72319 pass. -/
theorem upto0080 : Upto test 71680 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 71680 to 72447 pass. -/
theorem upto0096 : Upto test 71680 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 71680 to 72575 pass. -/
theorem upto0112 : Upto test 71680 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 71680 to 72703 pass. -/
theorem rows : Upto test 71680 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part070

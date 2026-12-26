import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part104

/-! Rows 141312 to 142335 of the row test, window 138 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part138` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part138
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[333,334,429,503,547,551,552,553,554,555],[138],[41,53,62,68,69],
    [4088,4089,4090,4091,4092,4093,4094,4095,4096,4097,4098,4099,4100,4101,4102,4103,4104,4105,4106,4107,6033,6034,
    6035,6036,6037,6038,6039,6040,6041,6042,6043,6044,6045,6046,6047,6048,6049,6050,6051,6052,7277,7278,7279,7280,
    7281,7282,7283,7284,7285,7286,7287,7288,7289,7290,7291,7292,7293,7294,8024,8031,8116,8117,8118,8119,8120,8121,
    8122,8123,8124,8125,8126,8127,8128,8129,8130,8131,8132,8133],[69],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 547 (.fork 429 (.fork 334 (.fork 333 (.one 333 Edges.chunk00333) (.one 334
    Edges.chunk00334)) (.one 429 Edges.chunk00429)) (.fork 503 (.one 503 Edges.chunk00503) (.one 547
    Edges.chunk00547))) (.fork 553 (.fork 552 (.fork 551 (.one 551 Edges.chunk00551) (.one 552 Edges.chunk00552))
    (.one 553 Edges.chunk00553)) (.fork 554 (.one 554 Edges.chunk00554) (.one 555 Edges.chunk00555))))
  gauge := ChunkTree.get (.one 138 Gauges.chunk00138)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 69
    OutputStarts.chunk00069)))
  out := ChunkTree.get (.fork 6051 (.fork 4107 (.fork 4097 (.fork 4092 (.fork 4090 (.fork 4089 (.fork 4088 (.one 4088
    Outputs.chunk04088) (.one 4089 Outputs.chunk04089)) (.one 4090 Outputs.chunk04090)) (.fork 4091 (.one 4091
    Outputs.chunk04091) (.one 4092 Outputs.chunk04092))) (.fork 4095 (.fork 4094 (.fork 4093 (.one 4093
    Outputs.chunk04093) (.one 4094 Outputs.chunk04094)) (.one 4095 Outputs.chunk04095)) (.fork 4096 (.one 4096
    Outputs.chunk04096) (.one 4097 Outputs.chunk04097)))) (.fork 4102 (.fork 4100 (.fork 4099 (.fork 4098 (.one 4098
    Outputs.chunk04098) (.one 4099 Outputs.chunk04099)) (.one 4100 Outputs.chunk04100)) (.fork 4101 (.one 4101
    Outputs.chunk04101) (.one 4102 Outputs.chunk04102))) (.fork 4105 (.fork 4104 (.fork 4103 (.one 4103
    Outputs.chunk04103) (.one 4104 Outputs.chunk04104)) (.one 4105 Outputs.chunk04105)) (.fork 4106 (.one 4106
    Outputs.chunk04106) (.one 4107 Outputs.chunk04107))))) (.fork 6042 (.fork 6037 (.fork 6035 (.fork 6034
    (.fork 6033 (.one 6033 Outputs.chunk06033) (.one 6034 Outputs.chunk06034)) (.one 6035 Outputs.chunk06035))
    (.fork 6036 (.one 6036 Outputs.chunk06036) (.one 6037 Outputs.chunk06037))) (.fork 6040 (.fork 6039 (.fork 6038
    (.one 6038 Outputs.chunk06038) (.one 6039 Outputs.chunk06039)) (.one 6040 Outputs.chunk06040)) (.fork 6041
    (.one 6041 Outputs.chunk06041) (.one 6042 Outputs.chunk06042)))) (.fork 6047 (.fork 6045 (.fork 6044 (.fork 6043
    (.one 6043 Outputs.chunk06043) (.one 6044 Outputs.chunk06044)) (.one 6045 Outputs.chunk06045)) (.fork 6046
    (.one 6046 Outputs.chunk06046) (.one 6047 Outputs.chunk06047))) (.fork 6049 (.fork 6048 (.one 6048
    Outputs.chunk06048) (.one 6049 Outputs.chunk06049)) (.fork 6050 (.one 6050 Outputs.chunk06050) (.one 6051
    Outputs.chunk06051)))))) (.fork 8024 (.fork 7285 (.fork 7280 (.fork 7278 (.fork 7277 (.fork 6052 (.one 6052
    Outputs.chunk06052) (.one 7277 Outputs.chunk07277)) (.one 7278 Outputs.chunk07278)) (.fork 7279 (.one 7279
    Outputs.chunk07279) (.one 7280 Outputs.chunk07280))) (.fork 7283 (.fork 7282 (.fork 7281 (.one 7281
    Outputs.chunk07281) (.one 7282 Outputs.chunk07282)) (.one 7283 Outputs.chunk07283)) (.fork 7284 (.one 7284
    Outputs.chunk07284) (.one 7285 Outputs.chunk07285)))) (.fork 7290 (.fork 7288 (.fork 7287 (.fork 7286 (.one 7286
    Outputs.chunk07286) (.one 7287 Outputs.chunk07287)) (.one 7288 Outputs.chunk07288)) (.fork 7289 (.one 7289
    Outputs.chunk07289) (.one 7290 Outputs.chunk07290))) (.fork 7293 (.fork 7292 (.fork 7291 (.one 7291
    Outputs.chunk07291) (.one 7292 Outputs.chunk07292)) (.one 7293 Outputs.chunk07293)) (.fork 7294 (.one 7294
    Outputs.chunk07294) (.one 8024 Outputs.chunk08024))))) (.fork 8124 (.fork 8119 (.fork 8117 (.fork 8116
    (.fork 8031 (.one 8031 Outputs.chunk08031) (.one 8116 Outputs.chunk08116)) (.one 8117 Outputs.chunk08117))
    (.fork 8118 (.one 8118 Outputs.chunk08118) (.one 8119 Outputs.chunk08119))) (.fork 8122 (.fork 8121 (.fork 8120
    (.one 8120 Outputs.chunk08120) (.one 8121 Outputs.chunk08121)) (.one 8122 Outputs.chunk08122)) (.fork 8123
    (.one 8123 Outputs.chunk08123) (.one 8124 Outputs.chunk08124)))) (.fork 8129 (.fork 8127 (.fork 8126 (.fork 8125
    (.one 8125 Outputs.chunk08125) (.one 8126 Outputs.chunk08126)) (.one 8127 Outputs.chunk08127)) (.fork 8128
    (.one 8128 Outputs.chunk08128) (.one 8129 Outputs.chunk08129))) (.fork 8131 (.fork 8130 (.one 8130
    Outputs.chunk08130) (.one 8131 Outputs.chunk08131)) (.fork 8132 (.one 8132 Outputs.chunk08132) (.one 8133
    Outputs.chunk08133)))))))
  cstart := ChunkTree.get (.one 69 CopyStarts.chunk00069)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 141312 to 141319. -/
theorem rows000 : run test 141312 8 = true := by decide +kernel
/-- Rows 141320 to 141327. -/
theorem rows001 : run test 141320 8 = true := by decide +kernel
/-- Rows 141328 to 141335. -/
theorem rows002 : run test 141328 8 = true := by decide +kernel
/-- Rows 141336 to 141343. -/
theorem rows003 : run test 141336 8 = true := by decide +kernel
/-- Rows 141344 to 141351. -/
theorem rows004 : run test 141344 8 = true := by decide +kernel
/-- Rows 141352 to 141359. -/
theorem rows005 : run test 141352 8 = true := by decide +kernel
/-- Rows 141360 to 141367. -/
theorem rows006 : run test 141360 8 = true := by decide +kernel
/-- Rows 141368 to 141375. -/
theorem rows007 : run test 141368 8 = true := by decide +kernel
/-- Rows 141376 to 141383. -/
theorem rows008 : run test 141376 8 = true := by decide +kernel
/-- Rows 141384 to 141391. -/
theorem rows009 : run test 141384 8 = true := by decide +kernel
/-- Rows 141392 to 141399. -/
theorem rows010 : run test 141392 8 = true := by decide +kernel
/-- Rows 141400 to 141407. -/
theorem rows011 : run test 141400 8 = true := by decide +kernel
/-- Rows 141408 to 141415. -/
theorem rows012 : run test 141408 8 = true := by decide +kernel
/-- Rows 141416 to 141423. -/
theorem rows013 : run test 141416 8 = true := by decide +kernel
/-- Rows 141424 to 141431. -/
theorem rows014 : run test 141424 8 = true := by decide +kernel
/-- Rows 141432 to 141439. -/
theorem rows015 : run test 141432 8 = true := by decide +kernel
/-- Rows 141440 to 141447. -/
theorem rows016 : run test 141440 8 = true := by decide +kernel
/-- Rows 141448 to 141455. -/
theorem rows017 : run test 141448 8 = true := by decide +kernel
/-- Rows 141456 to 141463. -/
theorem rows018 : run test 141456 8 = true := by decide +kernel
/-- Rows 141464 to 141471. -/
theorem rows019 : run test 141464 8 = true := by decide +kernel
/-- Rows 141472 to 141479. -/
theorem rows020 : run test 141472 8 = true := by decide +kernel
/-- Rows 141480 to 141487. -/
theorem rows021 : run test 141480 8 = true := by decide +kernel
/-- Rows 141488 to 141495. -/
theorem rows022 : run test 141488 8 = true := by decide +kernel
/-- Rows 141496 to 141503. -/
theorem rows023 : run test 141496 8 = true := by decide +kernel
/-- Rows 141504 to 141511. -/
theorem rows024 : run test 141504 8 = true := by decide +kernel
/-- Rows 141512 to 141519. -/
theorem rows025 : run test 141512 8 = true := by decide +kernel
/-- Rows 141520 to 141527. -/
theorem rows026 : run test 141520 8 = true := by decide +kernel
/-- Rows 141528 to 141535. -/
theorem rows027 : run test 141528 8 = true := by decide +kernel
/-- Rows 141536 to 141543. -/
theorem rows028 : run test 141536 8 = true := by decide +kernel
/-- Rows 141544 to 141551. -/
theorem rows029 : run test 141544 8 = true := by decide +kernel
/-- Rows 141552 to 141559. -/
theorem rows030 : run test 141552 8 = true := by decide +kernel
/-- Rows 141560 to 141567. -/
theorem rows031 : run test 141560 8 = true := by decide +kernel
/-- Rows 141568 to 141575. -/
theorem rows032 : run test 141568 8 = true := by decide +kernel
/-- Rows 141576 to 141583. -/
theorem rows033 : run test 141576 8 = true := by decide +kernel
/-- Rows 141584 to 141591. -/
theorem rows034 : run test 141584 8 = true := by decide +kernel
/-- Rows 141592 to 141599. -/
theorem rows035 : run test 141592 8 = true := by decide +kernel
/-- Rows 141600 to 141607. -/
theorem rows036 : run test 141600 8 = true := by decide +kernel
/-- Rows 141608 to 141615. -/
theorem rows037 : run test 141608 8 = true := by decide +kernel
/-- Rows 141616 to 141623. -/
theorem rows038 : run test 141616 8 = true := by decide +kernel
/-- Rows 141624 to 141631. -/
theorem rows039 : run test 141624 8 = true := by decide +kernel
/-- Rows 141632 to 141639. -/
theorem rows040 : run test 141632 8 = true := by decide +kernel
/-- Rows 141640 to 141647. -/
theorem rows041 : run test 141640 8 = true := by decide +kernel
/-- Rows 141648 to 141655. -/
theorem rows042 : run test 141648 8 = true := by decide +kernel
/-- Rows 141656 to 141663. -/
theorem rows043 : run test 141656 8 = true := by decide +kernel
/-- Rows 141664 to 141671. -/
theorem rows044 : run test 141664 8 = true := by decide +kernel
/-- Rows 141672 to 141679. -/
theorem rows045 : run test 141672 8 = true := by decide +kernel
/-- Rows 141680 to 141687. -/
theorem rows046 : run test 141680 8 = true := by decide +kernel
/-- Rows 141688 to 141695. -/
theorem rows047 : run test 141688 8 = true := by decide +kernel
/-- Rows 141696 to 141703. -/
theorem rows048 : run test 141696 8 = true := by decide +kernel
/-- Rows 141704 to 141711. -/
theorem rows049 : run test 141704 8 = true := by decide +kernel
/-- Rows 141712 to 141719. -/
theorem rows050 : run test 141712 8 = true := by decide +kernel
/-- Rows 141720 to 141727. -/
theorem rows051 : run test 141720 8 = true := by decide +kernel
/-- Rows 141728 to 141735. -/
theorem rows052 : run test 141728 8 = true := by decide +kernel
/-- Rows 141736 to 141743. -/
theorem rows053 : run test 141736 8 = true := by decide +kernel
/-- Rows 141744 to 141751. -/
theorem rows054 : run test 141744 8 = true := by decide +kernel
/-- Rows 141752 to 141759. -/
theorem rows055 : run test 141752 8 = true := by decide +kernel
/-- Rows 141760 to 141767. -/
theorem rows056 : run test 141760 8 = true := by decide +kernel
/-- Rows 141768 to 141775. -/
theorem rows057 : run test 141768 8 = true := by decide +kernel
/-- Rows 141776 to 141783. -/
theorem rows058 : run test 141776 8 = true := by decide +kernel
/-- Rows 141784 to 141791. -/
theorem rows059 : run test 141784 8 = true := by decide +kernel
/-- Rows 141792 to 141799. -/
theorem rows060 : run test 141792 8 = true := by decide +kernel
/-- Rows 141800 to 141807. -/
theorem rows061 : run test 141800 8 = true := by decide +kernel
/-- Rows 141808 to 141815. -/
theorem rows062 : run test 141808 8 = true := by decide +kernel
/-- Rows 141816 to 141823. -/
theorem rows063 : run test 141816 8 = true := by decide +kernel
/-- Rows 141824 to 141831. -/
theorem rows064 : run test 141824 8 = true := by decide +kernel
/-- Rows 141832 to 141839. -/
theorem rows065 : run test 141832 8 = true := by decide +kernel
/-- Rows 141840 to 141847. -/
theorem rows066 : run test 141840 8 = true := by decide +kernel
/-- Rows 141848 to 141855. -/
theorem rows067 : run test 141848 8 = true := by decide +kernel
/-- Rows 141856 to 141863. -/
theorem rows068 : run test 141856 8 = true := by decide +kernel
/-- Rows 141864 to 141871. -/
theorem rows069 : run test 141864 8 = true := by decide +kernel
/-- Rows 141872 to 141879. -/
theorem rows070 : run test 141872 8 = true := by decide +kernel
/-- Rows 141880 to 141887. -/
theorem rows071 : run test 141880 8 = true := by decide +kernel
/-- Rows 141888 to 141895. -/
theorem rows072 : run test 141888 8 = true := by decide +kernel
/-- Rows 141896 to 141903. -/
theorem rows073 : run test 141896 8 = true := by decide +kernel
/-- Rows 141904 to 141911. -/
theorem rows074 : run test 141904 8 = true := by decide +kernel
/-- Rows 141912 to 141919. -/
theorem rows075 : run test 141912 8 = true := by decide +kernel
/-- Rows 141920 to 141927. -/
theorem rows076 : run test 141920 8 = true := by decide +kernel
/-- Rows 141928 to 141935. -/
theorem rows077 : run test 141928 8 = true := by decide +kernel
/-- Rows 141936 to 141943. -/
theorem rows078 : run test 141936 8 = true := by decide +kernel
/-- Rows 141944 to 141951. -/
theorem rows079 : run test 141944 8 = true := by decide +kernel
/-- Rows 141952 to 141959. -/
theorem rows080 : run test 141952 8 = true := by decide +kernel
/-- Rows 141960 to 141967. -/
theorem rows081 : run test 141960 8 = true := by decide +kernel
/-- Rows 141968 to 141975. -/
theorem rows082 : run test 141968 8 = true := by decide +kernel
/-- Rows 141976 to 141983. -/
theorem rows083 : run test 141976 8 = true := by decide +kernel
/-- Rows 141984 to 141991. -/
theorem rows084 : run test 141984 8 = true := by decide +kernel
/-- Rows 141992 to 141999. -/
theorem rows085 : run test 141992 8 = true := by decide +kernel
/-- Rows 142000 to 142007. -/
theorem rows086 : run test 142000 8 = true := by decide +kernel
/-- Rows 142008 to 142015. -/
theorem rows087 : run test 142008 8 = true := by decide +kernel
/-- Rows 142016 to 142023. -/
theorem rows088 : run test 142016 8 = true := by decide +kernel
/-- Rows 142024 to 142031. -/
theorem rows089 : run test 142024 8 = true := by decide +kernel
/-- Rows 142032 to 142039. -/
theorem rows090 : run test 142032 8 = true := by decide +kernel
/-- Rows 142040 to 142047. -/
theorem rows091 : run test 142040 8 = true := by decide +kernel
/-- Rows 142048 to 142055. -/
theorem rows092 : run test 142048 8 = true := by decide +kernel
/-- Rows 142056 to 142063. -/
theorem rows093 : run test 142056 8 = true := by decide +kernel
/-- Rows 142064 to 142071. -/
theorem rows094 : run test 142064 8 = true := by decide +kernel
/-- Rows 142072 to 142079. -/
theorem rows095 : run test 142072 8 = true := by decide +kernel
/-- Rows 142080 to 142087. -/
theorem rows096 : run test 142080 8 = true := by decide +kernel
/-- Rows 142088 to 142095. -/
theorem rows097 : run test 142088 8 = true := by decide +kernel
/-- Rows 142096 to 142103. -/
theorem rows098 : run test 142096 8 = true := by decide +kernel
/-- Rows 142104 to 142111. -/
theorem rows099 : run test 142104 8 = true := by decide +kernel
/-- Rows 142112 to 142119. -/
theorem rows100 : run test 142112 8 = true := by decide +kernel
/-- Rows 142120 to 142127. -/
theorem rows101 : run test 142120 8 = true := by decide +kernel
/-- Rows 142128 to 142135. -/
theorem rows102 : run test 142128 8 = true := by decide +kernel
/-- Rows 142136 to 142143. -/
theorem rows103 : run test 142136 8 = true := by decide +kernel
/-- Rows 142144 to 142151. -/
theorem rows104 : run test 142144 8 = true := by decide +kernel
/-- Rows 142152 to 142159. -/
theorem rows105 : run test 142152 8 = true := by decide +kernel
/-- Rows 142160 to 142167. -/
theorem rows106 : run test 142160 8 = true := by decide +kernel
/-- Rows 142168 to 142175. -/
theorem rows107 : run test 142168 8 = true := by decide +kernel
/-- Rows 142176 to 142183. -/
theorem rows108 : run test 142176 8 = true := by decide +kernel
/-- Rows 142184 to 142191. -/
theorem rows109 : run test 142184 8 = true := by decide +kernel
/-- Rows 142192 to 142199. -/
theorem rows110 : run test 142192 8 = true := by decide +kernel
/-- Rows 142200 to 142207. -/
theorem rows111 : run test 142200 8 = true := by decide +kernel
/-- Rows 142208 to 142215. -/
theorem rows112 : run test 142208 8 = true := by decide +kernel
/-- Rows 142216 to 142223. -/
theorem rows113 : run test 142216 8 = true := by decide +kernel
/-- Rows 142224 to 142231. -/
theorem rows114 : run test 142224 8 = true := by decide +kernel
/-- Rows 142232 to 142239. -/
theorem rows115 : run test 142232 8 = true := by decide +kernel
/-- Rows 142240 to 142247. -/
theorem rows116 : run test 142240 8 = true := by decide +kernel
/-- Rows 142248 to 142255. -/
theorem rows117 : run test 142248 8 = true := by decide +kernel
/-- Rows 142256 to 142263. -/
theorem rows118 : run test 142256 8 = true := by decide +kernel
/-- Rows 142264 to 142271. -/
theorem rows119 : run test 142264 8 = true := by decide +kernel
/-- Rows 142272 to 142279. -/
theorem rows120 : run test 142272 8 = true := by decide +kernel
/-- Rows 142280 to 142287. -/
theorem rows121 : run test 142280 8 = true := by decide +kernel
/-- Rows 142288 to 142295. -/
theorem rows122 : run test 142288 8 = true := by decide +kernel
/-- Rows 142296 to 142303. -/
theorem rows123 : run test 142296 8 = true := by decide +kernel
/-- Rows 142304 to 142311. -/
theorem rows124 : run test 142304 8 = true := by decide +kernel
/-- Rows 142312 to 142319. -/
theorem rows125 : run test 142312 8 = true := by decide +kernel
/-- Rows 142320 to 142327. -/
theorem rows126 : run test 142320 8 = true := by decide +kernel
/-- Rows 142328 to 142335. -/
theorem rows127 : run test 142328 8 = true := by decide +kernel

/-- Rows 141312 to 141439 pass. -/
theorem upto0016 : Upto test 141312 128 :=
  Upto.nil (p := test) (a := 141312) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 141312 to 141567 pass. -/
theorem upto0032 : Upto test 141312 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 141312 to 141695 pass. -/
theorem upto0048 : Upto test 141312 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 141312 to 141823 pass. -/
theorem upto0064 : Upto test 141312 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 141312 to 141951 pass. -/
theorem upto0080 : Upto test 141312 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 141312 to 142079 pass. -/
theorem upto0096 : Upto test 141312 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 141312 to 142207 pass. -/
theorem upto0112 : Upto test 141312 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 141312 to 142335 pass. -/
theorem rows : Upto test 141312 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part138

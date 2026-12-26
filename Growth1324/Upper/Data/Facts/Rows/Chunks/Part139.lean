import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part052
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part104

/-! Rows 142336 to 143359 of the row test, window 139 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part139` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part139
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[334,429,430,504,547,548,555,556,557,558,559],[139],[41,53,63,68,69,
    70],[4107,4108,4109,4110,4111,4112,4113,4114,4115,4116,4117,4118,4119,4120,4121,4122,4123,4124,4125,6052,6053,
    6054,6055,6056,6057,6058,6059,6060,6061,6062,6063,6064,6065,6066,6067,6068,6069,6070,7295,7296,7297,7299,7300,
    7301,7302,7303,7304,7305,7306,7307,7308,7309,7310,7311,7312,7313,8038,8045,8052,8129,8130,8131,8132,8133,8134,
    8135,8136,8137,8138,8139,8140,8141,8142,8143,8144,8145,8146,8147,8148,8149],[69,70],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 548 (.fork 430 (.fork 429 (.fork 334 (.one 334 Edges.chunk00334) (.one 429
    Edges.chunk00429)) (.one 430 Edges.chunk00430)) (.fork 547 (.fork 504 (.one 504 Edges.chunk00504) (.one 547
    Edges.chunk00547)) (.one 548 Edges.chunk00548))) (.fork 557 (.fork 556 (.fork 555 (.one 555 Edges.chunk00555)
    (.one 556 Edges.chunk00556)) (.one 557 Edges.chunk00557)) (.fork 558 (.one 558 Edges.chunk00558) (.one 559
    Edges.chunk00559))))
  gauge := ChunkTree.get (.one 139 Gauges.chunk00139)
  start := ChunkTree.get (.fork 63 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 63 OutputStarts.chunk00063)) (.fork 69 (.fork 68 (.one 68
    OutputStarts.chunk00068) (.one 69 OutputStarts.chunk00069)) (.one 70 OutputStarts.chunk00070)))
  out := ChunkTree.get (.fork 7296 (.fork 6052 (.fork 4116 (.fork 4111 (.fork 4109 (.fork 4108 (.fork 4107 (.one 4107
    Outputs.chunk04107) (.one 4108 Outputs.chunk04108)) (.one 4109 Outputs.chunk04109)) (.fork 4110 (.one 4110
    Outputs.chunk04110) (.one 4111 Outputs.chunk04111))) (.fork 4114 (.fork 4113 (.fork 4112 (.one 4112
    Outputs.chunk04112) (.one 4113 Outputs.chunk04113)) (.one 4114 Outputs.chunk04114)) (.fork 4115 (.one 4115
    Outputs.chunk04115) (.one 4116 Outputs.chunk04116)))) (.fork 4121 (.fork 4119 (.fork 4118 (.fork 4117 (.one 4117
    Outputs.chunk04117) (.one 4118 Outputs.chunk04118)) (.one 4119 Outputs.chunk04119)) (.fork 4120 (.one 4120
    Outputs.chunk04120) (.one 4121 Outputs.chunk04121))) (.fork 4124 (.fork 4123 (.fork 4122 (.one 4122
    Outputs.chunk04122) (.one 4123 Outputs.chunk04123)) (.one 4124 Outputs.chunk04124)) (.fork 4125 (.one 4125
    Outputs.chunk04125) (.one 6052 Outputs.chunk06052))))) (.fork 6062 (.fork 6057 (.fork 6055 (.fork 6054
    (.fork 6053 (.one 6053 Outputs.chunk06053) (.one 6054 Outputs.chunk06054)) (.one 6055 Outputs.chunk06055))
    (.fork 6056 (.one 6056 Outputs.chunk06056) (.one 6057 Outputs.chunk06057))) (.fork 6060 (.fork 6059 (.fork 6058
    (.one 6058 Outputs.chunk06058) (.one 6059 Outputs.chunk06059)) (.one 6060 Outputs.chunk06060)) (.fork 6061
    (.one 6061 Outputs.chunk06061) (.one 6062 Outputs.chunk06062)))) (.fork 6067 (.fork 6065 (.fork 6064 (.fork 6063
    (.one 6063 Outputs.chunk06063) (.one 6064 Outputs.chunk06064)) (.one 6065 Outputs.chunk06065)) (.fork 6066
    (.one 6066 Outputs.chunk06066) (.one 6067 Outputs.chunk06067))) (.fork 6070 (.fork 6069 (.fork 6068 (.one 6068
    Outputs.chunk06068) (.one 6069 Outputs.chunk06069)) (.one 6070 Outputs.chunk06070)) (.fork 7295 (.one 7295
    Outputs.chunk07295) (.one 7296 Outputs.chunk07296)))))) (.fork 8129 (.fork 7307 (.fork 7302 (.fork 7300
    (.fork 7299 (.fork 7297 (.one 7297 Outputs.chunk07297) (.one 7299 Outputs.chunk07299)) (.one 7300
    Outputs.chunk07300)) (.fork 7301 (.one 7301 Outputs.chunk07301) (.one 7302 Outputs.chunk07302))) (.fork 7305
    (.fork 7304 (.fork 7303 (.one 7303 Outputs.chunk07303) (.one 7304 Outputs.chunk07304)) (.one 7305
    Outputs.chunk07305)) (.fork 7306 (.one 7306 Outputs.chunk07306) (.one 7307 Outputs.chunk07307)))) (.fork 7312
    (.fork 7310 (.fork 7309 (.fork 7308 (.one 7308 Outputs.chunk07308) (.one 7309 Outputs.chunk07309)) (.one 7310
    Outputs.chunk07310)) (.fork 7311 (.one 7311 Outputs.chunk07311) (.one 7312 Outputs.chunk07312))) (.fork 8045
    (.fork 8038 (.fork 7313 (.one 7313 Outputs.chunk07313) (.one 8038 Outputs.chunk08038)) (.one 8045
    Outputs.chunk08045)) (.fork 8052 (.one 8052 Outputs.chunk08052) (.one 8129 Outputs.chunk08129))))) (.fork 8139
    (.fork 8134 (.fork 8132 (.fork 8131 (.fork 8130 (.one 8130 Outputs.chunk08130) (.one 8131 Outputs.chunk08131))
    (.one 8132 Outputs.chunk08132)) (.fork 8133 (.one 8133 Outputs.chunk08133) (.one 8134 Outputs.chunk08134)))
    (.fork 8137 (.fork 8136 (.fork 8135 (.one 8135 Outputs.chunk08135) (.one 8136 Outputs.chunk08136)) (.one 8137
    Outputs.chunk08137)) (.fork 8138 (.one 8138 Outputs.chunk08138) (.one 8139 Outputs.chunk08139)))) (.fork 8144
    (.fork 8142 (.fork 8141 (.fork 8140 (.one 8140 Outputs.chunk08140) (.one 8141 Outputs.chunk08141)) (.one 8142
    Outputs.chunk08142)) (.fork 8143 (.one 8143 Outputs.chunk08143) (.one 8144 Outputs.chunk08144))) (.fork 8147
    (.fork 8146 (.fork 8145 (.one 8145 Outputs.chunk08145) (.one 8146 Outputs.chunk08146)) (.one 8147
    Outputs.chunk08147)) (.fork 8148 (.one 8148 Outputs.chunk08148) (.one 8149 Outputs.chunk08149)))))))
  cstart := ChunkTree.get (.fork 69 (.one 69 CopyStarts.chunk00069) (.one 70 CopyStarts.chunk00070))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 142336 to 142343. -/
theorem rows000 : run test 142336 8 = true := by decide +kernel
/-- Rows 142344 to 142351. -/
theorem rows001 : run test 142344 8 = true := by decide +kernel
/-- Rows 142352 to 142359. -/
theorem rows002 : run test 142352 8 = true := by decide +kernel
/-- Rows 142360 to 142367. -/
theorem rows003 : run test 142360 8 = true := by decide +kernel
/-- Rows 142368 to 142375. -/
theorem rows004 : run test 142368 8 = true := by decide +kernel
/-- Rows 142376 to 142383. -/
theorem rows005 : run test 142376 8 = true := by decide +kernel
/-- Rows 142384 to 142391. -/
theorem rows006 : run test 142384 8 = true := by decide +kernel
/-- Rows 142392 to 142399. -/
theorem rows007 : run test 142392 8 = true := by decide +kernel
/-- Rows 142400 to 142407. -/
theorem rows008 : run test 142400 8 = true := by decide +kernel
/-- Rows 142408 to 142415. -/
theorem rows009 : run test 142408 8 = true := by decide +kernel
/-- Rows 142416 to 142423. -/
theorem rows010 : run test 142416 8 = true := by decide +kernel
/-- Rows 142424 to 142431. -/
theorem rows011 : run test 142424 8 = true := by decide +kernel
/-- Rows 142432 to 142439. -/
theorem rows012 : run test 142432 8 = true := by decide +kernel
/-- Rows 142440 to 142447. -/
theorem rows013 : run test 142440 8 = true := by decide +kernel
/-- Rows 142448 to 142455. -/
theorem rows014 : run test 142448 8 = true := by decide +kernel
/-- Rows 142456 to 142463. -/
theorem rows015 : run test 142456 8 = true := by decide +kernel
/-- Rows 142464 to 142471. -/
theorem rows016 : run test 142464 8 = true := by decide +kernel
/-- Rows 142472 to 142479. -/
theorem rows017 : run test 142472 8 = true := by decide +kernel
/-- Rows 142480 to 142487. -/
theorem rows018 : run test 142480 8 = true := by decide +kernel
/-- Rows 142488 to 142495. -/
theorem rows019 : run test 142488 8 = true := by decide +kernel
/-- Rows 142496 to 142503. -/
theorem rows020 : run test 142496 8 = true := by decide +kernel
/-- Rows 142504 to 142511. -/
theorem rows021 : run test 142504 8 = true := by decide +kernel
/-- Rows 142512 to 142519. -/
theorem rows022 : run test 142512 8 = true := by decide +kernel
/-- Rows 142520 to 142527. -/
theorem rows023 : run test 142520 8 = true := by decide +kernel
/-- Rows 142528 to 142535. -/
theorem rows024 : run test 142528 8 = true := by decide +kernel
/-- Rows 142536 to 142543. -/
theorem rows025 : run test 142536 8 = true := by decide +kernel
/-- Rows 142544 to 142551. -/
theorem rows026 : run test 142544 8 = true := by decide +kernel
/-- Rows 142552 to 142559. -/
theorem rows027 : run test 142552 8 = true := by decide +kernel
/-- Rows 142560 to 142567. -/
theorem rows028 : run test 142560 8 = true := by decide +kernel
/-- Rows 142568 to 142575. -/
theorem rows029 : run test 142568 8 = true := by decide +kernel
/-- Rows 142576 to 142583. -/
theorem rows030 : run test 142576 8 = true := by decide +kernel
/-- Rows 142584 to 142591. -/
theorem rows031 : run test 142584 8 = true := by decide +kernel
/-- Rows 142592 to 142599. -/
theorem rows032 : run test 142592 8 = true := by decide +kernel
/-- Rows 142600 to 142607. -/
theorem rows033 : run test 142600 8 = true := by decide +kernel
/-- Rows 142608 to 142615. -/
theorem rows034 : run test 142608 8 = true := by decide +kernel
/-- Rows 142616 to 142623. -/
theorem rows035 : run test 142616 8 = true := by decide +kernel
/-- Rows 142624 to 142631. -/
theorem rows036 : run test 142624 8 = true := by decide +kernel
/-- Rows 142632 to 142639. -/
theorem rows037 : run test 142632 8 = true := by decide +kernel
/-- Rows 142640 to 142647. -/
theorem rows038 : run test 142640 8 = true := by decide +kernel
/-- Rows 142648 to 142655. -/
theorem rows039 : run test 142648 8 = true := by decide +kernel
/-- Rows 142656 to 142663. -/
theorem rows040 : run test 142656 8 = true := by decide +kernel
/-- Rows 142664 to 142671. -/
theorem rows041 : run test 142664 8 = true := by decide +kernel
/-- Rows 142672 to 142679. -/
theorem rows042 : run test 142672 8 = true := by decide +kernel
/-- Rows 142680 to 142687. -/
theorem rows043 : run test 142680 8 = true := by decide +kernel
/-- Rows 142688 to 142695. -/
theorem rows044 : run test 142688 8 = true := by decide +kernel
/-- Rows 142696 to 142703. -/
theorem rows045 : run test 142696 8 = true := by decide +kernel
/-- Rows 142704 to 142711. -/
theorem rows046 : run test 142704 8 = true := by decide +kernel
/-- Rows 142712 to 142719. -/
theorem rows047 : run test 142712 8 = true := by decide +kernel
/-- Rows 142720 to 142727. -/
theorem rows048 : run test 142720 8 = true := by decide +kernel
/-- Rows 142728 to 142735. -/
theorem rows049 : run test 142728 8 = true := by decide +kernel
/-- Rows 142736 to 142743. -/
theorem rows050 : run test 142736 8 = true := by decide +kernel
/-- Rows 142744 to 142751. -/
theorem rows051 : run test 142744 8 = true := by decide +kernel
/-- Rows 142752 to 142759. -/
theorem rows052 : run test 142752 8 = true := by decide +kernel
/-- Rows 142760 to 142767. -/
theorem rows053 : run test 142760 8 = true := by decide +kernel
/-- Rows 142768 to 142775. -/
theorem rows054 : run test 142768 8 = true := by decide +kernel
/-- Rows 142776 to 142783. -/
theorem rows055 : run test 142776 8 = true := by decide +kernel
/-- Rows 142784 to 142791. -/
theorem rows056 : run test 142784 8 = true := by decide +kernel
/-- Rows 142792 to 142799. -/
theorem rows057 : run test 142792 8 = true := by decide +kernel
/-- Rows 142800 to 142807. -/
theorem rows058 : run test 142800 8 = true := by decide +kernel
/-- Rows 142808 to 142815. -/
theorem rows059 : run test 142808 8 = true := by decide +kernel
/-- Rows 142816 to 142823. -/
theorem rows060 : run test 142816 8 = true := by decide +kernel
/-- Rows 142824 to 142831. -/
theorem rows061 : run test 142824 8 = true := by decide +kernel
/-- Rows 142832 to 142839. -/
theorem rows062 : run test 142832 8 = true := by decide +kernel
/-- Rows 142840 to 142847. -/
theorem rows063 : run test 142840 8 = true := by decide +kernel
/-- Rows 142848 to 142855. -/
theorem rows064 : run test 142848 8 = true := by decide +kernel
/-- Rows 142856 to 142863. -/
theorem rows065 : run test 142856 8 = true := by decide +kernel
/-- Rows 142864 to 142871. -/
theorem rows066 : run test 142864 8 = true := by decide +kernel
/-- Rows 142872 to 142879. -/
theorem rows067 : run test 142872 8 = true := by decide +kernel
/-- Rows 142880 to 142887. -/
theorem rows068 : run test 142880 8 = true := by decide +kernel
/-- Rows 142888 to 142895. -/
theorem rows069 : run test 142888 8 = true := by decide +kernel
/-- Rows 142896 to 142903. -/
theorem rows070 : run test 142896 8 = true := by decide +kernel
/-- Rows 142904 to 142911. -/
theorem rows071 : run test 142904 8 = true := by decide +kernel
/-- Rows 142912 to 142919. -/
theorem rows072 : run test 142912 8 = true := by decide +kernel
/-- Rows 142920 to 142927. -/
theorem rows073 : run test 142920 8 = true := by decide +kernel
/-- Rows 142928 to 142935. -/
theorem rows074 : run test 142928 8 = true := by decide +kernel
/-- Rows 142936 to 142943. -/
theorem rows075 : run test 142936 8 = true := by decide +kernel
/-- Rows 142944 to 142951. -/
theorem rows076 : run test 142944 8 = true := by decide +kernel
/-- Rows 142952 to 142959. -/
theorem rows077 : run test 142952 8 = true := by decide +kernel
/-- Rows 142960 to 142967. -/
theorem rows078 : run test 142960 8 = true := by decide +kernel
/-- Rows 142968 to 142975. -/
theorem rows079 : run test 142968 8 = true := by decide +kernel
/-- Rows 142976 to 142983. -/
theorem rows080 : run test 142976 8 = true := by decide +kernel
/-- Rows 142984 to 142991. -/
theorem rows081 : run test 142984 8 = true := by decide +kernel
/-- Rows 142992 to 142999. -/
theorem rows082 : run test 142992 8 = true := by decide +kernel
/-- Rows 143000 to 143007. -/
theorem rows083 : run test 143000 8 = true := by decide +kernel
/-- Rows 143008 to 143015. -/
theorem rows084 : run test 143008 8 = true := by decide +kernel
/-- Rows 143016 to 143023. -/
theorem rows085 : run test 143016 8 = true := by decide +kernel
/-- Rows 143024 to 143031. -/
theorem rows086 : run test 143024 8 = true := by decide +kernel
/-- Rows 143032 to 143039. -/
theorem rows087 : run test 143032 8 = true := by decide +kernel
/-- Rows 143040 to 143047. -/
theorem rows088 : run test 143040 8 = true := by decide +kernel
/-- Rows 143048 to 143055. -/
theorem rows089 : run test 143048 8 = true := by decide +kernel
/-- Rows 143056 to 143063. -/
theorem rows090 : run test 143056 8 = true := by decide +kernel
/-- Rows 143064 to 143071. -/
theorem rows091 : run test 143064 8 = true := by decide +kernel
/-- Rows 143072 to 143079. -/
theorem rows092 : run test 143072 8 = true := by decide +kernel
/-- Rows 143080 to 143087. -/
theorem rows093 : run test 143080 8 = true := by decide +kernel
/-- Rows 143088 to 143095. -/
theorem rows094 : run test 143088 8 = true := by decide +kernel
/-- Rows 143096 to 143103. -/
theorem rows095 : run test 143096 8 = true := by decide +kernel
/-- Rows 143104 to 143111. -/
theorem rows096 : run test 143104 8 = true := by decide +kernel
/-- Rows 143112 to 143119. -/
theorem rows097 : run test 143112 8 = true := by decide +kernel
/-- Rows 143120 to 143127. -/
theorem rows098 : run test 143120 8 = true := by decide +kernel
/-- Rows 143128 to 143135. -/
theorem rows099 : run test 143128 8 = true := by decide +kernel
/-- Rows 143136 to 143143. -/
theorem rows100 : run test 143136 8 = true := by decide +kernel
/-- Rows 143144 to 143151. -/
theorem rows101 : run test 143144 8 = true := by decide +kernel
/-- Rows 143152 to 143159. -/
theorem rows102 : run test 143152 8 = true := by decide +kernel
/-- Rows 143160 to 143167. -/
theorem rows103 : run test 143160 8 = true := by decide +kernel
/-- Rows 143168 to 143175. -/
theorem rows104 : run test 143168 8 = true := by decide +kernel
/-- Rows 143176 to 143183. -/
theorem rows105 : run test 143176 8 = true := by decide +kernel
/-- Rows 143184 to 143191. -/
theorem rows106 : run test 143184 8 = true := by decide +kernel
/-- Rows 143192 to 143199. -/
theorem rows107 : run test 143192 8 = true := by decide +kernel
/-- Rows 143200 to 143207. -/
theorem rows108 : run test 143200 8 = true := by decide +kernel
/-- Rows 143208 to 143215. -/
theorem rows109 : run test 143208 8 = true := by decide +kernel
/-- Rows 143216 to 143223. -/
theorem rows110 : run test 143216 8 = true := by decide +kernel
/-- Rows 143224 to 143231. -/
theorem rows111 : run test 143224 8 = true := by decide +kernel
/-- Rows 143232 to 143239. -/
theorem rows112 : run test 143232 8 = true := by decide +kernel
/-- Rows 143240 to 143247. -/
theorem rows113 : run test 143240 8 = true := by decide +kernel
/-- Rows 143248 to 143255. -/
theorem rows114 : run test 143248 8 = true := by decide +kernel
/-- Rows 143256 to 143263. -/
theorem rows115 : run test 143256 8 = true := by decide +kernel
/-- Rows 143264 to 143271. -/
theorem rows116 : run test 143264 8 = true := by decide +kernel
/-- Rows 143272 to 143279. -/
theorem rows117 : run test 143272 8 = true := by decide +kernel
/-- Rows 143280 to 143287. -/
theorem rows118 : run test 143280 8 = true := by decide +kernel
/-- Rows 143288 to 143295. -/
theorem rows119 : run test 143288 8 = true := by decide +kernel
/-- Rows 143296 to 143303. -/
theorem rows120 : run test 143296 8 = true := by decide +kernel
/-- Rows 143304 to 143311. -/
theorem rows121 : run test 143304 8 = true := by decide +kernel
/-- Rows 143312 to 143319. -/
theorem rows122 : run test 143312 8 = true := by decide +kernel
/-- Rows 143320 to 143327. -/
theorem rows123 : run test 143320 8 = true := by decide +kernel
/-- Rows 143328 to 143335. -/
theorem rows124 : run test 143328 8 = true := by decide +kernel
/-- Rows 143336 to 143343. -/
theorem rows125 : run test 143336 8 = true := by decide +kernel
/-- Rows 143344 to 143351. -/
theorem rows126 : run test 143344 8 = true := by decide +kernel
/-- Rows 143352 to 143359. -/
theorem rows127 : run test 143352 8 = true := by decide +kernel

/-- Rows 142336 to 142463 pass. -/
theorem upto0016 : Upto test 142336 128 :=
  Upto.nil (p := test) (a := 142336) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 142336 to 142591 pass. -/
theorem upto0032 : Upto test 142336 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 142336 to 142719 pass. -/
theorem upto0048 : Upto test 142336 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 142336 to 142847 pass. -/
theorem upto0064 : Upto test 142336 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 142336 to 142975 pass. -/
theorem upto0080 : Upto test 142336 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 142336 to 143103 pass. -/
theorem upto0096 : Upto test 142336 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 142336 to 143231 pass. -/
theorem upto0112 : Upto test 142336 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 142336 to 143359 pass. -/
theorem rows : Upto test 142336 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part139

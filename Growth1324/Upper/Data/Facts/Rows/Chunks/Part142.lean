import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part106

/-! Rows 145408 to 146431 of the row test, window 142 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part142` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part142
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[336,337,432,506,545,546,567,568,569,570,571],[142],[42,54,63,68,70,
    71],[4175,4176,4177,4178,4179,4180,4181,4182,4183,4184,4185,4186,4187,4188,4189,4190,4191,4192,4193,6110,6111,
    6112,6113,6114,6115,6116,6117,6118,6119,6120,6121,6122,6123,6124,6125,6126,6127,6128,7354,7355,7356,7357,7358,
    7359,7360,7361,7362,7363,7364,7365,7366,7367,7368,7369,7370,7371,7973,7981,8274,8275,8276,8277,8278,8279,8280,
    8281,8282,8283,8284,8285,8286,8287,8288,8289,8290],[71],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 546 (.fork 432 (.fork 337 (.fork 336 (.one 336 Edges.chunk00336) (.one 337
    Edges.chunk00337)) (.one 432 Edges.chunk00432)) (.fork 545 (.fork 506 (.one 506 Edges.chunk00506) (.one 545
    Edges.chunk00545)) (.one 546 Edges.chunk00546))) (.fork 569 (.fork 568 (.fork 567 (.one 567 Edges.chunk00567)
    (.one 568 Edges.chunk00568)) (.one 569 Edges.chunk00569)) (.fork 570 (.one 570 Edges.chunk00570) (.one 571
    Edges.chunk00571))))
  gauge := ChunkTree.get (.one 142 Gauges.chunk00142)
  start := ChunkTree.get (.fork 63 (.fork 54 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 54
    OutputStarts.chunk00054)) (.one 63 OutputStarts.chunk00063)) (.fork 70 (.fork 68 (.one 68
    OutputStarts.chunk00068) (.one 70 OutputStarts.chunk00070)) (.one 71 OutputStarts.chunk00071)))
  out := ChunkTree.get (.fork 6128 (.fork 4193 (.fork 4184 (.fork 4179 (.fork 4177 (.fork 4176 (.fork 4175 (.one 4175
    Outputs.chunk04175) (.one 4176 Outputs.chunk04176)) (.one 4177 Outputs.chunk04177)) (.fork 4178 (.one 4178
    Outputs.chunk04178) (.one 4179 Outputs.chunk04179))) (.fork 4182 (.fork 4181 (.fork 4180 (.one 4180
    Outputs.chunk04180) (.one 4181 Outputs.chunk04181)) (.one 4182 Outputs.chunk04182)) (.fork 4183 (.one 4183
    Outputs.chunk04183) (.one 4184 Outputs.chunk04184)))) (.fork 4189 (.fork 4187 (.fork 4186 (.fork 4185 (.one 4185
    Outputs.chunk04185) (.one 4186 Outputs.chunk04186)) (.one 4187 Outputs.chunk04187)) (.fork 4188 (.one 4188
    Outputs.chunk04188) (.one 4189 Outputs.chunk04189))) (.fork 4191 (.fork 4190 (.one 4190 Outputs.chunk04190)
    (.one 4191 Outputs.chunk04191)) (.fork 4192 (.one 4192 Outputs.chunk04192) (.one 4193 Outputs.chunk04193)))))
    (.fork 6119 (.fork 6114 (.fork 6112 (.fork 6111 (.fork 6110 (.one 6110 Outputs.chunk06110) (.one 6111
    Outputs.chunk06111)) (.one 6112 Outputs.chunk06112)) (.fork 6113 (.one 6113 Outputs.chunk06113) (.one 6114
    Outputs.chunk06114))) (.fork 6117 (.fork 6116 (.fork 6115 (.one 6115 Outputs.chunk06115) (.one 6116
    Outputs.chunk06116)) (.one 6117 Outputs.chunk06117)) (.fork 6118 (.one 6118 Outputs.chunk06118) (.one 6119
    Outputs.chunk06119)))) (.fork 6124 (.fork 6122 (.fork 6121 (.fork 6120 (.one 6120 Outputs.chunk06120) (.one 6121
    Outputs.chunk06121)) (.one 6122 Outputs.chunk06122)) (.fork 6123 (.one 6123 Outputs.chunk06123) (.one 6124
    Outputs.chunk06124))) (.fork 6126 (.fork 6125 (.one 6125 Outputs.chunk06125) (.one 6126 Outputs.chunk06126))
    (.fork 6127 (.one 6127 Outputs.chunk06127) (.one 6128 Outputs.chunk06128)))))) (.fork 7973 (.fork 7363
    (.fork 7358 (.fork 7356 (.fork 7355 (.fork 7354 (.one 7354 Outputs.chunk07354) (.one 7355 Outputs.chunk07355))
    (.one 7356 Outputs.chunk07356)) (.fork 7357 (.one 7357 Outputs.chunk07357) (.one 7358 Outputs.chunk07358)))
    (.fork 7361 (.fork 7360 (.fork 7359 (.one 7359 Outputs.chunk07359) (.one 7360 Outputs.chunk07360)) (.one 7361
    Outputs.chunk07361)) (.fork 7362 (.one 7362 Outputs.chunk07362) (.one 7363 Outputs.chunk07363)))) (.fork 7368
    (.fork 7366 (.fork 7365 (.fork 7364 (.one 7364 Outputs.chunk07364) (.one 7365 Outputs.chunk07365)) (.one 7366
    Outputs.chunk07366)) (.fork 7367 (.one 7367 Outputs.chunk07367) (.one 7368 Outputs.chunk07368))) (.fork 7370
    (.fork 7369 (.one 7369 Outputs.chunk07369) (.one 7370 Outputs.chunk07370)) (.fork 7371 (.one 7371
    Outputs.chunk07371) (.one 7973 Outputs.chunk07973))))) (.fork 8281 (.fork 8277 (.fork 8275 (.fork 8274
    (.fork 7981 (.one 7981 Outputs.chunk07981) (.one 8274 Outputs.chunk08274)) (.one 8275 Outputs.chunk08275))
    (.fork 8276 (.one 8276 Outputs.chunk08276) (.one 8277 Outputs.chunk08277))) (.fork 8279 (.fork 8278 (.one 8278
    Outputs.chunk08278) (.one 8279 Outputs.chunk08279)) (.fork 8280 (.one 8280 Outputs.chunk08280) (.one 8281
    Outputs.chunk08281)))) (.fork 8286 (.fork 8284 (.fork 8283 (.fork 8282 (.one 8282 Outputs.chunk08282) (.one 8283
    Outputs.chunk08283)) (.one 8284 Outputs.chunk08284)) (.fork 8285 (.one 8285 Outputs.chunk08285) (.one 8286
    Outputs.chunk08286))) (.fork 8288 (.fork 8287 (.one 8287 Outputs.chunk08287) (.one 8288 Outputs.chunk08288))
    (.fork 8289 (.one 8289 Outputs.chunk08289) (.one 8290 Outputs.chunk08290)))))))
  cstart := ChunkTree.get (.one 71 CopyStarts.chunk00071)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 145408 to 145415. -/
theorem rows000 : run test 145408 8 = true := by decide +kernel
/-- Rows 145416 to 145423. -/
theorem rows001 : run test 145416 8 = true := by decide +kernel
/-- Rows 145424 to 145431. -/
theorem rows002 : run test 145424 8 = true := by decide +kernel
/-- Rows 145432 to 145439. -/
theorem rows003 : run test 145432 8 = true := by decide +kernel
/-- Rows 145440 to 145447. -/
theorem rows004 : run test 145440 8 = true := by decide +kernel
/-- Rows 145448 to 145455. -/
theorem rows005 : run test 145448 8 = true := by decide +kernel
/-- Rows 145456 to 145463. -/
theorem rows006 : run test 145456 8 = true := by decide +kernel
/-- Rows 145464 to 145471. -/
theorem rows007 : run test 145464 8 = true := by decide +kernel
/-- Rows 145472 to 145479. -/
theorem rows008 : run test 145472 8 = true := by decide +kernel
/-- Rows 145480 to 145487. -/
theorem rows009 : run test 145480 8 = true := by decide +kernel
/-- Rows 145488 to 145495. -/
theorem rows010 : run test 145488 8 = true := by decide +kernel
/-- Rows 145496 to 145503. -/
theorem rows011 : run test 145496 8 = true := by decide +kernel
/-- Rows 145504 to 145511. -/
theorem rows012 : run test 145504 8 = true := by decide +kernel
/-- Rows 145512 to 145519. -/
theorem rows013 : run test 145512 8 = true := by decide +kernel
/-- Rows 145520 to 145527. -/
theorem rows014 : run test 145520 8 = true := by decide +kernel
/-- Rows 145528 to 145535. -/
theorem rows015 : run test 145528 8 = true := by decide +kernel
/-- Rows 145536 to 145543. -/
theorem rows016 : run test 145536 8 = true := by decide +kernel
/-- Rows 145544 to 145551. -/
theorem rows017 : run test 145544 8 = true := by decide +kernel
/-- Rows 145552 to 145559. -/
theorem rows018 : run test 145552 8 = true := by decide +kernel
/-- Rows 145560 to 145567. -/
theorem rows019 : run test 145560 8 = true := by decide +kernel
/-- Rows 145568 to 145575. -/
theorem rows020 : run test 145568 8 = true := by decide +kernel
/-- Rows 145576 to 145583. -/
theorem rows021 : run test 145576 8 = true := by decide +kernel
/-- Rows 145584 to 145591. -/
theorem rows022 : run test 145584 8 = true := by decide +kernel
/-- Rows 145592 to 145599. -/
theorem rows023 : run test 145592 8 = true := by decide +kernel
/-- Rows 145600 to 145607. -/
theorem rows024 : run test 145600 8 = true := by decide +kernel
/-- Rows 145608 to 145615. -/
theorem rows025 : run test 145608 8 = true := by decide +kernel
/-- Rows 145616 to 145623. -/
theorem rows026 : run test 145616 8 = true := by decide +kernel
/-- Rows 145624 to 145631. -/
theorem rows027 : run test 145624 8 = true := by decide +kernel
/-- Rows 145632 to 145639. -/
theorem rows028 : run test 145632 8 = true := by decide +kernel
/-- Rows 145640 to 145647. -/
theorem rows029 : run test 145640 8 = true := by decide +kernel
/-- Rows 145648 to 145655. -/
theorem rows030 : run test 145648 8 = true := by decide +kernel
/-- Rows 145656 to 145663. -/
theorem rows031 : run test 145656 8 = true := by decide +kernel
/-- Rows 145664 to 145671. -/
theorem rows032 : run test 145664 8 = true := by decide +kernel
/-- Rows 145672 to 145679. -/
theorem rows033 : run test 145672 8 = true := by decide +kernel
/-- Rows 145680 to 145687. -/
theorem rows034 : run test 145680 8 = true := by decide +kernel
/-- Rows 145688 to 145695. -/
theorem rows035 : run test 145688 8 = true := by decide +kernel
/-- Rows 145696 to 145703. -/
theorem rows036 : run test 145696 8 = true := by decide +kernel
/-- Rows 145704 to 145711. -/
theorem rows037 : run test 145704 8 = true := by decide +kernel
/-- Rows 145712 to 145719. -/
theorem rows038 : run test 145712 8 = true := by decide +kernel
/-- Rows 145720 to 145727. -/
theorem rows039 : run test 145720 8 = true := by decide +kernel
/-- Rows 145728 to 145735. -/
theorem rows040 : run test 145728 8 = true := by decide +kernel
/-- Rows 145736 to 145743. -/
theorem rows041 : run test 145736 8 = true := by decide +kernel
/-- Rows 145744 to 145751. -/
theorem rows042 : run test 145744 8 = true := by decide +kernel
/-- Rows 145752 to 145759. -/
theorem rows043 : run test 145752 8 = true := by decide +kernel
/-- Rows 145760 to 145767. -/
theorem rows044 : run test 145760 8 = true := by decide +kernel
/-- Rows 145768 to 145775. -/
theorem rows045 : run test 145768 8 = true := by decide +kernel
/-- Rows 145776 to 145783. -/
theorem rows046 : run test 145776 8 = true := by decide +kernel
/-- Rows 145784 to 145791. -/
theorem rows047 : run test 145784 8 = true := by decide +kernel
/-- Rows 145792 to 145799. -/
theorem rows048 : run test 145792 8 = true := by decide +kernel
/-- Rows 145800 to 145807. -/
theorem rows049 : run test 145800 8 = true := by decide +kernel
/-- Rows 145808 to 145815. -/
theorem rows050 : run test 145808 8 = true := by decide +kernel
/-- Rows 145816 to 145823. -/
theorem rows051 : run test 145816 8 = true := by decide +kernel
/-- Rows 145824 to 145831. -/
theorem rows052 : run test 145824 8 = true := by decide +kernel
/-- Rows 145832 to 145839. -/
theorem rows053 : run test 145832 8 = true := by decide +kernel
/-- Rows 145840 to 145847. -/
theorem rows054 : run test 145840 8 = true := by decide +kernel
/-- Rows 145848 to 145855. -/
theorem rows055 : run test 145848 8 = true := by decide +kernel
/-- Rows 145856 to 145863. -/
theorem rows056 : run test 145856 8 = true := by decide +kernel
/-- Rows 145864 to 145871. -/
theorem rows057 : run test 145864 8 = true := by decide +kernel
/-- Rows 145872 to 145879. -/
theorem rows058 : run test 145872 8 = true := by decide +kernel
/-- Rows 145880 to 145887. -/
theorem rows059 : run test 145880 8 = true := by decide +kernel
/-- Rows 145888 to 145895. -/
theorem rows060 : run test 145888 8 = true := by decide +kernel
/-- Rows 145896 to 145903. -/
theorem rows061 : run test 145896 8 = true := by decide +kernel
/-- Rows 145904 to 145911. -/
theorem rows062 : run test 145904 8 = true := by decide +kernel
/-- Rows 145912 to 145919. -/
theorem rows063 : run test 145912 8 = true := by decide +kernel
/-- Rows 145920 to 145927. -/
theorem rows064 : run test 145920 8 = true := by decide +kernel
/-- Rows 145928 to 145935. -/
theorem rows065 : run test 145928 8 = true := by decide +kernel
/-- Rows 145936 to 145943. -/
theorem rows066 : run test 145936 8 = true := by decide +kernel
/-- Rows 145944 to 145951. -/
theorem rows067 : run test 145944 8 = true := by decide +kernel
/-- Rows 145952 to 145959. -/
theorem rows068 : run test 145952 8 = true := by decide +kernel
/-- Rows 145960 to 145967. -/
theorem rows069 : run test 145960 8 = true := by decide +kernel
/-- Rows 145968 to 145975. -/
theorem rows070 : run test 145968 8 = true := by decide +kernel
/-- Rows 145976 to 145983. -/
theorem rows071 : run test 145976 8 = true := by decide +kernel
/-- Rows 145984 to 145991. -/
theorem rows072 : run test 145984 8 = true := by decide +kernel
/-- Rows 145992 to 145999. -/
theorem rows073 : run test 145992 8 = true := by decide +kernel
/-- Rows 146000 to 146007. -/
theorem rows074 : run test 146000 8 = true := by decide +kernel
/-- Rows 146008 to 146015. -/
theorem rows075 : run test 146008 8 = true := by decide +kernel
/-- Rows 146016 to 146023. -/
theorem rows076 : run test 146016 8 = true := by decide +kernel
/-- Rows 146024 to 146031. -/
theorem rows077 : run test 146024 8 = true := by decide +kernel
/-- Rows 146032 to 146039. -/
theorem rows078 : run test 146032 8 = true := by decide +kernel
/-- Rows 146040 to 146047. -/
theorem rows079 : run test 146040 8 = true := by decide +kernel
/-- Rows 146048 to 146055. -/
theorem rows080 : run test 146048 8 = true := by decide +kernel
/-- Rows 146056 to 146063. -/
theorem rows081 : run test 146056 8 = true := by decide +kernel
/-- Rows 146064 to 146071. -/
theorem rows082 : run test 146064 8 = true := by decide +kernel
/-- Rows 146072 to 146079. -/
theorem rows083 : run test 146072 8 = true := by decide +kernel
/-- Rows 146080 to 146087. -/
theorem rows084 : run test 146080 8 = true := by decide +kernel
/-- Rows 146088 to 146095. -/
theorem rows085 : run test 146088 8 = true := by decide +kernel
/-- Rows 146096 to 146103. -/
theorem rows086 : run test 146096 8 = true := by decide +kernel
/-- Rows 146104 to 146111. -/
theorem rows087 : run test 146104 8 = true := by decide +kernel
/-- Rows 146112 to 146119. -/
theorem rows088 : run test 146112 8 = true := by decide +kernel
/-- Rows 146120 to 146127. -/
theorem rows089 : run test 146120 8 = true := by decide +kernel
/-- Rows 146128 to 146135. -/
theorem rows090 : run test 146128 8 = true := by decide +kernel
/-- Rows 146136 to 146143. -/
theorem rows091 : run test 146136 8 = true := by decide +kernel
/-- Rows 146144 to 146151. -/
theorem rows092 : run test 146144 8 = true := by decide +kernel
/-- Rows 146152 to 146159. -/
theorem rows093 : run test 146152 8 = true := by decide +kernel
/-- Rows 146160 to 146167. -/
theorem rows094 : run test 146160 8 = true := by decide +kernel
/-- Rows 146168 to 146175. -/
theorem rows095 : run test 146168 8 = true := by decide +kernel
/-- Rows 146176 to 146183. -/
theorem rows096 : run test 146176 8 = true := by decide +kernel
/-- Rows 146184 to 146191. -/
theorem rows097 : run test 146184 8 = true := by decide +kernel
/-- Rows 146192 to 146199. -/
theorem rows098 : run test 146192 8 = true := by decide +kernel
/-- Rows 146200 to 146207. -/
theorem rows099 : run test 146200 8 = true := by decide +kernel
/-- Rows 146208 to 146215. -/
theorem rows100 : run test 146208 8 = true := by decide +kernel
/-- Rows 146216 to 146223. -/
theorem rows101 : run test 146216 8 = true := by decide +kernel
/-- Rows 146224 to 146231. -/
theorem rows102 : run test 146224 8 = true := by decide +kernel
/-- Rows 146232 to 146239. -/
theorem rows103 : run test 146232 8 = true := by decide +kernel
/-- Rows 146240 to 146247. -/
theorem rows104 : run test 146240 8 = true := by decide +kernel
/-- Rows 146248 to 146255. -/
theorem rows105 : run test 146248 8 = true := by decide +kernel
/-- Rows 146256 to 146263. -/
theorem rows106 : run test 146256 8 = true := by decide +kernel
/-- Rows 146264 to 146271. -/
theorem rows107 : run test 146264 8 = true := by decide +kernel
/-- Rows 146272 to 146279. -/
theorem rows108 : run test 146272 8 = true := by decide +kernel
/-- Rows 146280 to 146287. -/
theorem rows109 : run test 146280 8 = true := by decide +kernel
/-- Rows 146288 to 146295. -/
theorem rows110 : run test 146288 8 = true := by decide +kernel
/-- Rows 146296 to 146303. -/
theorem rows111 : run test 146296 8 = true := by decide +kernel
/-- Rows 146304 to 146311. -/
theorem rows112 : run test 146304 8 = true := by decide +kernel
/-- Rows 146312 to 146319. -/
theorem rows113 : run test 146312 8 = true := by decide +kernel
/-- Rows 146320 to 146327. -/
theorem rows114 : run test 146320 8 = true := by decide +kernel
/-- Rows 146328 to 146335. -/
theorem rows115 : run test 146328 8 = true := by decide +kernel
/-- Rows 146336 to 146343. -/
theorem rows116 : run test 146336 8 = true := by decide +kernel
/-- Rows 146344 to 146351. -/
theorem rows117 : run test 146344 8 = true := by decide +kernel
/-- Rows 146352 to 146359. -/
theorem rows118 : run test 146352 8 = true := by decide +kernel
/-- Rows 146360 to 146367. -/
theorem rows119 : run test 146360 8 = true := by decide +kernel
/-- Rows 146368 to 146375. -/
theorem rows120 : run test 146368 8 = true := by decide +kernel
/-- Rows 146376 to 146383. -/
theorem rows121 : run test 146376 8 = true := by decide +kernel
/-- Rows 146384 to 146391. -/
theorem rows122 : run test 146384 8 = true := by decide +kernel
/-- Rows 146392 to 146399. -/
theorem rows123 : run test 146392 8 = true := by decide +kernel
/-- Rows 146400 to 146407. -/
theorem rows124 : run test 146400 8 = true := by decide +kernel
/-- Rows 146408 to 146415. -/
theorem rows125 : run test 146408 8 = true := by decide +kernel
/-- Rows 146416 to 146423. -/
theorem rows126 : run test 146416 8 = true := by decide +kernel
/-- Rows 146424 to 146431. -/
theorem rows127 : run test 146424 8 = true := by decide +kernel

/-- Rows 145408 to 145535 pass. -/
theorem upto0016 : Upto test 145408 128 :=
  Upto.nil (p := test) (a := 145408) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 145408 to 145663 pass. -/
theorem upto0032 : Upto test 145408 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 145408 to 145791 pass. -/
theorem upto0048 : Upto test 145408 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 145408 to 145919 pass. -/
theorem upto0064 : Upto test 145408 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 145408 to 146047 pass. -/
theorem upto0080 : Upto test 145408 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 145408 to 146175 pass. -/
theorem upto0096 : Upto test 145408 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 145408 to 146303 pass. -/
theorem upto0112 : Upto test 145408 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 145408 to 146431 pass. -/
theorem rows : Upto test 145408 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part142

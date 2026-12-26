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
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part106

/-! Rows 144384 to 145407 of the row test, window 141 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part141` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part141
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[336,431,432,505,506,545,563,564,565,566,567],[141],[42,53,54,63,68,
    70,71],[4157,4158,4159,4160,4161,4162,4163,4164,4165,4166,4167,4168,4169,4170,4171,4172,4173,4174,4175,6091,6092,
    6093,6094,6095,6096,6097,6098,6099,6100,6101,6102,6103,6104,6105,6106,6107,6108,6109,7336,7337,7338,7339,7340,
    7341,7342,7343,7344,7345,7346,7347,7348,7349,7350,7351,7352,7353,7952,7959,7966,8218,8225,8232,8239,8240,8241,
    8242,8243,8244,8245,8246,8247,8248,8249,8250,8251,8252,8253,8254,8255,8256,8257,8258,8259,8260,8261,8262,8263,
    8264,8265,8266,8267,8268,8269,8270,8271,8272,8273,8274],[70,71],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 545 (.fork 432 (.fork 431 (.fork 336 (.one 336 Edges.chunk00336) (.one 431
    Edges.chunk00431)) (.one 432 Edges.chunk00432)) (.fork 506 (.fork 505 (.one 505 Edges.chunk00505) (.one 506
    Edges.chunk00506)) (.one 545 Edges.chunk00545))) (.fork 565 (.fork 564 (.fork 563 (.one 563 Edges.chunk00563)
    (.one 564 Edges.chunk00564)) (.one 565 Edges.chunk00565)) (.fork 566 (.one 566 Edges.chunk00566) (.one 567
    Edges.chunk00567))))
  gauge := ChunkTree.get (.one 141 Gauges.chunk00141)
  start := ChunkTree.get (.fork 63 (.fork 53 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 53
    OutputStarts.chunk00053)) (.fork 54 (.one 54 OutputStarts.chunk00054) (.one 63 OutputStarts.chunk00063)))
    (.fork 70 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 70 OutputStarts.chunk00070)) (.one 71
    OutputStarts.chunk00071)))
  out := ChunkTree.get (.fork 7346 (.fork 6096 (.fork 4169 (.fork 4163 (.fork 4160 (.fork 4158 (.fork 4157 (.one 4157
    Outputs.chunk04157) (.one 4158 Outputs.chunk04158)) (.fork 4159 (.one 4159 Outputs.chunk04159) (.one 4160
    Outputs.chunk04160))) (.fork 4162 (.fork 4161 (.one 4161 Outputs.chunk04161) (.one 4162 Outputs.chunk04162))
    (.one 4163 Outputs.chunk04163))) (.fork 4166 (.fork 4165 (.fork 4164 (.one 4164 Outputs.chunk04164) (.one 4165
    Outputs.chunk04165)) (.one 4166 Outputs.chunk04166)) (.fork 4168 (.fork 4167 (.one 4167 Outputs.chunk04167)
    (.one 4168 Outputs.chunk04168)) (.one 4169 Outputs.chunk04169)))) (.fork 4175 (.fork 4172 (.fork 4171 (.fork 4170
    (.one 4170 Outputs.chunk04170) (.one 4171 Outputs.chunk04171)) (.one 4172 Outputs.chunk04172)) (.fork 4174
    (.fork 4173 (.one 4173 Outputs.chunk04173) (.one 4174 Outputs.chunk04174)) (.one 4175 Outputs.chunk04175)))
    (.fork 6093 (.fork 6092 (.fork 6091 (.one 6091 Outputs.chunk06091) (.one 6092 Outputs.chunk06092)) (.one 6093
    Outputs.chunk06093)) (.fork 6095 (.fork 6094 (.one 6094 Outputs.chunk06094) (.one 6095 Outputs.chunk06095))
    (.one 6096 Outputs.chunk06096))))) (.fork 6108 (.fork 6102 (.fork 6099 (.fork 6098 (.fork 6097 (.one 6097
    Outputs.chunk06097) (.one 6098 Outputs.chunk06098)) (.one 6099 Outputs.chunk06099)) (.fork 6101 (.fork 6100
    (.one 6100 Outputs.chunk06100) (.one 6101 Outputs.chunk06101)) (.one 6102 Outputs.chunk06102))) (.fork 6105
    (.fork 6104 (.fork 6103 (.one 6103 Outputs.chunk06103) (.one 6104 Outputs.chunk06104)) (.one 6105
    Outputs.chunk06105)) (.fork 6107 (.fork 6106 (.one 6106 Outputs.chunk06106) (.one 6107 Outputs.chunk06107))
    (.one 6108 Outputs.chunk06108)))) (.fork 7340 (.fork 7337 (.fork 7336 (.fork 6109 (.one 6109 Outputs.chunk06109)
    (.one 7336 Outputs.chunk07336)) (.one 7337 Outputs.chunk07337)) (.fork 7339 (.fork 7338 (.one 7338
    Outputs.chunk07338) (.one 7339 Outputs.chunk07339)) (.one 7340 Outputs.chunk07340))) (.fork 7343 (.fork 7342
    (.fork 7341 (.one 7341 Outputs.chunk07341) (.one 7342 Outputs.chunk07342)) (.one 7343 Outputs.chunk07343))
    (.fork 7345 (.fork 7344 (.one 7344 Outputs.chunk07344) (.one 7345 Outputs.chunk07345)) (.one 7346
    Outputs.chunk07346)))))) (.fork 8250 (.fork 8232 (.fork 7353 (.fork 7350 (.fork 7348 (.fork 7347 (.one 7347
    Outputs.chunk07347) (.one 7348 Outputs.chunk07348)) (.fork 7349 (.one 7349 Outputs.chunk07349) (.one 7350
    Outputs.chunk07350))) (.fork 7352 (.fork 7351 (.one 7351 Outputs.chunk07351) (.one 7352 Outputs.chunk07352))
    (.one 7353 Outputs.chunk07353))) (.fork 7966 (.fork 7959 (.fork 7952 (.one 7952 Outputs.chunk07952) (.one 7959
    Outputs.chunk07959)) (.one 7966 Outputs.chunk07966)) (.fork 8225 (.fork 8218 (.one 8218 Outputs.chunk08218)
    (.one 8225 Outputs.chunk08225)) (.one 8232 Outputs.chunk08232)))) (.fork 8244 (.fork 8241 (.fork 8240 (.fork 8239
    (.one 8239 Outputs.chunk08239) (.one 8240 Outputs.chunk08240)) (.one 8241 Outputs.chunk08241)) (.fork 8243
    (.fork 8242 (.one 8242 Outputs.chunk08242) (.one 8243 Outputs.chunk08243)) (.one 8244 Outputs.chunk08244)))
    (.fork 8247 (.fork 8246 (.fork 8245 (.one 8245 Outputs.chunk08245) (.one 8246 Outputs.chunk08246)) (.one 8247
    Outputs.chunk08247)) (.fork 8249 (.fork 8248 (.one 8248 Outputs.chunk08248) (.one 8249 Outputs.chunk08249))
    (.one 8250 Outputs.chunk08250))))) (.fork 8262 (.fork 8256 (.fork 8253 (.fork 8252 (.fork 8251 (.one 8251
    Outputs.chunk08251) (.one 8252 Outputs.chunk08252)) (.one 8253 Outputs.chunk08253)) (.fork 8255 (.fork 8254
    (.one 8254 Outputs.chunk08254) (.one 8255 Outputs.chunk08255)) (.one 8256 Outputs.chunk08256))) (.fork 8259
    (.fork 8258 (.fork 8257 (.one 8257 Outputs.chunk08257) (.one 8258 Outputs.chunk08258)) (.one 8259
    Outputs.chunk08259)) (.fork 8261 (.fork 8260 (.one 8260 Outputs.chunk08260) (.one 8261 Outputs.chunk08261))
    (.one 8262 Outputs.chunk08262)))) (.fork 8268 (.fork 8265 (.fork 8264 (.fork 8263 (.one 8263 Outputs.chunk08263)
    (.one 8264 Outputs.chunk08264)) (.one 8265 Outputs.chunk08265)) (.fork 8267 (.fork 8266 (.one 8266
    Outputs.chunk08266) (.one 8267 Outputs.chunk08267)) (.one 8268 Outputs.chunk08268))) (.fork 8271 (.fork 8270
    (.fork 8269 (.one 8269 Outputs.chunk08269) (.one 8270 Outputs.chunk08270)) (.one 8271 Outputs.chunk08271))
    (.fork 8273 (.fork 8272 (.one 8272 Outputs.chunk08272) (.one 8273 Outputs.chunk08273)) (.one 8274
    Outputs.chunk08274)))))))
  cstart := ChunkTree.get (.fork 70 (.one 70 CopyStarts.chunk00070) (.one 71 CopyStarts.chunk00071))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 144384 to 144391. -/
theorem rows000 : run test 144384 8 = true := by decide +kernel
/-- Rows 144392 to 144399. -/
theorem rows001 : run test 144392 8 = true := by decide +kernel
/-- Rows 144400 to 144407. -/
theorem rows002 : run test 144400 8 = true := by decide +kernel
/-- Rows 144408 to 144415. -/
theorem rows003 : run test 144408 8 = true := by decide +kernel
/-- Rows 144416 to 144423. -/
theorem rows004 : run test 144416 8 = true := by decide +kernel
/-- Rows 144424 to 144431. -/
theorem rows005 : run test 144424 8 = true := by decide +kernel
/-- Rows 144432 to 144439. -/
theorem rows006 : run test 144432 8 = true := by decide +kernel
/-- Rows 144440 to 144447. -/
theorem rows007 : run test 144440 8 = true := by decide +kernel
/-- Rows 144448 to 144455. -/
theorem rows008 : run test 144448 8 = true := by decide +kernel
/-- Rows 144456 to 144463. -/
theorem rows009 : run test 144456 8 = true := by decide +kernel
/-- Rows 144464 to 144471. -/
theorem rows010 : run test 144464 8 = true := by decide +kernel
/-- Rows 144472 to 144479. -/
theorem rows011 : run test 144472 8 = true := by decide +kernel
/-- Rows 144480 to 144487. -/
theorem rows012 : run test 144480 8 = true := by decide +kernel
/-- Rows 144488 to 144495. -/
theorem rows013 : run test 144488 8 = true := by decide +kernel
/-- Rows 144496 to 144503. -/
theorem rows014 : run test 144496 8 = true := by decide +kernel
/-- Rows 144504 to 144511. -/
theorem rows015 : run test 144504 8 = true := by decide +kernel
/-- Rows 144512 to 144519. -/
theorem rows016 : run test 144512 8 = true := by decide +kernel
/-- Rows 144520 to 144527. -/
theorem rows017 : run test 144520 8 = true := by decide +kernel
/-- Rows 144528 to 144535. -/
theorem rows018 : run test 144528 8 = true := by decide +kernel
/-- Rows 144536 to 144543. -/
theorem rows019 : run test 144536 8 = true := by decide +kernel
/-- Rows 144544 to 144551. -/
theorem rows020 : run test 144544 8 = true := by decide +kernel
/-- Rows 144552 to 144559. -/
theorem rows021 : run test 144552 8 = true := by decide +kernel
/-- Rows 144560 to 144567. -/
theorem rows022 : run test 144560 8 = true := by decide +kernel
/-- Rows 144568 to 144575. -/
theorem rows023 : run test 144568 8 = true := by decide +kernel
/-- Rows 144576 to 144583. -/
theorem rows024 : run test 144576 8 = true := by decide +kernel
/-- Rows 144584 to 144591. -/
theorem rows025 : run test 144584 8 = true := by decide +kernel
/-- Rows 144592 to 144599. -/
theorem rows026 : run test 144592 8 = true := by decide +kernel
/-- Rows 144600 to 144607. -/
theorem rows027 : run test 144600 8 = true := by decide +kernel
/-- Rows 144608 to 144615. -/
theorem rows028 : run test 144608 8 = true := by decide +kernel
/-- Rows 144616 to 144623. -/
theorem rows029 : run test 144616 8 = true := by decide +kernel
/-- Rows 144624 to 144631. -/
theorem rows030 : run test 144624 8 = true := by decide +kernel
/-- Rows 144632 to 144639. -/
theorem rows031 : run test 144632 8 = true := by decide +kernel
/-- Rows 144640 to 144647. -/
theorem rows032 : run test 144640 8 = true := by decide +kernel
/-- Rows 144648 to 144655. -/
theorem rows033 : run test 144648 8 = true := by decide +kernel
/-- Rows 144656 to 144663. -/
theorem rows034 : run test 144656 8 = true := by decide +kernel
/-- Rows 144664 to 144671. -/
theorem rows035 : run test 144664 8 = true := by decide +kernel
/-- Rows 144672 to 144679. -/
theorem rows036 : run test 144672 8 = true := by decide +kernel
/-- Rows 144680 to 144687. -/
theorem rows037 : run test 144680 8 = true := by decide +kernel
/-- Rows 144688 to 144695. -/
theorem rows038 : run test 144688 8 = true := by decide +kernel
/-- Rows 144696 to 144703. -/
theorem rows039 : run test 144696 8 = true := by decide +kernel
/-- Rows 144704 to 144711. -/
theorem rows040 : run test 144704 8 = true := by decide +kernel
/-- Rows 144712 to 144719. -/
theorem rows041 : run test 144712 8 = true := by decide +kernel
/-- Rows 144720 to 144727. -/
theorem rows042 : run test 144720 8 = true := by decide +kernel
/-- Rows 144728 to 144735. -/
theorem rows043 : run test 144728 8 = true := by decide +kernel
/-- Rows 144736 to 144743. -/
theorem rows044 : run test 144736 8 = true := by decide +kernel
/-- Rows 144744 to 144751. -/
theorem rows045 : run test 144744 8 = true := by decide +kernel
/-- Rows 144752 to 144759. -/
theorem rows046 : run test 144752 8 = true := by decide +kernel
/-- Rows 144760 to 144767. -/
theorem rows047 : run test 144760 8 = true := by decide +kernel
/-- Rows 144768 to 144775. -/
theorem rows048 : run test 144768 8 = true := by decide +kernel
/-- Rows 144776 to 144783. -/
theorem rows049 : run test 144776 8 = true := by decide +kernel
/-- Rows 144784 to 144791. -/
theorem rows050 : run test 144784 8 = true := by decide +kernel
/-- Rows 144792 to 144799. -/
theorem rows051 : run test 144792 8 = true := by decide +kernel
/-- Rows 144800 to 144807. -/
theorem rows052 : run test 144800 8 = true := by decide +kernel
/-- Rows 144808 to 144815. -/
theorem rows053 : run test 144808 8 = true := by decide +kernel
/-- Rows 144816 to 144823. -/
theorem rows054 : run test 144816 8 = true := by decide +kernel
/-- Rows 144824 to 144831. -/
theorem rows055 : run test 144824 8 = true := by decide +kernel
/-- Rows 144832 to 144839. -/
theorem rows056 : run test 144832 8 = true := by decide +kernel
/-- Rows 144840 to 144847. -/
theorem rows057 : run test 144840 8 = true := by decide +kernel
/-- Rows 144848 to 144855. -/
theorem rows058 : run test 144848 8 = true := by decide +kernel
/-- Rows 144856 to 144863. -/
theorem rows059 : run test 144856 8 = true := by decide +kernel
/-- Rows 144864 to 144871. -/
theorem rows060 : run test 144864 8 = true := by decide +kernel
/-- Rows 144872 to 144879. -/
theorem rows061 : run test 144872 8 = true := by decide +kernel
/-- Rows 144880 to 144887. -/
theorem rows062 : run test 144880 8 = true := by decide +kernel
/-- Rows 144888 to 144895. -/
theorem rows063 : run test 144888 8 = true := by decide +kernel
/-- Rows 144896 to 144903. -/
theorem rows064 : run test 144896 8 = true := by decide +kernel
/-- Rows 144904 to 144911. -/
theorem rows065 : run test 144904 8 = true := by decide +kernel
/-- Rows 144912 to 144919. -/
theorem rows066 : run test 144912 8 = true := by decide +kernel
/-- Rows 144920 to 144927. -/
theorem rows067 : run test 144920 8 = true := by decide +kernel
/-- Rows 144928 to 144935. -/
theorem rows068 : run test 144928 8 = true := by decide +kernel
/-- Rows 144936 to 144943. -/
theorem rows069 : run test 144936 8 = true := by decide +kernel
/-- Rows 144944 to 144951. -/
theorem rows070 : run test 144944 8 = true := by decide +kernel
/-- Rows 144952 to 144959. -/
theorem rows071 : run test 144952 8 = true := by decide +kernel
/-- Rows 144960 to 144967. -/
theorem rows072 : run test 144960 8 = true := by decide +kernel
/-- Rows 144968 to 144975. -/
theorem rows073 : run test 144968 8 = true := by decide +kernel
/-- Rows 144976 to 144983. -/
theorem rows074 : run test 144976 8 = true := by decide +kernel
/-- Rows 144984 to 144991. -/
theorem rows075 : run test 144984 8 = true := by decide +kernel
/-- Rows 144992 to 144999. -/
theorem rows076 : run test 144992 8 = true := by decide +kernel
/-- Rows 145000 to 145007. -/
theorem rows077 : run test 145000 8 = true := by decide +kernel
/-- Rows 145008 to 145015. -/
theorem rows078 : run test 145008 8 = true := by decide +kernel
/-- Rows 145016 to 145023. -/
theorem rows079 : run test 145016 8 = true := by decide +kernel
/-- Rows 145024 to 145031. -/
theorem rows080 : run test 145024 8 = true := by decide +kernel
/-- Rows 145032 to 145039. -/
theorem rows081 : run test 145032 8 = true := by decide +kernel
/-- Rows 145040 to 145047. -/
theorem rows082 : run test 145040 8 = true := by decide +kernel
/-- Rows 145048 to 145055. -/
theorem rows083 : run test 145048 8 = true := by decide +kernel
/-- Rows 145056 to 145063. -/
theorem rows084 : run test 145056 8 = true := by decide +kernel
/-- Rows 145064 to 145071. -/
theorem rows085 : run test 145064 8 = true := by decide +kernel
/-- Rows 145072 to 145079. -/
theorem rows086 : run test 145072 8 = true := by decide +kernel
/-- Rows 145080 to 145087. -/
theorem rows087 : run test 145080 8 = true := by decide +kernel
/-- Rows 145088 to 145095. -/
theorem rows088 : run test 145088 8 = true := by decide +kernel
/-- Rows 145096 to 145103. -/
theorem rows089 : run test 145096 8 = true := by decide +kernel
/-- Rows 145104 to 145111. -/
theorem rows090 : run test 145104 8 = true := by decide +kernel
/-- Rows 145112 to 145119. -/
theorem rows091 : run test 145112 8 = true := by decide +kernel
/-- Rows 145120 to 145127. -/
theorem rows092 : run test 145120 8 = true := by decide +kernel
/-- Rows 145128 to 145135. -/
theorem rows093 : run test 145128 8 = true := by decide +kernel
/-- Rows 145136 to 145143. -/
theorem rows094 : run test 145136 8 = true := by decide +kernel
/-- Rows 145144 to 145151. -/
theorem rows095 : run test 145144 8 = true := by decide +kernel
/-- Rows 145152 to 145159. -/
theorem rows096 : run test 145152 8 = true := by decide +kernel
/-- Rows 145160 to 145167. -/
theorem rows097 : run test 145160 8 = true := by decide +kernel
/-- Rows 145168 to 145175. -/
theorem rows098 : run test 145168 8 = true := by decide +kernel
/-- Rows 145176 to 145183. -/
theorem rows099 : run test 145176 8 = true := by decide +kernel
/-- Rows 145184 to 145191. -/
theorem rows100 : run test 145184 8 = true := by decide +kernel
/-- Rows 145192 to 145199. -/
theorem rows101 : run test 145192 8 = true := by decide +kernel
/-- Rows 145200 to 145207. -/
theorem rows102 : run test 145200 8 = true := by decide +kernel
/-- Rows 145208 to 145215. -/
theorem rows103 : run test 145208 8 = true := by decide +kernel
/-- Rows 145216 to 145223. -/
theorem rows104 : run test 145216 8 = true := by decide +kernel
/-- Rows 145224 to 145231. -/
theorem rows105 : run test 145224 8 = true := by decide +kernel
/-- Rows 145232 to 145239. -/
theorem rows106 : run test 145232 8 = true := by decide +kernel
/-- Rows 145240 to 145247. -/
theorem rows107 : run test 145240 8 = true := by decide +kernel
/-- Rows 145248 to 145255. -/
theorem rows108 : run test 145248 8 = true := by decide +kernel
/-- Rows 145256 to 145263. -/
theorem rows109 : run test 145256 8 = true := by decide +kernel
/-- Rows 145264 to 145271. -/
theorem rows110 : run test 145264 8 = true := by decide +kernel
/-- Rows 145272 to 145279. -/
theorem rows111 : run test 145272 8 = true := by decide +kernel
/-- Rows 145280 to 145287. -/
theorem rows112 : run test 145280 8 = true := by decide +kernel
/-- Rows 145288 to 145295. -/
theorem rows113 : run test 145288 8 = true := by decide +kernel
/-- Rows 145296 to 145303. -/
theorem rows114 : run test 145296 8 = true := by decide +kernel
/-- Rows 145304 to 145311. -/
theorem rows115 : run test 145304 8 = true := by decide +kernel
/-- Rows 145312 to 145319. -/
theorem rows116 : run test 145312 8 = true := by decide +kernel
/-- Rows 145320 to 145327. -/
theorem rows117 : run test 145320 8 = true := by decide +kernel
/-- Rows 145328 to 145335. -/
theorem rows118 : run test 145328 8 = true := by decide +kernel
/-- Rows 145336 to 145343. -/
theorem rows119 : run test 145336 8 = true := by decide +kernel
/-- Rows 145344 to 145351. -/
theorem rows120 : run test 145344 8 = true := by decide +kernel
/-- Rows 145352 to 145359. -/
theorem rows121 : run test 145352 8 = true := by decide +kernel
/-- Rows 145360 to 145367. -/
theorem rows122 : run test 145360 8 = true := by decide +kernel
/-- Rows 145368 to 145375. -/
theorem rows123 : run test 145368 8 = true := by decide +kernel
/-- Rows 145376 to 145383. -/
theorem rows124 : run test 145376 8 = true := by decide +kernel
/-- Rows 145384 to 145391. -/
theorem rows125 : run test 145384 8 = true := by decide +kernel
/-- Rows 145392 to 145399. -/
theorem rows126 : run test 145392 8 = true := by decide +kernel
/-- Rows 145400 to 145407. -/
theorem rows127 : run test 145400 8 = true := by decide +kernel

/-- Rows 144384 to 144511 pass. -/
theorem upto0016 : Upto test 144384 128 :=
  Upto.nil (p := test) (a := 144384) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 144384 to 144639 pass. -/
theorem upto0032 : Upto test 144384 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 144384 to 144767 pass. -/
theorem upto0048 : Upto test 144384 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 144384 to 144895 pass. -/
theorem upto0064 : Upto test 144384 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 144384 to 145023 pass. -/
theorem upto0080 : Upto test 144384 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 144384 to 145151 pass. -/
theorem upto0096 : Upto test 144384 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 144384 to 145279 pass. -/
theorem upto0112 : Upto test 144384 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 144384 to 145407 pass. -/
theorem rows : Upto test 144384 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part141

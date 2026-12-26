import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part109
import Growth1324.Upper.Data.Rows.Outputs.Part110
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part137

/-! Rows 205824 to 206847 of the row test, window 201 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part201` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part201
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[548,549,550,562,611,612,613,746,748,755,780,782,789,800,802,803,804,
    805,806,807],[201],[68,70,76,93,94,97,98,100,101],[8060,8061,8062,8063,8064,8065,8066,8067,8068,8069,8070,8071,
    8072,8073,8074,8075,8076,8077,8078,8079,8080,8081,8082,8083,8084,8085,8086,8087,8088,8089,8090,8091,8092,8093,
    8094,8095,8096,8097,8098,8099,8100,8101,8102,8103,8104,8105,8106,8107,8108,8109,8200,8201,8202,8203,8204,8205,
    8206,8207,8208,8209,8210,8536,8537,8538,8539,8540,8541,8542,8543,8544,8545,8546,8547,8548,8549,8550,8551,8552,
    8553,8554,8555,8556,8557,8558,8559,8560,8561,8562,8563,8564,8565,8566,8567,8568,8569,8570,8571,8572,8573,8574,
    8575,8576,8577,8578,8579,8580,8581,8582,8583,8584,8585,8586,8587,8588,8589,8590,8591,8592,8593,8594,8595,8596,
    8597,8598,8599,8600,8601,8602,8603,10158,10159,10160,10161,10162,10163,10164,10165,10178,10179,10226,10227,10228,
    10229,10230,10231,10232,10233,10234,10235,10547,10548,10549,10550,10551,10564,10565,10613,10615,10616,10617,10618,
    10619,10620,10621,10709,10723,10724,10725,10726,10727,10728,10729,10730,10731,10732,10733,10734,10735,10736,10737,
    10738,10739,10740,10741,10742,10743,10744,10745,10746,10747,10748,10749,10750,10751,10752,10753,10754,10755,
    10756],[76,94,97,98,100,101],[586,587,588,723,724,745,748],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 755 (.fork 611 (.fork 550 (.fork 549 (.fork 548 (.one 548 Edges.chunk00548) (.one 549
    Edges.chunk00549)) (.one 550 Edges.chunk00550)) (.fork 562 (.one 562 Edges.chunk00562) (.one 611
    Edges.chunk00611))) (.fork 746 (.fork 613 (.fork 612 (.one 612 Edges.chunk00612) (.one 613 Edges.chunk00613))
    (.one 746 Edges.chunk00746)) (.fork 748 (.one 748 Edges.chunk00748) (.one 755 Edges.chunk00755)))) (.fork 802
    (.fork 789 (.fork 782 (.fork 780 (.one 780 Edges.chunk00780) (.one 782 Edges.chunk00782)) (.one 789
    Edges.chunk00789)) (.fork 800 (.one 800 Edges.chunk00800) (.one 802 Edges.chunk00802))) (.fork 805 (.fork 804
    (.fork 803 (.one 803 Edges.chunk00803) (.one 804 Edges.chunk00804)) (.one 805 Edges.chunk00805)) (.fork 806
    (.one 806 Edges.chunk00806) (.one 807 Edges.chunk00807)))))
  gauge := ChunkTree.get (.one 201 Gauges.chunk00201)
  start := ChunkTree.get (.fork 94 (.fork 76 (.fork 70 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 70
    OutputStarts.chunk00070)) (.one 76 OutputStarts.chunk00076)) (.fork 93 (.one 93 OutputStarts.chunk00093) (.one 94
    OutputStarts.chunk00094))) (.fork 98 (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98
    OutputStarts.chunk00098)) (.fork 100 (.one 100 OutputStarts.chunk00100) (.one 101 OutputStarts.chunk00101))))
  out := ChunkTree.get (.fork 8574 (.fork 8109 (.fork 8084 (.fork 8072 (.fork 8066 (.fork 8063 (.fork 8061
    (.fork 8060 (.one 8060 Outputs.chunk08060) (.one 8061 Outputs.chunk08061)) (.fork 8062 (.one 8062
    Outputs.chunk08062) (.one 8063 Outputs.chunk08063))) (.fork 8065 (.fork 8064 (.one 8064 Outputs.chunk08064)
    (.one 8065 Outputs.chunk08065)) (.one 8066 Outputs.chunk08066))) (.fork 8069 (.fork 8068 (.fork 8067 (.one 8067
    Outputs.chunk08067) (.one 8068 Outputs.chunk08068)) (.one 8069 Outputs.chunk08069)) (.fork 8071 (.fork 8070
    (.one 8070 Outputs.chunk08070) (.one 8071 Outputs.chunk08071)) (.one 8072 Outputs.chunk08072)))) (.fork 8078
    (.fork 8075 (.fork 8074 (.fork 8073 (.one 8073 Outputs.chunk08073) (.one 8074 Outputs.chunk08074)) (.one 8075
    Outputs.chunk08075)) (.fork 8077 (.fork 8076 (.one 8076 Outputs.chunk08076) (.one 8077 Outputs.chunk08077))
    (.one 8078 Outputs.chunk08078))) (.fork 8081 (.fork 8080 (.fork 8079 (.one 8079 Outputs.chunk08079) (.one 8080
    Outputs.chunk08080)) (.one 8081 Outputs.chunk08081)) (.fork 8083 (.fork 8082 (.one 8082 Outputs.chunk08082)
    (.one 8083 Outputs.chunk08083)) (.one 8084 Outputs.chunk08084))))) (.fork 8097 (.fork 8091 (.fork 8088
    (.fork 8086 (.fork 8085 (.one 8085 Outputs.chunk08085) (.one 8086 Outputs.chunk08086)) (.fork 8087 (.one 8087
    Outputs.chunk08087) (.one 8088 Outputs.chunk08088))) (.fork 8090 (.fork 8089 (.one 8089 Outputs.chunk08089)
    (.one 8090 Outputs.chunk08090)) (.one 8091 Outputs.chunk08091))) (.fork 8094 (.fork 8093 (.fork 8092 (.one 8092
    Outputs.chunk08092) (.one 8093 Outputs.chunk08093)) (.one 8094 Outputs.chunk08094)) (.fork 8096 (.fork 8095
    (.one 8095 Outputs.chunk08095) (.one 8096 Outputs.chunk08096)) (.one 8097 Outputs.chunk08097)))) (.fork 8103
    (.fork 8100 (.fork 8099 (.fork 8098 (.one 8098 Outputs.chunk08098) (.one 8099 Outputs.chunk08099)) (.one 8100
    Outputs.chunk08100)) (.fork 8102 (.fork 8101 (.one 8101 Outputs.chunk08101) (.one 8102 Outputs.chunk08102))
    (.one 8103 Outputs.chunk08103))) (.fork 8106 (.fork 8105 (.fork 8104 (.one 8104 Outputs.chunk08104) (.one 8105
    Outputs.chunk08105)) (.one 8106 Outputs.chunk08106)) (.fork 8108 (.fork 8107 (.one 8107 Outputs.chunk08107)
    (.one 8108 Outputs.chunk08108)) (.one 8109 Outputs.chunk08109)))))) (.fork 8549 (.fork 8537 (.fork 8206
    (.fork 8203 (.fork 8201 (.fork 8200 (.one 8200 Outputs.chunk08200) (.one 8201 Outputs.chunk08201)) (.fork 8202
    (.one 8202 Outputs.chunk08202) (.one 8203 Outputs.chunk08203))) (.fork 8205 (.fork 8204 (.one 8204
    Outputs.chunk08204) (.one 8205 Outputs.chunk08205)) (.one 8206 Outputs.chunk08206))) (.fork 8209 (.fork 8208
    (.fork 8207 (.one 8207 Outputs.chunk08207) (.one 8208 Outputs.chunk08208)) (.one 8209 Outputs.chunk08209))
    (.fork 8536 (.fork 8210 (.one 8210 Outputs.chunk08210) (.one 8536 Outputs.chunk08536)) (.one 8537
    Outputs.chunk08537)))) (.fork 8543 (.fork 8540 (.fork 8539 (.fork 8538 (.one 8538 Outputs.chunk08538) (.one 8539
    Outputs.chunk08539)) (.one 8540 Outputs.chunk08540)) (.fork 8542 (.fork 8541 (.one 8541 Outputs.chunk08541)
    (.one 8542 Outputs.chunk08542)) (.one 8543 Outputs.chunk08543))) (.fork 8546 (.fork 8545 (.fork 8544 (.one 8544
    Outputs.chunk08544) (.one 8545 Outputs.chunk08545)) (.one 8546 Outputs.chunk08546)) (.fork 8548 (.fork 8547
    (.one 8547 Outputs.chunk08547) (.one 8548 Outputs.chunk08548)) (.one 8549 Outputs.chunk08549))))) (.fork 8562
    (.fork 8556 (.fork 8553 (.fork 8551 (.fork 8550 (.one 8550 Outputs.chunk08550) (.one 8551 Outputs.chunk08551))
    (.fork 8552 (.one 8552 Outputs.chunk08552) (.one 8553 Outputs.chunk08553))) (.fork 8555 (.fork 8554 (.one 8554
    Outputs.chunk08554) (.one 8555 Outputs.chunk08555)) (.one 8556 Outputs.chunk08556))) (.fork 8559 (.fork 8558
    (.fork 8557 (.one 8557 Outputs.chunk08557) (.one 8558 Outputs.chunk08558)) (.one 8559 Outputs.chunk08559))
    (.fork 8561 (.fork 8560 (.one 8560 Outputs.chunk08560) (.one 8561 Outputs.chunk08561)) (.one 8562
    Outputs.chunk08562)))) (.fork 8568 (.fork 8565 (.fork 8564 (.fork 8563 (.one 8563 Outputs.chunk08563) (.one 8564
    Outputs.chunk08564)) (.one 8565 Outputs.chunk08565)) (.fork 8567 (.fork 8566 (.one 8566 Outputs.chunk08566)
    (.one 8567 Outputs.chunk08567)) (.one 8568 Outputs.chunk08568))) (.fork 8571 (.fork 8570 (.fork 8569 (.one 8569
    Outputs.chunk08569) (.one 8570 Outputs.chunk08570)) (.one 8571 Outputs.chunk08571)) (.fork 8573 (.fork 8572
    (.one 8572 Outputs.chunk08572) (.one 8573 Outputs.chunk08573)) (.one 8574 Outputs.chunk08574))))))) (.fork 10547
    (.fork 8599 (.fork 8587 (.fork 8581 (.fork 8578 (.fork 8576 (.fork 8575 (.one 8575 Outputs.chunk08575) (.one 8576
    Outputs.chunk08576)) (.fork 8577 (.one 8577 Outputs.chunk08577) (.one 8578 Outputs.chunk08578))) (.fork 8580
    (.fork 8579 (.one 8579 Outputs.chunk08579) (.one 8580 Outputs.chunk08580)) (.one 8581 Outputs.chunk08581)))
    (.fork 8584 (.fork 8583 (.fork 8582 (.one 8582 Outputs.chunk08582) (.one 8583 Outputs.chunk08583)) (.one 8584
    Outputs.chunk08584)) (.fork 8586 (.fork 8585 (.one 8585 Outputs.chunk08585) (.one 8586 Outputs.chunk08586))
    (.one 8587 Outputs.chunk08587)))) (.fork 8593 (.fork 8590 (.fork 8589 (.fork 8588 (.one 8588 Outputs.chunk08588)
    (.one 8589 Outputs.chunk08589)) (.one 8590 Outputs.chunk08590)) (.fork 8592 (.fork 8591 (.one 8591
    Outputs.chunk08591) (.one 8592 Outputs.chunk08592)) (.one 8593 Outputs.chunk08593))) (.fork 8596 (.fork 8595
    (.fork 8594 (.one 8594 Outputs.chunk08594) (.one 8595 Outputs.chunk08595)) (.one 8596 Outputs.chunk08596))
    (.fork 8598 (.fork 8597 (.one 8597 Outputs.chunk08597) (.one 8598 Outputs.chunk08598)) (.one 8599
    Outputs.chunk08599))))) (.fork 10178 (.fork 10160 (.fork 8603 (.fork 8601 (.fork 8600 (.one 8600
    Outputs.chunk08600) (.one 8601 Outputs.chunk08601)) (.fork 8602 (.one 8602 Outputs.chunk08602) (.one 8603
    Outputs.chunk08603))) (.fork 10159 (.fork 10158 (.one 10158 Outputs.chunk10158) (.one 10159 Outputs.chunk10159))
    (.one 10160 Outputs.chunk10160))) (.fork 10163 (.fork 10162 (.fork 10161 (.one 10161 Outputs.chunk10161)
    (.one 10162 Outputs.chunk10162)) (.one 10163 Outputs.chunk10163)) (.fork 10165 (.fork 10164 (.one 10164
    Outputs.chunk10164) (.one 10165 Outputs.chunk10165)) (.one 10178 Outputs.chunk10178)))) (.fork 10230 (.fork 10227
    (.fork 10226 (.fork 10179 (.one 10179 Outputs.chunk10179) (.one 10226 Outputs.chunk10226)) (.one 10227
    Outputs.chunk10227)) (.fork 10229 (.fork 10228 (.one 10228 Outputs.chunk10228) (.one 10229 Outputs.chunk10229))
    (.one 10230 Outputs.chunk10230))) (.fork 10233 (.fork 10232 (.fork 10231 (.one 10231 Outputs.chunk10231)
    (.one 10232 Outputs.chunk10232)) (.one 10233 Outputs.chunk10233)) (.fork 10235 (.fork 10234 (.one 10234
    Outputs.chunk10234) (.one 10235 Outputs.chunk10235)) (.one 10547 Outputs.chunk10547)))))) (.fork 10732
    (.fork 10620 (.fork 10613 (.fork 10551 (.fork 10549 (.fork 10548 (.one 10548 Outputs.chunk10548) (.one 10549
    Outputs.chunk10549)) (.fork 10550 (.one 10550 Outputs.chunk10550) (.one 10551 Outputs.chunk10551))) (.fork 10565
    (.fork 10564 (.one 10564 Outputs.chunk10564) (.one 10565 Outputs.chunk10565)) (.one 10613 Outputs.chunk10613)))
    (.fork 10617 (.fork 10616 (.fork 10615 (.one 10615 Outputs.chunk10615) (.one 10616 Outputs.chunk10616))
    (.one 10617 Outputs.chunk10617)) (.fork 10619 (.fork 10618 (.one 10618 Outputs.chunk10618) (.one 10619
    Outputs.chunk10619)) (.one 10620 Outputs.chunk10620)))) (.fork 10726 (.fork 10723 (.fork 10709 (.fork 10621
    (.one 10621 Outputs.chunk10621) (.one 10709 Outputs.chunk10709)) (.one 10723 Outputs.chunk10723)) (.fork 10725
    (.fork 10724 (.one 10724 Outputs.chunk10724) (.one 10725 Outputs.chunk10725)) (.one 10726 Outputs.chunk10726)))
    (.fork 10729 (.fork 10728 (.fork 10727 (.one 10727 Outputs.chunk10727) (.one 10728 Outputs.chunk10728))
    (.one 10729 Outputs.chunk10729)) (.fork 10731 (.fork 10730 (.one 10730 Outputs.chunk10730) (.one 10731
    Outputs.chunk10731)) (.one 10732 Outputs.chunk10732))))) (.fork 10744 (.fork 10738 (.fork 10735 (.fork 10734
    (.fork 10733 (.one 10733 Outputs.chunk10733) (.one 10734 Outputs.chunk10734)) (.one 10735 Outputs.chunk10735))
    (.fork 10737 (.fork 10736 (.one 10736 Outputs.chunk10736) (.one 10737 Outputs.chunk10737)) (.one 10738
    Outputs.chunk10738))) (.fork 10741 (.fork 10740 (.fork 10739 (.one 10739 Outputs.chunk10739) (.one 10740
    Outputs.chunk10740)) (.one 10741 Outputs.chunk10741)) (.fork 10743 (.fork 10742 (.one 10742 Outputs.chunk10742)
    (.one 10743 Outputs.chunk10743)) (.one 10744 Outputs.chunk10744)))) (.fork 10750 (.fork 10747 (.fork 10746
    (.fork 10745 (.one 10745 Outputs.chunk10745) (.one 10746 Outputs.chunk10746)) (.one 10747 Outputs.chunk10747))
    (.fork 10749 (.fork 10748 (.one 10748 Outputs.chunk10748) (.one 10749 Outputs.chunk10749)) (.one 10750
    Outputs.chunk10750))) (.fork 10753 (.fork 10752 (.fork 10751 (.one 10751 Outputs.chunk10751) (.one 10752
    Outputs.chunk10752)) (.one 10753 Outputs.chunk10753)) (.fork 10755 (.fork 10754 (.one 10754 Outputs.chunk10754)
    (.one 10755 Outputs.chunk10755)) (.one 10756 Outputs.chunk10756))))))))
  cstart := ChunkTree.get (.fork 97 (.fork 94 (.fork 76 (.one 76 CopyStarts.chunk00076) (.one 94
    CopyStarts.chunk00094)) (.one 97 CopyStarts.chunk00097)) (.fork 100 (.fork 98 (.one 98 CopyStarts.chunk00098)
    (.one 100 CopyStarts.chunk00100)) (.one 101 CopyStarts.chunk00101)))
  copy := ChunkTree.get (.fork 723 (.fork 587 (.fork 586 (.one 586 Copies.chunk00586) (.one 587 Copies.chunk00587))
    (.fork 588 (.one 588 Copies.chunk00588) (.one 723 Copies.chunk00723))) (.fork 745 (.fork 724 (.one 724
    Copies.chunk00724) (.one 745 Copies.chunk00745)) (.one 748 Copies.chunk00748)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 205824 to 205831. -/
theorem rows000 : run test 205824 8 = true := by decide +kernel
/-- Rows 205832 to 205839. -/
theorem rows001 : run test 205832 8 = true := by decide +kernel
/-- Rows 205840 to 205847. -/
theorem rows002 : run test 205840 8 = true := by decide +kernel
/-- Rows 205848 to 205855. -/
theorem rows003 : run test 205848 8 = true := by decide +kernel
/-- Rows 205856 to 205863. -/
theorem rows004 : run test 205856 8 = true := by decide +kernel
/-- Rows 205864 to 205871. -/
theorem rows005 : run test 205864 8 = true := by decide +kernel
/-- Rows 205872 to 205879. -/
theorem rows006 : run test 205872 8 = true := by decide +kernel
/-- Rows 205880 to 205887. -/
theorem rows007 : run test 205880 8 = true := by decide +kernel
/-- Rows 205888 to 205895. -/
theorem rows008 : run test 205888 8 = true := by decide +kernel
/-- Rows 205896 to 205903. -/
theorem rows009 : run test 205896 8 = true := by decide +kernel
/-- Rows 205904 to 205911. -/
theorem rows010 : run test 205904 8 = true := by decide +kernel
/-- Rows 205912 to 205919. -/
theorem rows011 : run test 205912 8 = true := by decide +kernel
/-- Rows 205920 to 205927. -/
theorem rows012 : run test 205920 8 = true := by decide +kernel
/-- Rows 205928 to 205935. -/
theorem rows013 : run test 205928 8 = true := by decide +kernel
/-- Rows 205936 to 205943. -/
theorem rows014 : run test 205936 8 = true := by decide +kernel
/-- Rows 205944 to 205951. -/
theorem rows015 : run test 205944 8 = true := by decide +kernel
/-- Rows 205952 to 205959. -/
theorem rows016 : run test 205952 8 = true := by decide +kernel
/-- Rows 205960 to 205967. -/
theorem rows017 : run test 205960 8 = true := by decide +kernel
/-- Rows 205968 to 205975. -/
theorem rows018 : run test 205968 8 = true := by decide +kernel
/-- Rows 205976 to 205983. -/
theorem rows019 : run test 205976 8 = true := by decide +kernel
/-- Rows 205984 to 205991. -/
theorem rows020 : run test 205984 8 = true := by decide +kernel
/-- Rows 205992 to 205999. -/
theorem rows021 : run test 205992 8 = true := by decide +kernel
/-- Rows 206000 to 206007. -/
theorem rows022 : run test 206000 8 = true := by decide +kernel
/-- Rows 206008 to 206015. -/
theorem rows023 : run test 206008 8 = true := by decide +kernel
/-- Rows 206016 to 206023. -/
theorem rows024 : run test 206016 8 = true := by decide +kernel
/-- Rows 206024 to 206031. -/
theorem rows025 : run test 206024 8 = true := by decide +kernel
/-- Rows 206032 to 206039. -/
theorem rows026 : run test 206032 8 = true := by decide +kernel
/-- Rows 206040 to 206047. -/
theorem rows027 : run test 206040 8 = true := by decide +kernel
/-- Rows 206048 to 206055. -/
theorem rows028 : run test 206048 8 = true := by decide +kernel
/-- Rows 206056 to 206063. -/
theorem rows029 : run test 206056 8 = true := by decide +kernel
/-- Rows 206064 to 206071. -/
theorem rows030 : run test 206064 8 = true := by decide +kernel
/-- Rows 206072 to 206079. -/
theorem rows031 : run test 206072 8 = true := by decide +kernel
/-- Rows 206080 to 206087. -/
theorem rows032 : run test 206080 8 = true := by decide +kernel
/-- Rows 206088 to 206095. -/
theorem rows033 : run test 206088 8 = true := by decide +kernel
/-- Rows 206096 to 206103. -/
theorem rows034 : run test 206096 8 = true := by decide +kernel
/-- Rows 206104 to 206111. -/
theorem rows035 : run test 206104 8 = true := by decide +kernel
/-- Rows 206112 to 206119. -/
theorem rows036 : run test 206112 8 = true := by decide +kernel
/-- Rows 206120 to 206127. -/
theorem rows037 : run test 206120 8 = true := by decide +kernel
/-- Rows 206128 to 206135. -/
theorem rows038 : run test 206128 8 = true := by decide +kernel
/-- Rows 206136 to 206143. -/
theorem rows039 : run test 206136 8 = true := by decide +kernel
/-- Rows 206144 to 206151. -/
theorem rows040 : run test 206144 8 = true := by decide +kernel
/-- Rows 206152 to 206159. -/
theorem rows041 : run test 206152 8 = true := by decide +kernel
/-- Rows 206160 to 206167. -/
theorem rows042 : run test 206160 8 = true := by decide +kernel
/-- Rows 206168 to 206175. -/
theorem rows043 : run test 206168 8 = true := by decide +kernel
/-- Rows 206176 to 206183. -/
theorem rows044 : run test 206176 8 = true := by decide +kernel
/-- Rows 206184 to 206191. -/
theorem rows045 : run test 206184 8 = true := by decide +kernel
/-- Rows 206192 to 206199. -/
theorem rows046 : run test 206192 8 = true := by decide +kernel
/-- Rows 206200 to 206207. -/
theorem rows047 : run test 206200 8 = true := by decide +kernel
/-- Rows 206208 to 206215. -/
theorem rows048 : run test 206208 8 = true := by decide +kernel
/-- Rows 206216 to 206223. -/
theorem rows049 : run test 206216 8 = true := by decide +kernel
/-- Rows 206224 to 206231. -/
theorem rows050 : run test 206224 8 = true := by decide +kernel
/-- Rows 206232 to 206239. -/
theorem rows051 : run test 206232 8 = true := by decide +kernel
/-- Rows 206240 to 206247. -/
theorem rows052 : run test 206240 8 = true := by decide +kernel
/-- Rows 206248 to 206255. -/
theorem rows053 : run test 206248 8 = true := by decide +kernel
/-- Rows 206256 to 206263. -/
theorem rows054 : run test 206256 8 = true := by decide +kernel
/-- Rows 206264 to 206271. -/
theorem rows055 : run test 206264 8 = true := by decide +kernel
/-- Rows 206272 to 206279. -/
theorem rows056 : run test 206272 8 = true := by decide +kernel
/-- Rows 206280 to 206287. -/
theorem rows057 : run test 206280 8 = true := by decide +kernel
/-- Rows 206288 to 206295. -/
theorem rows058 : run test 206288 8 = true := by decide +kernel
/-- Rows 206296 to 206303. -/
theorem rows059 : run test 206296 8 = true := by decide +kernel
/-- Rows 206304 to 206311. -/
theorem rows060 : run test 206304 8 = true := by decide +kernel
/-- Rows 206312 to 206319. -/
theorem rows061 : run test 206312 8 = true := by decide +kernel
/-- Rows 206320 to 206327. -/
theorem rows062 : run test 206320 8 = true := by decide +kernel
/-- Rows 206328 to 206335. -/
theorem rows063 : run test 206328 8 = true := by decide +kernel
/-- Rows 206336 to 206343. -/
theorem rows064 : run test 206336 8 = true := by decide +kernel
/-- Rows 206344 to 206351. -/
theorem rows065 : run test 206344 8 = true := by decide +kernel
/-- Rows 206352 to 206359. -/
theorem rows066 : run test 206352 8 = true := by decide +kernel
/-- Rows 206360 to 206367. -/
theorem rows067 : run test 206360 8 = true := by decide +kernel
/-- Rows 206368 to 206375. -/
theorem rows068 : run test 206368 8 = true := by decide +kernel
/-- Rows 206376 to 206383. -/
theorem rows069 : run test 206376 8 = true := by decide +kernel
/-- Rows 206384 to 206391. -/
theorem rows070 : run test 206384 8 = true := by decide +kernel
/-- Rows 206392 to 206399. -/
theorem rows071 : run test 206392 8 = true := by decide +kernel
/-- Rows 206400 to 206407. -/
theorem rows072 : run test 206400 8 = true := by decide +kernel
/-- Rows 206408 to 206415. -/
theorem rows073 : run test 206408 8 = true := by decide +kernel
/-- Rows 206416 to 206423. -/
theorem rows074 : run test 206416 8 = true := by decide +kernel
/-- Rows 206424 to 206431. -/
theorem rows075 : run test 206424 8 = true := by decide +kernel
/-- Rows 206432 to 206439. -/
theorem rows076 : run test 206432 8 = true := by decide +kernel
/-- Rows 206440 to 206447. -/
theorem rows077 : run test 206440 8 = true := by decide +kernel
/-- Rows 206448 to 206455. -/
theorem rows078 : run test 206448 8 = true := by decide +kernel
/-- Rows 206456 to 206463. -/
theorem rows079 : run test 206456 8 = true := by decide +kernel
/-- Rows 206464 to 206471. -/
theorem rows080 : run test 206464 8 = true := by decide +kernel
/-- Rows 206472 to 206479. -/
theorem rows081 : run test 206472 8 = true := by decide +kernel
/-- Rows 206480 to 206487. -/
theorem rows082 : run test 206480 8 = true := by decide +kernel
/-- Rows 206488 to 206495. -/
theorem rows083 : run test 206488 8 = true := by decide +kernel
/-- Rows 206496 to 206503. -/
theorem rows084 : run test 206496 8 = true := by decide +kernel
/-- Rows 206504 to 206511. -/
theorem rows085 : run test 206504 8 = true := by decide +kernel
/-- Rows 206512 to 206519. -/
theorem rows086 : run test 206512 8 = true := by decide +kernel
/-- Rows 206520 to 206527. -/
theorem rows087 : run test 206520 8 = true := by decide +kernel
/-- Rows 206528 to 206535. -/
theorem rows088 : run test 206528 8 = true := by decide +kernel
/-- Rows 206536 to 206543. -/
theorem rows089 : run test 206536 8 = true := by decide +kernel
/-- Rows 206544 to 206551. -/
theorem rows090 : run test 206544 8 = true := by decide +kernel
/-- Rows 206552 to 206559. -/
theorem rows091 : run test 206552 8 = true := by decide +kernel
/-- Rows 206560 to 206567. -/
theorem rows092 : run test 206560 8 = true := by decide +kernel
/-- Rows 206568 to 206575. -/
theorem rows093 : run test 206568 8 = true := by decide +kernel
/-- Rows 206576 to 206583. -/
theorem rows094 : run test 206576 8 = true := by decide +kernel
/-- Rows 206584 to 206591. -/
theorem rows095 : run test 206584 8 = true := by decide +kernel
/-- Rows 206592 to 206599. -/
theorem rows096 : run test 206592 8 = true := by decide +kernel
/-- Rows 206600 to 206607. -/
theorem rows097 : run test 206600 8 = true := by decide +kernel
/-- Rows 206608 to 206615. -/
theorem rows098 : run test 206608 8 = true := by decide +kernel
/-- Rows 206616 to 206623. -/
theorem rows099 : run test 206616 8 = true := by decide +kernel
/-- Rows 206624 to 206631. -/
theorem rows100 : run test 206624 8 = true := by decide +kernel
/-- Rows 206632 to 206639. -/
theorem rows101 : run test 206632 8 = true := by decide +kernel
/-- Rows 206640 to 206647. -/
theorem rows102 : run test 206640 8 = true := by decide +kernel
/-- Rows 206648 to 206655. -/
theorem rows103 : run test 206648 8 = true := by decide +kernel
/-- Rows 206656 to 206663. -/
theorem rows104 : run test 206656 8 = true := by decide +kernel
/-- Rows 206664 to 206671. -/
theorem rows105 : run test 206664 8 = true := by decide +kernel
/-- Rows 206672 to 206679. -/
theorem rows106 : run test 206672 8 = true := by decide +kernel
/-- Rows 206680 to 206687. -/
theorem rows107 : run test 206680 8 = true := by decide +kernel
/-- Rows 206688 to 206695. -/
theorem rows108 : run test 206688 8 = true := by decide +kernel
/-- Rows 206696 to 206703. -/
theorem rows109 : run test 206696 8 = true := by decide +kernel
/-- Rows 206704 to 206711. -/
theorem rows110 : run test 206704 8 = true := by decide +kernel
/-- Rows 206712 to 206719. -/
theorem rows111 : run test 206712 8 = true := by decide +kernel
/-- Rows 206720 to 206727. -/
theorem rows112 : run test 206720 8 = true := by decide +kernel
/-- Rows 206728 to 206735. -/
theorem rows113 : run test 206728 8 = true := by decide +kernel
/-- Rows 206736 to 206743. -/
theorem rows114 : run test 206736 8 = true := by decide +kernel
/-- Rows 206744 to 206751. -/
theorem rows115 : run test 206744 8 = true := by decide +kernel
/-- Rows 206752 to 206759. -/
theorem rows116 : run test 206752 8 = true := by decide +kernel
/-- Rows 206760 to 206767. -/
theorem rows117 : run test 206760 8 = true := by decide +kernel
/-- Rows 206768 to 206775. -/
theorem rows118 : run test 206768 8 = true := by decide +kernel
/-- Rows 206776 to 206783. -/
theorem rows119 : run test 206776 8 = true := by decide +kernel
/-- Rows 206784 to 206791. -/
theorem rows120 : run test 206784 8 = true := by decide +kernel
/-- Rows 206792 to 206799. -/
theorem rows121 : run test 206792 8 = true := by decide +kernel
/-- Rows 206800 to 206807. -/
theorem rows122 : run test 206800 8 = true := by decide +kernel
/-- Rows 206808 to 206815. -/
theorem rows123 : run test 206808 8 = true := by decide +kernel
/-- Rows 206816 to 206823. -/
theorem rows124 : run test 206816 8 = true := by decide +kernel
/-- Rows 206824 to 206831. -/
theorem rows125 : run test 206824 8 = true := by decide +kernel
/-- Rows 206832 to 206839. -/
theorem rows126 : run test 206832 8 = true := by decide +kernel
/-- Rows 206840 to 206847. -/
theorem rows127 : run test 206840 8 = true := by decide +kernel

/-- Rows 205824 to 205951 pass. -/
theorem upto0016 : Upto test 205824 128 :=
  Upto.nil (p := test) (a := 205824) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 205824 to 206079 pass. -/
theorem upto0032 : Upto test 205824 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 205824 to 206207 pass. -/
theorem upto0048 : Upto test 205824 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 205824 to 206335 pass. -/
theorem upto0064 : Upto test 205824 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 205824 to 206463 pass. -/
theorem upto0080 : Upto test 205824 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 205824 to 206591 pass. -/
theorem upto0096 : Upto test 205824 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 205824 to 206719 pass. -/
theorem upto0112 : Upto test 205824 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 205824 to 206847 pass. -/
theorem rows : Upto test 205824 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part201

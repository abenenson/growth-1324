import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part106
import Growth1324.Upper.Data.Rows.Outputs.Part107
import Growth1324.Upper.Data.Rows.Outputs.Part108
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part115
import Growth1324.Upper.Data.Rows.Outputs.Part116
import Growth1324.Upper.Data.Rows.Outputs.Part117
import Growth1324.Upper.Data.Rows.Outputs.Part118

/-! Rows 172032 to 173055 of the row test, window 168 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part168` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part168
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[575,576,577,588,589,618,619,620,644,646,650,652,654,655,656,661,663,
    666,671,672,673,674,675],[168],[71,72,73,77,80,81,82,83,84],[8305,8306,8307,8308,8309,8310,8311,8312,8313,8314,
    8315,8316,8317,8318,8319,8320,8321,8322,8323,8324,8325,8326,8327,8328,8329,8330,8331,8332,8333,8334,8335,8336,
    8337,8338,8339,8340,8341,8342,8343,8344,8345,8346,8347,8348,8349,8350,8351,8352,8353,8354,8421,8422,8423,8424,
    8425,8426,8427,8428,8429,8430,8431,8432,8433,8434,8435,8436,8437,8438,8439,8440,8441,8442,8443,8444,8445,8446,
    8447,8448,8672,8673,8674,8675,8676,8677,8678,8679,8680,8682,8683,8684,8685,8686,8687,8688,8689,8690,8691,8692,
    8693,8694,8695,8696,8697,8698,8699,8700,8701,8702,8703,8704,8705,8706,8707,8708,8710,8711,8712,8713,8714,8715,
    8716,8717,9026,9027,9028,9029,9039,9040,9041,9042,9074,9075,9076,9077,9078,9079,9087,9088,9089,9090,9091,9092,
    9102,9103,9104,9105,9106,9114,9115,9116,9117,9118,9119,9152,9166,9180,9181,9182,9183,9184,9185,9212,9213,9214,
    9215,9216,9217,9218,9219,9220,9221,9222,9223,9224,9225,9226,9227,9228,9229,9230,9231,9232,9233,9234,9235,9236,
    9237,9238,9239,9240,9241,9242,9243,9244,9245,9246,9247,9248,9249,9250,9251,9252,9253,9254,9255,9256,9257,9258,
    9259,9260,9261,9262,9263,9264,9265],[77,80,81,83,84],[591,592,593,594,595,596,597,613,615,616,617,618,619,620,
    621],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 652 (.fork 618 (.fork 577 (.fork 576 (.fork 575 (.one 575 Edges.chunk00575) (.one 576
    Edges.chunk00576)) (.one 577 Edges.chunk00577)) (.fork 589 (.fork 588 (.one 588 Edges.chunk00588) (.one 589
    Edges.chunk00589)) (.one 618 Edges.chunk00618))) (.fork 644 (.fork 620 (.fork 619 (.one 619 Edges.chunk00619)
    (.one 620 Edges.chunk00620)) (.one 644 Edges.chunk00644)) (.fork 650 (.fork 646 (.one 646 Edges.chunk00646)
    (.one 650 Edges.chunk00650)) (.one 652 Edges.chunk00652)))) (.fork 666 (.fork 656 (.fork 655 (.fork 654 (.one 654
    Edges.chunk00654) (.one 655 Edges.chunk00655)) (.one 656 Edges.chunk00656)) (.fork 663 (.fork 661 (.one 661
    Edges.chunk00661) (.one 663 Edges.chunk00663)) (.one 666 Edges.chunk00666))) (.fork 673 (.fork 672 (.fork 671
    (.one 671 Edges.chunk00671) (.one 672 Edges.chunk00672)) (.one 673 Edges.chunk00673)) (.fork 674 (.one 674
    Edges.chunk00674) (.one 675 Edges.chunk00675)))))
  gauge := ChunkTree.get (.one 168 Gauges.chunk00168)
  start := ChunkTree.get (.fork 80 (.fork 73 (.fork 72 (.fork 71 (.one 71 OutputStarts.chunk00071) (.one 72
    OutputStarts.chunk00072)) (.one 73 OutputStarts.chunk00073)) (.fork 77 (.one 77 OutputStarts.chunk00077) (.one 80
    OutputStarts.chunk00080))) (.fork 82 (.fork 81 (.one 81 OutputStarts.chunk00081) (.one 82
    OutputStarts.chunk00082)) (.fork 83 (.one 83 OutputStarts.chunk00083) (.one 84 OutputStarts.chunk00084))))
  out := ChunkTree.get (.fork 8702 (.fork 8424 (.fork 8331 (.fork 8318 (.fork 8311 (.fork 8308 (.fork 8306
    (.fork 8305 (.one 8305 Outputs.chunk08305) (.one 8306 Outputs.chunk08306)) (.fork 8307 (.one 8307
    Outputs.chunk08307) (.one 8308 Outputs.chunk08308))) (.fork 8310 (.fork 8309 (.one 8309 Outputs.chunk08309)
    (.one 8310 Outputs.chunk08310)) (.one 8311 Outputs.chunk08311))) (.fork 8315 (.fork 8313 (.fork 8312 (.one 8312
    Outputs.chunk08312) (.one 8313 Outputs.chunk08313)) (.fork 8314 (.one 8314 Outputs.chunk08314) (.one 8315
    Outputs.chunk08315))) (.fork 8317 (.fork 8316 (.one 8316 Outputs.chunk08316) (.one 8317 Outputs.chunk08317))
    (.one 8318 Outputs.chunk08318)))) (.fork 8325 (.fork 8322 (.fork 8320 (.fork 8319 (.one 8319 Outputs.chunk08319)
    (.one 8320 Outputs.chunk08320)) (.fork 8321 (.one 8321 Outputs.chunk08321) (.one 8322 Outputs.chunk08322)))
    (.fork 8324 (.fork 8323 (.one 8323 Outputs.chunk08323) (.one 8324 Outputs.chunk08324)) (.one 8325
    Outputs.chunk08325))) (.fork 8328 (.fork 8327 (.fork 8326 (.one 8326 Outputs.chunk08326) (.one 8327
    Outputs.chunk08327)) (.one 8328 Outputs.chunk08328)) (.fork 8330 (.fork 8329 (.one 8329 Outputs.chunk08329)
    (.one 8330 Outputs.chunk08330)) (.one 8331 Outputs.chunk08331))))) (.fork 8345 (.fork 8338 (.fork 8335
    (.fork 8333 (.fork 8332 (.one 8332 Outputs.chunk08332) (.one 8333 Outputs.chunk08333)) (.fork 8334 (.one 8334
    Outputs.chunk08334) (.one 8335 Outputs.chunk08335))) (.fork 8337 (.fork 8336 (.one 8336 Outputs.chunk08336)
    (.one 8337 Outputs.chunk08337)) (.one 8338 Outputs.chunk08338))) (.fork 8342 (.fork 8340 (.fork 8339 (.one 8339
    Outputs.chunk08339) (.one 8340 Outputs.chunk08340)) (.fork 8341 (.one 8341 Outputs.chunk08341) (.one 8342
    Outputs.chunk08342))) (.fork 8344 (.fork 8343 (.one 8343 Outputs.chunk08343) (.one 8344 Outputs.chunk08344))
    (.one 8345 Outputs.chunk08345)))) (.fork 8352 (.fork 8349 (.fork 8347 (.fork 8346 (.one 8346 Outputs.chunk08346)
    (.one 8347 Outputs.chunk08347)) (.fork 8348 (.one 8348 Outputs.chunk08348) (.one 8349 Outputs.chunk08349)))
    (.fork 8351 (.fork 8350 (.one 8350 Outputs.chunk08350) (.one 8351 Outputs.chunk08351)) (.one 8352
    Outputs.chunk08352))) (.fork 8421 (.fork 8354 (.fork 8353 (.one 8353 Outputs.chunk08353) (.one 8354
    Outputs.chunk08354)) (.one 8421 Outputs.chunk08421)) (.fork 8423 (.fork 8422 (.one 8422 Outputs.chunk08422)
    (.one 8423 Outputs.chunk08423)) (.one 8424 Outputs.chunk08424)))))) (.fork 8674 (.fork 8438 (.fork 8431
    (.fork 8428 (.fork 8426 (.fork 8425 (.one 8425 Outputs.chunk08425) (.one 8426 Outputs.chunk08426)) (.fork 8427
    (.one 8427 Outputs.chunk08427) (.one 8428 Outputs.chunk08428))) (.fork 8430 (.fork 8429 (.one 8429
    Outputs.chunk08429) (.one 8430 Outputs.chunk08430)) (.one 8431 Outputs.chunk08431))) (.fork 8435 (.fork 8433
    (.fork 8432 (.one 8432 Outputs.chunk08432) (.one 8433 Outputs.chunk08433)) (.fork 8434 (.one 8434
    Outputs.chunk08434) (.one 8435 Outputs.chunk08435))) (.fork 8437 (.fork 8436 (.one 8436 Outputs.chunk08436)
    (.one 8437 Outputs.chunk08437)) (.one 8438 Outputs.chunk08438)))) (.fork 8445 (.fork 8442 (.fork 8440 (.fork 8439
    (.one 8439 Outputs.chunk08439) (.one 8440 Outputs.chunk08440)) (.fork 8441 (.one 8441 Outputs.chunk08441)
    (.one 8442 Outputs.chunk08442))) (.fork 8444 (.fork 8443 (.one 8443 Outputs.chunk08443) (.one 8444
    Outputs.chunk08444)) (.one 8445 Outputs.chunk08445))) (.fork 8448 (.fork 8447 (.fork 8446 (.one 8446
    Outputs.chunk08446) (.one 8447 Outputs.chunk08447)) (.one 8448 Outputs.chunk08448)) (.fork 8673 (.fork 8672
    (.one 8672 Outputs.chunk08672) (.one 8673 Outputs.chunk08673)) (.one 8674 Outputs.chunk08674))))) (.fork 8689
    (.fork 8682 (.fork 8678 (.fork 8676 (.fork 8675 (.one 8675 Outputs.chunk08675) (.one 8676 Outputs.chunk08676))
    (.fork 8677 (.one 8677 Outputs.chunk08677) (.one 8678 Outputs.chunk08678))) (.fork 8680 (.fork 8679 (.one 8679
    Outputs.chunk08679) (.one 8680 Outputs.chunk08680)) (.one 8682 Outputs.chunk08682))) (.fork 8686 (.fork 8684
    (.fork 8683 (.one 8683 Outputs.chunk08683) (.one 8684 Outputs.chunk08684)) (.fork 8685 (.one 8685
    Outputs.chunk08685) (.one 8686 Outputs.chunk08686))) (.fork 8688 (.fork 8687 (.one 8687 Outputs.chunk08687)
    (.one 8688 Outputs.chunk08688)) (.one 8689 Outputs.chunk08689)))) (.fork 8696 (.fork 8693 (.fork 8691 (.fork 8690
    (.one 8690 Outputs.chunk08690) (.one 8691 Outputs.chunk08691)) (.fork 8692 (.one 8692 Outputs.chunk08692)
    (.one 8693 Outputs.chunk08693))) (.fork 8695 (.fork 8694 (.one 8694 Outputs.chunk08694) (.one 8695
    Outputs.chunk08695)) (.one 8696 Outputs.chunk08696))) (.fork 8699 (.fork 8698 (.fork 8697 (.one 8697
    Outputs.chunk08697) (.one 8698 Outputs.chunk08698)) (.one 8699 Outputs.chunk08699)) (.fork 8701 (.fork 8700
    (.one 8700 Outputs.chunk08700) (.one 8701 Outputs.chunk08701)) (.one 8702 Outputs.chunk08702))))))) (.fork 9212
    (.fork 9078 (.fork 8717 (.fork 8710 (.fork 8706 (.fork 8704 (.fork 8703 (.one 8703 Outputs.chunk08703) (.one 8704
    Outputs.chunk08704)) (.fork 8705 (.one 8705 Outputs.chunk08705) (.one 8706 Outputs.chunk08706))) (.fork 8708
    (.fork 8707 (.one 8707 Outputs.chunk08707) (.one 8708 Outputs.chunk08708)) (.one 8710 Outputs.chunk08710)))
    (.fork 8714 (.fork 8712 (.fork 8711 (.one 8711 Outputs.chunk08711) (.one 8712 Outputs.chunk08712)) (.fork 8713
    (.one 8713 Outputs.chunk08713) (.one 8714 Outputs.chunk08714))) (.fork 8716 (.fork 8715 (.one 8715
    Outputs.chunk08715) (.one 8716 Outputs.chunk08716)) (.one 8717 Outputs.chunk08717)))) (.fork 9041 (.fork 9029
    (.fork 9027 (.fork 9026 (.one 9026 Outputs.chunk09026) (.one 9027 Outputs.chunk09027)) (.fork 9028 (.one 9028
    Outputs.chunk09028) (.one 9029 Outputs.chunk09029))) (.fork 9040 (.fork 9039 (.one 9039 Outputs.chunk09039)
    (.one 9040 Outputs.chunk09040)) (.one 9041 Outputs.chunk09041))) (.fork 9075 (.fork 9074 (.fork 9042 (.one 9042
    Outputs.chunk09042) (.one 9074 Outputs.chunk09074)) (.one 9075 Outputs.chunk09075)) (.fork 9077 (.fork 9076
    (.one 9076 Outputs.chunk09076) (.one 9077 Outputs.chunk09077)) (.one 9078 Outputs.chunk09078))))) (.fork 9115
    (.fork 9092 (.fork 9089 (.fork 9087 (.fork 9079 (.one 9079 Outputs.chunk09079) (.one 9087 Outputs.chunk09087))
    (.fork 9088 (.one 9088 Outputs.chunk09088) (.one 9089 Outputs.chunk09089))) (.fork 9091 (.fork 9090 (.one 9090
    Outputs.chunk09090) (.one 9091 Outputs.chunk09091)) (.one 9092 Outputs.chunk09092))) (.fork 9105 (.fork 9103
    (.fork 9102 (.one 9102 Outputs.chunk09102) (.one 9103 Outputs.chunk09103)) (.fork 9104 (.one 9104
    Outputs.chunk09104) (.one 9105 Outputs.chunk09105))) (.fork 9114 (.fork 9106 (.one 9106 Outputs.chunk09106)
    (.one 9114 Outputs.chunk09114)) (.one 9115 Outputs.chunk09115)))) (.fork 9180 (.fork 9119 (.fork 9117 (.fork 9116
    (.one 9116 Outputs.chunk09116) (.one 9117 Outputs.chunk09117)) (.fork 9118 (.one 9118 Outputs.chunk09118)
    (.one 9119 Outputs.chunk09119))) (.fork 9166 (.fork 9152 (.one 9152 Outputs.chunk09152) (.one 9166
    Outputs.chunk09166)) (.one 9180 Outputs.chunk09180))) (.fork 9183 (.fork 9182 (.fork 9181 (.one 9181
    Outputs.chunk09181) (.one 9182 Outputs.chunk09182)) (.one 9183 Outputs.chunk09183)) (.fork 9185 (.fork 9184
    (.one 9184 Outputs.chunk09184) (.one 9185 Outputs.chunk09185)) (.one 9212 Outputs.chunk09212)))))) (.fork 9239
    (.fork 9226 (.fork 9219 (.fork 9216 (.fork 9214 (.fork 9213 (.one 9213 Outputs.chunk09213) (.one 9214
    Outputs.chunk09214)) (.fork 9215 (.one 9215 Outputs.chunk09215) (.one 9216 Outputs.chunk09216))) (.fork 9218
    (.fork 9217 (.one 9217 Outputs.chunk09217) (.one 9218 Outputs.chunk09218)) (.one 9219 Outputs.chunk09219)))
    (.fork 9223 (.fork 9221 (.fork 9220 (.one 9220 Outputs.chunk09220) (.one 9221 Outputs.chunk09221)) (.fork 9222
    (.one 9222 Outputs.chunk09222) (.one 9223 Outputs.chunk09223))) (.fork 9225 (.fork 9224 (.one 9224
    Outputs.chunk09224) (.one 9225 Outputs.chunk09225)) (.one 9226 Outputs.chunk09226)))) (.fork 9233 (.fork 9230
    (.fork 9228 (.fork 9227 (.one 9227 Outputs.chunk09227) (.one 9228 Outputs.chunk09228)) (.fork 9229 (.one 9229
    Outputs.chunk09229) (.one 9230 Outputs.chunk09230))) (.fork 9232 (.fork 9231 (.one 9231 Outputs.chunk09231)
    (.one 9232 Outputs.chunk09232)) (.one 9233 Outputs.chunk09233))) (.fork 9236 (.fork 9235 (.fork 9234 (.one 9234
    Outputs.chunk09234) (.one 9235 Outputs.chunk09235)) (.one 9236 Outputs.chunk09236)) (.fork 9238 (.fork 9237
    (.one 9237 Outputs.chunk09237) (.one 9238 Outputs.chunk09238)) (.one 9239 Outputs.chunk09239))))) (.fork 9252
    (.fork 9246 (.fork 9243 (.fork 9241 (.fork 9240 (.one 9240 Outputs.chunk09240) (.one 9241 Outputs.chunk09241))
    (.fork 9242 (.one 9242 Outputs.chunk09242) (.one 9243 Outputs.chunk09243))) (.fork 9245 (.fork 9244 (.one 9244
    Outputs.chunk09244) (.one 9245 Outputs.chunk09245)) (.one 9246 Outputs.chunk09246))) (.fork 9249 (.fork 9248
    (.fork 9247 (.one 9247 Outputs.chunk09247) (.one 9248 Outputs.chunk09248)) (.one 9249 Outputs.chunk09249))
    (.fork 9251 (.fork 9250 (.one 9250 Outputs.chunk09250) (.one 9251 Outputs.chunk09251)) (.one 9252
    Outputs.chunk09252)))) (.fork 9259 (.fork 9256 (.fork 9254 (.fork 9253 (.one 9253 Outputs.chunk09253) (.one 9254
    Outputs.chunk09254)) (.fork 9255 (.one 9255 Outputs.chunk09255) (.one 9256 Outputs.chunk09256))) (.fork 9258
    (.fork 9257 (.one 9257 Outputs.chunk09257) (.one 9258 Outputs.chunk09258)) (.one 9259 Outputs.chunk09259)))
    (.fork 9262 (.fork 9261 (.fork 9260 (.one 9260 Outputs.chunk09260) (.one 9261 Outputs.chunk09261)) (.one 9262
    Outputs.chunk09262)) (.fork 9264 (.fork 9263 (.one 9263 Outputs.chunk09263) (.one 9264 Outputs.chunk09264))
    (.one 9265 Outputs.chunk09265))))))))
  cstart := ChunkTree.get (.fork 81 (.fork 80 (.fork 77 (.one 77 CopyStarts.chunk00077) (.one 80
    CopyStarts.chunk00080)) (.one 81 CopyStarts.chunk00081)) (.fork 83 (.one 83 CopyStarts.chunk00083) (.one 84
    CopyStarts.chunk00084)))
  copy := ChunkTree.get (.fork 613 (.fork 594 (.fork 592 (.fork 591 (.one 591 Copies.chunk00591) (.one 592
    Copies.chunk00592)) (.fork 593 (.one 593 Copies.chunk00593) (.one 594 Copies.chunk00594))) (.fork 596 (.fork 595
    (.one 595 Copies.chunk00595) (.one 596 Copies.chunk00596)) (.fork 597 (.one 597 Copies.chunk00597) (.one 613
    Copies.chunk00613)))) (.fork 618 (.fork 616 (.fork 615 (.one 615 Copies.chunk00615) (.one 616 Copies.chunk00616))
    (.fork 617 (.one 617 Copies.chunk00617) (.one 618 Copies.chunk00618))) (.fork 620 (.fork 619 (.one 619
    Copies.chunk00619) (.one 620 Copies.chunk00620)) (.one 621 Copies.chunk00621))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 172032 to 172039. -/
theorem rows000 : run test 172032 8 = true := by decide +kernel
/-- Rows 172040 to 172047. -/
theorem rows001 : run test 172040 8 = true := by decide +kernel
/-- Rows 172048 to 172055. -/
theorem rows002 : run test 172048 8 = true := by decide +kernel
/-- Rows 172056 to 172063. -/
theorem rows003 : run test 172056 8 = true := by decide +kernel
/-- Rows 172064 to 172071. -/
theorem rows004 : run test 172064 8 = true := by decide +kernel
/-- Rows 172072 to 172079. -/
theorem rows005 : run test 172072 8 = true := by decide +kernel
/-- Rows 172080 to 172087. -/
theorem rows006 : run test 172080 8 = true := by decide +kernel
/-- Rows 172088 to 172095. -/
theorem rows007 : run test 172088 8 = true := by decide +kernel
/-- Rows 172096 to 172103. -/
theorem rows008 : run test 172096 8 = true := by decide +kernel
/-- Rows 172104 to 172111. -/
theorem rows009 : run test 172104 8 = true := by decide +kernel
/-- Rows 172112 to 172119. -/
theorem rows010 : run test 172112 8 = true := by decide +kernel
/-- Rows 172120 to 172127. -/
theorem rows011 : run test 172120 8 = true := by decide +kernel
/-- Rows 172128 to 172135. -/
theorem rows012 : run test 172128 8 = true := by decide +kernel
/-- Rows 172136 to 172143. -/
theorem rows013 : run test 172136 8 = true := by decide +kernel
/-- Rows 172144 to 172151. -/
theorem rows014 : run test 172144 8 = true := by decide +kernel
/-- Rows 172152 to 172159. -/
theorem rows015 : run test 172152 8 = true := by decide +kernel
/-- Rows 172160 to 172167. -/
theorem rows016 : run test 172160 8 = true := by decide +kernel
/-- Rows 172168 to 172175. -/
theorem rows017 : run test 172168 8 = true := by decide +kernel
/-- Rows 172176 to 172183. -/
theorem rows018 : run test 172176 8 = true := by decide +kernel
/-- Rows 172184 to 172191. -/
theorem rows019 : run test 172184 8 = true := by decide +kernel
/-- Rows 172192 to 172199. -/
theorem rows020 : run test 172192 8 = true := by decide +kernel
/-- Rows 172200 to 172207. -/
theorem rows021 : run test 172200 8 = true := by decide +kernel
/-- Rows 172208 to 172215. -/
theorem rows022 : run test 172208 8 = true := by decide +kernel
/-- Rows 172216 to 172223. -/
theorem rows023 : run test 172216 8 = true := by decide +kernel
/-- Rows 172224 to 172231. -/
theorem rows024 : run test 172224 8 = true := by decide +kernel
/-- Rows 172232 to 172239. -/
theorem rows025 : run test 172232 8 = true := by decide +kernel
/-- Rows 172240 to 172247. -/
theorem rows026 : run test 172240 8 = true := by decide +kernel
/-- Rows 172248 to 172255. -/
theorem rows027 : run test 172248 8 = true := by decide +kernel
/-- Rows 172256 to 172263. -/
theorem rows028 : run test 172256 8 = true := by decide +kernel
/-- Rows 172264 to 172271. -/
theorem rows029 : run test 172264 8 = true := by decide +kernel
/-- Rows 172272 to 172279. -/
theorem rows030 : run test 172272 8 = true := by decide +kernel
/-- Rows 172280 to 172287. -/
theorem rows031 : run test 172280 8 = true := by decide +kernel
/-- Rows 172288 to 172295. -/
theorem rows032 : run test 172288 8 = true := by decide +kernel
/-- Rows 172296 to 172303. -/
theorem rows033 : run test 172296 8 = true := by decide +kernel
/-- Rows 172304 to 172311. -/
theorem rows034 : run test 172304 8 = true := by decide +kernel
/-- Rows 172312 to 172319. -/
theorem rows035 : run test 172312 8 = true := by decide +kernel
/-- Rows 172320 to 172327. -/
theorem rows036 : run test 172320 8 = true := by decide +kernel
/-- Rows 172328 to 172335. -/
theorem rows037 : run test 172328 8 = true := by decide +kernel
/-- Rows 172336 to 172343. -/
theorem rows038 : run test 172336 8 = true := by decide +kernel
/-- Rows 172344 to 172351. -/
theorem rows039 : run test 172344 8 = true := by decide +kernel
/-- Rows 172352 to 172359. -/
theorem rows040 : run test 172352 8 = true := by decide +kernel
/-- Rows 172360 to 172367. -/
theorem rows041 : run test 172360 8 = true := by decide +kernel
/-- Rows 172368 to 172375. -/
theorem rows042 : run test 172368 8 = true := by decide +kernel
/-- Rows 172376 to 172383. -/
theorem rows043 : run test 172376 8 = true := by decide +kernel
/-- Rows 172384 to 172391. -/
theorem rows044 : run test 172384 8 = true := by decide +kernel
/-- Rows 172392 to 172399. -/
theorem rows045 : run test 172392 8 = true := by decide +kernel
/-- Rows 172400 to 172407. -/
theorem rows046 : run test 172400 8 = true := by decide +kernel
/-- Rows 172408 to 172415. -/
theorem rows047 : run test 172408 8 = true := by decide +kernel
/-- Rows 172416 to 172423. -/
theorem rows048 : run test 172416 8 = true := by decide +kernel
/-- Rows 172424 to 172431. -/
theorem rows049 : run test 172424 8 = true := by decide +kernel
/-- Rows 172432 to 172439. -/
theorem rows050 : run test 172432 8 = true := by decide +kernel
/-- Rows 172440 to 172447. -/
theorem rows051 : run test 172440 8 = true := by decide +kernel
/-- Rows 172448 to 172455. -/
theorem rows052 : run test 172448 8 = true := by decide +kernel
/-- Rows 172456 to 172463. -/
theorem rows053 : run test 172456 8 = true := by decide +kernel
/-- Rows 172464 to 172471. -/
theorem rows054 : run test 172464 8 = true := by decide +kernel
/-- Rows 172472 to 172479. -/
theorem rows055 : run test 172472 8 = true := by decide +kernel
/-- Rows 172480 to 172487. -/
theorem rows056 : run test 172480 8 = true := by decide +kernel
/-- Rows 172488 to 172495. -/
theorem rows057 : run test 172488 8 = true := by decide +kernel
/-- Rows 172496 to 172503. -/
theorem rows058 : run test 172496 8 = true := by decide +kernel
/-- Rows 172504 to 172511. -/
theorem rows059 : run test 172504 8 = true := by decide +kernel
/-- Rows 172512 to 172519. -/
theorem rows060 : run test 172512 8 = true := by decide +kernel
/-- Rows 172520 to 172527. -/
theorem rows061 : run test 172520 8 = true := by decide +kernel
/-- Rows 172528 to 172535. -/
theorem rows062 : run test 172528 8 = true := by decide +kernel
/-- Rows 172536 to 172543. -/
theorem rows063 : run test 172536 8 = true := by decide +kernel
/-- Rows 172544 to 172551. -/
theorem rows064 : run test 172544 8 = true := by decide +kernel
/-- Rows 172552 to 172559. -/
theorem rows065 : run test 172552 8 = true := by decide +kernel
/-- Rows 172560 to 172567. -/
theorem rows066 : run test 172560 8 = true := by decide +kernel
/-- Rows 172568 to 172575. -/
theorem rows067 : run test 172568 8 = true := by decide +kernel
/-- Rows 172576 to 172583. -/
theorem rows068 : run test 172576 8 = true := by decide +kernel
/-- Rows 172584 to 172591. -/
theorem rows069 : run test 172584 8 = true := by decide +kernel
/-- Rows 172592 to 172599. -/
theorem rows070 : run test 172592 8 = true := by decide +kernel
/-- Rows 172600 to 172607. -/
theorem rows071 : run test 172600 8 = true := by decide +kernel
/-- Rows 172608 to 172615. -/
theorem rows072 : run test 172608 8 = true := by decide +kernel
/-- Rows 172616 to 172623. -/
theorem rows073 : run test 172616 8 = true := by decide +kernel
/-- Rows 172624 to 172631. -/
theorem rows074 : run test 172624 8 = true := by decide +kernel
/-- Rows 172632 to 172639. -/
theorem rows075 : run test 172632 8 = true := by decide +kernel
/-- Rows 172640 to 172647. -/
theorem rows076 : run test 172640 8 = true := by decide +kernel
/-- Rows 172648 to 172655. -/
theorem rows077 : run test 172648 8 = true := by decide +kernel
/-- Rows 172656 to 172663. -/
theorem rows078 : run test 172656 8 = true := by decide +kernel
/-- Rows 172664 to 172671. -/
theorem rows079 : run test 172664 8 = true := by decide +kernel
/-- Rows 172672 to 172679. -/
theorem rows080 : run test 172672 8 = true := by decide +kernel
/-- Rows 172680 to 172687. -/
theorem rows081 : run test 172680 8 = true := by decide +kernel
/-- Rows 172688 to 172695. -/
theorem rows082 : run test 172688 8 = true := by decide +kernel
/-- Rows 172696 to 172703. -/
theorem rows083 : run test 172696 8 = true := by decide +kernel
/-- Rows 172704 to 172711. -/
theorem rows084 : run test 172704 8 = true := by decide +kernel
/-- Rows 172712 to 172719. -/
theorem rows085 : run test 172712 8 = true := by decide +kernel
/-- Rows 172720 to 172727. -/
theorem rows086 : run test 172720 8 = true := by decide +kernel
/-- Rows 172728 to 172735. -/
theorem rows087 : run test 172728 8 = true := by decide +kernel
/-- Rows 172736 to 172743. -/
theorem rows088 : run test 172736 8 = true := by decide +kernel
/-- Rows 172744 to 172751. -/
theorem rows089 : run test 172744 8 = true := by decide +kernel
/-- Rows 172752 to 172759. -/
theorem rows090 : run test 172752 8 = true := by decide +kernel
/-- Rows 172760 to 172767. -/
theorem rows091 : run test 172760 8 = true := by decide +kernel
/-- Rows 172768 to 172775. -/
theorem rows092 : run test 172768 8 = true := by decide +kernel
/-- Rows 172776 to 172783. -/
theorem rows093 : run test 172776 8 = true := by decide +kernel
/-- Rows 172784 to 172791. -/
theorem rows094 : run test 172784 8 = true := by decide +kernel
/-- Rows 172792 to 172799. -/
theorem rows095 : run test 172792 8 = true := by decide +kernel
/-- Rows 172800 to 172807. -/
theorem rows096 : run test 172800 8 = true := by decide +kernel
/-- Rows 172808 to 172815. -/
theorem rows097 : run test 172808 8 = true := by decide +kernel
/-- Rows 172816 to 172823. -/
theorem rows098 : run test 172816 8 = true := by decide +kernel
/-- Rows 172824 to 172831. -/
theorem rows099 : run test 172824 8 = true := by decide +kernel
/-- Rows 172832 to 172839. -/
theorem rows100 : run test 172832 8 = true := by decide +kernel
/-- Rows 172840 to 172847. -/
theorem rows101 : run test 172840 8 = true := by decide +kernel
/-- Rows 172848 to 172855. -/
theorem rows102 : run test 172848 8 = true := by decide +kernel
/-- Rows 172856 to 172863. -/
theorem rows103 : run test 172856 8 = true := by decide +kernel
/-- Rows 172864 to 172871. -/
theorem rows104 : run test 172864 8 = true := by decide +kernel
/-- Rows 172872 to 172879. -/
theorem rows105 : run test 172872 8 = true := by decide +kernel
/-- Rows 172880 to 172887. -/
theorem rows106 : run test 172880 8 = true := by decide +kernel
/-- Rows 172888 to 172895. -/
theorem rows107 : run test 172888 8 = true := by decide +kernel
/-- Rows 172896 to 172903. -/
theorem rows108 : run test 172896 8 = true := by decide +kernel
/-- Rows 172904 to 172911. -/
theorem rows109 : run test 172904 8 = true := by decide +kernel
/-- Rows 172912 to 172919. -/
theorem rows110 : run test 172912 8 = true := by decide +kernel
/-- Rows 172920 to 172927. -/
theorem rows111 : run test 172920 8 = true := by decide +kernel
/-- Rows 172928 to 172935. -/
theorem rows112 : run test 172928 8 = true := by decide +kernel
/-- Rows 172936 to 172943. -/
theorem rows113 : run test 172936 8 = true := by decide +kernel
/-- Rows 172944 to 172951. -/
theorem rows114 : run test 172944 8 = true := by decide +kernel
/-- Rows 172952 to 172959. -/
theorem rows115 : run test 172952 8 = true := by decide +kernel
/-- Rows 172960 to 172967. -/
theorem rows116 : run test 172960 8 = true := by decide +kernel
/-- Rows 172968 to 172975. -/
theorem rows117 : run test 172968 8 = true := by decide +kernel
/-- Rows 172976 to 172983. -/
theorem rows118 : run test 172976 8 = true := by decide +kernel
/-- Rows 172984 to 172991. -/
theorem rows119 : run test 172984 8 = true := by decide +kernel
/-- Rows 172992 to 172999. -/
theorem rows120 : run test 172992 8 = true := by decide +kernel
/-- Rows 173000 to 173007. -/
theorem rows121 : run test 173000 8 = true := by decide +kernel
/-- Rows 173008 to 173015. -/
theorem rows122 : run test 173008 8 = true := by decide +kernel
/-- Rows 173016 to 173023. -/
theorem rows123 : run test 173016 8 = true := by decide +kernel
/-- Rows 173024 to 173031. -/
theorem rows124 : run test 173024 8 = true := by decide +kernel
/-- Rows 173032 to 173039. -/
theorem rows125 : run test 173032 8 = true := by decide +kernel
/-- Rows 173040 to 173047. -/
theorem rows126 : run test 173040 8 = true := by decide +kernel
/-- Rows 173048 to 173055. -/
theorem rows127 : run test 173048 8 = true := by decide +kernel

/-- Rows 172032 to 172159 pass. -/
theorem upto0016 : Upto test 172032 128 :=
  Upto.nil (p := test) (a := 172032) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 172032 to 172287 pass. -/
theorem upto0032 : Upto test 172032 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 172032 to 172415 pass. -/
theorem upto0048 : Upto test 172032 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 172032 to 172543 pass. -/
theorem upto0064 : Upto test 172032 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 172032 to 172671 pass. -/
theorem upto0080 : Upto test 172032 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 172032 to 172799 pass. -/
theorem upto0096 : Upto test 172032 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 172032 to 172927 pass. -/
theorem upto0112 : Upto test 172032 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 172032 to 173055 pass. -/
theorem rows : Upto test 172032 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part168

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part107
import Growth1324.Upper.Data.Rows.Outputs.Part108
import Growth1324.Upper.Data.Rows.Outputs.Part110
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part138

/-! Rows 206848 to 207871 of the row test, window 202 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part202` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part202
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[563,564,588,589,613,614,615,748,752,755,782,786,789,790,799,807,808,
    809,810,811],[202],[70,73,76,93,94,97,98,99,100,101],[8211,8212,8213,8214,8215,8216,8217,8218,8219,8220,8221,8222,
    8223,8224,8225,8226,8227,8228,8229,8230,8231,8232,8233,8234,8235,8236,8237,8238,8239,8240,8241,8242,8243,8244,
    8245,8246,8247,8248,8249,8250,8251,8252,8253,8254,8255,8256,8257,8258,8259,8260,8398,8399,8400,8401,8402,8403,
    8404,8405,8406,8407,8408,8409,8410,8411,8412,8413,8414,8415,8416,8417,8418,8419,8420,8421,8422,8423,8424,8425,
    8426,8427,8428,8429,8430,8603,8604,8605,8606,8607,8608,8609,8610,8611,8612,8613,8614,8615,8616,8617,8618,8619,
    8620,8621,8622,8623,8624,8625,8626,8627,8628,8629,8630,8631,8632,8633,8634,8635,8636,8637,8638,8639,8640,8641,
    8642,8643,8644,8645,8646,8647,8648,8649,8650,10180,10181,10182,10183,10184,10185,10186,10206,10207,10208,10209,
    10210,10236,10237,10238,10239,10240,10241,10242,10567,10568,10569,10570,10571,10572,10595,10596,10623,10624,10625,
    10626,10627,10628,10696,10756,10757,10758,10759,10760,10761,10762,10763,10764,10765,10766,10767,10768,10769,10770,
    10771,10772],[97,98,101],[746,747,748],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 755 (.fork 613 (.fork 588 (.fork 564 (.fork 563 (.one 563 Edges.chunk00563) (.one 564
    Edges.chunk00564)) (.one 588 Edges.chunk00588)) (.fork 589 (.one 589 Edges.chunk00589) (.one 613
    Edges.chunk00613))) (.fork 748 (.fork 615 (.fork 614 (.one 614 Edges.chunk00614) (.one 615 Edges.chunk00615))
    (.one 748 Edges.chunk00748)) (.fork 752 (.one 752 Edges.chunk00752) (.one 755 Edges.chunk00755)))) (.fork 799
    (.fork 789 (.fork 786 (.fork 782 (.one 782 Edges.chunk00782) (.one 786 Edges.chunk00786)) (.one 789
    Edges.chunk00789)) (.fork 790 (.one 790 Edges.chunk00790) (.one 799 Edges.chunk00799))) (.fork 809 (.fork 808
    (.fork 807 (.one 807 Edges.chunk00807) (.one 808 Edges.chunk00808)) (.one 809 Edges.chunk00809)) (.fork 810
    (.one 810 Edges.chunk00810) (.one 811 Edges.chunk00811)))))
  gauge := ChunkTree.get (.one 202 Gauges.chunk00202)
  start := ChunkTree.get (.fork 94 (.fork 76 (.fork 73 (.fork 70 (.one 70 OutputStarts.chunk00070) (.one 73
    OutputStarts.chunk00073)) (.one 76 OutputStarts.chunk00076)) (.fork 93 (.one 93 OutputStarts.chunk00093) (.one 94
    OutputStarts.chunk00094))) (.fork 99 (.fork 98 (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98
    OutputStarts.chunk00098)) (.one 99 OutputStarts.chunk00099)) (.fork 100 (.one 100 OutputStarts.chunk00100)
    (.one 101 OutputStarts.chunk00101))))
  out := ChunkTree.get (.fork 8610 (.fork 8256 (.fork 8233 (.fork 8222 (.fork 8216 (.fork 8213 (.fork 8212
    (.fork 8211 (.one 8211 Outputs.chunk08211) (.one 8212 Outputs.chunk08212)) (.one 8213 Outputs.chunk08213))
    (.fork 8215 (.fork 8214 (.one 8214 Outputs.chunk08214) (.one 8215 Outputs.chunk08215)) (.one 8216
    Outputs.chunk08216))) (.fork 8219 (.fork 8218 (.fork 8217 (.one 8217 Outputs.chunk08217) (.one 8218
    Outputs.chunk08218)) (.one 8219 Outputs.chunk08219)) (.fork 8221 (.fork 8220 (.one 8220 Outputs.chunk08220)
    (.one 8221 Outputs.chunk08221)) (.one 8222 Outputs.chunk08222)))) (.fork 8228 (.fork 8225 (.fork 8224 (.fork 8223
    (.one 8223 Outputs.chunk08223) (.one 8224 Outputs.chunk08224)) (.one 8225 Outputs.chunk08225)) (.fork 8227
    (.fork 8226 (.one 8226 Outputs.chunk08226) (.one 8227 Outputs.chunk08227)) (.one 8228 Outputs.chunk08228)))
    (.fork 8231 (.fork 8230 (.fork 8229 (.one 8229 Outputs.chunk08229) (.one 8230 Outputs.chunk08230)) (.one 8231
    Outputs.chunk08231)) (.fork 8232 (.one 8232 Outputs.chunk08232) (.one 8233 Outputs.chunk08233))))) (.fork 8245
    (.fork 8239 (.fork 8236 (.fork 8235 (.fork 8234 (.one 8234 Outputs.chunk08234) (.one 8235 Outputs.chunk08235))
    (.one 8236 Outputs.chunk08236)) (.fork 8238 (.fork 8237 (.one 8237 Outputs.chunk08237) (.one 8238
    Outputs.chunk08238)) (.one 8239 Outputs.chunk08239))) (.fork 8242 (.fork 8241 (.fork 8240 (.one 8240
    Outputs.chunk08240) (.one 8241 Outputs.chunk08241)) (.one 8242 Outputs.chunk08242)) (.fork 8244 (.fork 8243
    (.one 8243 Outputs.chunk08243) (.one 8244 Outputs.chunk08244)) (.one 8245 Outputs.chunk08245)))) (.fork 8251
    (.fork 8248 (.fork 8247 (.fork 8246 (.one 8246 Outputs.chunk08246) (.one 8247 Outputs.chunk08247)) (.one 8248
    Outputs.chunk08248)) (.fork 8250 (.fork 8249 (.one 8249 Outputs.chunk08249) (.one 8250 Outputs.chunk08250))
    (.one 8251 Outputs.chunk08251))) (.fork 8254 (.fork 8253 (.fork 8252 (.one 8252 Outputs.chunk08252) (.one 8253
    Outputs.chunk08253)) (.one 8254 Outputs.chunk08254)) (.fork 8255 (.one 8255 Outputs.chunk08255) (.one 8256
    Outputs.chunk08256)))))) (.fork 8416 (.fork 8405 (.fork 8399 (.fork 8259 (.fork 8258 (.fork 8257 (.one 8257
    Outputs.chunk08257) (.one 8258 Outputs.chunk08258)) (.one 8259 Outputs.chunk08259)) (.fork 8398 (.fork 8260
    (.one 8260 Outputs.chunk08260) (.one 8398 Outputs.chunk08398)) (.one 8399 Outputs.chunk08399))) (.fork 8402
    (.fork 8401 (.fork 8400 (.one 8400 Outputs.chunk08400) (.one 8401 Outputs.chunk08401)) (.one 8402
    Outputs.chunk08402)) (.fork 8404 (.fork 8403 (.one 8403 Outputs.chunk08403) (.one 8404 Outputs.chunk08404))
    (.one 8405 Outputs.chunk08405)))) (.fork 8411 (.fork 8408 (.fork 8407 (.fork 8406 (.one 8406 Outputs.chunk08406)
    (.one 8407 Outputs.chunk08407)) (.one 8408 Outputs.chunk08408)) (.fork 8410 (.fork 8409 (.one 8409
    Outputs.chunk08409) (.one 8410 Outputs.chunk08410)) (.one 8411 Outputs.chunk08411))) (.fork 8414 (.fork 8413
    (.fork 8412 (.one 8412 Outputs.chunk08412) (.one 8413 Outputs.chunk08413)) (.one 8414 Outputs.chunk08414))
    (.fork 8415 (.one 8415 Outputs.chunk08415) (.one 8416 Outputs.chunk08416))))) (.fork 8427 (.fork 8422 (.fork 8419
    (.fork 8418 (.fork 8417 (.one 8417 Outputs.chunk08417) (.one 8418 Outputs.chunk08418)) (.one 8419
    Outputs.chunk08419)) (.fork 8421 (.fork 8420 (.one 8420 Outputs.chunk08420) (.one 8421 Outputs.chunk08421))
    (.one 8422 Outputs.chunk08422))) (.fork 8425 (.fork 8424 (.fork 8423 (.one 8423 Outputs.chunk08423) (.one 8424
    Outputs.chunk08424)) (.one 8425 Outputs.chunk08425)) (.fork 8426 (.one 8426 Outputs.chunk08426) (.one 8427
    Outputs.chunk08427)))) (.fork 8605 (.fork 8430 (.fork 8429 (.fork 8428 (.one 8428 Outputs.chunk08428) (.one 8429
    Outputs.chunk08429)) (.one 8430 Outputs.chunk08430)) (.fork 8604 (.fork 8603 (.one 8603 Outputs.chunk08603)
    (.one 8604 Outputs.chunk08604)) (.one 8605 Outputs.chunk08605))) (.fork 8608 (.fork 8607 (.fork 8606 (.one 8606
    Outputs.chunk08606) (.one 8607 Outputs.chunk08607)) (.one 8608 Outputs.chunk08608)) (.fork 8609 (.one 8609
    Outputs.chunk08609) (.one 8610 Outputs.chunk08610))))))) (.fork 10185 (.fork 8633 (.fork 8622 (.fork 8616
    (.fork 8613 (.fork 8612 (.fork 8611 (.one 8611 Outputs.chunk08611) (.one 8612 Outputs.chunk08612)) (.one 8613
    Outputs.chunk08613)) (.fork 8615 (.fork 8614 (.one 8614 Outputs.chunk08614) (.one 8615 Outputs.chunk08615))
    (.one 8616 Outputs.chunk08616))) (.fork 8619 (.fork 8618 (.fork 8617 (.one 8617 Outputs.chunk08617) (.one 8618
    Outputs.chunk08618)) (.one 8619 Outputs.chunk08619)) (.fork 8621 (.fork 8620 (.one 8620 Outputs.chunk08620)
    (.one 8621 Outputs.chunk08621)) (.one 8622 Outputs.chunk08622)))) (.fork 8628 (.fork 8625 (.fork 8624 (.fork 8623
    (.one 8623 Outputs.chunk08623) (.one 8624 Outputs.chunk08624)) (.one 8625 Outputs.chunk08625)) (.fork 8627
    (.fork 8626 (.one 8626 Outputs.chunk08626) (.one 8627 Outputs.chunk08627)) (.one 8628 Outputs.chunk08628)))
    (.fork 8631 (.fork 8630 (.fork 8629 (.one 8629 Outputs.chunk08629) (.one 8630 Outputs.chunk08630)) (.one 8631
    Outputs.chunk08631)) (.fork 8632 (.one 8632 Outputs.chunk08632) (.one 8633 Outputs.chunk08633))))) (.fork 8645
    (.fork 8639 (.fork 8636 (.fork 8635 (.fork 8634 (.one 8634 Outputs.chunk08634) (.one 8635 Outputs.chunk08635))
    (.one 8636 Outputs.chunk08636)) (.fork 8638 (.fork 8637 (.one 8637 Outputs.chunk08637) (.one 8638
    Outputs.chunk08638)) (.one 8639 Outputs.chunk08639))) (.fork 8642 (.fork 8641 (.fork 8640 (.one 8640
    Outputs.chunk08640) (.one 8641 Outputs.chunk08641)) (.one 8642 Outputs.chunk08642)) (.fork 8644 (.fork 8643
    (.one 8643 Outputs.chunk08643) (.one 8644 Outputs.chunk08644)) (.one 8645 Outputs.chunk08645)))) (.fork 10180
    (.fork 8648 (.fork 8647 (.fork 8646 (.one 8646 Outputs.chunk08646) (.one 8647 Outputs.chunk08647)) (.one 8648
    Outputs.chunk08648)) (.fork 8650 (.fork 8649 (.one 8649 Outputs.chunk08649) (.one 8650 Outputs.chunk08650))
    (.one 10180 Outputs.chunk10180))) (.fork 10183 (.fork 10182 (.fork 10181 (.one 10181 Outputs.chunk10181)
    (.one 10182 Outputs.chunk10182)) (.one 10183 Outputs.chunk10183)) (.fork 10184 (.one 10184 Outputs.chunk10184)
    (.one 10185 Outputs.chunk10185)))))) (.fork 10624 (.fork 10241 (.fork 10210 (.fork 10207 (.fork 10206
    (.fork 10186 (.one 10186 Outputs.chunk10186) (.one 10206 Outputs.chunk10206)) (.one 10207 Outputs.chunk10207))
    (.fork 10209 (.fork 10208 (.one 10208 Outputs.chunk10208) (.one 10209 Outputs.chunk10209)) (.one 10210
    Outputs.chunk10210))) (.fork 10238 (.fork 10237 (.fork 10236 (.one 10236 Outputs.chunk10236) (.one 10237
    Outputs.chunk10237)) (.one 10238 Outputs.chunk10238)) (.fork 10240 (.fork 10239 (.one 10239 Outputs.chunk10239)
    (.one 10240 Outputs.chunk10240)) (.one 10241 Outputs.chunk10241)))) (.fork 10571 (.fork 10568 (.fork 10567
    (.fork 10242 (.one 10242 Outputs.chunk10242) (.one 10567 Outputs.chunk10567)) (.one 10568 Outputs.chunk10568))
    (.fork 10570 (.fork 10569 (.one 10569 Outputs.chunk10569) (.one 10570 Outputs.chunk10570)) (.one 10571
    Outputs.chunk10571))) (.fork 10596 (.fork 10595 (.fork 10572 (.one 10572 Outputs.chunk10572) (.one 10595
    Outputs.chunk10595)) (.one 10596 Outputs.chunk10596)) (.fork 10623 (.one 10623 Outputs.chunk10623) (.one 10624
    Outputs.chunk10624))))) (.fork 10761 (.fork 10756 (.fork 10627 (.fork 10626 (.fork 10625 (.one 10625
    Outputs.chunk10625) (.one 10626 Outputs.chunk10626)) (.one 10627 Outputs.chunk10627)) (.fork 10696 (.fork 10628
    (.one 10628 Outputs.chunk10628) (.one 10696 Outputs.chunk10696)) (.one 10756 Outputs.chunk10756))) (.fork 10759
    (.fork 10758 (.fork 10757 (.one 10757 Outputs.chunk10757) (.one 10758 Outputs.chunk10758)) (.one 10759
    Outputs.chunk10759)) (.fork 10760 (.one 10760 Outputs.chunk10760) (.one 10761 Outputs.chunk10761)))) (.fork 10767
    (.fork 10764 (.fork 10763 (.fork 10762 (.one 10762 Outputs.chunk10762) (.one 10763 Outputs.chunk10763))
    (.one 10764 Outputs.chunk10764)) (.fork 10766 (.fork 10765 (.one 10765 Outputs.chunk10765) (.one 10766
    Outputs.chunk10766)) (.one 10767 Outputs.chunk10767))) (.fork 10770 (.fork 10769 (.fork 10768 (.one 10768
    Outputs.chunk10768) (.one 10769 Outputs.chunk10769)) (.one 10770 Outputs.chunk10770)) (.fork 10771 (.one 10771
    Outputs.chunk10771) (.one 10772 Outputs.chunk10772))))))))
  cstart := ChunkTree.get (.fork 98 (.fork 97 (.one 97 CopyStarts.chunk00097) (.one 98 CopyStarts.chunk00098))
    (.one 101 CopyStarts.chunk00101))
  copy := ChunkTree.get (.fork 747 (.fork 746 (.one 746 Copies.chunk00746) (.one 747 Copies.chunk00747)) (.one 748
    Copies.chunk00748))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 206848 to 206855. -/
theorem rows000 : run test 206848 8 = true := by decide +kernel
/-- Rows 206856 to 206863. -/
theorem rows001 : run test 206856 8 = true := by decide +kernel
/-- Rows 206864 to 206871. -/
theorem rows002 : run test 206864 8 = true := by decide +kernel
/-- Rows 206872 to 206879. -/
theorem rows003 : run test 206872 8 = true := by decide +kernel
/-- Rows 206880 to 206887. -/
theorem rows004 : run test 206880 8 = true := by decide +kernel
/-- Rows 206888 to 206895. -/
theorem rows005 : run test 206888 8 = true := by decide +kernel
/-- Rows 206896 to 206903. -/
theorem rows006 : run test 206896 8 = true := by decide +kernel
/-- Rows 206904 to 206911. -/
theorem rows007 : run test 206904 8 = true := by decide +kernel
/-- Rows 206912 to 206919. -/
theorem rows008 : run test 206912 8 = true := by decide +kernel
/-- Rows 206920 to 206927. -/
theorem rows009 : run test 206920 8 = true := by decide +kernel
/-- Rows 206928 to 206935. -/
theorem rows010 : run test 206928 8 = true := by decide +kernel
/-- Rows 206936 to 206943. -/
theorem rows011 : run test 206936 8 = true := by decide +kernel
/-- Rows 206944 to 206951. -/
theorem rows012 : run test 206944 8 = true := by decide +kernel
/-- Rows 206952 to 206959. -/
theorem rows013 : run test 206952 8 = true := by decide +kernel
/-- Rows 206960 to 206967. -/
theorem rows014 : run test 206960 8 = true := by decide +kernel
/-- Rows 206968 to 206975. -/
theorem rows015 : run test 206968 8 = true := by decide +kernel
/-- Rows 206976 to 206983. -/
theorem rows016 : run test 206976 8 = true := by decide +kernel
/-- Rows 206984 to 206991. -/
theorem rows017 : run test 206984 8 = true := by decide +kernel
/-- Rows 206992 to 206999. -/
theorem rows018 : run test 206992 8 = true := by decide +kernel
/-- Rows 207000 to 207007. -/
theorem rows019 : run test 207000 8 = true := by decide +kernel
/-- Rows 207008 to 207015. -/
theorem rows020 : run test 207008 8 = true := by decide +kernel
/-- Rows 207016 to 207023. -/
theorem rows021 : run test 207016 8 = true := by decide +kernel
/-- Rows 207024 to 207031. -/
theorem rows022 : run test 207024 8 = true := by decide +kernel
/-- Rows 207032 to 207039. -/
theorem rows023 : run test 207032 8 = true := by decide +kernel
/-- Rows 207040 to 207047. -/
theorem rows024 : run test 207040 8 = true := by decide +kernel
/-- Rows 207048 to 207055. -/
theorem rows025 : run test 207048 8 = true := by decide +kernel
/-- Rows 207056 to 207063. -/
theorem rows026 : run test 207056 8 = true := by decide +kernel
/-- Rows 207064 to 207071. -/
theorem rows027 : run test 207064 8 = true := by decide +kernel
/-- Rows 207072 to 207079. -/
theorem rows028 : run test 207072 8 = true := by decide +kernel
/-- Rows 207080 to 207087. -/
theorem rows029 : run test 207080 8 = true := by decide +kernel
/-- Rows 207088 to 207095. -/
theorem rows030 : run test 207088 8 = true := by decide +kernel
/-- Rows 207096 to 207103. -/
theorem rows031 : run test 207096 8 = true := by decide +kernel
/-- Rows 207104 to 207111. -/
theorem rows032 : run test 207104 8 = true := by decide +kernel
/-- Rows 207112 to 207119. -/
theorem rows033 : run test 207112 8 = true := by decide +kernel
/-- Rows 207120 to 207127. -/
theorem rows034 : run test 207120 8 = true := by decide +kernel
/-- Rows 207128 to 207135. -/
theorem rows035 : run test 207128 8 = true := by decide +kernel
/-- Rows 207136 to 207143. -/
theorem rows036 : run test 207136 8 = true := by decide +kernel
/-- Rows 207144 to 207151. -/
theorem rows037 : run test 207144 8 = true := by decide +kernel
/-- Rows 207152 to 207159. -/
theorem rows038 : run test 207152 8 = true := by decide +kernel
/-- Rows 207160 to 207167. -/
theorem rows039 : run test 207160 8 = true := by decide +kernel
/-- Rows 207168 to 207175. -/
theorem rows040 : run test 207168 8 = true := by decide +kernel
/-- Rows 207176 to 207183. -/
theorem rows041 : run test 207176 8 = true := by decide +kernel
/-- Rows 207184 to 207191. -/
theorem rows042 : run test 207184 8 = true := by decide +kernel
/-- Rows 207192 to 207199. -/
theorem rows043 : run test 207192 8 = true := by decide +kernel
/-- Rows 207200 to 207207. -/
theorem rows044 : run test 207200 8 = true := by decide +kernel
/-- Rows 207208 to 207215. -/
theorem rows045 : run test 207208 8 = true := by decide +kernel
/-- Rows 207216 to 207223. -/
theorem rows046 : run test 207216 8 = true := by decide +kernel
/-- Rows 207224 to 207231. -/
theorem rows047 : run test 207224 8 = true := by decide +kernel
/-- Rows 207232 to 207239. -/
theorem rows048 : run test 207232 8 = true := by decide +kernel
/-- Rows 207240 to 207247. -/
theorem rows049 : run test 207240 8 = true := by decide +kernel
/-- Rows 207248 to 207255. -/
theorem rows050 : run test 207248 8 = true := by decide +kernel
/-- Rows 207256 to 207263. -/
theorem rows051 : run test 207256 8 = true := by decide +kernel
/-- Rows 207264 to 207271. -/
theorem rows052 : run test 207264 8 = true := by decide +kernel
/-- Rows 207272 to 207279. -/
theorem rows053 : run test 207272 8 = true := by decide +kernel
/-- Rows 207280 to 207287. -/
theorem rows054 : run test 207280 8 = true := by decide +kernel
/-- Rows 207288 to 207295. -/
theorem rows055 : run test 207288 8 = true := by decide +kernel
/-- Rows 207296 to 207303. -/
theorem rows056 : run test 207296 8 = true := by decide +kernel
/-- Rows 207304 to 207311. -/
theorem rows057 : run test 207304 8 = true := by decide +kernel
/-- Rows 207312 to 207319. -/
theorem rows058 : run test 207312 8 = true := by decide +kernel
/-- Rows 207320 to 207327. -/
theorem rows059 : run test 207320 8 = true := by decide +kernel
/-- Rows 207328 to 207335. -/
theorem rows060 : run test 207328 8 = true := by decide +kernel
/-- Rows 207336 to 207343. -/
theorem rows061 : run test 207336 8 = true := by decide +kernel
/-- Rows 207344 to 207351. -/
theorem rows062 : run test 207344 8 = true := by decide +kernel
/-- Rows 207352 to 207359. -/
theorem rows063 : run test 207352 8 = true := by decide +kernel
/-- Rows 207360 to 207367. -/
theorem rows064 : run test 207360 8 = true := by decide +kernel
/-- Rows 207368 to 207375. -/
theorem rows065 : run test 207368 8 = true := by decide +kernel
/-- Rows 207376 to 207383. -/
theorem rows066 : run test 207376 8 = true := by decide +kernel
/-- Rows 207384 to 207391. -/
theorem rows067 : run test 207384 8 = true := by decide +kernel
/-- Rows 207392 to 207399. -/
theorem rows068 : run test 207392 8 = true := by decide +kernel
/-- Rows 207400 to 207407. -/
theorem rows069 : run test 207400 8 = true := by decide +kernel
/-- Rows 207408 to 207415. -/
theorem rows070 : run test 207408 8 = true := by decide +kernel
/-- Rows 207416 to 207423. -/
theorem rows071 : run test 207416 8 = true := by decide +kernel
/-- Rows 207424 to 207431. -/
theorem rows072 : run test 207424 8 = true := by decide +kernel
/-- Rows 207432 to 207439. -/
theorem rows073 : run test 207432 8 = true := by decide +kernel
/-- Rows 207440 to 207447. -/
theorem rows074 : run test 207440 8 = true := by decide +kernel
/-- Rows 207448 to 207455. -/
theorem rows075 : run test 207448 8 = true := by decide +kernel
/-- Rows 207456 to 207463. -/
theorem rows076 : run test 207456 8 = true := by decide +kernel
/-- Rows 207464 to 207471. -/
theorem rows077 : run test 207464 8 = true := by decide +kernel
/-- Rows 207472 to 207479. -/
theorem rows078 : run test 207472 8 = true := by decide +kernel
/-- Rows 207480 to 207487. -/
theorem rows079 : run test 207480 8 = true := by decide +kernel
/-- Rows 207488 to 207495. -/
theorem rows080 : run test 207488 8 = true := by decide +kernel
/-- Rows 207496 to 207503. -/
theorem rows081 : run test 207496 8 = true := by decide +kernel
/-- Rows 207504 to 207511. -/
theorem rows082 : run test 207504 8 = true := by decide +kernel
/-- Rows 207512 to 207519. -/
theorem rows083 : run test 207512 8 = true := by decide +kernel
/-- Rows 207520 to 207527. -/
theorem rows084 : run test 207520 8 = true := by decide +kernel
/-- Rows 207528 to 207535. -/
theorem rows085 : run test 207528 8 = true := by decide +kernel
/-- Rows 207536 to 207543. -/
theorem rows086 : run test 207536 8 = true := by decide +kernel
/-- Rows 207544 to 207551. -/
theorem rows087 : run test 207544 8 = true := by decide +kernel
/-- Rows 207552 to 207559. -/
theorem rows088 : run test 207552 8 = true := by decide +kernel
/-- Rows 207560 to 207567. -/
theorem rows089 : run test 207560 8 = true := by decide +kernel
/-- Rows 207568 to 207575. -/
theorem rows090 : run test 207568 8 = true := by decide +kernel
/-- Rows 207576 to 207583. -/
theorem rows091 : run test 207576 8 = true := by decide +kernel
/-- Rows 207584 to 207591. -/
theorem rows092 : run test 207584 8 = true := by decide +kernel
/-- Rows 207592 to 207599. -/
theorem rows093 : run test 207592 8 = true := by decide +kernel
/-- Rows 207600 to 207607. -/
theorem rows094 : run test 207600 8 = true := by decide +kernel
/-- Rows 207608 to 207615. -/
theorem rows095 : run test 207608 8 = true := by decide +kernel
/-- Rows 207616 to 207623. -/
theorem rows096 : run test 207616 8 = true := by decide +kernel
/-- Rows 207624 to 207631. -/
theorem rows097 : run test 207624 8 = true := by decide +kernel
/-- Rows 207632 to 207639. -/
theorem rows098 : run test 207632 8 = true := by decide +kernel
/-- Rows 207640 to 207647. -/
theorem rows099 : run test 207640 8 = true := by decide +kernel
/-- Rows 207648 to 207655. -/
theorem rows100 : run test 207648 8 = true := by decide +kernel
/-- Rows 207656 to 207663. -/
theorem rows101 : run test 207656 8 = true := by decide +kernel
/-- Rows 207664 to 207671. -/
theorem rows102 : run test 207664 8 = true := by decide +kernel
/-- Rows 207672 to 207679. -/
theorem rows103 : run test 207672 8 = true := by decide +kernel
/-- Rows 207680 to 207687. -/
theorem rows104 : run test 207680 8 = true := by decide +kernel
/-- Rows 207688 to 207695. -/
theorem rows105 : run test 207688 8 = true := by decide +kernel
/-- Rows 207696 to 207703. -/
theorem rows106 : run test 207696 8 = true := by decide +kernel
/-- Rows 207704 to 207711. -/
theorem rows107 : run test 207704 8 = true := by decide +kernel
/-- Rows 207712 to 207719. -/
theorem rows108 : run test 207712 8 = true := by decide +kernel
/-- Rows 207720 to 207727. -/
theorem rows109 : run test 207720 8 = true := by decide +kernel
/-- Rows 207728 to 207735. -/
theorem rows110 : run test 207728 8 = true := by decide +kernel
/-- Rows 207736 to 207743. -/
theorem rows111 : run test 207736 8 = true := by decide +kernel
/-- Rows 207744 to 207751. -/
theorem rows112 : run test 207744 8 = true := by decide +kernel
/-- Rows 207752 to 207759. -/
theorem rows113 : run test 207752 8 = true := by decide +kernel
/-- Rows 207760 to 207767. -/
theorem rows114 : run test 207760 8 = true := by decide +kernel
/-- Rows 207768 to 207775. -/
theorem rows115 : run test 207768 8 = true := by decide +kernel
/-- Rows 207776 to 207783. -/
theorem rows116 : run test 207776 8 = true := by decide +kernel
/-- Rows 207784 to 207791. -/
theorem rows117 : run test 207784 8 = true := by decide +kernel
/-- Rows 207792 to 207799. -/
theorem rows118 : run test 207792 8 = true := by decide +kernel
/-- Rows 207800 to 207807. -/
theorem rows119 : run test 207800 8 = true := by decide +kernel
/-- Rows 207808 to 207815. -/
theorem rows120 : run test 207808 8 = true := by decide +kernel
/-- Rows 207816 to 207823. -/
theorem rows121 : run test 207816 8 = true := by decide +kernel
/-- Rows 207824 to 207831. -/
theorem rows122 : run test 207824 8 = true := by decide +kernel
/-- Rows 207832 to 207839. -/
theorem rows123 : run test 207832 8 = true := by decide +kernel
/-- Rows 207840 to 207847. -/
theorem rows124 : run test 207840 8 = true := by decide +kernel
/-- Rows 207848 to 207855. -/
theorem rows125 : run test 207848 8 = true := by decide +kernel
/-- Rows 207856 to 207863. -/
theorem rows126 : run test 207856 8 = true := by decide +kernel
/-- Rows 207864 to 207871. -/
theorem rows127 : run test 207864 8 = true := by decide +kernel

/-- Rows 206848 to 206975 pass. -/
theorem upto0016 : Upto test 206848 128 :=
  Upto.nil (p := test) (a := 206848) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 206848 to 207103 pass. -/
theorem upto0032 : Upto test 206848 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 206848 to 207231 pass. -/
theorem upto0048 : Upto test 206848 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 206848 to 207359 pass. -/
theorem upto0064 : Upto test 206848 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 206848 to 207487 pass. -/
theorem upto0080 : Upto test 206848 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 206848 to 207615 pass. -/
theorem upto0096 : Upto test 206848 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 206848 to 207743 pass. -/
theorem upto0112 : Upto test 206848 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 206848 to 207871 pass. -/
theorem rows : Upto test 206848 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part202

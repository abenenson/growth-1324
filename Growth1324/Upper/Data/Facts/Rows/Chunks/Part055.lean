import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part036

/-! Rows 56320 to 57343 of the row test, window 55 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part055` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part055
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[7,8,9,59,65,66,219,220,221,222,223],[55],[0,1,7,8,27,28],[244,245,
    246,247,248,249,252,253,254,255,256,257,258,259,260,261,264,265,266,267,268,269,270,274,275,276,277,278,281,282,
    283,284,285,289,290,291,292,296,297,298,299,300,301,1893,1894,1895,1896,1897,1898,1899,1900,1901,1902,1903,1904,
    1905,1906,1907,1908,1909,1910,1911,1912,1913,1914,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,
    2102,2103,2104,2105,2106,2107,2108,2109,2112,2114,2115,2116,2117,2829,2830,2831,2832,2833,2834,2835,2836,2837,
    2838,2839,2840,2841,2842,2843,2844,2845],[0,1,7,8,27,28],[82,83,84,85,86,87,88,89,90,91,92,93,202,225,226,227],[],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 66 (.fork 9 (.fork 8 (.fork 7 (.one 7 Edges.chunk00007) (.one 8 Edges.chunk00008))
    (.one 9 Edges.chunk00009)) (.fork 65 (.fork 59 (.one 59 Edges.chunk00059) (.one 65 Edges.chunk00065)) (.one 66
    Edges.chunk00066))) (.fork 221 (.fork 220 (.fork 219 (.one 219 Edges.chunk00219) (.one 220 Edges.chunk00220))
    (.one 221 Edges.chunk00221)) (.fork 222 (.one 222 Edges.chunk00222) (.one 223 Edges.chunk00223))))
  gauge := ChunkTree.get (.one 55 Gauges.chunk00055)
  start := ChunkTree.get (.fork 7 (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1
    OutputStarts.chunk00001)) (.one 7 OutputStarts.chunk00007)) (.fork 27 (.fork 8 (.one 8 OutputStarts.chunk00008)
    (.one 27 OutputStarts.chunk00027)) (.one 28 OutputStarts.chunk00028)))
  out := ChunkTree.get (.fork 1903 (.fork 277 (.fork 259 (.fork 252 (.fork 247 (.fork 245 (.fork 244 (.one 244
    Outputs.chunk00244) (.one 245 Outputs.chunk00245)) (.fork 246 (.one 246 Outputs.chunk00246) (.one 247
    Outputs.chunk00247))) (.fork 249 (.fork 248 (.one 248 Outputs.chunk00248) (.one 249 Outputs.chunk00249))
    (.one 252 Outputs.chunk00252))) (.fork 256 (.fork 254 (.fork 253 (.one 253 Outputs.chunk00253) (.one 254
    Outputs.chunk00254)) (.fork 255 (.one 255 Outputs.chunk00255) (.one 256 Outputs.chunk00256))) (.fork 258
    (.fork 257 (.one 257 Outputs.chunk00257) (.one 258 Outputs.chunk00258)) (.one 259 Outputs.chunk00259))))
    (.fork 268 (.fork 265 (.fork 261 (.fork 260 (.one 260 Outputs.chunk00260) (.one 261 Outputs.chunk00261))
    (.fork 264 (.one 264 Outputs.chunk00264) (.one 265 Outputs.chunk00265))) (.fork 267 (.fork 266 (.one 266
    Outputs.chunk00266) (.one 267 Outputs.chunk00267)) (.one 268 Outputs.chunk00268))) (.fork 274 (.fork 270
    (.fork 269 (.one 269 Outputs.chunk00269) (.one 270 Outputs.chunk00270)) (.one 274 Outputs.chunk00274)) (.fork 276
    (.fork 275 (.one 275 Outputs.chunk00275) (.one 276 Outputs.chunk00276)) (.one 277 Outputs.chunk00277)))))
    (.fork 299 (.fork 289 (.fork 283 (.fork 281 (.fork 278 (.one 278 Outputs.chunk00278) (.one 281
    Outputs.chunk00281)) (.fork 282 (.one 282 Outputs.chunk00282) (.one 283 Outputs.chunk00283))) (.fork 285
    (.fork 284 (.one 284 Outputs.chunk00284) (.one 285 Outputs.chunk00285)) (.one 289 Outputs.chunk00289)))
    (.fork 296 (.fork 291 (.fork 290 (.one 290 Outputs.chunk00290) (.one 291 Outputs.chunk00291)) (.fork 292
    (.one 292 Outputs.chunk00292) (.one 296 Outputs.chunk00296))) (.fork 298 (.fork 297 (.one 297 Outputs.chunk00297)
    (.one 298 Outputs.chunk00298)) (.one 299 Outputs.chunk00299)))) (.fork 1897 (.fork 1894 (.fork 301 (.fork 300
    (.one 300 Outputs.chunk00300) (.one 301 Outputs.chunk00301)) (.fork 1893 (.one 1893 Outputs.chunk01893)
    (.one 1894 Outputs.chunk01894))) (.fork 1896 (.fork 1895 (.one 1895 Outputs.chunk01895) (.one 1896
    Outputs.chunk01896)) (.one 1897 Outputs.chunk01897))) (.fork 1900 (.fork 1899 (.fork 1898 (.one 1898
    Outputs.chunk01898) (.one 1899 Outputs.chunk01899)) (.one 1900 Outputs.chunk01900)) (.fork 1902 (.fork 1901
    (.one 1901 Outputs.chunk01901) (.one 1902 Outputs.chunk01902)) (.one 1903 Outputs.chunk01903)))))) (.fork 2105
    (.fork 2092 (.fork 1910 (.fork 1907 (.fork 1905 (.fork 1904 (.one 1904 Outputs.chunk01904) (.one 1905
    Outputs.chunk01905)) (.fork 1906 (.one 1906 Outputs.chunk01906) (.one 1907 Outputs.chunk01907))) (.fork 1909
    (.fork 1908 (.one 1908 Outputs.chunk01908) (.one 1909 Outputs.chunk01909)) (.one 1910 Outputs.chunk01910)))
    (.fork 1914 (.fork 1912 (.fork 1911 (.one 1911 Outputs.chunk01911) (.one 1912 Outputs.chunk01912)) (.fork 1913
    (.one 1913 Outputs.chunk01913) (.one 1914 Outputs.chunk01914))) (.fork 2091 (.fork 2090 (.one 2090
    Outputs.chunk02090) (.one 2091 Outputs.chunk02091)) (.one 2092 Outputs.chunk02092)))) (.fork 2099 (.fork 2096
    (.fork 2094 (.fork 2093 (.one 2093 Outputs.chunk02093) (.one 2094 Outputs.chunk02094)) (.fork 2095 (.one 2095
    Outputs.chunk02095) (.one 2096 Outputs.chunk02096))) (.fork 2098 (.fork 2097 (.one 2097 Outputs.chunk02097)
    (.one 2098 Outputs.chunk02098)) (.one 2099 Outputs.chunk02099))) (.fork 2102 (.fork 2101 (.fork 2100 (.one 2100
    Outputs.chunk02100) (.one 2101 Outputs.chunk02101)) (.one 2102 Outputs.chunk02102)) (.fork 2104 (.fork 2103
    (.one 2103 Outputs.chunk02103) (.one 2104 Outputs.chunk02104)) (.one 2105 Outputs.chunk02105))))) (.fork 2832
    (.fork 2115 (.fork 2109 (.fork 2107 (.fork 2106 (.one 2106 Outputs.chunk02106) (.one 2107 Outputs.chunk02107))
    (.fork 2108 (.one 2108 Outputs.chunk02108) (.one 2109 Outputs.chunk02109))) (.fork 2114 (.fork 2112 (.one 2112
    Outputs.chunk02112) (.one 2114 Outputs.chunk02114)) (.one 2115 Outputs.chunk02115))) (.fork 2829 (.fork 2117
    (.fork 2116 (.one 2116 Outputs.chunk02116) (.one 2117 Outputs.chunk02117)) (.one 2829 Outputs.chunk02829))
    (.fork 2831 (.fork 2830 (.one 2830 Outputs.chunk02830) (.one 2831 Outputs.chunk02831)) (.one 2832
    Outputs.chunk02832)))) (.fork 2839 (.fork 2836 (.fork 2834 (.fork 2833 (.one 2833 Outputs.chunk02833) (.one 2834
    Outputs.chunk02834)) (.fork 2835 (.one 2835 Outputs.chunk02835) (.one 2836 Outputs.chunk02836))) (.fork 2838
    (.fork 2837 (.one 2837 Outputs.chunk02837) (.one 2838 Outputs.chunk02838)) (.one 2839 Outputs.chunk02839)))
    (.fork 2842 (.fork 2841 (.fork 2840 (.one 2840 Outputs.chunk02840) (.one 2841 Outputs.chunk02841)) (.one 2842
    Outputs.chunk02842)) (.fork 2844 (.fork 2843 (.one 2843 Outputs.chunk02843) (.one 2844 Outputs.chunk02844))
    (.one 2845 Outputs.chunk02845)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001))
    (.one 7 CopyStarts.chunk00007)) (.fork 27 (.fork 8 (.one 8 CopyStarts.chunk00008) (.one 27
    CopyStarts.chunk00027)) (.one 28 CopyStarts.chunk00028)))
  copy := ChunkTree.get (.fork 89 (.fork 85 (.fork 83 (.fork 82 (.one 82 Copies.chunk00082) (.one 83
    Copies.chunk00083)) (.fork 84 (.one 84 Copies.chunk00084) (.one 85 Copies.chunk00085))) (.fork 87 (.fork 86
    (.one 86 Copies.chunk00086) (.one 87 Copies.chunk00087)) (.fork 88 (.one 88 Copies.chunk00088) (.one 89
    Copies.chunk00089)))) (.fork 93 (.fork 91 (.fork 90 (.one 90 Copies.chunk00090) (.one 91 Copies.chunk00091))
    (.fork 92 (.one 92 Copies.chunk00092) (.one 93 Copies.chunk00093))) (.fork 225 (.fork 202 (.one 202
    Copies.chunk00202) (.one 225 Copies.chunk00225)) (.fork 226 (.one 226 Copies.chunk00226) (.one 227
    Copies.chunk00227)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 56320 to 56327. -/
theorem rows000 : run test 56320 8 = true := by decide +kernel
/-- Rows 56328 to 56335. -/
theorem rows001 : run test 56328 8 = true := by decide +kernel
/-- Rows 56336 to 56343. -/
theorem rows002 : run test 56336 8 = true := by decide +kernel
/-- Rows 56344 to 56351. -/
theorem rows003 : run test 56344 8 = true := by decide +kernel
/-- Rows 56352 to 56359. -/
theorem rows004 : run test 56352 8 = true := by decide +kernel
/-- Rows 56360 to 56367. -/
theorem rows005 : run test 56360 8 = true := by decide +kernel
/-- Rows 56368 to 56375. -/
theorem rows006 : run test 56368 8 = true := by decide +kernel
/-- Rows 56376 to 56383. -/
theorem rows007 : run test 56376 8 = true := by decide +kernel
/-- Rows 56384 to 56391. -/
theorem rows008 : run test 56384 8 = true := by decide +kernel
/-- Rows 56392 to 56399. -/
theorem rows009 : run test 56392 8 = true := by decide +kernel
/-- Rows 56400 to 56407. -/
theorem rows010 : run test 56400 8 = true := by decide +kernel
/-- Rows 56408 to 56415. -/
theorem rows011 : run test 56408 8 = true := by decide +kernel
/-- Rows 56416 to 56423. -/
theorem rows012 : run test 56416 8 = true := by decide +kernel
/-- Rows 56424 to 56431. -/
theorem rows013 : run test 56424 8 = true := by decide +kernel
/-- Rows 56432 to 56439. -/
theorem rows014 : run test 56432 8 = true := by decide +kernel
/-- Rows 56440 to 56447. -/
theorem rows015 : run test 56440 8 = true := by decide +kernel
/-- Rows 56448 to 56455. -/
theorem rows016 : run test 56448 8 = true := by decide +kernel
/-- Rows 56456 to 56463. -/
theorem rows017 : run test 56456 8 = true := by decide +kernel
/-- Rows 56464 to 56471. -/
theorem rows018 : run test 56464 8 = true := by decide +kernel
/-- Rows 56472 to 56479. -/
theorem rows019 : run test 56472 8 = true := by decide +kernel
/-- Rows 56480 to 56487. -/
theorem rows020 : run test 56480 8 = true := by decide +kernel
/-- Rows 56488 to 56495. -/
theorem rows021 : run test 56488 8 = true := by decide +kernel
/-- Rows 56496 to 56503. -/
theorem rows022 : run test 56496 8 = true := by decide +kernel
/-- Rows 56504 to 56511. -/
theorem rows023 : run test 56504 8 = true := by decide +kernel
/-- Rows 56512 to 56519. -/
theorem rows024 : run test 56512 8 = true := by decide +kernel
/-- Rows 56520 to 56527. -/
theorem rows025 : run test 56520 8 = true := by decide +kernel
/-- Rows 56528 to 56535. -/
theorem rows026 : run test 56528 8 = true := by decide +kernel
/-- Rows 56536 to 56543. -/
theorem rows027 : run test 56536 8 = true := by decide +kernel
/-- Rows 56544 to 56551. -/
theorem rows028 : run test 56544 8 = true := by decide +kernel
/-- Rows 56552 to 56559. -/
theorem rows029 : run test 56552 8 = true := by decide +kernel
/-- Rows 56560 to 56567. -/
theorem rows030 : run test 56560 8 = true := by decide +kernel
/-- Rows 56568 to 56575. -/
theorem rows031 : run test 56568 8 = true := by decide +kernel
/-- Rows 56576 to 56583. -/
theorem rows032 : run test 56576 8 = true := by decide +kernel
/-- Rows 56584 to 56591. -/
theorem rows033 : run test 56584 8 = true := by decide +kernel
/-- Rows 56592 to 56599. -/
theorem rows034 : run test 56592 8 = true := by decide +kernel
/-- Rows 56600 to 56607. -/
theorem rows035 : run test 56600 8 = true := by decide +kernel
/-- Rows 56608 to 56615. -/
theorem rows036 : run test 56608 8 = true := by decide +kernel
/-- Rows 56616 to 56623. -/
theorem rows037 : run test 56616 8 = true := by decide +kernel
/-- Rows 56624 to 56631. -/
theorem rows038 : run test 56624 8 = true := by decide +kernel
/-- Rows 56632 to 56639. -/
theorem rows039 : run test 56632 8 = true := by decide +kernel
/-- Rows 56640 to 56647. -/
theorem rows040 : run test 56640 8 = true := by decide +kernel
/-- Rows 56648 to 56655. -/
theorem rows041 : run test 56648 8 = true := by decide +kernel
/-- Rows 56656 to 56663. -/
theorem rows042 : run test 56656 8 = true := by decide +kernel
/-- Rows 56664 to 56671. -/
theorem rows043 : run test 56664 8 = true := by decide +kernel
/-- Rows 56672 to 56679. -/
theorem rows044 : run test 56672 8 = true := by decide +kernel
/-- Rows 56680 to 56687. -/
theorem rows045 : run test 56680 8 = true := by decide +kernel
/-- Rows 56688 to 56695. -/
theorem rows046 : run test 56688 8 = true := by decide +kernel
/-- Rows 56696 to 56703. -/
theorem rows047 : run test 56696 8 = true := by decide +kernel
/-- Rows 56704 to 56711. -/
theorem rows048 : run test 56704 8 = true := by decide +kernel
/-- Rows 56712 to 56719. -/
theorem rows049 : run test 56712 8 = true := by decide +kernel
/-- Rows 56720 to 56727. -/
theorem rows050 : run test 56720 8 = true := by decide +kernel
/-- Rows 56728 to 56735. -/
theorem rows051 : run test 56728 8 = true := by decide +kernel
/-- Rows 56736 to 56743. -/
theorem rows052 : run test 56736 8 = true := by decide +kernel
/-- Rows 56744 to 56751. -/
theorem rows053 : run test 56744 8 = true := by decide +kernel
/-- Rows 56752 to 56759. -/
theorem rows054 : run test 56752 8 = true := by decide +kernel
/-- Rows 56760 to 56767. -/
theorem rows055 : run test 56760 8 = true := by decide +kernel
/-- Rows 56768 to 56775. -/
theorem rows056 : run test 56768 8 = true := by decide +kernel
/-- Rows 56776 to 56783. -/
theorem rows057 : run test 56776 8 = true := by decide +kernel
/-- Rows 56784 to 56791. -/
theorem rows058 : run test 56784 8 = true := by decide +kernel
/-- Rows 56792 to 56799. -/
theorem rows059 : run test 56792 8 = true := by decide +kernel
/-- Rows 56800 to 56807. -/
theorem rows060 : run test 56800 8 = true := by decide +kernel
/-- Rows 56808 to 56815. -/
theorem rows061 : run test 56808 8 = true := by decide +kernel
/-- Rows 56816 to 56823. -/
theorem rows062 : run test 56816 8 = true := by decide +kernel
/-- Rows 56824 to 56831. -/
theorem rows063 : run test 56824 8 = true := by decide +kernel
/-- Rows 56832 to 56839. -/
theorem rows064 : run test 56832 8 = true := by decide +kernel
/-- Rows 56840 to 56847. -/
theorem rows065 : run test 56840 8 = true := by decide +kernel
/-- Rows 56848 to 56855. -/
theorem rows066 : run test 56848 8 = true := by decide +kernel
/-- Rows 56856 to 56863. -/
theorem rows067 : run test 56856 8 = true := by decide +kernel
/-- Rows 56864 to 56871. -/
theorem rows068 : run test 56864 8 = true := by decide +kernel
/-- Rows 56872 to 56879. -/
theorem rows069 : run test 56872 8 = true := by decide +kernel
/-- Rows 56880 to 56887. -/
theorem rows070 : run test 56880 8 = true := by decide +kernel
/-- Rows 56888 to 56895. -/
theorem rows071 : run test 56888 8 = true := by decide +kernel
/-- Rows 56896 to 56903. -/
theorem rows072 : run test 56896 8 = true := by decide +kernel
/-- Rows 56904 to 56911. -/
theorem rows073 : run test 56904 8 = true := by decide +kernel
/-- Rows 56912 to 56919. -/
theorem rows074 : run test 56912 8 = true := by decide +kernel
/-- Rows 56920 to 56927. -/
theorem rows075 : run test 56920 8 = true := by decide +kernel
/-- Rows 56928 to 56935. -/
theorem rows076 : run test 56928 8 = true := by decide +kernel
/-- Rows 56936 to 56943. -/
theorem rows077 : run test 56936 8 = true := by decide +kernel
/-- Rows 56944 to 56951. -/
theorem rows078 : run test 56944 8 = true := by decide +kernel
/-- Rows 56952 to 56959. -/
theorem rows079 : run test 56952 8 = true := by decide +kernel
/-- Rows 56960 to 56967. -/
theorem rows080 : run test 56960 8 = true := by decide +kernel
/-- Rows 56968 to 56975. -/
theorem rows081 : run test 56968 8 = true := by decide +kernel
/-- Rows 56976 to 56983. -/
theorem rows082 : run test 56976 8 = true := by decide +kernel
/-- Rows 56984 to 56991. -/
theorem rows083 : run test 56984 8 = true := by decide +kernel
/-- Rows 56992 to 56999. -/
theorem rows084 : run test 56992 8 = true := by decide +kernel
/-- Rows 57000 to 57007. -/
theorem rows085 : run test 57000 8 = true := by decide +kernel
/-- Rows 57008 to 57015. -/
theorem rows086 : run test 57008 8 = true := by decide +kernel
/-- Rows 57016 to 57023. -/
theorem rows087 : run test 57016 8 = true := by decide +kernel
/-- Rows 57024 to 57031. -/
theorem rows088 : run test 57024 8 = true := by decide +kernel
/-- Rows 57032 to 57039. -/
theorem rows089 : run test 57032 8 = true := by decide +kernel
/-- Rows 57040 to 57047. -/
theorem rows090 : run test 57040 8 = true := by decide +kernel
/-- Rows 57048 to 57055. -/
theorem rows091 : run test 57048 8 = true := by decide +kernel
/-- Rows 57056 to 57063. -/
theorem rows092 : run test 57056 8 = true := by decide +kernel
/-- Rows 57064 to 57071. -/
theorem rows093 : run test 57064 8 = true := by decide +kernel
/-- Rows 57072 to 57079. -/
theorem rows094 : run test 57072 8 = true := by decide +kernel
/-- Rows 57080 to 57087. -/
theorem rows095 : run test 57080 8 = true := by decide +kernel
/-- Rows 57088 to 57095. -/
theorem rows096 : run test 57088 8 = true := by decide +kernel
/-- Rows 57096 to 57103. -/
theorem rows097 : run test 57096 8 = true := by decide +kernel
/-- Rows 57104 to 57111. -/
theorem rows098 : run test 57104 8 = true := by decide +kernel
/-- Rows 57112 to 57119. -/
theorem rows099 : run test 57112 8 = true := by decide +kernel
/-- Rows 57120 to 57127. -/
theorem rows100 : run test 57120 8 = true := by decide +kernel
/-- Rows 57128 to 57135. -/
theorem rows101 : run test 57128 8 = true := by decide +kernel
/-- Rows 57136 to 57143. -/
theorem rows102 : run test 57136 8 = true := by decide +kernel
/-- Rows 57144 to 57151. -/
theorem rows103 : run test 57144 8 = true := by decide +kernel
/-- Rows 57152 to 57159. -/
theorem rows104 : run test 57152 8 = true := by decide +kernel
/-- Rows 57160 to 57167. -/
theorem rows105 : run test 57160 8 = true := by decide +kernel
/-- Rows 57168 to 57175. -/
theorem rows106 : run test 57168 8 = true := by decide +kernel
/-- Rows 57176 to 57183. -/
theorem rows107 : run test 57176 8 = true := by decide +kernel
/-- Rows 57184 to 57191. -/
theorem rows108 : run test 57184 8 = true := by decide +kernel
/-- Rows 57192 to 57199. -/
theorem rows109 : run test 57192 8 = true := by decide +kernel
/-- Rows 57200 to 57207. -/
theorem rows110 : run test 57200 8 = true := by decide +kernel
/-- Rows 57208 to 57215. -/
theorem rows111 : run test 57208 8 = true := by decide +kernel
/-- Rows 57216 to 57223. -/
theorem rows112 : run test 57216 8 = true := by decide +kernel
/-- Rows 57224 to 57231. -/
theorem rows113 : run test 57224 8 = true := by decide +kernel
/-- Rows 57232 to 57239. -/
theorem rows114 : run test 57232 8 = true := by decide +kernel
/-- Rows 57240 to 57247. -/
theorem rows115 : run test 57240 8 = true := by decide +kernel
/-- Rows 57248 to 57255. -/
theorem rows116 : run test 57248 8 = true := by decide +kernel
/-- Rows 57256 to 57263. -/
theorem rows117 : run test 57256 8 = true := by decide +kernel
/-- Rows 57264 to 57271. -/
theorem rows118 : run test 57264 8 = true := by decide +kernel
/-- Rows 57272 to 57279. -/
theorem rows119 : run test 57272 8 = true := by decide +kernel
/-- Rows 57280 to 57287. -/
theorem rows120 : run test 57280 8 = true := by decide +kernel
/-- Rows 57288 to 57295. -/
theorem rows121 : run test 57288 8 = true := by decide +kernel
/-- Rows 57296 to 57303. -/
theorem rows122 : run test 57296 8 = true := by decide +kernel
/-- Rows 57304 to 57311. -/
theorem rows123 : run test 57304 8 = true := by decide +kernel
/-- Rows 57312 to 57319. -/
theorem rows124 : run test 57312 8 = true := by decide +kernel
/-- Rows 57320 to 57327. -/
theorem rows125 : run test 57320 8 = true := by decide +kernel
/-- Rows 57328 to 57335. -/
theorem rows126 : run test 57328 8 = true := by decide +kernel
/-- Rows 57336 to 57343. -/
theorem rows127 : run test 57336 8 = true := by decide +kernel

/-- Rows 56320 to 56447 pass. -/
theorem upto0016 : Upto test 56320 128 :=
  Upto.nil (p := test) (a := 56320) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 56320 to 56575 pass. -/
theorem upto0032 : Upto test 56320 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 56320 to 56703 pass. -/
theorem upto0048 : Upto test 56320 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 56320 to 56831 pass. -/
theorem upto0064 : Upto test 56320 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 56320 to 56959 pass. -/
theorem upto0080 : Upto test 56320 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 56320 to 57087 pass. -/
theorem upto0096 : Upto test 56320 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 56320 to 57215 pass. -/
theorem upto0112 : Upto test 56320 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 56320 to 57343 pass. -/
theorem rows : Upto test 56320 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part055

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
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part036

/-! Rows 57344 to 58367 of the row test, window 56 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part056` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part056
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[9,10,11,12,59,60,66,223,224,225,226,227],[56],[1,7,8,27,28],[302,303,
    304,308,309,310,311,312,315,316,317,318,319,323,324,325,326,327,331,332,333,334,338,339,340,341,345,346,347,348,
    349,352,353,354,355,356,360,361,362,363,366,367,368,369,370,374,375,376,377,381,382,383,384,389,390,391,392,396,
    397,398,399,403,404,405,406,407,1914,1915,1916,1917,1918,1919,1920,1921,1922,1923,1924,1925,1926,1927,1928,1929,
    1930,1931,1932,1933,2117,2118,2119,2120,2121,2122,2123,2124,2125,2126,2128,2129,2131,2845,2846,2847,2848,2849,
    2850,2851,2852,2853,2854,2855,2856,2857,2858,2859,2860,2861],[1,7,8,28],[93,94,95,96,97,98,99,100,101,102,203,204,
    205,227,228,229,230],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 60 (.fork 11 (.fork 10 (.fork 9 (.one 9 Edges.chunk00009) (.one 10 Edges.chunk00010))
    (.one 11 Edges.chunk00011)) (.fork 59 (.fork 12 (.one 12 Edges.chunk00012) (.one 59 Edges.chunk00059)) (.one 60
    Edges.chunk00060))) (.fork 224 (.fork 223 (.fork 66 (.one 66 Edges.chunk00066) (.one 223 Edges.chunk00223))
    (.one 224 Edges.chunk00224)) (.fork 226 (.fork 225 (.one 225 Edges.chunk00225) (.one 226 Edges.chunk00226))
    (.one 227 Edges.chunk00227))))
  gauge := ChunkTree.get (.one 56 Gauges.chunk00056)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 27 (.one 27 OutputStarts.chunk00027) (.one 28
    OutputStarts.chunk00028)))
  out := ChunkTree.get (.fork 396 (.fork 347 (.fork 324 (.fork 312 (.fork 308 (.fork 303 (.fork 302 (.one 302
    Outputs.chunk00302) (.one 303 Outputs.chunk00303)) (.fork 304 (.one 304 Outputs.chunk00304) (.one 308
    Outputs.chunk00308))) (.fork 310 (.fork 309 (.one 309 Outputs.chunk00309) (.one 310 Outputs.chunk00310))
    (.fork 311 (.one 311 Outputs.chunk00311) (.one 312 Outputs.chunk00312)))) (.fork 318 (.fork 316 (.fork 315
    (.one 315 Outputs.chunk00315) (.one 316 Outputs.chunk00316)) (.fork 317 (.one 317 Outputs.chunk00317) (.one 318
    Outputs.chunk00318))) (.fork 323 (.fork 319 (.one 319 Outputs.chunk00319) (.one 323 Outputs.chunk00323))
    (.one 324 Outputs.chunk00324)))) (.fork 334 (.fork 331 (.fork 326 (.fork 325 (.one 325 Outputs.chunk00325)
    (.one 326 Outputs.chunk00326)) (.fork 327 (.one 327 Outputs.chunk00327) (.one 331 Outputs.chunk00331)))
    (.fork 333 (.fork 332 (.one 332 Outputs.chunk00332) (.one 333 Outputs.chunk00333)) (.one 334
    Outputs.chunk00334))) (.fork 341 (.fork 339 (.fork 338 (.one 338 Outputs.chunk00338) (.one 339
    Outputs.chunk00339)) (.fork 340 (.one 340 Outputs.chunk00340) (.one 341 Outputs.chunk00341))) (.fork 346
    (.fork 345 (.one 345 Outputs.chunk00345) (.one 346 Outputs.chunk00346)) (.one 347 Outputs.chunk00347)))))
    (.fork 369 (.fork 360 (.fork 353 (.fork 349 (.fork 348 (.one 348 Outputs.chunk00348) (.one 349
    Outputs.chunk00349)) (.fork 352 (.one 352 Outputs.chunk00352) (.one 353 Outputs.chunk00353))) (.fork 355
    (.fork 354 (.one 354 Outputs.chunk00354) (.one 355 Outputs.chunk00355)) (.fork 356 (.one 356 Outputs.chunk00356)
    (.one 360 Outputs.chunk00360)))) (.fork 366 (.fork 362 (.fork 361 (.one 361 Outputs.chunk00361) (.one 362
    Outputs.chunk00362)) (.fork 363 (.one 363 Outputs.chunk00363) (.one 366 Outputs.chunk00366))) (.fork 368
    (.fork 367 (.one 367 Outputs.chunk00367) (.one 368 Outputs.chunk00368)) (.one 369 Outputs.chunk00369))))
    (.fork 382 (.fork 376 (.fork 374 (.fork 370 (.one 370 Outputs.chunk00370) (.one 374 Outputs.chunk00374))
    (.fork 375 (.one 375 Outputs.chunk00375) (.one 376 Outputs.chunk00376))) (.fork 381 (.fork 377 (.one 377
    Outputs.chunk00377) (.one 381 Outputs.chunk00381)) (.one 382 Outputs.chunk00382))) (.fork 390 (.fork 384
    (.fork 383 (.one 383 Outputs.chunk00383) (.one 384 Outputs.chunk00384)) (.fork 389 (.one 389 Outputs.chunk00389)
    (.one 390 Outputs.chunk00390))) (.fork 392 (.fork 391 (.one 391 Outputs.chunk00391) (.one 392
    Outputs.chunk00392)) (.one 396 Outputs.chunk00396)))))) (.fork 2117 (.fork 1920 (.fork 407 (.fork 403 (.fork 398
    (.fork 397 (.one 397 Outputs.chunk00397) (.one 398 Outputs.chunk00398)) (.fork 399 (.one 399 Outputs.chunk00399)
    (.one 403 Outputs.chunk00403))) (.fork 405 (.fork 404 (.one 404 Outputs.chunk00404) (.one 405
    Outputs.chunk00405)) (.fork 406 (.one 406 Outputs.chunk00406) (.one 407 Outputs.chunk00407)))) (.fork 1917
    (.fork 1915 (.fork 1914 (.one 1914 Outputs.chunk01914) (.one 1915 Outputs.chunk01915)) (.fork 1916 (.one 1916
    Outputs.chunk01916) (.one 1917 Outputs.chunk01917))) (.fork 1919 (.fork 1918 (.one 1918 Outputs.chunk01918)
    (.one 1919 Outputs.chunk01919)) (.one 1920 Outputs.chunk01920)))) (.fork 1927 (.fork 1924 (.fork 1922 (.fork 1921
    (.one 1921 Outputs.chunk01921) (.one 1922 Outputs.chunk01922)) (.fork 1923 (.one 1923 Outputs.chunk01923)
    (.one 1924 Outputs.chunk01924))) (.fork 1926 (.fork 1925 (.one 1925 Outputs.chunk01925) (.one 1926
    Outputs.chunk01926)) (.one 1927 Outputs.chunk01927))) (.fork 1931 (.fork 1929 (.fork 1928 (.one 1928
    Outputs.chunk01928) (.one 1929 Outputs.chunk01929)) (.fork 1930 (.one 1930 Outputs.chunk01930) (.one 1931
    Outputs.chunk01931))) (.fork 1933 (.fork 1932 (.one 1932 Outputs.chunk01932) (.one 1933 Outputs.chunk01933))
    (.one 2117 Outputs.chunk02117))))) (.fork 2847 (.fork 2125 (.fork 2121 (.fork 2119 (.fork 2118 (.one 2118
    Outputs.chunk02118) (.one 2119 Outputs.chunk02119)) (.fork 2120 (.one 2120 Outputs.chunk02120) (.one 2121
    Outputs.chunk02121))) (.fork 2123 (.fork 2122 (.one 2122 Outputs.chunk02122) (.one 2123 Outputs.chunk02123))
    (.fork 2124 (.one 2124 Outputs.chunk02124) (.one 2125 Outputs.chunk02125)))) (.fork 2131 (.fork 2128 (.fork 2126
    (.one 2126 Outputs.chunk02126) (.one 2128 Outputs.chunk02128)) (.fork 2129 (.one 2129 Outputs.chunk02129)
    (.one 2131 Outputs.chunk02131))) (.fork 2846 (.fork 2845 (.one 2845 Outputs.chunk02845) (.one 2846
    Outputs.chunk02846)) (.one 2847 Outputs.chunk02847)))) (.fork 2854 (.fork 2851 (.fork 2849 (.fork 2848 (.one 2848
    Outputs.chunk02848) (.one 2849 Outputs.chunk02849)) (.fork 2850 (.one 2850 Outputs.chunk02850) (.one 2851
    Outputs.chunk02851))) (.fork 2853 (.fork 2852 (.one 2852 Outputs.chunk02852) (.one 2853 Outputs.chunk02853))
    (.one 2854 Outputs.chunk02854))) (.fork 2858 (.fork 2856 (.fork 2855 (.one 2855 Outputs.chunk02855) (.one 2856
    Outputs.chunk02856)) (.fork 2857 (.one 2857 Outputs.chunk02857) (.one 2858 Outputs.chunk02858))) (.fork 2860
    (.fork 2859 (.one 2859 Outputs.chunk02859) (.one 2860 Outputs.chunk02860)) (.one 2861 Outputs.chunk02861)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 7 CopyStarts.chunk00007)) (.fork 8
    (.one 8 CopyStarts.chunk00008) (.one 28 CopyStarts.chunk00028)))
  copy := ChunkTree.get (.fork 101 (.fork 97 (.fork 95 (.fork 94 (.fork 93 (.one 93 Copies.chunk00093) (.one 94
    Copies.chunk00094)) (.one 95 Copies.chunk00095)) (.fork 96 (.one 96 Copies.chunk00096) (.one 97
    Copies.chunk00097))) (.fork 99 (.fork 98 (.one 98 Copies.chunk00098) (.one 99 Copies.chunk00099)) (.fork 100
    (.one 100 Copies.chunk00100) (.one 101 Copies.chunk00101)))) (.fork 205 (.fork 203 (.fork 102 (.one 102
    Copies.chunk00102) (.one 203 Copies.chunk00203)) (.fork 204 (.one 204 Copies.chunk00204) (.one 205
    Copies.chunk00205))) (.fork 228 (.fork 227 (.one 227 Copies.chunk00227) (.one 228 Copies.chunk00228)) (.fork 229
    (.one 229 Copies.chunk00229) (.one 230 Copies.chunk00230)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 57344 to 57351. -/
theorem rows000 : run test 57344 8 = true := by decide +kernel
/-- Rows 57352 to 57359. -/
theorem rows001 : run test 57352 8 = true := by decide +kernel
/-- Rows 57360 to 57367. -/
theorem rows002 : run test 57360 8 = true := by decide +kernel
/-- Rows 57368 to 57375. -/
theorem rows003 : run test 57368 8 = true := by decide +kernel
/-- Rows 57376 to 57383. -/
theorem rows004 : run test 57376 8 = true := by decide +kernel
/-- Rows 57384 to 57391. -/
theorem rows005 : run test 57384 8 = true := by decide +kernel
/-- Rows 57392 to 57399. -/
theorem rows006 : run test 57392 8 = true := by decide +kernel
/-- Rows 57400 to 57407. -/
theorem rows007 : run test 57400 8 = true := by decide +kernel
/-- Rows 57408 to 57415. -/
theorem rows008 : run test 57408 8 = true := by decide +kernel
/-- Rows 57416 to 57423. -/
theorem rows009 : run test 57416 8 = true := by decide +kernel
/-- Rows 57424 to 57431. -/
theorem rows010 : run test 57424 8 = true := by decide +kernel
/-- Rows 57432 to 57439. -/
theorem rows011 : run test 57432 8 = true := by decide +kernel
/-- Rows 57440 to 57447. -/
theorem rows012 : run test 57440 8 = true := by decide +kernel
/-- Rows 57448 to 57455. -/
theorem rows013 : run test 57448 8 = true := by decide +kernel
/-- Rows 57456 to 57463. -/
theorem rows014 : run test 57456 8 = true := by decide +kernel
/-- Rows 57464 to 57471. -/
theorem rows015 : run test 57464 8 = true := by decide +kernel
/-- Rows 57472 to 57479. -/
theorem rows016 : run test 57472 8 = true := by decide +kernel
/-- Rows 57480 to 57487. -/
theorem rows017 : run test 57480 8 = true := by decide +kernel
/-- Rows 57488 to 57495. -/
theorem rows018 : run test 57488 8 = true := by decide +kernel
/-- Rows 57496 to 57503. -/
theorem rows019 : run test 57496 8 = true := by decide +kernel
/-- Rows 57504 to 57511. -/
theorem rows020 : run test 57504 8 = true := by decide +kernel
/-- Rows 57512 to 57519. -/
theorem rows021 : run test 57512 8 = true := by decide +kernel
/-- Rows 57520 to 57527. -/
theorem rows022 : run test 57520 8 = true := by decide +kernel
/-- Rows 57528 to 57535. -/
theorem rows023 : run test 57528 8 = true := by decide +kernel
/-- Rows 57536 to 57543. -/
theorem rows024 : run test 57536 8 = true := by decide +kernel
/-- Rows 57544 to 57551. -/
theorem rows025 : run test 57544 8 = true := by decide +kernel
/-- Rows 57552 to 57559. -/
theorem rows026 : run test 57552 8 = true := by decide +kernel
/-- Rows 57560 to 57567. -/
theorem rows027 : run test 57560 8 = true := by decide +kernel
/-- Rows 57568 to 57575. -/
theorem rows028 : run test 57568 8 = true := by decide +kernel
/-- Rows 57576 to 57583. -/
theorem rows029 : run test 57576 8 = true := by decide +kernel
/-- Rows 57584 to 57591. -/
theorem rows030 : run test 57584 8 = true := by decide +kernel
/-- Rows 57592 to 57599. -/
theorem rows031 : run test 57592 8 = true := by decide +kernel
/-- Rows 57600 to 57607. -/
theorem rows032 : run test 57600 8 = true := by decide +kernel
/-- Rows 57608 to 57615. -/
theorem rows033 : run test 57608 8 = true := by decide +kernel
/-- Rows 57616 to 57623. -/
theorem rows034 : run test 57616 8 = true := by decide +kernel
/-- Rows 57624 to 57631. -/
theorem rows035 : run test 57624 8 = true := by decide +kernel
/-- Rows 57632 to 57639. -/
theorem rows036 : run test 57632 8 = true := by decide +kernel
/-- Rows 57640 to 57647. -/
theorem rows037 : run test 57640 8 = true := by decide +kernel
/-- Rows 57648 to 57655. -/
theorem rows038 : run test 57648 8 = true := by decide +kernel
/-- Rows 57656 to 57663. -/
theorem rows039 : run test 57656 8 = true := by decide +kernel
/-- Rows 57664 to 57671. -/
theorem rows040 : run test 57664 8 = true := by decide +kernel
/-- Rows 57672 to 57679. -/
theorem rows041 : run test 57672 8 = true := by decide +kernel
/-- Rows 57680 to 57687. -/
theorem rows042 : run test 57680 8 = true := by decide +kernel
/-- Rows 57688 to 57695. -/
theorem rows043 : run test 57688 8 = true := by decide +kernel
/-- Rows 57696 to 57703. -/
theorem rows044 : run test 57696 8 = true := by decide +kernel
/-- Rows 57704 to 57711. -/
theorem rows045 : run test 57704 8 = true := by decide +kernel
/-- Rows 57712 to 57719. -/
theorem rows046 : run test 57712 8 = true := by decide +kernel
/-- Rows 57720 to 57727. -/
theorem rows047 : run test 57720 8 = true := by decide +kernel
/-- Rows 57728 to 57735. -/
theorem rows048 : run test 57728 8 = true := by decide +kernel
/-- Rows 57736 to 57743. -/
theorem rows049 : run test 57736 8 = true := by decide +kernel
/-- Rows 57744 to 57751. -/
theorem rows050 : run test 57744 8 = true := by decide +kernel
/-- Rows 57752 to 57759. -/
theorem rows051 : run test 57752 8 = true := by decide +kernel
/-- Rows 57760 to 57767. -/
theorem rows052 : run test 57760 8 = true := by decide +kernel
/-- Rows 57768 to 57775. -/
theorem rows053 : run test 57768 8 = true := by decide +kernel
/-- Rows 57776 to 57783. -/
theorem rows054 : run test 57776 8 = true := by decide +kernel
/-- Rows 57784 to 57791. -/
theorem rows055 : run test 57784 8 = true := by decide +kernel
/-- Rows 57792 to 57799. -/
theorem rows056 : run test 57792 8 = true := by decide +kernel
/-- Rows 57800 to 57807. -/
theorem rows057 : run test 57800 8 = true := by decide +kernel
/-- Rows 57808 to 57815. -/
theorem rows058 : run test 57808 8 = true := by decide +kernel
/-- Rows 57816 to 57823. -/
theorem rows059 : run test 57816 8 = true := by decide +kernel
/-- Rows 57824 to 57831. -/
theorem rows060 : run test 57824 8 = true := by decide +kernel
/-- Rows 57832 to 57839. -/
theorem rows061 : run test 57832 8 = true := by decide +kernel
/-- Rows 57840 to 57847. -/
theorem rows062 : run test 57840 8 = true := by decide +kernel
/-- Rows 57848 to 57855. -/
theorem rows063 : run test 57848 8 = true := by decide +kernel
/-- Rows 57856 to 57863. -/
theorem rows064 : run test 57856 8 = true := by decide +kernel
/-- Rows 57864 to 57871. -/
theorem rows065 : run test 57864 8 = true := by decide +kernel
/-- Rows 57872 to 57879. -/
theorem rows066 : run test 57872 8 = true := by decide +kernel
/-- Rows 57880 to 57887. -/
theorem rows067 : run test 57880 8 = true := by decide +kernel
/-- Rows 57888 to 57895. -/
theorem rows068 : run test 57888 8 = true := by decide +kernel
/-- Rows 57896 to 57903. -/
theorem rows069 : run test 57896 8 = true := by decide +kernel
/-- Rows 57904 to 57911. -/
theorem rows070 : run test 57904 8 = true := by decide +kernel
/-- Rows 57912 to 57919. -/
theorem rows071 : run test 57912 8 = true := by decide +kernel
/-- Rows 57920 to 57927. -/
theorem rows072 : run test 57920 8 = true := by decide +kernel
/-- Rows 57928 to 57935. -/
theorem rows073 : run test 57928 8 = true := by decide +kernel
/-- Rows 57936 to 57943. -/
theorem rows074 : run test 57936 8 = true := by decide +kernel
/-- Rows 57944 to 57951. -/
theorem rows075 : run test 57944 8 = true := by decide +kernel
/-- Rows 57952 to 57959. -/
theorem rows076 : run test 57952 8 = true := by decide +kernel
/-- Rows 57960 to 57967. -/
theorem rows077 : run test 57960 8 = true := by decide +kernel
/-- Rows 57968 to 57975. -/
theorem rows078 : run test 57968 8 = true := by decide +kernel
/-- Rows 57976 to 57983. -/
theorem rows079 : run test 57976 8 = true := by decide +kernel
/-- Rows 57984 to 57991. -/
theorem rows080 : run test 57984 8 = true := by decide +kernel
/-- Rows 57992 to 57999. -/
theorem rows081 : run test 57992 8 = true := by decide +kernel
/-- Rows 58000 to 58007. -/
theorem rows082 : run test 58000 8 = true := by decide +kernel
/-- Rows 58008 to 58015. -/
theorem rows083 : run test 58008 8 = true := by decide +kernel
/-- Rows 58016 to 58023. -/
theorem rows084 : run test 58016 8 = true := by decide +kernel
/-- Rows 58024 to 58031. -/
theorem rows085 : run test 58024 8 = true := by decide +kernel
/-- Rows 58032 to 58039. -/
theorem rows086 : run test 58032 8 = true := by decide +kernel
/-- Rows 58040 to 58047. -/
theorem rows087 : run test 58040 8 = true := by decide +kernel
/-- Rows 58048 to 58055. -/
theorem rows088 : run test 58048 8 = true := by decide +kernel
/-- Rows 58056 to 58063. -/
theorem rows089 : run test 58056 8 = true := by decide +kernel
/-- Rows 58064 to 58071. -/
theorem rows090 : run test 58064 8 = true := by decide +kernel
/-- Rows 58072 to 58079. -/
theorem rows091 : run test 58072 8 = true := by decide +kernel
/-- Rows 58080 to 58087. -/
theorem rows092 : run test 58080 8 = true := by decide +kernel
/-- Rows 58088 to 58095. -/
theorem rows093 : run test 58088 8 = true := by decide +kernel
/-- Rows 58096 to 58103. -/
theorem rows094 : run test 58096 8 = true := by decide +kernel
/-- Rows 58104 to 58111. -/
theorem rows095 : run test 58104 8 = true := by decide +kernel
/-- Rows 58112 to 58119. -/
theorem rows096 : run test 58112 8 = true := by decide +kernel
/-- Rows 58120 to 58127. -/
theorem rows097 : run test 58120 8 = true := by decide +kernel
/-- Rows 58128 to 58135. -/
theorem rows098 : run test 58128 8 = true := by decide +kernel
/-- Rows 58136 to 58143. -/
theorem rows099 : run test 58136 8 = true := by decide +kernel
/-- Rows 58144 to 58151. -/
theorem rows100 : run test 58144 8 = true := by decide +kernel
/-- Rows 58152 to 58159. -/
theorem rows101 : run test 58152 8 = true := by decide +kernel
/-- Rows 58160 to 58167. -/
theorem rows102 : run test 58160 8 = true := by decide +kernel
/-- Rows 58168 to 58175. -/
theorem rows103 : run test 58168 8 = true := by decide +kernel
/-- Rows 58176 to 58183. -/
theorem rows104 : run test 58176 8 = true := by decide +kernel
/-- Rows 58184 to 58191. -/
theorem rows105 : run test 58184 8 = true := by decide +kernel
/-- Rows 58192 to 58199. -/
theorem rows106 : run test 58192 8 = true := by decide +kernel
/-- Rows 58200 to 58207. -/
theorem rows107 : run test 58200 8 = true := by decide +kernel
/-- Rows 58208 to 58215. -/
theorem rows108 : run test 58208 8 = true := by decide +kernel
/-- Rows 58216 to 58223. -/
theorem rows109 : run test 58216 8 = true := by decide +kernel
/-- Rows 58224 to 58231. -/
theorem rows110 : run test 58224 8 = true := by decide +kernel
/-- Rows 58232 to 58239. -/
theorem rows111 : run test 58232 8 = true := by decide +kernel
/-- Rows 58240 to 58247. -/
theorem rows112 : run test 58240 8 = true := by decide +kernel
/-- Rows 58248 to 58255. -/
theorem rows113 : run test 58248 8 = true := by decide +kernel
/-- Rows 58256 to 58263. -/
theorem rows114 : run test 58256 8 = true := by decide +kernel
/-- Rows 58264 to 58271. -/
theorem rows115 : run test 58264 8 = true := by decide +kernel
/-- Rows 58272 to 58279. -/
theorem rows116 : run test 58272 8 = true := by decide +kernel
/-- Rows 58280 to 58287. -/
theorem rows117 : run test 58280 8 = true := by decide +kernel
/-- Rows 58288 to 58295. -/
theorem rows118 : run test 58288 8 = true := by decide +kernel
/-- Rows 58296 to 58303. -/
theorem rows119 : run test 58296 8 = true := by decide +kernel
/-- Rows 58304 to 58311. -/
theorem rows120 : run test 58304 8 = true := by decide +kernel
/-- Rows 58312 to 58319. -/
theorem rows121 : run test 58312 8 = true := by decide +kernel
/-- Rows 58320 to 58327. -/
theorem rows122 : run test 58320 8 = true := by decide +kernel
/-- Rows 58328 to 58335. -/
theorem rows123 : run test 58328 8 = true := by decide +kernel
/-- Rows 58336 to 58343. -/
theorem rows124 : run test 58336 8 = true := by decide +kernel
/-- Rows 58344 to 58351. -/
theorem rows125 : run test 58344 8 = true := by decide +kernel
/-- Rows 58352 to 58359. -/
theorem rows126 : run test 58352 8 = true := by decide +kernel
/-- Rows 58360 to 58367. -/
theorem rows127 : run test 58360 8 = true := by decide +kernel

/-- Rows 57344 to 57471 pass. -/
theorem upto0016 : Upto test 57344 128 :=
  Upto.nil (p := test) (a := 57344) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 57344 to 57599 pass. -/
theorem upto0032 : Upto test 57344 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 57344 to 57727 pass. -/
theorem upto0048 : Upto test 57344 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 57344 to 57855 pass. -/
theorem upto0064 : Upto test 57344 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 57344 to 57983 pass. -/
theorem upto0080 : Upto test 57344 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 57344 to 58111 pass. -/
theorem upto0096 : Upto test 57344 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 57344 to 58239 pass. -/
theorem upto0112 : Upto test 57344 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 57344 to 58367 pass. -/
theorem rows : Upto test 57344 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part056

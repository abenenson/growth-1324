import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part005
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part036

/-! Rows 58368 to 59391 of the row test, window 57 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part057` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part057
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[12,13,60,61,66,67,227,228,229,230,231],[57],[1,7,8,28,29],[407,408,
    409,410,411,412,413,414,415,416,417,418,419,420,421,423,424,425,426,1934,1935,1936,1937,1938,1939,1940,1941,1942,
    1943,1944,1945,1946,1947,1948,1949,1950,1951,1952,1953,2119,2120,2122,2123,2125,2126,2127,2128,2129,2130,2131,
    2133,2134,2135,2136,2137,2138,2139,2140,2141,2142,2143,2144,2145,2861,2862,2863,2864,2865,2866,2867,2868,2869,
    2870,2871,2872,2873,2874,2875,2876,2877],[1,7,8,28,29],[102,103,104,105,106,107,108,109,110,111,112,205,206,228,
    230,231,232],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 67 (.fork 60 (.fork 13 (.fork 12 (.one 12 Edges.chunk00012) (.one 13
    Edges.chunk00013)) (.one 60 Edges.chunk00060)) (.fork 66 (.fork 61 (.one 61 Edges.chunk00061) (.one 66
    Edges.chunk00066)) (.one 67 Edges.chunk00067))) (.fork 229 (.fork 228 (.fork 227 (.one 227 Edges.chunk00227)
    (.one 228 Edges.chunk00228)) (.one 229 Edges.chunk00229)) (.fork 230 (.one 230 Edges.chunk00230) (.one 231
    Edges.chunk00231))))
  gauge := ChunkTree.get (.one 57 Gauges.chunk00057)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 28 (.one 28 OutputStarts.chunk00028) (.one 29
    OutputStarts.chunk00029)))
  out := ChunkTree.get (.fork 2119 (.fork 1934 (.fork 416 (.fork 411 (.fork 409 (.fork 408 (.fork 407 (.one 407
    Outputs.chunk00407) (.one 408 Outputs.chunk00408)) (.one 409 Outputs.chunk00409)) (.fork 410 (.one 410
    Outputs.chunk00410) (.one 411 Outputs.chunk00411))) (.fork 414 (.fork 413 (.fork 412 (.one 412
    Outputs.chunk00412) (.one 413 Outputs.chunk00413)) (.one 414 Outputs.chunk00414)) (.fork 415 (.one 415
    Outputs.chunk00415) (.one 416 Outputs.chunk00416)))) (.fork 421 (.fork 419 (.fork 418 (.fork 417 (.one 417
    Outputs.chunk00417) (.one 418 Outputs.chunk00418)) (.one 419 Outputs.chunk00419)) (.fork 420 (.one 420
    Outputs.chunk00420) (.one 421 Outputs.chunk00421))) (.fork 425 (.fork 424 (.fork 423 (.one 423
    Outputs.chunk00423) (.one 424 Outputs.chunk00424)) (.one 425 Outputs.chunk00425)) (.fork 426 (.one 426
    Outputs.chunk00426) (.one 1934 Outputs.chunk01934))))) (.fork 1944 (.fork 1939 (.fork 1937 (.fork 1936
    (.fork 1935 (.one 1935 Outputs.chunk01935) (.one 1936 Outputs.chunk01936)) (.one 1937 Outputs.chunk01937))
    (.fork 1938 (.one 1938 Outputs.chunk01938) (.one 1939 Outputs.chunk01939))) (.fork 1942 (.fork 1941 (.fork 1940
    (.one 1940 Outputs.chunk01940) (.one 1941 Outputs.chunk01941)) (.one 1942 Outputs.chunk01942)) (.fork 1943
    (.one 1943 Outputs.chunk01943) (.one 1944 Outputs.chunk01944)))) (.fork 1949 (.fork 1947 (.fork 1946 (.fork 1945
    (.one 1945 Outputs.chunk01945) (.one 1946 Outputs.chunk01946)) (.one 1947 Outputs.chunk01947)) (.fork 1948
    (.one 1948 Outputs.chunk01948) (.one 1949 Outputs.chunk01949))) (.fork 1952 (.fork 1951 (.fork 1950 (.one 1950
    Outputs.chunk01950) (.one 1951 Outputs.chunk01951)) (.one 1952 Outputs.chunk01952)) (.fork 1953 (.one 1953
    Outputs.chunk01953) (.one 2119 Outputs.chunk02119)))))) (.fork 2142 (.fork 2131 (.fork 2126 (.fork 2123
    (.fork 2122 (.fork 2120 (.one 2120 Outputs.chunk02120) (.one 2122 Outputs.chunk02122)) (.one 2123
    Outputs.chunk02123)) (.fork 2125 (.one 2125 Outputs.chunk02125) (.one 2126 Outputs.chunk02126))) (.fork 2129
    (.fork 2128 (.fork 2127 (.one 2127 Outputs.chunk02127) (.one 2128 Outputs.chunk02128)) (.one 2129
    Outputs.chunk02129)) (.fork 2130 (.one 2130 Outputs.chunk02130) (.one 2131 Outputs.chunk02131)))) (.fork 2137
    (.fork 2135 (.fork 2134 (.fork 2133 (.one 2133 Outputs.chunk02133) (.one 2134 Outputs.chunk02134)) (.one 2135
    Outputs.chunk02135)) (.fork 2136 (.one 2136 Outputs.chunk02136) (.one 2137 Outputs.chunk02137))) (.fork 2140
    (.fork 2139 (.fork 2138 (.one 2138 Outputs.chunk02138) (.one 2139 Outputs.chunk02139)) (.one 2140
    Outputs.chunk02140)) (.fork 2141 (.one 2141 Outputs.chunk02141) (.one 2142 Outputs.chunk02142))))) (.fork 2867
    (.fork 2862 (.fork 2145 (.fork 2144 (.fork 2143 (.one 2143 Outputs.chunk02143) (.one 2144 Outputs.chunk02144))
    (.one 2145 Outputs.chunk02145)) (.fork 2861 (.one 2861 Outputs.chunk02861) (.one 2862 Outputs.chunk02862)))
    (.fork 2865 (.fork 2864 (.fork 2863 (.one 2863 Outputs.chunk02863) (.one 2864 Outputs.chunk02864)) (.one 2865
    Outputs.chunk02865)) (.fork 2866 (.one 2866 Outputs.chunk02866) (.one 2867 Outputs.chunk02867)))) (.fork 2872
    (.fork 2870 (.fork 2869 (.fork 2868 (.one 2868 Outputs.chunk02868) (.one 2869 Outputs.chunk02869)) (.one 2870
    Outputs.chunk02870)) (.fork 2871 (.one 2871 Outputs.chunk02871) (.one 2872 Outputs.chunk02872))) (.fork 2875
    (.fork 2874 (.fork 2873 (.one 2873 Outputs.chunk02873) (.one 2874 Outputs.chunk02874)) (.one 2875
    Outputs.chunk02875)) (.fork 2876 (.one 2876 Outputs.chunk02876) (.one 2877 Outputs.chunk02877)))))))
  cstart := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 7 CopyStarts.chunk00007))
    (.one 8 CopyStarts.chunk00008)) (.fork 28 (.one 28 CopyStarts.chunk00028) (.one 29 CopyStarts.chunk00029)))
  copy := ChunkTree.get (.fork 110 (.fork 106 (.fork 104 (.fork 103 (.fork 102 (.one 102 Copies.chunk00102) (.one 103
    Copies.chunk00103)) (.one 104 Copies.chunk00104)) (.fork 105 (.one 105 Copies.chunk00105) (.one 106
    Copies.chunk00106))) (.fork 108 (.fork 107 (.one 107 Copies.chunk00107) (.one 108 Copies.chunk00108)) (.fork 109
    (.one 109 Copies.chunk00109) (.one 110 Copies.chunk00110)))) (.fork 206 (.fork 112 (.fork 111 (.one 111
    Copies.chunk00111) (.one 112 Copies.chunk00112)) (.fork 205 (.one 205 Copies.chunk00205) (.one 206
    Copies.chunk00206))) (.fork 230 (.fork 228 (.one 228 Copies.chunk00228) (.one 230 Copies.chunk00230)) (.fork 231
    (.one 231 Copies.chunk00231) (.one 232 Copies.chunk00232)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 58368 to 58375. -/
theorem rows000 : run test 58368 8 = true := by decide +kernel
/-- Rows 58376 to 58383. -/
theorem rows001 : run test 58376 8 = true := by decide +kernel
/-- Rows 58384 to 58391. -/
theorem rows002 : run test 58384 8 = true := by decide +kernel
/-- Rows 58392 to 58399. -/
theorem rows003 : run test 58392 8 = true := by decide +kernel
/-- Rows 58400 to 58407. -/
theorem rows004 : run test 58400 8 = true := by decide +kernel
/-- Rows 58408 to 58415. -/
theorem rows005 : run test 58408 8 = true := by decide +kernel
/-- Rows 58416 to 58423. -/
theorem rows006 : run test 58416 8 = true := by decide +kernel
/-- Rows 58424 to 58431. -/
theorem rows007 : run test 58424 8 = true := by decide +kernel
/-- Rows 58432 to 58439. -/
theorem rows008 : run test 58432 8 = true := by decide +kernel
/-- Rows 58440 to 58447. -/
theorem rows009 : run test 58440 8 = true := by decide +kernel
/-- Rows 58448 to 58455. -/
theorem rows010 : run test 58448 8 = true := by decide +kernel
/-- Rows 58456 to 58463. -/
theorem rows011 : run test 58456 8 = true := by decide +kernel
/-- Rows 58464 to 58471. -/
theorem rows012 : run test 58464 8 = true := by decide +kernel
/-- Rows 58472 to 58479. -/
theorem rows013 : run test 58472 8 = true := by decide +kernel
/-- Rows 58480 to 58487. -/
theorem rows014 : run test 58480 8 = true := by decide +kernel
/-- Rows 58488 to 58495. -/
theorem rows015 : run test 58488 8 = true := by decide +kernel
/-- Rows 58496 to 58503. -/
theorem rows016 : run test 58496 8 = true := by decide +kernel
/-- Rows 58504 to 58511. -/
theorem rows017 : run test 58504 8 = true := by decide +kernel
/-- Rows 58512 to 58519. -/
theorem rows018 : run test 58512 8 = true := by decide +kernel
/-- Rows 58520 to 58527. -/
theorem rows019 : run test 58520 8 = true := by decide +kernel
/-- Rows 58528 to 58535. -/
theorem rows020 : run test 58528 8 = true := by decide +kernel
/-- Rows 58536 to 58543. -/
theorem rows021 : run test 58536 8 = true := by decide +kernel
/-- Rows 58544 to 58551. -/
theorem rows022 : run test 58544 8 = true := by decide +kernel
/-- Rows 58552 to 58559. -/
theorem rows023 : run test 58552 8 = true := by decide +kernel
/-- Rows 58560 to 58567. -/
theorem rows024 : run test 58560 8 = true := by decide +kernel
/-- Rows 58568 to 58575. -/
theorem rows025 : run test 58568 8 = true := by decide +kernel
/-- Rows 58576 to 58583. -/
theorem rows026 : run test 58576 8 = true := by decide +kernel
/-- Rows 58584 to 58591. -/
theorem rows027 : run test 58584 8 = true := by decide +kernel
/-- Rows 58592 to 58599. -/
theorem rows028 : run test 58592 8 = true := by decide +kernel
/-- Rows 58600 to 58607. -/
theorem rows029 : run test 58600 8 = true := by decide +kernel
/-- Rows 58608 to 58615. -/
theorem rows030 : run test 58608 8 = true := by decide +kernel
/-- Rows 58616 to 58623. -/
theorem rows031 : run test 58616 8 = true := by decide +kernel
/-- Rows 58624 to 58631. -/
theorem rows032 : run test 58624 8 = true := by decide +kernel
/-- Rows 58632 to 58639. -/
theorem rows033 : run test 58632 8 = true := by decide +kernel
/-- Rows 58640 to 58647. -/
theorem rows034 : run test 58640 8 = true := by decide +kernel
/-- Rows 58648 to 58655. -/
theorem rows035 : run test 58648 8 = true := by decide +kernel
/-- Rows 58656 to 58663. -/
theorem rows036 : run test 58656 8 = true := by decide +kernel
/-- Rows 58664 to 58671. -/
theorem rows037 : run test 58664 8 = true := by decide +kernel
/-- Rows 58672 to 58679. -/
theorem rows038 : run test 58672 8 = true := by decide +kernel
/-- Rows 58680 to 58687. -/
theorem rows039 : run test 58680 8 = true := by decide +kernel
/-- Rows 58688 to 58695. -/
theorem rows040 : run test 58688 8 = true := by decide +kernel
/-- Rows 58696 to 58703. -/
theorem rows041 : run test 58696 8 = true := by decide +kernel
/-- Rows 58704 to 58711. -/
theorem rows042 : run test 58704 8 = true := by decide +kernel
/-- Rows 58712 to 58719. -/
theorem rows043 : run test 58712 8 = true := by decide +kernel
/-- Rows 58720 to 58727. -/
theorem rows044 : run test 58720 8 = true := by decide +kernel
/-- Rows 58728 to 58735. -/
theorem rows045 : run test 58728 8 = true := by decide +kernel
/-- Rows 58736 to 58743. -/
theorem rows046 : run test 58736 8 = true := by decide +kernel
/-- Rows 58744 to 58751. -/
theorem rows047 : run test 58744 8 = true := by decide +kernel
/-- Rows 58752 to 58759. -/
theorem rows048 : run test 58752 8 = true := by decide +kernel
/-- Rows 58760 to 58767. -/
theorem rows049 : run test 58760 8 = true := by decide +kernel
/-- Rows 58768 to 58775. -/
theorem rows050 : run test 58768 8 = true := by decide +kernel
/-- Rows 58776 to 58783. -/
theorem rows051 : run test 58776 8 = true := by decide +kernel
/-- Rows 58784 to 58791. -/
theorem rows052 : run test 58784 8 = true := by decide +kernel
/-- Rows 58792 to 58799. -/
theorem rows053 : run test 58792 8 = true := by decide +kernel
/-- Rows 58800 to 58807. -/
theorem rows054 : run test 58800 8 = true := by decide +kernel
/-- Rows 58808 to 58815. -/
theorem rows055 : run test 58808 8 = true := by decide +kernel
/-- Rows 58816 to 58823. -/
theorem rows056 : run test 58816 8 = true := by decide +kernel
/-- Rows 58824 to 58831. -/
theorem rows057 : run test 58824 8 = true := by decide +kernel
/-- Rows 58832 to 58839. -/
theorem rows058 : run test 58832 8 = true := by decide +kernel
/-- Rows 58840 to 58847. -/
theorem rows059 : run test 58840 8 = true := by decide +kernel
/-- Rows 58848 to 58855. -/
theorem rows060 : run test 58848 8 = true := by decide +kernel
/-- Rows 58856 to 58863. -/
theorem rows061 : run test 58856 8 = true := by decide +kernel
/-- Rows 58864 to 58871. -/
theorem rows062 : run test 58864 8 = true := by decide +kernel
/-- Rows 58872 to 58879. -/
theorem rows063 : run test 58872 8 = true := by decide +kernel
/-- Rows 58880 to 58887. -/
theorem rows064 : run test 58880 8 = true := by decide +kernel
/-- Rows 58888 to 58895. -/
theorem rows065 : run test 58888 8 = true := by decide +kernel
/-- Rows 58896 to 58903. -/
theorem rows066 : run test 58896 8 = true := by decide +kernel
/-- Rows 58904 to 58911. -/
theorem rows067 : run test 58904 8 = true := by decide +kernel
/-- Rows 58912 to 58919. -/
theorem rows068 : run test 58912 8 = true := by decide +kernel
/-- Rows 58920 to 58927. -/
theorem rows069 : run test 58920 8 = true := by decide +kernel
/-- Rows 58928 to 58935. -/
theorem rows070 : run test 58928 8 = true := by decide +kernel
/-- Rows 58936 to 58943. -/
theorem rows071 : run test 58936 8 = true := by decide +kernel
/-- Rows 58944 to 58951. -/
theorem rows072 : run test 58944 8 = true := by decide +kernel
/-- Rows 58952 to 58959. -/
theorem rows073 : run test 58952 8 = true := by decide +kernel
/-- Rows 58960 to 58967. -/
theorem rows074 : run test 58960 8 = true := by decide +kernel
/-- Rows 58968 to 58975. -/
theorem rows075 : run test 58968 8 = true := by decide +kernel
/-- Rows 58976 to 58983. -/
theorem rows076 : run test 58976 8 = true := by decide +kernel
/-- Rows 58984 to 58991. -/
theorem rows077 : run test 58984 8 = true := by decide +kernel
/-- Rows 58992 to 58999. -/
theorem rows078 : run test 58992 8 = true := by decide +kernel
/-- Rows 59000 to 59007. -/
theorem rows079 : run test 59000 8 = true := by decide +kernel
/-- Rows 59008 to 59015. -/
theorem rows080 : run test 59008 8 = true := by decide +kernel
/-- Rows 59016 to 59023. -/
theorem rows081 : run test 59016 8 = true := by decide +kernel
/-- Rows 59024 to 59031. -/
theorem rows082 : run test 59024 8 = true := by decide +kernel
/-- Rows 59032 to 59039. -/
theorem rows083 : run test 59032 8 = true := by decide +kernel
/-- Rows 59040 to 59047. -/
theorem rows084 : run test 59040 8 = true := by decide +kernel
/-- Rows 59048 to 59055. -/
theorem rows085 : run test 59048 8 = true := by decide +kernel
/-- Rows 59056 to 59063. -/
theorem rows086 : run test 59056 8 = true := by decide +kernel
/-- Rows 59064 to 59071. -/
theorem rows087 : run test 59064 8 = true := by decide +kernel
/-- Rows 59072 to 59079. -/
theorem rows088 : run test 59072 8 = true := by decide +kernel
/-- Rows 59080 to 59087. -/
theorem rows089 : run test 59080 8 = true := by decide +kernel
/-- Rows 59088 to 59095. -/
theorem rows090 : run test 59088 8 = true := by decide +kernel
/-- Rows 59096 to 59103. -/
theorem rows091 : run test 59096 8 = true := by decide +kernel
/-- Rows 59104 to 59111. -/
theorem rows092 : run test 59104 8 = true := by decide +kernel
/-- Rows 59112 to 59119. -/
theorem rows093 : run test 59112 8 = true := by decide +kernel
/-- Rows 59120 to 59127. -/
theorem rows094 : run test 59120 8 = true := by decide +kernel
/-- Rows 59128 to 59135. -/
theorem rows095 : run test 59128 8 = true := by decide +kernel
/-- Rows 59136 to 59143. -/
theorem rows096 : run test 59136 8 = true := by decide +kernel
/-- Rows 59144 to 59151. -/
theorem rows097 : run test 59144 8 = true := by decide +kernel
/-- Rows 59152 to 59159. -/
theorem rows098 : run test 59152 8 = true := by decide +kernel
/-- Rows 59160 to 59167. -/
theorem rows099 : run test 59160 8 = true := by decide +kernel
/-- Rows 59168 to 59175. -/
theorem rows100 : run test 59168 8 = true := by decide +kernel
/-- Rows 59176 to 59183. -/
theorem rows101 : run test 59176 8 = true := by decide +kernel
/-- Rows 59184 to 59191. -/
theorem rows102 : run test 59184 8 = true := by decide +kernel
/-- Rows 59192 to 59199. -/
theorem rows103 : run test 59192 8 = true := by decide +kernel
/-- Rows 59200 to 59207. -/
theorem rows104 : run test 59200 8 = true := by decide +kernel
/-- Rows 59208 to 59215. -/
theorem rows105 : run test 59208 8 = true := by decide +kernel
/-- Rows 59216 to 59223. -/
theorem rows106 : run test 59216 8 = true := by decide +kernel
/-- Rows 59224 to 59231. -/
theorem rows107 : run test 59224 8 = true := by decide +kernel
/-- Rows 59232 to 59239. -/
theorem rows108 : run test 59232 8 = true := by decide +kernel
/-- Rows 59240 to 59247. -/
theorem rows109 : run test 59240 8 = true := by decide +kernel
/-- Rows 59248 to 59255. -/
theorem rows110 : run test 59248 8 = true := by decide +kernel
/-- Rows 59256 to 59263. -/
theorem rows111 : run test 59256 8 = true := by decide +kernel
/-- Rows 59264 to 59271. -/
theorem rows112 : run test 59264 8 = true := by decide +kernel
/-- Rows 59272 to 59279. -/
theorem rows113 : run test 59272 8 = true := by decide +kernel
/-- Rows 59280 to 59287. -/
theorem rows114 : run test 59280 8 = true := by decide +kernel
/-- Rows 59288 to 59295. -/
theorem rows115 : run test 59288 8 = true := by decide +kernel
/-- Rows 59296 to 59303. -/
theorem rows116 : run test 59296 8 = true := by decide +kernel
/-- Rows 59304 to 59311. -/
theorem rows117 : run test 59304 8 = true := by decide +kernel
/-- Rows 59312 to 59319. -/
theorem rows118 : run test 59312 8 = true := by decide +kernel
/-- Rows 59320 to 59327. -/
theorem rows119 : run test 59320 8 = true := by decide +kernel
/-- Rows 59328 to 59335. -/
theorem rows120 : run test 59328 8 = true := by decide +kernel
/-- Rows 59336 to 59343. -/
theorem rows121 : run test 59336 8 = true := by decide +kernel
/-- Rows 59344 to 59351. -/
theorem rows122 : run test 59344 8 = true := by decide +kernel
/-- Rows 59352 to 59359. -/
theorem rows123 : run test 59352 8 = true := by decide +kernel
/-- Rows 59360 to 59367. -/
theorem rows124 : run test 59360 8 = true := by decide +kernel
/-- Rows 59368 to 59375. -/
theorem rows125 : run test 59368 8 = true := by decide +kernel
/-- Rows 59376 to 59383. -/
theorem rows126 : run test 59376 8 = true := by decide +kernel
/-- Rows 59384 to 59391. -/
theorem rows127 : run test 59384 8 = true := by decide +kernel

/-- Rows 58368 to 58495 pass. -/
theorem upto0016 : Upto test 58368 128 :=
  Upto.nil (p := test) (a := 58368) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 58368 to 58623 pass. -/
theorem upto0032 : Upto test 58368 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 58368 to 58751 pass. -/
theorem upto0048 : Upto test 58368 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 58368 to 58879 pass. -/
theorem upto0064 : Upto test 58368 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 58368 to 59007 pass. -/
theorem upto0080 : Upto test 58368 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 58368 to 59135 pass. -/
theorem upto0096 : Upto test 58368 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 58368 to 59263 pass. -/
theorem upto0112 : Upto test 58368 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 58368 to 59391 pass. -/
theorem rows : Upto test 58368 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part057

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part036

/-! Rows 55296 to 56319 of the row test, window 54 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part054` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part054
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[4,5,6,7,58,59,64,65,215,216,217,218,219],[54],[0,7,8,26,27],[145,149,
    150,151,152,153,154,155,156,157,158,179,187,194,201,208,209,210,213,214,215,216,217,221,222,223,224,225,229,230,
    231,232,236,237,238,239,240,241,242,243,244,1873,1874,1875,1876,1877,1878,1879,1880,1881,1882,1883,1884,1885,1886,
    1887,1888,1889,1890,1891,1892,1893,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,
    2087,2088,2089,2812,2813,2814,2815,2816,2817,2818,2819,2820,2821,2822,2823,2824,2825,2826,2827,2828,2829],[0,7,8,
    27],[73,74,75,76,77,78,79,80,81,82,200,201,222,223,224],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 64 (.fork 7 (.fork 5 (.fork 4 (.one 4 Edges.chunk00004) (.one 5 Edges.chunk00005))
    (.fork 6 (.one 6 Edges.chunk00006) (.one 7 Edges.chunk00007))) (.fork 59 (.fork 58 (.one 58 Edges.chunk00058)
    (.one 59 Edges.chunk00059)) (.one 64 Edges.chunk00064))) (.fork 216 (.fork 215 (.fork 65 (.one 65
    Edges.chunk00065) (.one 215 Edges.chunk00215)) (.one 216 Edges.chunk00216)) (.fork 218 (.fork 217 (.one 217
    Edges.chunk00217) (.one 218 Edges.chunk00218)) (.one 219 Edges.chunk00219))))
  gauge := ChunkTree.get (.one 54 Gauges.chunk00054)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 26 (.one 26 OutputStarts.chunk00026) (.one 27
    OutputStarts.chunk00027)))
  out := ChunkTree.get (.fork 1880 (.fork 222 (.fork 187 (.fork 154 (.fork 151 (.fork 149 (.fork 145 (.one 145
    Outputs.chunk00145) (.one 149 Outputs.chunk00149)) (.fork 150 (.one 150 Outputs.chunk00150) (.one 151
    Outputs.chunk00151))) (.fork 153 (.fork 152 (.one 152 Outputs.chunk00152) (.one 153 Outputs.chunk00153))
    (.one 154 Outputs.chunk00154))) (.fork 157 (.fork 156 (.fork 155 (.one 155 Outputs.chunk00155) (.one 156
    Outputs.chunk00156)) (.one 157 Outputs.chunk00157)) (.fork 179 (.fork 158 (.one 158 Outputs.chunk00158) (.one 179
    Outputs.chunk00179)) (.one 187 Outputs.chunk00187)))) (.fork 213 (.fork 208 (.fork 201 (.fork 194 (.one 194
    Outputs.chunk00194) (.one 201 Outputs.chunk00201)) (.one 208 Outputs.chunk00208)) (.fork 210 (.fork 209 (.one 209
    Outputs.chunk00209) (.one 210 Outputs.chunk00210)) (.one 213 Outputs.chunk00213))) (.fork 216 (.fork 215
    (.fork 214 (.one 214 Outputs.chunk00214) (.one 215 Outputs.chunk00215)) (.one 216 Outputs.chunk00216)) (.fork 221
    (.fork 217 (.one 217 Outputs.chunk00217) (.one 221 Outputs.chunk00221)) (.one 222 Outputs.chunk00222)))))
    (.fork 240 (.fork 231 (.fork 225 (.fork 224 (.fork 223 (.one 223 Outputs.chunk00223) (.one 224
    Outputs.chunk00224)) (.one 225 Outputs.chunk00225)) (.fork 230 (.fork 229 (.one 229 Outputs.chunk00229) (.one 230
    Outputs.chunk00230)) (.one 231 Outputs.chunk00231))) (.fork 237 (.fork 236 (.fork 232 (.one 232
    Outputs.chunk00232) (.one 236 Outputs.chunk00236)) (.one 237 Outputs.chunk00237)) (.fork 239 (.fork 238 (.one 238
    Outputs.chunk00238) (.one 239 Outputs.chunk00239)) (.one 240 Outputs.chunk00240)))) (.fork 1874 (.fork 243
    (.fork 242 (.fork 241 (.one 241 Outputs.chunk00241) (.one 242 Outputs.chunk00242)) (.one 243 Outputs.chunk00243))
    (.fork 1873 (.fork 244 (.one 244 Outputs.chunk00244) (.one 1873 Outputs.chunk01873)) (.one 1874
    Outputs.chunk01874))) (.fork 1877 (.fork 1876 (.fork 1875 (.one 1875 Outputs.chunk01875) (.one 1876
    Outputs.chunk01876)) (.one 1877 Outputs.chunk01877)) (.fork 1879 (.fork 1878 (.one 1878 Outputs.chunk01878)
    (.one 1879 Outputs.chunk01879)) (.one 1880 Outputs.chunk01880)))))) (.fork 2083 (.fork 1893 (.fork 1887
    (.fork 1884 (.fork 1882 (.fork 1881 (.one 1881 Outputs.chunk01881) (.one 1882 Outputs.chunk01882)) (.fork 1883
    (.one 1883 Outputs.chunk01883) (.one 1884 Outputs.chunk01884))) (.fork 1886 (.fork 1885 (.one 1885
    Outputs.chunk01885) (.one 1886 Outputs.chunk01886)) (.one 1887 Outputs.chunk01887))) (.fork 1890 (.fork 1889
    (.fork 1888 (.one 1888 Outputs.chunk01888) (.one 1889 Outputs.chunk01889)) (.one 1890 Outputs.chunk01890))
    (.fork 1892 (.fork 1891 (.one 1891 Outputs.chunk01891) (.one 1892 Outputs.chunk01892)) (.one 1893
    Outputs.chunk01893)))) (.fork 2077 (.fork 2074 (.fork 2073 (.fork 2072 (.one 2072 Outputs.chunk02072) (.one 2073
    Outputs.chunk02073)) (.one 2074 Outputs.chunk02074)) (.fork 2076 (.fork 2075 (.one 2075 Outputs.chunk02075)
    (.one 2076 Outputs.chunk02076)) (.one 2077 Outputs.chunk02077))) (.fork 2080 (.fork 2079 (.fork 2078 (.one 2078
    Outputs.chunk02078) (.one 2079 Outputs.chunk02079)) (.one 2080 Outputs.chunk02080)) (.fork 2082 (.fork 2081
    (.one 2081 Outputs.chunk02081) (.one 2082 Outputs.chunk02082)) (.one 2083 Outputs.chunk02083))))) (.fork 2817
    (.fork 2089 (.fork 2086 (.fork 2085 (.fork 2084 (.one 2084 Outputs.chunk02084) (.one 2085 Outputs.chunk02085))
    (.one 2086 Outputs.chunk02086)) (.fork 2088 (.fork 2087 (.one 2087 Outputs.chunk02087) (.one 2088
    Outputs.chunk02088)) (.one 2089 Outputs.chunk02089))) (.fork 2814 (.fork 2813 (.fork 2812 (.one 2812
    Outputs.chunk02812) (.one 2813 Outputs.chunk02813)) (.one 2814 Outputs.chunk02814)) (.fork 2816 (.fork 2815
    (.one 2815 Outputs.chunk02815) (.one 2816 Outputs.chunk02816)) (.one 2817 Outputs.chunk02817)))) (.fork 2823
    (.fork 2820 (.fork 2819 (.fork 2818 (.one 2818 Outputs.chunk02818) (.one 2819 Outputs.chunk02819)) (.one 2820
    Outputs.chunk02820)) (.fork 2822 (.fork 2821 (.one 2821 Outputs.chunk02821) (.one 2822 Outputs.chunk02822))
    (.one 2823 Outputs.chunk02823))) (.fork 2826 (.fork 2825 (.fork 2824 (.one 2824 Outputs.chunk02824) (.one 2825
    Outputs.chunk02825)) (.one 2826 Outputs.chunk02826)) (.fork 2828 (.fork 2827 (.one 2827 Outputs.chunk02827)
    (.one 2828 Outputs.chunk02828)) (.one 2829 Outputs.chunk02829)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 7 CopyStarts.chunk00007)) (.fork 8
    (.one 8 CopyStarts.chunk00008) (.one 27 CopyStarts.chunk00027)))
  copy := ChunkTree.get (.fork 80 (.fork 76 (.fork 74 (.fork 73 (.one 73 Copies.chunk00073) (.one 74
    Copies.chunk00074)) (.fork 75 (.one 75 Copies.chunk00075) (.one 76 Copies.chunk00076))) (.fork 78 (.fork 77
    (.one 77 Copies.chunk00077) (.one 78 Copies.chunk00078)) (.fork 79 (.one 79 Copies.chunk00079) (.one 80
    Copies.chunk00080)))) (.fork 201 (.fork 82 (.fork 81 (.one 81 Copies.chunk00081) (.one 82 Copies.chunk00082))
    (.fork 200 (.one 200 Copies.chunk00200) (.one 201 Copies.chunk00201))) (.fork 223 (.fork 222 (.one 222
    Copies.chunk00222) (.one 223 Copies.chunk00223)) (.one 224 Copies.chunk00224))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 55296 to 55303. -/
theorem rows000 : run test 55296 8 = true := by decide +kernel
/-- Rows 55304 to 55311. -/
theorem rows001 : run test 55304 8 = true := by decide +kernel
/-- Rows 55312 to 55319. -/
theorem rows002 : run test 55312 8 = true := by decide +kernel
/-- Rows 55320 to 55327. -/
theorem rows003 : run test 55320 8 = true := by decide +kernel
/-- Rows 55328 to 55335. -/
theorem rows004 : run test 55328 8 = true := by decide +kernel
/-- Rows 55336 to 55343. -/
theorem rows005 : run test 55336 8 = true := by decide +kernel
/-- Rows 55344 to 55351. -/
theorem rows006 : run test 55344 8 = true := by decide +kernel
/-- Rows 55352 to 55359. -/
theorem rows007 : run test 55352 8 = true := by decide +kernel
/-- Rows 55360 to 55367. -/
theorem rows008 : run test 55360 8 = true := by decide +kernel
/-- Rows 55368 to 55375. -/
theorem rows009 : run test 55368 8 = true := by decide +kernel
/-- Rows 55376 to 55383. -/
theorem rows010 : run test 55376 8 = true := by decide +kernel
/-- Rows 55384 to 55391. -/
theorem rows011 : run test 55384 8 = true := by decide +kernel
/-- Rows 55392 to 55399. -/
theorem rows012 : run test 55392 8 = true := by decide +kernel
/-- Rows 55400 to 55407. -/
theorem rows013 : run test 55400 8 = true := by decide +kernel
/-- Rows 55408 to 55415. -/
theorem rows014 : run test 55408 8 = true := by decide +kernel
/-- Rows 55416 to 55423. -/
theorem rows015 : run test 55416 8 = true := by decide +kernel
/-- Rows 55424 to 55431. -/
theorem rows016 : run test 55424 8 = true := by decide +kernel
/-- Rows 55432 to 55439. -/
theorem rows017 : run test 55432 8 = true := by decide +kernel
/-- Rows 55440 to 55447. -/
theorem rows018 : run test 55440 8 = true := by decide +kernel
/-- Rows 55448 to 55455. -/
theorem rows019 : run test 55448 8 = true := by decide +kernel
/-- Rows 55456 to 55463. -/
theorem rows020 : run test 55456 8 = true := by decide +kernel
/-- Rows 55464 to 55471. -/
theorem rows021 : run test 55464 8 = true := by decide +kernel
/-- Rows 55472 to 55479. -/
theorem rows022 : run test 55472 8 = true := by decide +kernel
/-- Rows 55480 to 55487. -/
theorem rows023 : run test 55480 8 = true := by decide +kernel
/-- Rows 55488 to 55495. -/
theorem rows024 : run test 55488 8 = true := by decide +kernel
/-- Rows 55496 to 55503. -/
theorem rows025 : run test 55496 8 = true := by decide +kernel
/-- Rows 55504 to 55511. -/
theorem rows026 : run test 55504 8 = true := by decide +kernel
/-- Rows 55512 to 55519. -/
theorem rows027 : run test 55512 8 = true := by decide +kernel
/-- Rows 55520 to 55527. -/
theorem rows028 : run test 55520 8 = true := by decide +kernel
/-- Rows 55528 to 55535. -/
theorem rows029 : run test 55528 8 = true := by decide +kernel
/-- Rows 55536 to 55543. -/
theorem rows030 : run test 55536 8 = true := by decide +kernel
/-- Rows 55544 to 55551. -/
theorem rows031 : run test 55544 8 = true := by decide +kernel
/-- Rows 55552 to 55559. -/
theorem rows032 : run test 55552 8 = true := by decide +kernel
/-- Rows 55560 to 55567. -/
theorem rows033 : run test 55560 8 = true := by decide +kernel
/-- Rows 55568 to 55575. -/
theorem rows034 : run test 55568 8 = true := by decide +kernel
/-- Rows 55576 to 55583. -/
theorem rows035 : run test 55576 8 = true := by decide +kernel
/-- Rows 55584 to 55591. -/
theorem rows036 : run test 55584 8 = true := by decide +kernel
/-- Rows 55592 to 55599. -/
theorem rows037 : run test 55592 8 = true := by decide +kernel
/-- Rows 55600 to 55607. -/
theorem rows038 : run test 55600 8 = true := by decide +kernel
/-- Rows 55608 to 55615. -/
theorem rows039 : run test 55608 8 = true := by decide +kernel
/-- Rows 55616 to 55623. -/
theorem rows040 : run test 55616 8 = true := by decide +kernel
/-- Rows 55624 to 55631. -/
theorem rows041 : run test 55624 8 = true := by decide +kernel
/-- Rows 55632 to 55639. -/
theorem rows042 : run test 55632 8 = true := by decide +kernel
/-- Rows 55640 to 55647. -/
theorem rows043 : run test 55640 8 = true := by decide +kernel
/-- Rows 55648 to 55655. -/
theorem rows044 : run test 55648 8 = true := by decide +kernel
/-- Rows 55656 to 55663. -/
theorem rows045 : run test 55656 8 = true := by decide +kernel
/-- Rows 55664 to 55671. -/
theorem rows046 : run test 55664 8 = true := by decide +kernel
/-- Rows 55672 to 55679. -/
theorem rows047 : run test 55672 8 = true := by decide +kernel
/-- Rows 55680 to 55687. -/
theorem rows048 : run test 55680 8 = true := by decide +kernel
/-- Rows 55688 to 55695. -/
theorem rows049 : run test 55688 8 = true := by decide +kernel
/-- Rows 55696 to 55703. -/
theorem rows050 : run test 55696 8 = true := by decide +kernel
/-- Rows 55704 to 55711. -/
theorem rows051 : run test 55704 8 = true := by decide +kernel
/-- Rows 55712 to 55719. -/
theorem rows052 : run test 55712 8 = true := by decide +kernel
/-- Rows 55720 to 55727. -/
theorem rows053 : run test 55720 8 = true := by decide +kernel
/-- Rows 55728 to 55735. -/
theorem rows054 : run test 55728 8 = true := by decide +kernel
/-- Rows 55736 to 55743. -/
theorem rows055 : run test 55736 8 = true := by decide +kernel
/-- Rows 55744 to 55751. -/
theorem rows056 : run test 55744 8 = true := by decide +kernel
/-- Rows 55752 to 55759. -/
theorem rows057 : run test 55752 8 = true := by decide +kernel
/-- Rows 55760 to 55767. -/
theorem rows058 : run test 55760 8 = true := by decide +kernel
/-- Rows 55768 to 55775. -/
theorem rows059 : run test 55768 8 = true := by decide +kernel
/-- Rows 55776 to 55783. -/
theorem rows060 : run test 55776 8 = true := by decide +kernel
/-- Rows 55784 to 55791. -/
theorem rows061 : run test 55784 8 = true := by decide +kernel
/-- Rows 55792 to 55799. -/
theorem rows062 : run test 55792 8 = true := by decide +kernel
/-- Rows 55800 to 55807. -/
theorem rows063 : run test 55800 8 = true := by decide +kernel
/-- Rows 55808 to 55815. -/
theorem rows064 : run test 55808 8 = true := by decide +kernel
/-- Rows 55816 to 55823. -/
theorem rows065 : run test 55816 8 = true := by decide +kernel
/-- Rows 55824 to 55831. -/
theorem rows066 : run test 55824 8 = true := by decide +kernel
/-- Rows 55832 to 55839. -/
theorem rows067 : run test 55832 8 = true := by decide +kernel
/-- Rows 55840 to 55847. -/
theorem rows068 : run test 55840 8 = true := by decide +kernel
/-- Rows 55848 to 55855. -/
theorem rows069 : run test 55848 8 = true := by decide +kernel
/-- Rows 55856 to 55863. -/
theorem rows070 : run test 55856 8 = true := by decide +kernel
/-- Rows 55864 to 55871. -/
theorem rows071 : run test 55864 8 = true := by decide +kernel
/-- Rows 55872 to 55879. -/
theorem rows072 : run test 55872 8 = true := by decide +kernel
/-- Rows 55880 to 55887. -/
theorem rows073 : run test 55880 8 = true := by decide +kernel
/-- Rows 55888 to 55895. -/
theorem rows074 : run test 55888 8 = true := by decide +kernel
/-- Rows 55896 to 55903. -/
theorem rows075 : run test 55896 8 = true := by decide +kernel
/-- Rows 55904 to 55911. -/
theorem rows076 : run test 55904 8 = true := by decide +kernel
/-- Rows 55912 to 55919. -/
theorem rows077 : run test 55912 8 = true := by decide +kernel
/-- Rows 55920 to 55927. -/
theorem rows078 : run test 55920 8 = true := by decide +kernel
/-- Rows 55928 to 55935. -/
theorem rows079 : run test 55928 8 = true := by decide +kernel
/-- Rows 55936 to 55943. -/
theorem rows080 : run test 55936 8 = true := by decide +kernel
/-- Rows 55944 to 55951. -/
theorem rows081 : run test 55944 8 = true := by decide +kernel
/-- Rows 55952 to 55959. -/
theorem rows082 : run test 55952 8 = true := by decide +kernel
/-- Rows 55960 to 55967. -/
theorem rows083 : run test 55960 8 = true := by decide +kernel
/-- Rows 55968 to 55975. -/
theorem rows084 : run test 55968 8 = true := by decide +kernel
/-- Rows 55976 to 55983. -/
theorem rows085 : run test 55976 8 = true := by decide +kernel
/-- Rows 55984 to 55991. -/
theorem rows086 : run test 55984 8 = true := by decide +kernel
/-- Rows 55992 to 55999. -/
theorem rows087 : run test 55992 8 = true := by decide +kernel
/-- Rows 56000 to 56007. -/
theorem rows088 : run test 56000 8 = true := by decide +kernel
/-- Rows 56008 to 56015. -/
theorem rows089 : run test 56008 8 = true := by decide +kernel
/-- Rows 56016 to 56023. -/
theorem rows090 : run test 56016 8 = true := by decide +kernel
/-- Rows 56024 to 56031. -/
theorem rows091 : run test 56024 8 = true := by decide +kernel
/-- Rows 56032 to 56039. -/
theorem rows092 : run test 56032 8 = true := by decide +kernel
/-- Rows 56040 to 56047. -/
theorem rows093 : run test 56040 8 = true := by decide +kernel
/-- Rows 56048 to 56055. -/
theorem rows094 : run test 56048 8 = true := by decide +kernel
/-- Rows 56056 to 56063. -/
theorem rows095 : run test 56056 8 = true := by decide +kernel
/-- Rows 56064 to 56071. -/
theorem rows096 : run test 56064 8 = true := by decide +kernel
/-- Rows 56072 to 56079. -/
theorem rows097 : run test 56072 8 = true := by decide +kernel
/-- Rows 56080 to 56087. -/
theorem rows098 : run test 56080 8 = true := by decide +kernel
/-- Rows 56088 to 56095. -/
theorem rows099 : run test 56088 8 = true := by decide +kernel
/-- Rows 56096 to 56103. -/
theorem rows100 : run test 56096 8 = true := by decide +kernel
/-- Rows 56104 to 56111. -/
theorem rows101 : run test 56104 8 = true := by decide +kernel
/-- Rows 56112 to 56119. -/
theorem rows102 : run test 56112 8 = true := by decide +kernel
/-- Rows 56120 to 56127. -/
theorem rows103 : run test 56120 8 = true := by decide +kernel
/-- Rows 56128 to 56135. -/
theorem rows104 : run test 56128 8 = true := by decide +kernel
/-- Rows 56136 to 56143. -/
theorem rows105 : run test 56136 8 = true := by decide +kernel
/-- Rows 56144 to 56151. -/
theorem rows106 : run test 56144 8 = true := by decide +kernel
/-- Rows 56152 to 56159. -/
theorem rows107 : run test 56152 8 = true := by decide +kernel
/-- Rows 56160 to 56167. -/
theorem rows108 : run test 56160 8 = true := by decide +kernel
/-- Rows 56168 to 56175. -/
theorem rows109 : run test 56168 8 = true := by decide +kernel
/-- Rows 56176 to 56183. -/
theorem rows110 : run test 56176 8 = true := by decide +kernel
/-- Rows 56184 to 56191. -/
theorem rows111 : run test 56184 8 = true := by decide +kernel
/-- Rows 56192 to 56199. -/
theorem rows112 : run test 56192 8 = true := by decide +kernel
/-- Rows 56200 to 56207. -/
theorem rows113 : run test 56200 8 = true := by decide +kernel
/-- Rows 56208 to 56215. -/
theorem rows114 : run test 56208 8 = true := by decide +kernel
/-- Rows 56216 to 56223. -/
theorem rows115 : run test 56216 8 = true := by decide +kernel
/-- Rows 56224 to 56231. -/
theorem rows116 : run test 56224 8 = true := by decide +kernel
/-- Rows 56232 to 56239. -/
theorem rows117 : run test 56232 8 = true := by decide +kernel
/-- Rows 56240 to 56247. -/
theorem rows118 : run test 56240 8 = true := by decide +kernel
/-- Rows 56248 to 56255. -/
theorem rows119 : run test 56248 8 = true := by decide +kernel
/-- Rows 56256 to 56263. -/
theorem rows120 : run test 56256 8 = true := by decide +kernel
/-- Rows 56264 to 56271. -/
theorem rows121 : run test 56264 8 = true := by decide +kernel
/-- Rows 56272 to 56279. -/
theorem rows122 : run test 56272 8 = true := by decide +kernel
/-- Rows 56280 to 56287. -/
theorem rows123 : run test 56280 8 = true := by decide +kernel
/-- Rows 56288 to 56295. -/
theorem rows124 : run test 56288 8 = true := by decide +kernel
/-- Rows 56296 to 56303. -/
theorem rows125 : run test 56296 8 = true := by decide +kernel
/-- Rows 56304 to 56311. -/
theorem rows126 : run test 56304 8 = true := by decide +kernel
/-- Rows 56312 to 56319. -/
theorem rows127 : run test 56312 8 = true := by decide +kernel

/-- Rows 55296 to 55423 pass. -/
theorem upto0016 : Upto test 55296 128 :=
  Upto.nil (p := test) (a := 55296) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 55296 to 55551 pass. -/
theorem upto0032 : Upto test 55296 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 55296 to 55679 pass. -/
theorem upto0048 : Upto test 55296 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 55296 to 55807 pass. -/
theorem upto0064 : Upto test 55296 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 55296 to 55935 pass. -/
theorem upto0080 : Upto test 55296 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 55296 to 56063 pass. -/
theorem upto0096 : Upto test 55296 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 55296 to 56191 pass. -/
theorem upto0112 : Upto test 55296 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 55296 to 56319 pass. -/
theorem rows : Upto test 55296 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part054

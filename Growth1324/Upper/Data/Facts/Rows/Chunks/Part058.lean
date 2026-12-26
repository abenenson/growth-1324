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
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part027
import Growth1324.Upper.Data.Rows.Outputs.Part036
import Growth1324.Upper.Data.Rows.Outputs.Part037

/-! Rows 59392 to 60415 of the row test, window 58 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part058` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part058
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[13,61,67,231,232,233,234,235],[58],[1,7,8,28,29],[426,427,428,429,
    430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,1953,1954,1955,1956,1957,1958,1959,1960,1961,
    1962,1963,1964,1965,1966,1967,1968,1969,1970,1971,1972,1973,2145,2146,2147,2148,2149,2150,2151,2154,2155,2156,
    2157,2159,2161,2162,2165,2877,2878,2879,2880,2881,2882,2883,2884,2885,2886,2887,2888,2889,2890,2891,2892,2893],[1,
    7,8,29],[113,114,115,116,117,118,119,120,121,122,123,207,208,232,233,234,235,236],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 231 (.fork 61 (.fork 13 (.one 13 Edges.chunk00013) (.one 61 Edges.chunk00061))
    (.fork 67 (.one 67 Edges.chunk00067) (.one 231 Edges.chunk00231))) (.fork 233 (.fork 232 (.one 232
    Edges.chunk00232) (.one 233 Edges.chunk00233)) (.fork 234 (.one 234 Edges.chunk00234) (.one 235
    Edges.chunk00235))))
  gauge := ChunkTree.get (.one 58 Gauges.chunk00058)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 1 (.one 1 OutputStarts.chunk00001) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 28 (.one 28 OutputStarts.chunk00028) (.one 29
    OutputStarts.chunk00029)))
  out := ChunkTree.get (.fork 1968 (.fork 444 (.fork 435 (.fork 430 (.fork 428 (.fork 427 (.fork 426 (.one 426
    Outputs.chunk00426) (.one 427 Outputs.chunk00427)) (.one 428 Outputs.chunk00428)) (.fork 429 (.one 429
    Outputs.chunk00429) (.one 430 Outputs.chunk00430))) (.fork 433 (.fork 432 (.fork 431 (.one 431
    Outputs.chunk00431) (.one 432 Outputs.chunk00432)) (.one 433 Outputs.chunk00433)) (.fork 434 (.one 434
    Outputs.chunk00434) (.one 435 Outputs.chunk00435)))) (.fork 440 (.fork 438 (.fork 437 (.fork 436 (.one 436
    Outputs.chunk00436) (.one 437 Outputs.chunk00437)) (.one 438 Outputs.chunk00438)) (.fork 439 (.one 439
    Outputs.chunk00439) (.one 440 Outputs.chunk00440))) (.fork 442 (.fork 441 (.one 441 Outputs.chunk00441) (.one 442
    Outputs.chunk00442)) (.fork 443 (.one 443 Outputs.chunk00443) (.one 444 Outputs.chunk00444))))) (.fork 1959
    (.fork 1955 (.fork 1953 (.fork 446 (.fork 445 (.one 445 Outputs.chunk00445) (.one 446 Outputs.chunk00446))
    (.one 1953 Outputs.chunk01953)) (.fork 1954 (.one 1954 Outputs.chunk01954) (.one 1955 Outputs.chunk01955)))
    (.fork 1957 (.fork 1956 (.one 1956 Outputs.chunk01956) (.one 1957 Outputs.chunk01957)) (.fork 1958 (.one 1958
    Outputs.chunk01958) (.one 1959 Outputs.chunk01959)))) (.fork 1964 (.fork 1962 (.fork 1961 (.fork 1960 (.one 1960
    Outputs.chunk01960) (.one 1961 Outputs.chunk01961)) (.one 1962 Outputs.chunk01962)) (.fork 1963 (.one 1963
    Outputs.chunk01963) (.one 1964 Outputs.chunk01964))) (.fork 1966 (.fork 1965 (.one 1965 Outputs.chunk01965)
    (.one 1966 Outputs.chunk01966)) (.fork 1967 (.one 1967 Outputs.chunk01967) (.one 1968 Outputs.chunk01968))))))
    (.fork 2162 (.fork 2149 (.fork 1973 (.fork 1971 (.fork 1970 (.fork 1969 (.one 1969 Outputs.chunk01969) (.one 1970
    Outputs.chunk01970)) (.one 1971 Outputs.chunk01971)) (.fork 1972 (.one 1972 Outputs.chunk01972) (.one 1973
    Outputs.chunk01973))) (.fork 2147 (.fork 2146 (.fork 2145 (.one 2145 Outputs.chunk02145) (.one 2146
    Outputs.chunk02146)) (.one 2147 Outputs.chunk02147)) (.fork 2148 (.one 2148 Outputs.chunk02148) (.one 2149
    Outputs.chunk02149)))) (.fork 2156 (.fork 2154 (.fork 2151 (.fork 2150 (.one 2150 Outputs.chunk02150) (.one 2151
    Outputs.chunk02151)) (.one 2154 Outputs.chunk02154)) (.fork 2155 (.one 2155 Outputs.chunk02155) (.one 2156
    Outputs.chunk02156))) (.fork 2159 (.fork 2157 (.one 2157 Outputs.chunk02157) (.one 2159 Outputs.chunk02159))
    (.fork 2161 (.one 2161 Outputs.chunk02161) (.one 2162 Outputs.chunk02162))))) (.fork 2884 (.fork 2880 (.fork 2878
    (.fork 2877 (.fork 2165 (.one 2165 Outputs.chunk02165) (.one 2877 Outputs.chunk02877)) (.one 2878
    Outputs.chunk02878)) (.fork 2879 (.one 2879 Outputs.chunk02879) (.one 2880 Outputs.chunk02880))) (.fork 2882
    (.fork 2881 (.one 2881 Outputs.chunk02881) (.one 2882 Outputs.chunk02882)) (.fork 2883 (.one 2883
    Outputs.chunk02883) (.one 2884 Outputs.chunk02884)))) (.fork 2889 (.fork 2887 (.fork 2886 (.fork 2885 (.one 2885
    Outputs.chunk02885) (.one 2886 Outputs.chunk02886)) (.one 2887 Outputs.chunk02887)) (.fork 2888 (.one 2888
    Outputs.chunk02888) (.one 2889 Outputs.chunk02889))) (.fork 2891 (.fork 2890 (.one 2890 Outputs.chunk02890)
    (.one 2891 Outputs.chunk02891)) (.fork 2892 (.one 2892 Outputs.chunk02892) (.one 2893 Outputs.chunk02893)))))))
  cstart := ChunkTree.get (.fork 7 (.fork 1 (.one 1 CopyStarts.chunk00001) (.one 7 CopyStarts.chunk00007)) (.fork 8
    (.one 8 CopyStarts.chunk00008) (.one 29 CopyStarts.chunk00029)))
  copy := ChunkTree.get (.fork 121 (.fork 117 (.fork 115 (.fork 114 (.fork 113 (.one 113 Copies.chunk00113) (.one 114
    Copies.chunk00114)) (.one 115 Copies.chunk00115)) (.fork 116 (.one 116 Copies.chunk00116) (.one 117
    Copies.chunk00117))) (.fork 119 (.fork 118 (.one 118 Copies.chunk00118) (.one 119 Copies.chunk00119)) (.fork 120
    (.one 120 Copies.chunk00120) (.one 121 Copies.chunk00121)))) (.fork 232 (.fork 207 (.fork 123 (.fork 122
    (.one 122 Copies.chunk00122) (.one 123 Copies.chunk00123)) (.one 207 Copies.chunk00207)) (.fork 208 (.one 208
    Copies.chunk00208) (.one 232 Copies.chunk00232))) (.fork 234 (.fork 233 (.one 233 Copies.chunk00233) (.one 234
    Copies.chunk00234)) (.fork 235 (.one 235 Copies.chunk00235) (.one 236 Copies.chunk00236)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 59392 to 59399. -/
theorem rows000 : run test 59392 8 = true := by decide +kernel
/-- Rows 59400 to 59407. -/
theorem rows001 : run test 59400 8 = true := by decide +kernel
/-- Rows 59408 to 59415. -/
theorem rows002 : run test 59408 8 = true := by decide +kernel
/-- Rows 59416 to 59423. -/
theorem rows003 : run test 59416 8 = true := by decide +kernel
/-- Rows 59424 to 59431. -/
theorem rows004 : run test 59424 8 = true := by decide +kernel
/-- Rows 59432 to 59439. -/
theorem rows005 : run test 59432 8 = true := by decide +kernel
/-- Rows 59440 to 59447. -/
theorem rows006 : run test 59440 8 = true := by decide +kernel
/-- Rows 59448 to 59455. -/
theorem rows007 : run test 59448 8 = true := by decide +kernel
/-- Rows 59456 to 59463. -/
theorem rows008 : run test 59456 8 = true := by decide +kernel
/-- Rows 59464 to 59471. -/
theorem rows009 : run test 59464 8 = true := by decide +kernel
/-- Rows 59472 to 59479. -/
theorem rows010 : run test 59472 8 = true := by decide +kernel
/-- Rows 59480 to 59487. -/
theorem rows011 : run test 59480 8 = true := by decide +kernel
/-- Rows 59488 to 59495. -/
theorem rows012 : run test 59488 8 = true := by decide +kernel
/-- Rows 59496 to 59503. -/
theorem rows013 : run test 59496 8 = true := by decide +kernel
/-- Rows 59504 to 59511. -/
theorem rows014 : run test 59504 8 = true := by decide +kernel
/-- Rows 59512 to 59519. -/
theorem rows015 : run test 59512 8 = true := by decide +kernel
/-- Rows 59520 to 59527. -/
theorem rows016 : run test 59520 8 = true := by decide +kernel
/-- Rows 59528 to 59535. -/
theorem rows017 : run test 59528 8 = true := by decide +kernel
/-- Rows 59536 to 59543. -/
theorem rows018 : run test 59536 8 = true := by decide +kernel
/-- Rows 59544 to 59551. -/
theorem rows019 : run test 59544 8 = true := by decide +kernel
/-- Rows 59552 to 59559. -/
theorem rows020 : run test 59552 8 = true := by decide +kernel
/-- Rows 59560 to 59567. -/
theorem rows021 : run test 59560 8 = true := by decide +kernel
/-- Rows 59568 to 59575. -/
theorem rows022 : run test 59568 8 = true := by decide +kernel
/-- Rows 59576 to 59583. -/
theorem rows023 : run test 59576 8 = true := by decide +kernel
/-- Rows 59584 to 59591. -/
theorem rows024 : run test 59584 8 = true := by decide +kernel
/-- Rows 59592 to 59599. -/
theorem rows025 : run test 59592 8 = true := by decide +kernel
/-- Rows 59600 to 59607. -/
theorem rows026 : run test 59600 8 = true := by decide +kernel
/-- Rows 59608 to 59615. -/
theorem rows027 : run test 59608 8 = true := by decide +kernel
/-- Rows 59616 to 59623. -/
theorem rows028 : run test 59616 8 = true := by decide +kernel
/-- Rows 59624 to 59631. -/
theorem rows029 : run test 59624 8 = true := by decide +kernel
/-- Rows 59632 to 59639. -/
theorem rows030 : run test 59632 8 = true := by decide +kernel
/-- Rows 59640 to 59647. -/
theorem rows031 : run test 59640 8 = true := by decide +kernel
/-- Rows 59648 to 59655. -/
theorem rows032 : run test 59648 8 = true := by decide +kernel
/-- Rows 59656 to 59663. -/
theorem rows033 : run test 59656 8 = true := by decide +kernel
/-- Rows 59664 to 59671. -/
theorem rows034 : run test 59664 8 = true := by decide +kernel
/-- Rows 59672 to 59679. -/
theorem rows035 : run test 59672 8 = true := by decide +kernel
/-- Rows 59680 to 59687. -/
theorem rows036 : run test 59680 8 = true := by decide +kernel
/-- Rows 59688 to 59695. -/
theorem rows037 : run test 59688 8 = true := by decide +kernel
/-- Rows 59696 to 59703. -/
theorem rows038 : run test 59696 8 = true := by decide +kernel
/-- Rows 59704 to 59711. -/
theorem rows039 : run test 59704 8 = true := by decide +kernel
/-- Rows 59712 to 59719. -/
theorem rows040 : run test 59712 8 = true := by decide +kernel
/-- Rows 59720 to 59727. -/
theorem rows041 : run test 59720 8 = true := by decide +kernel
/-- Rows 59728 to 59735. -/
theorem rows042 : run test 59728 8 = true := by decide +kernel
/-- Rows 59736 to 59743. -/
theorem rows043 : run test 59736 8 = true := by decide +kernel
/-- Rows 59744 to 59751. -/
theorem rows044 : run test 59744 8 = true := by decide +kernel
/-- Rows 59752 to 59759. -/
theorem rows045 : run test 59752 8 = true := by decide +kernel
/-- Rows 59760 to 59767. -/
theorem rows046 : run test 59760 8 = true := by decide +kernel
/-- Rows 59768 to 59775. -/
theorem rows047 : run test 59768 8 = true := by decide +kernel
/-- Rows 59776 to 59783. -/
theorem rows048 : run test 59776 8 = true := by decide +kernel
/-- Rows 59784 to 59791. -/
theorem rows049 : run test 59784 8 = true := by decide +kernel
/-- Rows 59792 to 59799. -/
theorem rows050 : run test 59792 8 = true := by decide +kernel
/-- Rows 59800 to 59807. -/
theorem rows051 : run test 59800 8 = true := by decide +kernel
/-- Rows 59808 to 59815. -/
theorem rows052 : run test 59808 8 = true := by decide +kernel
/-- Rows 59816 to 59823. -/
theorem rows053 : run test 59816 8 = true := by decide +kernel
/-- Rows 59824 to 59831. -/
theorem rows054 : run test 59824 8 = true := by decide +kernel
/-- Rows 59832 to 59839. -/
theorem rows055 : run test 59832 8 = true := by decide +kernel
/-- Rows 59840 to 59847. -/
theorem rows056 : run test 59840 8 = true := by decide +kernel
/-- Rows 59848 to 59855. -/
theorem rows057 : run test 59848 8 = true := by decide +kernel
/-- Rows 59856 to 59863. -/
theorem rows058 : run test 59856 8 = true := by decide +kernel
/-- Rows 59864 to 59871. -/
theorem rows059 : run test 59864 8 = true := by decide +kernel
/-- Rows 59872 to 59879. -/
theorem rows060 : run test 59872 8 = true := by decide +kernel
/-- Rows 59880 to 59887. -/
theorem rows061 : run test 59880 8 = true := by decide +kernel
/-- Rows 59888 to 59895. -/
theorem rows062 : run test 59888 8 = true := by decide +kernel
/-- Rows 59896 to 59903. -/
theorem rows063 : run test 59896 8 = true := by decide +kernel
/-- Rows 59904 to 59911. -/
theorem rows064 : run test 59904 8 = true := by decide +kernel
/-- Rows 59912 to 59919. -/
theorem rows065 : run test 59912 8 = true := by decide +kernel
/-- Rows 59920 to 59927. -/
theorem rows066 : run test 59920 8 = true := by decide +kernel
/-- Rows 59928 to 59935. -/
theorem rows067 : run test 59928 8 = true := by decide +kernel
/-- Rows 59936 to 59943. -/
theorem rows068 : run test 59936 8 = true := by decide +kernel
/-- Rows 59944 to 59951. -/
theorem rows069 : run test 59944 8 = true := by decide +kernel
/-- Rows 59952 to 59959. -/
theorem rows070 : run test 59952 8 = true := by decide +kernel
/-- Rows 59960 to 59967. -/
theorem rows071 : run test 59960 8 = true := by decide +kernel
/-- Rows 59968 to 59975. -/
theorem rows072 : run test 59968 8 = true := by decide +kernel
/-- Rows 59976 to 59983. -/
theorem rows073 : run test 59976 8 = true := by decide +kernel
/-- Rows 59984 to 59991. -/
theorem rows074 : run test 59984 8 = true := by decide +kernel
/-- Rows 59992 to 59999. -/
theorem rows075 : run test 59992 8 = true := by decide +kernel
/-- Rows 60000 to 60007. -/
theorem rows076 : run test 60000 8 = true := by decide +kernel
/-- Rows 60008 to 60015. -/
theorem rows077 : run test 60008 8 = true := by decide +kernel
/-- Rows 60016 to 60023. -/
theorem rows078 : run test 60016 8 = true := by decide +kernel
/-- Rows 60024 to 60031. -/
theorem rows079 : run test 60024 8 = true := by decide +kernel
/-- Rows 60032 to 60039. -/
theorem rows080 : run test 60032 8 = true := by decide +kernel
/-- Rows 60040 to 60047. -/
theorem rows081 : run test 60040 8 = true := by decide +kernel
/-- Rows 60048 to 60055. -/
theorem rows082 : run test 60048 8 = true := by decide +kernel
/-- Rows 60056 to 60063. -/
theorem rows083 : run test 60056 8 = true := by decide +kernel
/-- Rows 60064 to 60071. -/
theorem rows084 : run test 60064 8 = true := by decide +kernel
/-- Rows 60072 to 60079. -/
theorem rows085 : run test 60072 8 = true := by decide +kernel
/-- Rows 60080 to 60087. -/
theorem rows086 : run test 60080 8 = true := by decide +kernel
/-- Rows 60088 to 60095. -/
theorem rows087 : run test 60088 8 = true := by decide +kernel
/-- Rows 60096 to 60103. -/
theorem rows088 : run test 60096 8 = true := by decide +kernel
/-- Rows 60104 to 60111. -/
theorem rows089 : run test 60104 8 = true := by decide +kernel
/-- Rows 60112 to 60119. -/
theorem rows090 : run test 60112 8 = true := by decide +kernel
/-- Rows 60120 to 60127. -/
theorem rows091 : run test 60120 8 = true := by decide +kernel
/-- Rows 60128 to 60135. -/
theorem rows092 : run test 60128 8 = true := by decide +kernel
/-- Rows 60136 to 60143. -/
theorem rows093 : run test 60136 8 = true := by decide +kernel
/-- Rows 60144 to 60151. -/
theorem rows094 : run test 60144 8 = true := by decide +kernel
/-- Rows 60152 to 60159. -/
theorem rows095 : run test 60152 8 = true := by decide +kernel
/-- Rows 60160 to 60167. -/
theorem rows096 : run test 60160 8 = true := by decide +kernel
/-- Rows 60168 to 60175. -/
theorem rows097 : run test 60168 8 = true := by decide +kernel
/-- Rows 60176 to 60183. -/
theorem rows098 : run test 60176 8 = true := by decide +kernel
/-- Rows 60184 to 60191. -/
theorem rows099 : run test 60184 8 = true := by decide +kernel
/-- Rows 60192 to 60199. -/
theorem rows100 : run test 60192 8 = true := by decide +kernel
/-- Rows 60200 to 60207. -/
theorem rows101 : run test 60200 8 = true := by decide +kernel
/-- Rows 60208 to 60215. -/
theorem rows102 : run test 60208 8 = true := by decide +kernel
/-- Rows 60216 to 60223. -/
theorem rows103 : run test 60216 8 = true := by decide +kernel
/-- Rows 60224 to 60231. -/
theorem rows104 : run test 60224 8 = true := by decide +kernel
/-- Rows 60232 to 60239. -/
theorem rows105 : run test 60232 8 = true := by decide +kernel
/-- Rows 60240 to 60247. -/
theorem rows106 : run test 60240 8 = true := by decide +kernel
/-- Rows 60248 to 60255. -/
theorem rows107 : run test 60248 8 = true := by decide +kernel
/-- Rows 60256 to 60263. -/
theorem rows108 : run test 60256 8 = true := by decide +kernel
/-- Rows 60264 to 60271. -/
theorem rows109 : run test 60264 8 = true := by decide +kernel
/-- Rows 60272 to 60279. -/
theorem rows110 : run test 60272 8 = true := by decide +kernel
/-- Rows 60280 to 60287. -/
theorem rows111 : run test 60280 8 = true := by decide +kernel
/-- Rows 60288 to 60295. -/
theorem rows112 : run test 60288 8 = true := by decide +kernel
/-- Rows 60296 to 60303. -/
theorem rows113 : run test 60296 8 = true := by decide +kernel
/-- Rows 60304 to 60311. -/
theorem rows114 : run test 60304 8 = true := by decide +kernel
/-- Rows 60312 to 60319. -/
theorem rows115 : run test 60312 8 = true := by decide +kernel
/-- Rows 60320 to 60327. -/
theorem rows116 : run test 60320 8 = true := by decide +kernel
/-- Rows 60328 to 60335. -/
theorem rows117 : run test 60328 8 = true := by decide +kernel
/-- Rows 60336 to 60343. -/
theorem rows118 : run test 60336 8 = true := by decide +kernel
/-- Rows 60344 to 60351. -/
theorem rows119 : run test 60344 8 = true := by decide +kernel
/-- Rows 60352 to 60359. -/
theorem rows120 : run test 60352 8 = true := by decide +kernel
/-- Rows 60360 to 60367. -/
theorem rows121 : run test 60360 8 = true := by decide +kernel
/-- Rows 60368 to 60375. -/
theorem rows122 : run test 60368 8 = true := by decide +kernel
/-- Rows 60376 to 60383. -/
theorem rows123 : run test 60376 8 = true := by decide +kernel
/-- Rows 60384 to 60391. -/
theorem rows124 : run test 60384 8 = true := by decide +kernel
/-- Rows 60392 to 60399. -/
theorem rows125 : run test 60392 8 = true := by decide +kernel
/-- Rows 60400 to 60407. -/
theorem rows126 : run test 60400 8 = true := by decide +kernel
/-- Rows 60408 to 60415. -/
theorem rows127 : run test 60408 8 = true := by decide +kernel

/-- Rows 59392 to 59519 pass. -/
theorem upto0016 : Upto test 59392 128 :=
  Upto.nil (p := test) (a := 59392) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 59392 to 59647 pass. -/
theorem upto0032 : Upto test 59392 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 59392 to 59775 pass. -/
theorem upto0048 : Upto test 59392 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 59392 to 59903 pass. -/
theorem upto0064 : Upto test 59392 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 59392 to 60031 pass. -/
theorem upto0080 : Upto test 59392 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 59392 to 60159 pass. -/
theorem upto0096 : Upto test 59392 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 59392 to 60287 pass. -/
theorem upto0112 : Upto test 59392 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 59392 to 60415 pass. -/
theorem rows : Upto test 59392 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part058

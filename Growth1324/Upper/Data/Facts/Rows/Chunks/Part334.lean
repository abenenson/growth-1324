import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part136
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part192

/-! Rows 342016 to 343039 of the row test, window 334 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part334` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part334
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[776,777,779,780,782,789,814,815,829,1087,1088,1176,1177,1178,1179,
    1180,1181,1185,1225,1322,1323,1324,1326,1335,1336,1337,1338,1339],[334],[97,98,101,135,136,147,148,153,165,166,
    167],[10481,10489,10490,10498,10519,10528,10558,10613,10621,10798,10806,10814,10815,13147,13148,13149,13150,13152,
    13153,13154,13155,13157,13974,13976,13978,13979,13980,13982,13983,13984,13986,13989,13991,13999,14000,14002,14004,
    14034,14272,14273,14274,14275,14276,14277,14278,14900,14902,14904,14906,14909,14911,14913,14915,14917,14926,14928,
    14930,14979,14980,14981,14982,14983,14984,14985,14986,14987,14988,14989,14990,14991,14992,14993,14994,14995,14996,
    14997,14998,14999],[97,98,101,103,135,136,147,148,153,167],[740,741,742,743,744,745,746,747,748,753,754,769,868,
    869,870,871,872,976,977,978,979,980,984,1006,1007],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1178 (.fork 814 (.fork 780 (.fork 777 (.fork 776 (.one 776 Edges.chunk00776) (.one 777
    Edges.chunk00777)) (.fork 779 (.one 779 Edges.chunk00779) (.one 780 Edges.chunk00780))) (.fork 789 (.fork 782
    (.one 782 Edges.chunk00782) (.one 789 Edges.chunk00789)) (.one 814 Edges.chunk00814))) (.fork 1088 (.fork 829
    (.fork 815 (.one 815 Edges.chunk00815) (.one 829 Edges.chunk00829)) (.fork 1087 (.one 1087 Edges.chunk01087)
    (.one 1088 Edges.chunk01088))) (.fork 1177 (.fork 1176 (.one 1176 Edges.chunk01176) (.one 1177 Edges.chunk01177))
    (.one 1178 Edges.chunk01178)))) (.fork 1323 (.fork 1185 (.fork 1180 (.fork 1179 (.one 1179 Edges.chunk01179)
    (.one 1180 Edges.chunk01180)) (.fork 1181 (.one 1181 Edges.chunk01181) (.one 1185 Edges.chunk01185))) (.fork 1322
    (.fork 1225 (.one 1225 Edges.chunk01225) (.one 1322 Edges.chunk01322)) (.one 1323 Edges.chunk01323))) (.fork 1336
    (.fork 1326 (.fork 1324 (.one 1324 Edges.chunk01324) (.one 1326 Edges.chunk01326)) (.fork 1335 (.one 1335
    Edges.chunk01335) (.one 1336 Edges.chunk01336))) (.fork 1338 (.fork 1337 (.one 1337 Edges.chunk01337) (.one 1338
    Edges.chunk01338)) (.one 1339 Edges.chunk01339)))))
  gauge := ChunkTree.get (.one 334 Gauges.chunk00334)
  start := ChunkTree.get (.fork 147 (.fork 101 (.fork 98 (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98
    OutputStarts.chunk00098)) (.one 101 OutputStarts.chunk00101)) (.fork 136 (.fork 135 (.one 135
    OutputStarts.chunk00135) (.one 136 OutputStarts.chunk00136)) (.one 147 OutputStarts.chunk00147))) (.fork 165
    (.fork 153 (.fork 148 (.one 148 OutputStarts.chunk00148) (.one 153 OutputStarts.chunk00153)) (.one 165
    OutputStarts.chunk00165)) (.fork 166 (.one 166 OutputStarts.chunk00166) (.one 167 OutputStarts.chunk00167))))
  out := ChunkTree.get (.fork 14272 (.fork 13154 (.fork 10798 (.fork 10519 (.fork 10490 (.fork 10489 (.fork 10481
    (.one 10481 Outputs.chunk10481) (.one 10489 Outputs.chunk10489)) (.one 10490 Outputs.chunk10490)) (.fork 10498
    (.one 10498 Outputs.chunk10498) (.one 10519 Outputs.chunk10519))) (.fork 10613 (.fork 10558 (.fork 10528
    (.one 10528 Outputs.chunk10528) (.one 10558 Outputs.chunk10558)) (.one 10613 Outputs.chunk10613)) (.fork 10621
    (.one 10621 Outputs.chunk10621) (.one 10798 Outputs.chunk10798)))) (.fork 13148 (.fork 10815 (.fork 10814
    (.fork 10806 (.one 10806 Outputs.chunk10806) (.one 10814 Outputs.chunk10814)) (.one 10815 Outputs.chunk10815))
    (.fork 13147 (.one 13147 Outputs.chunk13147) (.one 13148 Outputs.chunk13148))) (.fork 13152 (.fork 13150
    (.fork 13149 (.one 13149 Outputs.chunk13149) (.one 13150 Outputs.chunk13150)) (.one 13152 Outputs.chunk13152))
    (.fork 13153 (.one 13153 Outputs.chunk13153) (.one 13154 Outputs.chunk13154))))) (.fork 13984 (.fork 13978
    (.fork 13974 (.fork 13157 (.fork 13155 (.one 13155 Outputs.chunk13155) (.one 13157 Outputs.chunk13157))
    (.one 13974 Outputs.chunk13974)) (.fork 13976 (.one 13976 Outputs.chunk13976) (.one 13978 Outputs.chunk13978)))
    (.fork 13982 (.fork 13980 (.fork 13979 (.one 13979 Outputs.chunk13979) (.one 13980 Outputs.chunk13980))
    (.one 13982 Outputs.chunk13982)) (.fork 13983 (.one 13983 Outputs.chunk13983) (.one 13984 Outputs.chunk13984))))
    (.fork 14000 (.fork 13991 (.fork 13989 (.fork 13986 (.one 13986 Outputs.chunk13986) (.one 13989
    Outputs.chunk13989)) (.one 13991 Outputs.chunk13991)) (.fork 13999 (.one 13999 Outputs.chunk13999) (.one 14000
    Outputs.chunk14000))) (.fork 14004 (.fork 14002 (.one 14002 Outputs.chunk14002) (.one 14004 Outputs.chunk14004))
    (.fork 14034 (.one 14034 Outputs.chunk14034) (.one 14272 Outputs.chunk14272)))))) (.fork 14980 (.fork 14906
    (.fork 14277 (.fork 14275 (.fork 14274 (.fork 14273 (.one 14273 Outputs.chunk14273) (.one 14274
    Outputs.chunk14274)) (.one 14275 Outputs.chunk14275)) (.fork 14276 (.one 14276 Outputs.chunk14276) (.one 14277
    Outputs.chunk14277))) (.fork 14902 (.fork 14900 (.fork 14278 (.one 14278 Outputs.chunk14278) (.one 14900
    Outputs.chunk14900)) (.one 14902 Outputs.chunk14902)) (.fork 14904 (.one 14904 Outputs.chunk14904) (.one 14906
    Outputs.chunk14906)))) (.fork 14917 (.fork 14913 (.fork 14911 (.fork 14909 (.one 14909 Outputs.chunk14909)
    (.one 14911 Outputs.chunk14911)) (.one 14913 Outputs.chunk14913)) (.fork 14915 (.one 14915 Outputs.chunk14915)
    (.one 14917 Outputs.chunk14917))) (.fork 14930 (.fork 14928 (.fork 14926 (.one 14926 Outputs.chunk14926)
    (.one 14928 Outputs.chunk14928)) (.one 14930 Outputs.chunk14930)) (.fork 14979 (.one 14979 Outputs.chunk14979)
    (.one 14980 Outputs.chunk14980))))) (.fork 14990 (.fork 14985 (.fork 14983 (.fork 14982 (.fork 14981 (.one 14981
    Outputs.chunk14981) (.one 14982 Outputs.chunk14982)) (.one 14983 Outputs.chunk14983)) (.fork 14984 (.one 14984
    Outputs.chunk14984) (.one 14985 Outputs.chunk14985))) (.fork 14988 (.fork 14987 (.fork 14986 (.one 14986
    Outputs.chunk14986) (.one 14987 Outputs.chunk14987)) (.one 14988 Outputs.chunk14988)) (.fork 14989 (.one 14989
    Outputs.chunk14989) (.one 14990 Outputs.chunk14990)))) (.fork 14995 (.fork 14993 (.fork 14992 (.fork 14991
    (.one 14991 Outputs.chunk14991) (.one 14992 Outputs.chunk14992)) (.one 14993 Outputs.chunk14993)) (.fork 14994
    (.one 14994 Outputs.chunk14994) (.one 14995 Outputs.chunk14995))) (.fork 14997 (.fork 14996 (.one 14996
    Outputs.chunk14996) (.one 14997 Outputs.chunk14997)) (.fork 14998 (.one 14998 Outputs.chunk14998) (.one 14999
    Outputs.chunk14999)))))))
  cstart := ChunkTree.get (.fork 135 (.fork 101 (.fork 98 (.fork 97 (.one 97 CopyStarts.chunk00097) (.one 98
    CopyStarts.chunk00098)) (.one 101 CopyStarts.chunk00101)) (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 135
    CopyStarts.chunk00135))) (.fork 148 (.fork 147 (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 147
    CopyStarts.chunk00147)) (.one 148 CopyStarts.chunk00148)) (.fork 153 (.one 153 CopyStarts.chunk00153) (.one 167
    CopyStarts.chunk00167))))
  copy := ChunkTree.get (.fork 868 (.fork 746 (.fork 743 (.fork 741 (.fork 740 (.one 740 Copies.chunk00740) (.one 741
    Copies.chunk00741)) (.fork 742 (.one 742 Copies.chunk00742) (.one 743 Copies.chunk00743))) (.fork 745 (.fork 744
    (.one 744 Copies.chunk00744) (.one 745 Copies.chunk00745)) (.one 746 Copies.chunk00746))) (.fork 753 (.fork 748
    (.fork 747 (.one 747 Copies.chunk00747) (.one 748 Copies.chunk00748)) (.one 753 Copies.chunk00753)) (.fork 769
    (.fork 754 (.one 754 Copies.chunk00754) (.one 769 Copies.chunk00769)) (.one 868 Copies.chunk00868)))) (.fork 977
    (.fork 871 (.fork 870 (.fork 869 (.one 869 Copies.chunk00869) (.one 870 Copies.chunk00870)) (.one 871
    Copies.chunk00871)) (.fork 976 (.fork 872 (.one 872 Copies.chunk00872) (.one 976 Copies.chunk00976)) (.one 977
    Copies.chunk00977))) (.fork 980 (.fork 979 (.fork 978 (.one 978 Copies.chunk00978) (.one 979 Copies.chunk00979))
    (.one 980 Copies.chunk00980)) (.fork 1006 (.fork 984 (.one 984 Copies.chunk00984) (.one 1006 Copies.chunk01006))
    (.one 1007 Copies.chunk01007)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 342016 to 342023. -/
theorem rows000 : run test 342016 8 = true := by decide +kernel
/-- Rows 342024 to 342031. -/
theorem rows001 : run test 342024 8 = true := by decide +kernel
/-- Rows 342032 to 342039. -/
theorem rows002 : run test 342032 8 = true := by decide +kernel
/-- Rows 342040 to 342047. -/
theorem rows003 : run test 342040 8 = true := by decide +kernel
/-- Rows 342048 to 342055. -/
theorem rows004 : run test 342048 8 = true := by decide +kernel
/-- Rows 342056 to 342063. -/
theorem rows005 : run test 342056 8 = true := by decide +kernel
/-- Rows 342064 to 342071. -/
theorem rows006 : run test 342064 8 = true := by decide +kernel
/-- Rows 342072 to 342079. -/
theorem rows007 : run test 342072 8 = true := by decide +kernel
/-- Rows 342080 to 342087. -/
theorem rows008 : run test 342080 8 = true := by decide +kernel
/-- Rows 342088 to 342095. -/
theorem rows009 : run test 342088 8 = true := by decide +kernel
/-- Rows 342096 to 342103. -/
theorem rows010 : run test 342096 8 = true := by decide +kernel
/-- Rows 342104 to 342111. -/
theorem rows011 : run test 342104 8 = true := by decide +kernel
/-- Rows 342112 to 342119. -/
theorem rows012 : run test 342112 8 = true := by decide +kernel
/-- Rows 342120 to 342127. -/
theorem rows013 : run test 342120 8 = true := by decide +kernel
/-- Rows 342128 to 342135. -/
theorem rows014 : run test 342128 8 = true := by decide +kernel
/-- Rows 342136 to 342143. -/
theorem rows015 : run test 342136 8 = true := by decide +kernel
/-- Rows 342144 to 342151. -/
theorem rows016 : run test 342144 8 = true := by decide +kernel
/-- Rows 342152 to 342159. -/
theorem rows017 : run test 342152 8 = true := by decide +kernel
/-- Rows 342160 to 342167. -/
theorem rows018 : run test 342160 8 = true := by decide +kernel
/-- Rows 342168 to 342175. -/
theorem rows019 : run test 342168 8 = true := by decide +kernel
/-- Rows 342176 to 342183. -/
theorem rows020 : run test 342176 8 = true := by decide +kernel
/-- Rows 342184 to 342191. -/
theorem rows021 : run test 342184 8 = true := by decide +kernel
/-- Rows 342192 to 342199. -/
theorem rows022 : run test 342192 8 = true := by decide +kernel
/-- Rows 342200 to 342207. -/
theorem rows023 : run test 342200 8 = true := by decide +kernel
/-- Rows 342208 to 342215. -/
theorem rows024 : run test 342208 8 = true := by decide +kernel
/-- Rows 342216 to 342223. -/
theorem rows025 : run test 342216 8 = true := by decide +kernel
/-- Rows 342224 to 342231. -/
theorem rows026 : run test 342224 8 = true := by decide +kernel
/-- Rows 342232 to 342239. -/
theorem rows027 : run test 342232 8 = true := by decide +kernel
/-- Rows 342240 to 342247. -/
theorem rows028 : run test 342240 8 = true := by decide +kernel
/-- Rows 342248 to 342255. -/
theorem rows029 : run test 342248 8 = true := by decide +kernel
/-- Rows 342256 to 342263. -/
theorem rows030 : run test 342256 8 = true := by decide +kernel
/-- Rows 342264 to 342271. -/
theorem rows031 : run test 342264 8 = true := by decide +kernel
/-- Rows 342272 to 342279. -/
theorem rows032 : run test 342272 8 = true := by decide +kernel
/-- Rows 342280 to 342287. -/
theorem rows033 : run test 342280 8 = true := by decide +kernel
/-- Rows 342288 to 342295. -/
theorem rows034 : run test 342288 8 = true := by decide +kernel
/-- Rows 342296 to 342303. -/
theorem rows035 : run test 342296 8 = true := by decide +kernel
/-- Rows 342304 to 342311. -/
theorem rows036 : run test 342304 8 = true := by decide +kernel
/-- Rows 342312 to 342319. -/
theorem rows037 : run test 342312 8 = true := by decide +kernel
/-- Rows 342320 to 342327. -/
theorem rows038 : run test 342320 8 = true := by decide +kernel
/-- Rows 342328 to 342335. -/
theorem rows039 : run test 342328 8 = true := by decide +kernel
/-- Rows 342336 to 342343. -/
theorem rows040 : run test 342336 8 = true := by decide +kernel
/-- Rows 342344 to 342351. -/
theorem rows041 : run test 342344 8 = true := by decide +kernel
/-- Rows 342352 to 342359. -/
theorem rows042 : run test 342352 8 = true := by decide +kernel
/-- Rows 342360 to 342367. -/
theorem rows043 : run test 342360 8 = true := by decide +kernel
/-- Rows 342368 to 342375. -/
theorem rows044 : run test 342368 8 = true := by decide +kernel
/-- Rows 342376 to 342383. -/
theorem rows045 : run test 342376 8 = true := by decide +kernel
/-- Rows 342384 to 342391. -/
theorem rows046 : run test 342384 8 = true := by decide +kernel
/-- Rows 342392 to 342399. -/
theorem rows047 : run test 342392 8 = true := by decide +kernel
/-- Rows 342400 to 342407. -/
theorem rows048 : run test 342400 8 = true := by decide +kernel
/-- Rows 342408 to 342415. -/
theorem rows049 : run test 342408 8 = true := by decide +kernel
/-- Rows 342416 to 342423. -/
theorem rows050 : run test 342416 8 = true := by decide +kernel
/-- Rows 342424 to 342431. -/
theorem rows051 : run test 342424 8 = true := by decide +kernel
/-- Rows 342432 to 342439. -/
theorem rows052 : run test 342432 8 = true := by decide +kernel
/-- Rows 342440 to 342447. -/
theorem rows053 : run test 342440 8 = true := by decide +kernel
/-- Rows 342448 to 342455. -/
theorem rows054 : run test 342448 8 = true := by decide +kernel
/-- Rows 342456 to 342463. -/
theorem rows055 : run test 342456 8 = true := by decide +kernel
/-- Rows 342464 to 342471. -/
theorem rows056 : run test 342464 8 = true := by decide +kernel
/-- Rows 342472 to 342479. -/
theorem rows057 : run test 342472 8 = true := by decide +kernel
/-- Rows 342480 to 342487. -/
theorem rows058 : run test 342480 8 = true := by decide +kernel
/-- Rows 342488 to 342495. -/
theorem rows059 : run test 342488 8 = true := by decide +kernel
/-- Rows 342496 to 342503. -/
theorem rows060 : run test 342496 8 = true := by decide +kernel
/-- Rows 342504 to 342511. -/
theorem rows061 : run test 342504 8 = true := by decide +kernel
/-- Rows 342512 to 342519. -/
theorem rows062 : run test 342512 8 = true := by decide +kernel
/-- Rows 342520 to 342527. -/
theorem rows063 : run test 342520 8 = true := by decide +kernel
/-- Rows 342528 to 342535. -/
theorem rows064 : run test 342528 8 = true := by decide +kernel
/-- Rows 342536 to 342543. -/
theorem rows065 : run test 342536 8 = true := by decide +kernel
/-- Rows 342544 to 342551. -/
theorem rows066 : run test 342544 8 = true := by decide +kernel
/-- Rows 342552 to 342559. -/
theorem rows067 : run test 342552 8 = true := by decide +kernel
/-- Rows 342560 to 342567. -/
theorem rows068 : run test 342560 8 = true := by decide +kernel
/-- Rows 342568 to 342575. -/
theorem rows069 : run test 342568 8 = true := by decide +kernel
/-- Rows 342576 to 342583. -/
theorem rows070 : run test 342576 8 = true := by decide +kernel
/-- Rows 342584 to 342591. -/
theorem rows071 : run test 342584 8 = true := by decide +kernel
/-- Rows 342592 to 342599. -/
theorem rows072 : run test 342592 8 = true := by decide +kernel
/-- Rows 342600 to 342607. -/
theorem rows073 : run test 342600 8 = true := by decide +kernel
/-- Rows 342608 to 342615. -/
theorem rows074 : run test 342608 8 = true := by decide +kernel
/-- Rows 342616 to 342623. -/
theorem rows075 : run test 342616 8 = true := by decide +kernel
/-- Rows 342624 to 342631. -/
theorem rows076 : run test 342624 8 = true := by decide +kernel
/-- Rows 342632 to 342639. -/
theorem rows077 : run test 342632 8 = true := by decide +kernel
/-- Rows 342640 to 342647. -/
theorem rows078 : run test 342640 8 = true := by decide +kernel
/-- Rows 342648 to 342655. -/
theorem rows079 : run test 342648 8 = true := by decide +kernel
/-- Rows 342656 to 342663. -/
theorem rows080 : run test 342656 8 = true := by decide +kernel
/-- Rows 342664 to 342671. -/
theorem rows081 : run test 342664 8 = true := by decide +kernel
/-- Rows 342672 to 342679. -/
theorem rows082 : run test 342672 8 = true := by decide +kernel
/-- Rows 342680 to 342687. -/
theorem rows083 : run test 342680 8 = true := by decide +kernel
/-- Rows 342688 to 342695. -/
theorem rows084 : run test 342688 8 = true := by decide +kernel
/-- Rows 342696 to 342703. -/
theorem rows085 : run test 342696 8 = true := by decide +kernel
/-- Rows 342704 to 342711. -/
theorem rows086 : run test 342704 8 = true := by decide +kernel
/-- Rows 342712 to 342719. -/
theorem rows087 : run test 342712 8 = true := by decide +kernel
/-- Rows 342720 to 342727. -/
theorem rows088 : run test 342720 8 = true := by decide +kernel
/-- Rows 342728 to 342735. -/
theorem rows089 : run test 342728 8 = true := by decide +kernel
/-- Rows 342736 to 342743. -/
theorem rows090 : run test 342736 8 = true := by decide +kernel
/-- Rows 342744 to 342751. -/
theorem rows091 : run test 342744 8 = true := by decide +kernel
/-- Rows 342752 to 342759. -/
theorem rows092 : run test 342752 8 = true := by decide +kernel
/-- Rows 342760 to 342767. -/
theorem rows093 : run test 342760 8 = true := by decide +kernel
/-- Rows 342768 to 342775. -/
theorem rows094 : run test 342768 8 = true := by decide +kernel
/-- Rows 342776 to 342783. -/
theorem rows095 : run test 342776 8 = true := by decide +kernel
/-- Rows 342784 to 342791. -/
theorem rows096 : run test 342784 8 = true := by decide +kernel
/-- Rows 342792 to 342799. -/
theorem rows097 : run test 342792 8 = true := by decide +kernel
/-- Rows 342800 to 342807. -/
theorem rows098 : run test 342800 8 = true := by decide +kernel
/-- Rows 342808 to 342815. -/
theorem rows099 : run test 342808 8 = true := by decide +kernel
/-- Rows 342816 to 342823. -/
theorem rows100 : run test 342816 8 = true := by decide +kernel
/-- Rows 342824 to 342831. -/
theorem rows101 : run test 342824 8 = true := by decide +kernel
/-- Rows 342832 to 342839. -/
theorem rows102 : run test 342832 8 = true := by decide +kernel
/-- Rows 342840 to 342847. -/
theorem rows103 : run test 342840 8 = true := by decide +kernel
/-- Rows 342848 to 342855. -/
theorem rows104 : run test 342848 8 = true := by decide +kernel
/-- Rows 342856 to 342863. -/
theorem rows105 : run test 342856 8 = true := by decide +kernel
/-- Rows 342864 to 342871. -/
theorem rows106 : run test 342864 8 = true := by decide +kernel
/-- Rows 342872 to 342879. -/
theorem rows107 : run test 342872 8 = true := by decide +kernel
/-- Rows 342880 to 342887. -/
theorem rows108 : run test 342880 8 = true := by decide +kernel
/-- Rows 342888 to 342895. -/
theorem rows109 : run test 342888 8 = true := by decide +kernel
/-- Rows 342896 to 342903. -/
theorem rows110 : run test 342896 8 = true := by decide +kernel
/-- Rows 342904 to 342911. -/
theorem rows111 : run test 342904 8 = true := by decide +kernel
/-- Rows 342912 to 342919. -/
theorem rows112 : run test 342912 8 = true := by decide +kernel
/-- Rows 342920 to 342927. -/
theorem rows113 : run test 342920 8 = true := by decide +kernel
/-- Rows 342928 to 342935. -/
theorem rows114 : run test 342928 8 = true := by decide +kernel
/-- Rows 342936 to 342943. -/
theorem rows115 : run test 342936 8 = true := by decide +kernel
/-- Rows 342944 to 342951. -/
theorem rows116 : run test 342944 8 = true := by decide +kernel
/-- Rows 342952 to 342959. -/
theorem rows117 : run test 342952 8 = true := by decide +kernel
/-- Rows 342960 to 342967. -/
theorem rows118 : run test 342960 8 = true := by decide +kernel
/-- Rows 342968 to 342975. -/
theorem rows119 : run test 342968 8 = true := by decide +kernel
/-- Rows 342976 to 342983. -/
theorem rows120 : run test 342976 8 = true := by decide +kernel
/-- Rows 342984 to 342991. -/
theorem rows121 : run test 342984 8 = true := by decide +kernel
/-- Rows 342992 to 342999. -/
theorem rows122 : run test 342992 8 = true := by decide +kernel
/-- Rows 343000 to 343007. -/
theorem rows123 : run test 343000 8 = true := by decide +kernel
/-- Rows 343008 to 343015. -/
theorem rows124 : run test 343008 8 = true := by decide +kernel
/-- Rows 343016 to 343023. -/
theorem rows125 : run test 343016 8 = true := by decide +kernel
/-- Rows 343024 to 343031. -/
theorem rows126 : run test 343024 8 = true := by decide +kernel
/-- Rows 343032 to 343039. -/
theorem rows127 : run test 343032 8 = true := by decide +kernel

/-- Rows 342016 to 342143 pass. -/
theorem upto0016 : Upto test 342016 128 :=
  Upto.nil (p := test) (a := 342016) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 342016 to 342271 pass. -/
theorem upto0032 : Upto test 342016 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 342016 to 342399 pass. -/
theorem upto0048 : Upto test 342016 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 342016 to 342527 pass. -/
theorem upto0064 : Upto test 342016 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 342016 to 342655 pass. -/
theorem upto0080 : Upto test 342016 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 342016 to 342783 pass. -/
theorem upto0096 : Upto test 342016 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 342016 to 342911 pass. -/
theorem upto0112 : Upto test 342016 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 342016 to 343039 pass. -/
theorem rows : Upto test 342016 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part334

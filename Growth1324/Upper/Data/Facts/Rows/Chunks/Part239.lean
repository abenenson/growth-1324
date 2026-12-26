import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part080
import Growth1324.Upper.Data.Rows.Outputs.Part083
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part157

/-! Rows 244736 to 245759 of the row test, window 239 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part239` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part239
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[431,433,447,467,748,750,752,759,928,929,930,931,944,946,948,955,956,
    957,958,959],[239],[53,54,55,58,93,94,116,118,119,120],[6092,6093,6094,6145,6146,6147,6148,6149,6150,6151,6296,
    6297,6298,6299,6300,6301,6302,6548,6549,6552,10184,10185,10186,10193,10194,10195,10196,10197,10198,10199,10200,
    10206,10207,10208,10209,10210,10211,10212,10213,10265,10267,12036,12037,12038,12045,12049,12050,12051,12061,12062,
    12063,12064,12065,12161,12175,12188,12228,12229,12230,12231,12232,12233,12234,12235,12236,12237,12238,12239,12240,
    12241,12242,12243,12244,12245,12246,12247,12248,12249,12250,12251,12252,12253,12254,12255,12256,12257,12258],[54,
    55,58,94,116,119,120],[516,517,518,530,531,532,726,824,825,830],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 929 (.fork 748 (.fork 447 (.fork 433 (.fork 431 (.one 431 Edges.chunk00431) (.one 433
    Edges.chunk00433)) (.one 447 Edges.chunk00447)) (.fork 467 (.one 467 Edges.chunk00467) (.one 748
    Edges.chunk00748))) (.fork 759 (.fork 752 (.fork 750 (.one 750 Edges.chunk00750) (.one 752 Edges.chunk00752))
    (.one 759 Edges.chunk00759)) (.fork 928 (.one 928 Edges.chunk00928) (.one 929 Edges.chunk00929)))) (.fork 948
    (.fork 944 (.fork 931 (.fork 930 (.one 930 Edges.chunk00930) (.one 931 Edges.chunk00931)) (.one 944
    Edges.chunk00944)) (.fork 946 (.one 946 Edges.chunk00946) (.one 948 Edges.chunk00948))) (.fork 957 (.fork 956
    (.fork 955 (.one 955 Edges.chunk00955) (.one 956 Edges.chunk00956)) (.one 957 Edges.chunk00957)) (.fork 958
    (.one 958 Edges.chunk00958) (.one 959 Edges.chunk00959)))))
  gauge := ChunkTree.get (.one 239 Gauges.chunk00239)
  start := ChunkTree.get (.fork 93 (.fork 55 (.fork 54 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54
    OutputStarts.chunk00054)) (.one 55 OutputStarts.chunk00055)) (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 93
    OutputStarts.chunk00093))) (.fork 118 (.fork 116 (.fork 94 (.one 94 OutputStarts.chunk00094) (.one 116
    OutputStarts.chunk00116)) (.one 118 OutputStarts.chunk00118)) (.fork 119 (.one 119 OutputStarts.chunk00119)
    (.one 120 OutputStarts.chunk00120))))
  out := ChunkTree.get (.fork 12038 (.fork 10185 (.fork 6296 (.fork 6147 (.fork 6094 (.fork 6093 (.fork 6092
    (.one 6092 Outputs.chunk06092) (.one 6093 Outputs.chunk06093)) (.one 6094 Outputs.chunk06094)) (.fork 6146
    (.fork 6145 (.one 6145 Outputs.chunk06145) (.one 6146 Outputs.chunk06146)) (.one 6147 Outputs.chunk06147)))
    (.fork 6150 (.fork 6149 (.fork 6148 (.one 6148 Outputs.chunk06148) (.one 6149 Outputs.chunk06149)) (.one 6150
    Outputs.chunk06150)) (.fork 6151 (.one 6151 Outputs.chunk06151) (.one 6296 Outputs.chunk06296)))) (.fork 6302
    (.fork 6299 (.fork 6298 (.fork 6297 (.one 6297 Outputs.chunk06297) (.one 6298 Outputs.chunk06298)) (.one 6299
    Outputs.chunk06299)) (.fork 6301 (.fork 6300 (.one 6300 Outputs.chunk06300) (.one 6301 Outputs.chunk06301))
    (.one 6302 Outputs.chunk06302))) (.fork 6552 (.fork 6549 (.fork 6548 (.one 6548 Outputs.chunk06548) (.one 6549
    Outputs.chunk06549)) (.one 6552 Outputs.chunk06552)) (.fork 10184 (.one 10184 Outputs.chunk10184) (.one 10185
    Outputs.chunk10185))))) (.fork 10207 (.fork 10197 (.fork 10194 (.fork 10193 (.fork 10186 (.one 10186
    Outputs.chunk10186) (.one 10193 Outputs.chunk10193)) (.one 10194 Outputs.chunk10194)) (.fork 10196 (.fork 10195
    (.one 10195 Outputs.chunk10195) (.one 10196 Outputs.chunk10196)) (.one 10197 Outputs.chunk10197))) (.fork 10200
    (.fork 10199 (.fork 10198 (.one 10198 Outputs.chunk10198) (.one 10199 Outputs.chunk10199)) (.one 10200
    Outputs.chunk10200)) (.fork 10206 (.one 10206 Outputs.chunk10206) (.one 10207 Outputs.chunk10207)))) (.fork 10213
    (.fork 10210 (.fork 10209 (.fork 10208 (.one 10208 Outputs.chunk10208) (.one 10209 Outputs.chunk10209))
    (.one 10210 Outputs.chunk10210)) (.fork 10212 (.fork 10211 (.one 10211 Outputs.chunk10211) (.one 10212
    Outputs.chunk10212)) (.one 10213 Outputs.chunk10213))) (.fork 12036 (.fork 10267 (.fork 10265 (.one 10265
    Outputs.chunk10265) (.one 10267 Outputs.chunk10267)) (.one 12036 Outputs.chunk12036)) (.fork 12037 (.one 12037
    Outputs.chunk12037) (.one 12038 Outputs.chunk12038)))))) (.fork 12237 (.fork 12175 (.fork 12062 (.fork 12050
    (.fork 12049 (.fork 12045 (.one 12045 Outputs.chunk12045) (.one 12049 Outputs.chunk12049)) (.one 12050
    Outputs.chunk12050)) (.fork 12061 (.fork 12051 (.one 12051 Outputs.chunk12051) (.one 12061 Outputs.chunk12061))
    (.one 12062 Outputs.chunk12062))) (.fork 12065 (.fork 12064 (.fork 12063 (.one 12063 Outputs.chunk12063)
    (.one 12064 Outputs.chunk12064)) (.one 12065 Outputs.chunk12065)) (.fork 12161 (.one 12161 Outputs.chunk12161)
    (.one 12175 Outputs.chunk12175)))) (.fork 12232 (.fork 12229 (.fork 12228 (.fork 12188 (.one 12188
    Outputs.chunk12188) (.one 12228 Outputs.chunk12228)) (.one 12229 Outputs.chunk12229)) (.fork 12231 (.fork 12230
    (.one 12230 Outputs.chunk12230) (.one 12231 Outputs.chunk12231)) (.one 12232 Outputs.chunk12232))) (.fork 12235
    (.fork 12234 (.fork 12233 (.one 12233 Outputs.chunk12233) (.one 12234 Outputs.chunk12234)) (.one 12235
    Outputs.chunk12235)) (.fork 12236 (.one 12236 Outputs.chunk12236) (.one 12237 Outputs.chunk12237)))))
    (.fork 12248 (.fork 12243 (.fork 12240 (.fork 12239 (.fork 12238 (.one 12238 Outputs.chunk12238) (.one 12239
    Outputs.chunk12239)) (.one 12240 Outputs.chunk12240)) (.fork 12242 (.fork 12241 (.one 12241 Outputs.chunk12241)
    (.one 12242 Outputs.chunk12242)) (.one 12243 Outputs.chunk12243))) (.fork 12246 (.fork 12245 (.fork 12244
    (.one 12244 Outputs.chunk12244) (.one 12245 Outputs.chunk12245)) (.one 12246 Outputs.chunk12246)) (.fork 12247
    (.one 12247 Outputs.chunk12247) (.one 12248 Outputs.chunk12248)))) (.fork 12253 (.fork 12251 (.fork 12250
    (.fork 12249 (.one 12249 Outputs.chunk12249) (.one 12250 Outputs.chunk12250)) (.one 12251 Outputs.chunk12251))
    (.fork 12252 (.one 12252 Outputs.chunk12252) (.one 12253 Outputs.chunk12253))) (.fork 12256 (.fork 12255
    (.fork 12254 (.one 12254 Outputs.chunk12254) (.one 12255 Outputs.chunk12255)) (.one 12256 Outputs.chunk12256))
    (.fork 12257 (.one 12257 Outputs.chunk12257) (.one 12258 Outputs.chunk12258)))))))
  cstart := ChunkTree.get (.fork 94 (.fork 55 (.fork 54 (.one 54 CopyStarts.chunk00054) (.one 55
    CopyStarts.chunk00055)) (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 94 CopyStarts.chunk00094))) (.fork 119
    (.fork 116 (.one 116 CopyStarts.chunk00116) (.one 119 CopyStarts.chunk00119)) (.one 120 CopyStarts.chunk00120)))
  copy := ChunkTree.get (.fork 531 (.fork 518 (.fork 517 (.fork 516 (.one 516 Copies.chunk00516) (.one 517
    Copies.chunk00517)) (.one 518 Copies.chunk00518)) (.fork 530 (.one 530 Copies.chunk00530) (.one 531
    Copies.chunk00531))) (.fork 824 (.fork 726 (.fork 532 (.one 532 Copies.chunk00532) (.one 726 Copies.chunk00726))
    (.one 824 Copies.chunk00824)) (.fork 825 (.one 825 Copies.chunk00825) (.one 830 Copies.chunk00830))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 244736 to 244743. -/
theorem rows000 : run test 244736 8 = true := by decide +kernel
/-- Rows 244744 to 244751. -/
theorem rows001 : run test 244744 8 = true := by decide +kernel
/-- Rows 244752 to 244759. -/
theorem rows002 : run test 244752 8 = true := by decide +kernel
/-- Rows 244760 to 244767. -/
theorem rows003 : run test 244760 8 = true := by decide +kernel
/-- Rows 244768 to 244775. -/
theorem rows004 : run test 244768 8 = true := by decide +kernel
/-- Rows 244776 to 244783. -/
theorem rows005 : run test 244776 8 = true := by decide +kernel
/-- Rows 244784 to 244791. -/
theorem rows006 : run test 244784 8 = true := by decide +kernel
/-- Rows 244792 to 244799. -/
theorem rows007 : run test 244792 8 = true := by decide +kernel
/-- Rows 244800 to 244807. -/
theorem rows008 : run test 244800 8 = true := by decide +kernel
/-- Rows 244808 to 244815. -/
theorem rows009 : run test 244808 8 = true := by decide +kernel
/-- Rows 244816 to 244823. -/
theorem rows010 : run test 244816 8 = true := by decide +kernel
/-- Rows 244824 to 244831. -/
theorem rows011 : run test 244824 8 = true := by decide +kernel
/-- Rows 244832 to 244839. -/
theorem rows012 : run test 244832 8 = true := by decide +kernel
/-- Rows 244840 to 244847. -/
theorem rows013 : run test 244840 8 = true := by decide +kernel
/-- Rows 244848 to 244855. -/
theorem rows014 : run test 244848 8 = true := by decide +kernel
/-- Rows 244856 to 244863. -/
theorem rows015 : run test 244856 8 = true := by decide +kernel
/-- Rows 244864 to 244871. -/
theorem rows016 : run test 244864 8 = true := by decide +kernel
/-- Rows 244872 to 244879. -/
theorem rows017 : run test 244872 8 = true := by decide +kernel
/-- Rows 244880 to 244887. -/
theorem rows018 : run test 244880 8 = true := by decide +kernel
/-- Rows 244888 to 244895. -/
theorem rows019 : run test 244888 8 = true := by decide +kernel
/-- Rows 244896 to 244903. -/
theorem rows020 : run test 244896 8 = true := by decide +kernel
/-- Rows 244904 to 244911. -/
theorem rows021 : run test 244904 8 = true := by decide +kernel
/-- Rows 244912 to 244919. -/
theorem rows022 : run test 244912 8 = true := by decide +kernel
/-- Rows 244920 to 244927. -/
theorem rows023 : run test 244920 8 = true := by decide +kernel
/-- Rows 244928 to 244935. -/
theorem rows024 : run test 244928 8 = true := by decide +kernel
/-- Rows 244936 to 244943. -/
theorem rows025 : run test 244936 8 = true := by decide +kernel
/-- Rows 244944 to 244951. -/
theorem rows026 : run test 244944 8 = true := by decide +kernel
/-- Rows 244952 to 244959. -/
theorem rows027 : run test 244952 8 = true := by decide +kernel
/-- Rows 244960 to 244967. -/
theorem rows028 : run test 244960 8 = true := by decide +kernel
/-- Rows 244968 to 244975. -/
theorem rows029 : run test 244968 8 = true := by decide +kernel
/-- Rows 244976 to 244983. -/
theorem rows030 : run test 244976 8 = true := by decide +kernel
/-- Rows 244984 to 244991. -/
theorem rows031 : run test 244984 8 = true := by decide +kernel
/-- Rows 244992 to 244999. -/
theorem rows032 : run test 244992 8 = true := by decide +kernel
/-- Rows 245000 to 245007. -/
theorem rows033 : run test 245000 8 = true := by decide +kernel
/-- Rows 245008 to 245015. -/
theorem rows034 : run test 245008 8 = true := by decide +kernel
/-- Rows 245016 to 245023. -/
theorem rows035 : run test 245016 8 = true := by decide +kernel
/-- Rows 245024 to 245031. -/
theorem rows036 : run test 245024 8 = true := by decide +kernel
/-- Rows 245032 to 245039. -/
theorem rows037 : run test 245032 8 = true := by decide +kernel
/-- Rows 245040 to 245047. -/
theorem rows038 : run test 245040 8 = true := by decide +kernel
/-- Rows 245048 to 245055. -/
theorem rows039 : run test 245048 8 = true := by decide +kernel
/-- Rows 245056 to 245063. -/
theorem rows040 : run test 245056 8 = true := by decide +kernel
/-- Rows 245064 to 245071. -/
theorem rows041 : run test 245064 8 = true := by decide +kernel
/-- Rows 245072 to 245079. -/
theorem rows042 : run test 245072 8 = true := by decide +kernel
/-- Rows 245080 to 245087. -/
theorem rows043 : run test 245080 8 = true := by decide +kernel
/-- Rows 245088 to 245095. -/
theorem rows044 : run test 245088 8 = true := by decide +kernel
/-- Rows 245096 to 245103. -/
theorem rows045 : run test 245096 8 = true := by decide +kernel
/-- Rows 245104 to 245111. -/
theorem rows046 : run test 245104 8 = true := by decide +kernel
/-- Rows 245112 to 245119. -/
theorem rows047 : run test 245112 8 = true := by decide +kernel
/-- Rows 245120 to 245127. -/
theorem rows048 : run test 245120 8 = true := by decide +kernel
/-- Rows 245128 to 245135. -/
theorem rows049 : run test 245128 8 = true := by decide +kernel
/-- Rows 245136 to 245143. -/
theorem rows050 : run test 245136 8 = true := by decide +kernel
/-- Rows 245144 to 245151. -/
theorem rows051 : run test 245144 8 = true := by decide +kernel
/-- Rows 245152 to 245159. -/
theorem rows052 : run test 245152 8 = true := by decide +kernel
/-- Rows 245160 to 245167. -/
theorem rows053 : run test 245160 8 = true := by decide +kernel
/-- Rows 245168 to 245175. -/
theorem rows054 : run test 245168 8 = true := by decide +kernel
/-- Rows 245176 to 245183. -/
theorem rows055 : run test 245176 8 = true := by decide +kernel
/-- Rows 245184 to 245191. -/
theorem rows056 : run test 245184 8 = true := by decide +kernel
/-- Rows 245192 to 245199. -/
theorem rows057 : run test 245192 8 = true := by decide +kernel
/-- Rows 245200 to 245207. -/
theorem rows058 : run test 245200 8 = true := by decide +kernel
/-- Rows 245208 to 245215. -/
theorem rows059 : run test 245208 8 = true := by decide +kernel
/-- Rows 245216 to 245223. -/
theorem rows060 : run test 245216 8 = true := by decide +kernel
/-- Rows 245224 to 245231. -/
theorem rows061 : run test 245224 8 = true := by decide +kernel
/-- Rows 245232 to 245239. -/
theorem rows062 : run test 245232 8 = true := by decide +kernel
/-- Rows 245240 to 245247. -/
theorem rows063 : run test 245240 8 = true := by decide +kernel
/-- Rows 245248 to 245255. -/
theorem rows064 : run test 245248 8 = true := by decide +kernel
/-- Rows 245256 to 245263. -/
theorem rows065 : run test 245256 8 = true := by decide +kernel
/-- Rows 245264 to 245271. -/
theorem rows066 : run test 245264 8 = true := by decide +kernel
/-- Rows 245272 to 245279. -/
theorem rows067 : run test 245272 8 = true := by decide +kernel
/-- Rows 245280 to 245287. -/
theorem rows068 : run test 245280 8 = true := by decide +kernel
/-- Rows 245288 to 245295. -/
theorem rows069 : run test 245288 8 = true := by decide +kernel
/-- Rows 245296 to 245303. -/
theorem rows070 : run test 245296 8 = true := by decide +kernel
/-- Rows 245304 to 245311. -/
theorem rows071 : run test 245304 8 = true := by decide +kernel
/-- Rows 245312 to 245319. -/
theorem rows072 : run test 245312 8 = true := by decide +kernel
/-- Rows 245320 to 245327. -/
theorem rows073 : run test 245320 8 = true := by decide +kernel
/-- Rows 245328 to 245335. -/
theorem rows074 : run test 245328 8 = true := by decide +kernel
/-- Rows 245336 to 245343. -/
theorem rows075 : run test 245336 8 = true := by decide +kernel
/-- Rows 245344 to 245351. -/
theorem rows076 : run test 245344 8 = true := by decide +kernel
/-- Rows 245352 to 245359. -/
theorem rows077 : run test 245352 8 = true := by decide +kernel
/-- Rows 245360 to 245367. -/
theorem rows078 : run test 245360 8 = true := by decide +kernel
/-- Rows 245368 to 245375. -/
theorem rows079 : run test 245368 8 = true := by decide +kernel
/-- Rows 245376 to 245383. -/
theorem rows080 : run test 245376 8 = true := by decide +kernel
/-- Rows 245384 to 245391. -/
theorem rows081 : run test 245384 8 = true := by decide +kernel
/-- Rows 245392 to 245399. -/
theorem rows082 : run test 245392 8 = true := by decide +kernel
/-- Rows 245400 to 245407. -/
theorem rows083 : run test 245400 8 = true := by decide +kernel
/-- Rows 245408 to 245415. -/
theorem rows084 : run test 245408 8 = true := by decide +kernel
/-- Rows 245416 to 245423. -/
theorem rows085 : run test 245416 8 = true := by decide +kernel
/-- Rows 245424 to 245431. -/
theorem rows086 : run test 245424 8 = true := by decide +kernel
/-- Rows 245432 to 245439. -/
theorem rows087 : run test 245432 8 = true := by decide +kernel
/-- Rows 245440 to 245447. -/
theorem rows088 : run test 245440 8 = true := by decide +kernel
/-- Rows 245448 to 245455. -/
theorem rows089 : run test 245448 8 = true := by decide +kernel
/-- Rows 245456 to 245463. -/
theorem rows090 : run test 245456 8 = true := by decide +kernel
/-- Rows 245464 to 245471. -/
theorem rows091 : run test 245464 8 = true := by decide +kernel
/-- Rows 245472 to 245479. -/
theorem rows092 : run test 245472 8 = true := by decide +kernel
/-- Rows 245480 to 245487. -/
theorem rows093 : run test 245480 8 = true := by decide +kernel
/-- Rows 245488 to 245495. -/
theorem rows094 : run test 245488 8 = true := by decide +kernel
/-- Rows 245496 to 245503. -/
theorem rows095 : run test 245496 8 = true := by decide +kernel
/-- Rows 245504 to 245511. -/
theorem rows096 : run test 245504 8 = true := by decide +kernel
/-- Rows 245512 to 245519. -/
theorem rows097 : run test 245512 8 = true := by decide +kernel
/-- Rows 245520 to 245527. -/
theorem rows098 : run test 245520 8 = true := by decide +kernel
/-- Rows 245528 to 245535. -/
theorem rows099 : run test 245528 8 = true := by decide +kernel
/-- Rows 245536 to 245543. -/
theorem rows100 : run test 245536 8 = true := by decide +kernel
/-- Rows 245544 to 245551. -/
theorem rows101 : run test 245544 8 = true := by decide +kernel
/-- Rows 245552 to 245559. -/
theorem rows102 : run test 245552 8 = true := by decide +kernel
/-- Rows 245560 to 245567. -/
theorem rows103 : run test 245560 8 = true := by decide +kernel
/-- Rows 245568 to 245575. -/
theorem rows104 : run test 245568 8 = true := by decide +kernel
/-- Rows 245576 to 245583. -/
theorem rows105 : run test 245576 8 = true := by decide +kernel
/-- Rows 245584 to 245591. -/
theorem rows106 : run test 245584 8 = true := by decide +kernel
/-- Rows 245592 to 245599. -/
theorem rows107 : run test 245592 8 = true := by decide +kernel
/-- Rows 245600 to 245607. -/
theorem rows108 : run test 245600 8 = true := by decide +kernel
/-- Rows 245608 to 245615. -/
theorem rows109 : run test 245608 8 = true := by decide +kernel
/-- Rows 245616 to 245623. -/
theorem rows110 : run test 245616 8 = true := by decide +kernel
/-- Rows 245624 to 245631. -/
theorem rows111 : run test 245624 8 = true := by decide +kernel
/-- Rows 245632 to 245639. -/
theorem rows112 : run test 245632 8 = true := by decide +kernel
/-- Rows 245640 to 245647. -/
theorem rows113 : run test 245640 8 = true := by decide +kernel
/-- Rows 245648 to 245655. -/
theorem rows114 : run test 245648 8 = true := by decide +kernel
/-- Rows 245656 to 245663. -/
theorem rows115 : run test 245656 8 = true := by decide +kernel
/-- Rows 245664 to 245671. -/
theorem rows116 : run test 245664 8 = true := by decide +kernel
/-- Rows 245672 to 245679. -/
theorem rows117 : run test 245672 8 = true := by decide +kernel
/-- Rows 245680 to 245687. -/
theorem rows118 : run test 245680 8 = true := by decide +kernel
/-- Rows 245688 to 245695. -/
theorem rows119 : run test 245688 8 = true := by decide +kernel
/-- Rows 245696 to 245703. -/
theorem rows120 : run test 245696 8 = true := by decide +kernel
/-- Rows 245704 to 245711. -/
theorem rows121 : run test 245704 8 = true := by decide +kernel
/-- Rows 245712 to 245719. -/
theorem rows122 : run test 245712 8 = true := by decide +kernel
/-- Rows 245720 to 245727. -/
theorem rows123 : run test 245720 8 = true := by decide +kernel
/-- Rows 245728 to 245735. -/
theorem rows124 : run test 245728 8 = true := by decide +kernel
/-- Rows 245736 to 245743. -/
theorem rows125 : run test 245736 8 = true := by decide +kernel
/-- Rows 245744 to 245751. -/
theorem rows126 : run test 245744 8 = true := by decide +kernel
/-- Rows 245752 to 245759. -/
theorem rows127 : run test 245752 8 = true := by decide +kernel

/-- Rows 244736 to 244863 pass. -/
theorem upto0016 : Upto test 244736 128 :=
  Upto.nil (p := test) (a := 244736) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 244736 to 244991 pass. -/
theorem upto0032 : Upto test 244736 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 244736 to 245119 pass. -/
theorem upto0048 : Upto test 244736 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 244736 to 245247 pass. -/
theorem upto0064 : Upto test 244736 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 244736 to 245375 pass. -/
theorem upto0080 : Upto test 244736 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 244736 to 245503 pass. -/
theorem upto0096 : Upto test 244736 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 244736 to 245631 pass. -/
theorem upto0112 : Upto test 244736 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 244736 to 245759 pass. -/
theorem rows : Upto test 244736 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part239

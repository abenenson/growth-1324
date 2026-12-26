import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part044
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part143

/-! Rows 216064 to 217087 of the row test, window 211 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part211` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part211
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[306,307,309,695,697,840,842,843,844,845,846,847],[211],[38,86,87,105,
    106],[3475,3476,3479,3480,3481,3482,3483,3484,3485,3486,3487,3547,3548,3549,3550,3551,3552,3553,3554,9478,9479,
    9480,9481,9482,9483,9484,9485,9486,9487,9488,9501,9502,9503,9504,9505,9506,9507,9508,9509,11102,11103,11104,11105,
    11106,11107,11108,11109,11110,11111,11126,11128,11129,11130,11131,11132,11133,11140,11141,11142,11143,11144,11145,
    11146,11147,11148,11149,11150,11151,11152,11153,11154,11155,11156,11157,11158,11159,11160,11161,11162,11163,11164,
    11165,11166,11167,11168,11169,11170,11171,11172,11173,11174],[38,86,87,105,106],[324,325,326,327,657,658,659,780],
    [35],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 840 (.fork 309 (.fork 307 (.fork 306 (.one 306 Edges.chunk00306) (.one 307
    Edges.chunk00307)) (.one 309 Edges.chunk00309)) (.fork 697 (.fork 695 (.one 695 Edges.chunk00695) (.one 697
    Edges.chunk00697)) (.one 840 Edges.chunk00840))) (.fork 844 (.fork 843 (.fork 842 (.one 842 Edges.chunk00842)
    (.one 843 Edges.chunk00843)) (.one 844 Edges.chunk00844)) (.fork 846 (.fork 845 (.one 845 Edges.chunk00845)
    (.one 846 Edges.chunk00846)) (.one 847 Edges.chunk00847))))
  gauge := ChunkTree.get (.one 211 Gauges.chunk00211)
  start := ChunkTree.get (.fork 87 (.fork 86 (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 86
    OutputStarts.chunk00086)) (.one 87 OutputStarts.chunk00087)) (.fork 105 (.one 105 OutputStarts.chunk00105)
    (.one 106 OutputStarts.chunk00106)))
  out := ChunkTree.get (.fork 11108 (.fork 9481 (.fork 3547 (.fork 3482 (.fork 3479 (.fork 3476 (.fork 3475
    (.one 3475 Outputs.chunk03475) (.one 3476 Outputs.chunk03476)) (.one 3479 Outputs.chunk03479)) (.fork 3481
    (.fork 3480 (.one 3480 Outputs.chunk03480) (.one 3481 Outputs.chunk03481)) (.one 3482 Outputs.chunk03482)))
    (.fork 3485 (.fork 3484 (.fork 3483 (.one 3483 Outputs.chunk03483) (.one 3484 Outputs.chunk03484)) (.one 3485
    Outputs.chunk03485)) (.fork 3487 (.fork 3486 (.one 3486 Outputs.chunk03486) (.one 3487 Outputs.chunk03487))
    (.one 3547 Outputs.chunk03547)))) (.fork 3553 (.fork 3550 (.fork 3549 (.fork 3548 (.one 3548 Outputs.chunk03548)
    (.one 3549 Outputs.chunk03549)) (.one 3550 Outputs.chunk03550)) (.fork 3552 (.fork 3551 (.one 3551
    Outputs.chunk03551) (.one 3552 Outputs.chunk03552)) (.one 3553 Outputs.chunk03553))) (.fork 9479 (.fork 9478
    (.fork 3554 (.one 3554 Outputs.chunk03554) (.one 9478 Outputs.chunk09478)) (.one 9479 Outputs.chunk09479))
    (.fork 9480 (.one 9480 Outputs.chunk09480) (.one 9481 Outputs.chunk09481))))) (.fork 9505 (.fork 9487 (.fork 9484
    (.fork 9483 (.fork 9482 (.one 9482 Outputs.chunk09482) (.one 9483 Outputs.chunk09483)) (.one 9484
    Outputs.chunk09484)) (.fork 9486 (.fork 9485 (.one 9485 Outputs.chunk09485) (.one 9486 Outputs.chunk09486))
    (.one 9487 Outputs.chunk09487))) (.fork 9502 (.fork 9501 (.fork 9488 (.one 9488 Outputs.chunk09488) (.one 9501
    Outputs.chunk09501)) (.one 9502 Outputs.chunk09502)) (.fork 9504 (.fork 9503 (.one 9503 Outputs.chunk09503)
    (.one 9504 Outputs.chunk09504)) (.one 9505 Outputs.chunk09505)))) (.fork 11103 (.fork 9508 (.fork 9507
    (.fork 9506 (.one 9506 Outputs.chunk09506) (.one 9507 Outputs.chunk09507)) (.one 9508 Outputs.chunk09508))
    (.fork 11102 (.fork 9509 (.one 9509 Outputs.chunk09509) (.one 11102 Outputs.chunk11102)) (.one 11103
    Outputs.chunk11103))) (.fork 11106 (.fork 11105 (.fork 11104 (.one 11104 Outputs.chunk11104) (.one 11105
    Outputs.chunk11105)) (.one 11106 Outputs.chunk11106)) (.fork 11107 (.one 11107 Outputs.chunk11107) (.one 11108
    Outputs.chunk11108)))))) (.fork 11152 (.fork 11141 (.fork 11129 (.fork 11111 (.fork 11110 (.fork 11109
    (.one 11109 Outputs.chunk11109) (.one 11110 Outputs.chunk11110)) (.one 11111 Outputs.chunk11111)) (.fork 11128
    (.fork 11126 (.one 11126 Outputs.chunk11126) (.one 11128 Outputs.chunk11128)) (.one 11129 Outputs.chunk11129)))
    (.fork 11132 (.fork 11131 (.fork 11130 (.one 11130 Outputs.chunk11130) (.one 11131 Outputs.chunk11131))
    (.one 11132 Outputs.chunk11132)) (.fork 11140 (.fork 11133 (.one 11133 Outputs.chunk11133) (.one 11140
    Outputs.chunk11140)) (.one 11141 Outputs.chunk11141)))) (.fork 11147 (.fork 11144 (.fork 11143 (.fork 11142
    (.one 11142 Outputs.chunk11142) (.one 11143 Outputs.chunk11143)) (.one 11144 Outputs.chunk11144)) (.fork 11146
    (.fork 11145 (.one 11145 Outputs.chunk11145) (.one 11146 Outputs.chunk11146)) (.one 11147 Outputs.chunk11147)))
    (.fork 11150 (.fork 11149 (.fork 11148 (.one 11148 Outputs.chunk11148) (.one 11149 Outputs.chunk11149))
    (.one 11150 Outputs.chunk11150)) (.fork 11151 (.one 11151 Outputs.chunk11151) (.one 11152 Outputs.chunk11152)))))
    (.fork 11163 (.fork 11158 (.fork 11155 (.fork 11154 (.fork 11153 (.one 11153 Outputs.chunk11153) (.one 11154
    Outputs.chunk11154)) (.one 11155 Outputs.chunk11155)) (.fork 11157 (.fork 11156 (.one 11156 Outputs.chunk11156)
    (.one 11157 Outputs.chunk11157)) (.one 11158 Outputs.chunk11158))) (.fork 11161 (.fork 11160 (.fork 11159
    (.one 11159 Outputs.chunk11159) (.one 11160 Outputs.chunk11160)) (.one 11161 Outputs.chunk11161)) (.fork 11162
    (.one 11162 Outputs.chunk11162) (.one 11163 Outputs.chunk11163)))) (.fork 11169 (.fork 11166 (.fork 11165
    (.fork 11164 (.one 11164 Outputs.chunk11164) (.one 11165 Outputs.chunk11165)) (.one 11166 Outputs.chunk11166))
    (.fork 11168 (.fork 11167 (.one 11167 Outputs.chunk11167) (.one 11168 Outputs.chunk11168)) (.one 11169
    Outputs.chunk11169))) (.fork 11172 (.fork 11171 (.fork 11170 (.one 11170 Outputs.chunk11170) (.one 11171
    Outputs.chunk11171)) (.one 11172 Outputs.chunk11172)) (.fork 11173 (.one 11173 Outputs.chunk11173) (.one 11174
    Outputs.chunk11174)))))))
  cstart := ChunkTree.get (.fork 87 (.fork 86 (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 86
    CopyStarts.chunk00086)) (.one 87 CopyStarts.chunk00087)) (.fork 105 (.one 105 CopyStarts.chunk00105) (.one 106
    CopyStarts.chunk00106)))
  copy := ChunkTree.get (.fork 327 (.fork 325 (.fork 324 (.one 324 Copies.chunk00324) (.one 325 Copies.chunk00325))
    (.fork 326 (.one 326 Copies.chunk00326) (.one 327 Copies.chunk00327))) (.fork 658 (.fork 657 (.one 657
    Copies.chunk00657) (.one 658 Copies.chunk00658)) (.fork 659 (.one 659 Copies.chunk00659) (.one 780
    Copies.chunk00780))))
  label := ChunkTree.get (.one 35 Labels.chunk00035)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 216064 to 216071. -/
theorem rows000 : run test 216064 8 = true := by decide +kernel
/-- Rows 216072 to 216079. -/
theorem rows001 : run test 216072 8 = true := by decide +kernel
/-- Rows 216080 to 216087. -/
theorem rows002 : run test 216080 8 = true := by decide +kernel
/-- Rows 216088 to 216095. -/
theorem rows003 : run test 216088 8 = true := by decide +kernel
/-- Rows 216096 to 216103. -/
theorem rows004 : run test 216096 8 = true := by decide +kernel
/-- Rows 216104 to 216111. -/
theorem rows005 : run test 216104 8 = true := by decide +kernel
/-- Rows 216112 to 216119. -/
theorem rows006 : run test 216112 8 = true := by decide +kernel
/-- Rows 216120 to 216127. -/
theorem rows007 : run test 216120 8 = true := by decide +kernel
/-- Rows 216128 to 216135. -/
theorem rows008 : run test 216128 8 = true := by decide +kernel
/-- Rows 216136 to 216143. -/
theorem rows009 : run test 216136 8 = true := by decide +kernel
/-- Rows 216144 to 216151. -/
theorem rows010 : run test 216144 8 = true := by decide +kernel
/-- Rows 216152 to 216159. -/
theorem rows011 : run test 216152 8 = true := by decide +kernel
/-- Rows 216160 to 216167. -/
theorem rows012 : run test 216160 8 = true := by decide +kernel
/-- Rows 216168 to 216175. -/
theorem rows013 : run test 216168 8 = true := by decide +kernel
/-- Rows 216176 to 216183. -/
theorem rows014 : run test 216176 8 = true := by decide +kernel
/-- Rows 216184 to 216191. -/
theorem rows015 : run test 216184 8 = true := by decide +kernel
/-- Rows 216192 to 216199. -/
theorem rows016 : run test 216192 8 = true := by decide +kernel
/-- Rows 216200 to 216207. -/
theorem rows017 : run test 216200 8 = true := by decide +kernel
/-- Rows 216208 to 216215. -/
theorem rows018 : run test 216208 8 = true := by decide +kernel
/-- Rows 216216 to 216223. -/
theorem rows019 : run test 216216 8 = true := by decide +kernel
/-- Rows 216224 to 216231. -/
theorem rows020 : run test 216224 8 = true := by decide +kernel
/-- Rows 216232 to 216239. -/
theorem rows021 : run test 216232 8 = true := by decide +kernel
/-- Rows 216240 to 216247. -/
theorem rows022 : run test 216240 8 = true := by decide +kernel
/-- Rows 216248 to 216255. -/
theorem rows023 : run test 216248 8 = true := by decide +kernel
/-- Rows 216256 to 216263. -/
theorem rows024 : run test 216256 8 = true := by decide +kernel
/-- Rows 216264 to 216271. -/
theorem rows025 : run test 216264 8 = true := by decide +kernel
/-- Rows 216272 to 216279. -/
theorem rows026 : run test 216272 8 = true := by decide +kernel
/-- Rows 216280 to 216287. -/
theorem rows027 : run test 216280 8 = true := by decide +kernel
/-- Rows 216288 to 216295. -/
theorem rows028 : run test 216288 8 = true := by decide +kernel
/-- Rows 216296 to 216303. -/
theorem rows029 : run test 216296 8 = true := by decide +kernel
/-- Rows 216304 to 216311. -/
theorem rows030 : run test 216304 8 = true := by decide +kernel
/-- Rows 216312 to 216319. -/
theorem rows031 : run test 216312 8 = true := by decide +kernel
/-- Rows 216320 to 216327. -/
theorem rows032 : run test 216320 8 = true := by decide +kernel
/-- Rows 216328 to 216335. -/
theorem rows033 : run test 216328 8 = true := by decide +kernel
/-- Rows 216336 to 216343. -/
theorem rows034 : run test 216336 8 = true := by decide +kernel
/-- Rows 216344 to 216351. -/
theorem rows035 : run test 216344 8 = true := by decide +kernel
/-- Rows 216352 to 216359. -/
theorem rows036 : run test 216352 8 = true := by decide +kernel
/-- Rows 216360 to 216367. -/
theorem rows037 : run test 216360 8 = true := by decide +kernel
/-- Rows 216368 to 216375. -/
theorem rows038 : run test 216368 8 = true := by decide +kernel
/-- Rows 216376 to 216383. -/
theorem rows039 : run test 216376 8 = true := by decide +kernel
/-- Rows 216384 to 216391. -/
theorem rows040 : run test 216384 8 = true := by decide +kernel
/-- Rows 216392 to 216399. -/
theorem rows041 : run test 216392 8 = true := by decide +kernel
/-- Rows 216400 to 216407. -/
theorem rows042 : run test 216400 8 = true := by decide +kernel
/-- Rows 216408 to 216415. -/
theorem rows043 : run test 216408 8 = true := by decide +kernel
/-- Rows 216416 to 216423. -/
theorem rows044 : run test 216416 8 = true := by decide +kernel
/-- Rows 216424 to 216431. -/
theorem rows045 : run test 216424 8 = true := by decide +kernel
/-- Rows 216432 to 216439. -/
theorem rows046 : run test 216432 8 = true := by decide +kernel
/-- Rows 216440 to 216447. -/
theorem rows047 : run test 216440 8 = true := by decide +kernel
/-- Rows 216448 to 216455. -/
theorem rows048 : run test 216448 8 = true := by decide +kernel
/-- Rows 216456 to 216463. -/
theorem rows049 : run test 216456 8 = true := by decide +kernel
/-- Rows 216464 to 216471. -/
theorem rows050 : run test 216464 8 = true := by decide +kernel
/-- Rows 216472 to 216479. -/
theorem rows051 : run test 216472 8 = true := by decide +kernel
/-- Rows 216480 to 216487. -/
theorem rows052 : run test 216480 8 = true := by decide +kernel
/-- Rows 216488 to 216495. -/
theorem rows053 : run test 216488 8 = true := by decide +kernel
/-- Rows 216496 to 216503. -/
theorem rows054 : run test 216496 8 = true := by decide +kernel
/-- Rows 216504 to 216511. -/
theorem rows055 : run test 216504 8 = true := by decide +kernel
/-- Rows 216512 to 216519. -/
theorem rows056 : run test 216512 8 = true := by decide +kernel
/-- Rows 216520 to 216527. -/
theorem rows057 : run test 216520 8 = true := by decide +kernel
/-- Rows 216528 to 216535. -/
theorem rows058 : run test 216528 8 = true := by decide +kernel
/-- Rows 216536 to 216543. -/
theorem rows059 : run test 216536 8 = true := by decide +kernel
/-- Rows 216544 to 216551. -/
theorem rows060 : run test 216544 8 = true := by decide +kernel
/-- Rows 216552 to 216559. -/
theorem rows061 : run test 216552 8 = true := by decide +kernel
/-- Rows 216560 to 216567. -/
theorem rows062 : run test 216560 8 = true := by decide +kernel
/-- Rows 216568 to 216575. -/
theorem rows063 : run test 216568 8 = true := by decide +kernel
/-- Rows 216576 to 216583. -/
theorem rows064 : run test 216576 8 = true := by decide +kernel
/-- Rows 216584 to 216591. -/
theorem rows065 : run test 216584 8 = true := by decide +kernel
/-- Rows 216592 to 216599. -/
theorem rows066 : run test 216592 8 = true := by decide +kernel
/-- Rows 216600 to 216607. -/
theorem rows067 : run test 216600 8 = true := by decide +kernel
/-- Rows 216608 to 216615. -/
theorem rows068 : run test 216608 8 = true := by decide +kernel
/-- Rows 216616 to 216623. -/
theorem rows069 : run test 216616 8 = true := by decide +kernel
/-- Rows 216624 to 216631. -/
theorem rows070 : run test 216624 8 = true := by decide +kernel
/-- Rows 216632 to 216639. -/
theorem rows071 : run test 216632 8 = true := by decide +kernel
/-- Rows 216640 to 216647. -/
theorem rows072 : run test 216640 8 = true := by decide +kernel
/-- Rows 216648 to 216655. -/
theorem rows073 : run test 216648 8 = true := by decide +kernel
/-- Rows 216656 to 216663. -/
theorem rows074 : run test 216656 8 = true := by decide +kernel
/-- Rows 216664 to 216671. -/
theorem rows075 : run test 216664 8 = true := by decide +kernel
/-- Rows 216672 to 216679. -/
theorem rows076 : run test 216672 8 = true := by decide +kernel
/-- Rows 216680 to 216687. -/
theorem rows077 : run test 216680 8 = true := by decide +kernel
/-- Rows 216688 to 216695. -/
theorem rows078 : run test 216688 8 = true := by decide +kernel
/-- Rows 216696 to 216703. -/
theorem rows079 : run test 216696 8 = true := by decide +kernel
/-- Rows 216704 to 216711. -/
theorem rows080 : run test 216704 8 = true := by decide +kernel
/-- Rows 216712 to 216719. -/
theorem rows081 : run test 216712 8 = true := by decide +kernel
/-- Rows 216720 to 216727. -/
theorem rows082 : run test 216720 8 = true := by decide +kernel
/-- Rows 216728 to 216735. -/
theorem rows083 : run test 216728 8 = true := by decide +kernel
/-- Rows 216736 to 216743. -/
theorem rows084 : run test 216736 8 = true := by decide +kernel
/-- Rows 216744 to 216751. -/
theorem rows085 : run test 216744 8 = true := by decide +kernel
/-- Rows 216752 to 216759. -/
theorem rows086 : run test 216752 8 = true := by decide +kernel
/-- Rows 216760 to 216767. -/
theorem rows087 : run test 216760 8 = true := by decide +kernel
/-- Rows 216768 to 216775. -/
theorem rows088 : run test 216768 8 = true := by decide +kernel
/-- Rows 216776 to 216783. -/
theorem rows089 : run test 216776 8 = true := by decide +kernel
/-- Rows 216784 to 216791. -/
theorem rows090 : run test 216784 8 = true := by decide +kernel
/-- Rows 216792 to 216799. -/
theorem rows091 : run test 216792 8 = true := by decide +kernel
/-- Rows 216800 to 216807. -/
theorem rows092 : run test 216800 8 = true := by decide +kernel
/-- Rows 216808 to 216815. -/
theorem rows093 : run test 216808 8 = true := by decide +kernel
/-- Rows 216816 to 216823. -/
theorem rows094 : run test 216816 8 = true := by decide +kernel
/-- Rows 216824 to 216831. -/
theorem rows095 : run test 216824 8 = true := by decide +kernel
/-- Rows 216832 to 216839. -/
theorem rows096 : run test 216832 8 = true := by decide +kernel
/-- Rows 216840 to 216847. -/
theorem rows097 : run test 216840 8 = true := by decide +kernel
/-- Rows 216848 to 216855. -/
theorem rows098 : run test 216848 8 = true := by decide +kernel
/-- Rows 216856 to 216863. -/
theorem rows099 : run test 216856 8 = true := by decide +kernel
/-- Rows 216864 to 216871. -/
theorem rows100 : run test 216864 8 = true := by decide +kernel
/-- Rows 216872 to 216879. -/
theorem rows101 : run test 216872 8 = true := by decide +kernel
/-- Rows 216880 to 216887. -/
theorem rows102 : run test 216880 8 = true := by decide +kernel
/-- Rows 216888 to 216895. -/
theorem rows103 : run test 216888 8 = true := by decide +kernel
/-- Rows 216896 to 216903. -/
theorem rows104 : run test 216896 8 = true := by decide +kernel
/-- Rows 216904 to 216911. -/
theorem rows105 : run test 216904 8 = true := by decide +kernel
/-- Rows 216912 to 216919. -/
theorem rows106 : run test 216912 8 = true := by decide +kernel
/-- Rows 216920 to 216927. -/
theorem rows107 : run test 216920 8 = true := by decide +kernel
/-- Rows 216928 to 216935. -/
theorem rows108 : run test 216928 8 = true := by decide +kernel
/-- Rows 216936 to 216943. -/
theorem rows109 : run test 216936 8 = true := by decide +kernel
/-- Rows 216944 to 216951. -/
theorem rows110 : run test 216944 8 = true := by decide +kernel
/-- Rows 216952 to 216959. -/
theorem rows111 : run test 216952 8 = true := by decide +kernel
/-- Rows 216960 to 216967. -/
theorem rows112 : run test 216960 8 = true := by decide +kernel
/-- Rows 216968 to 216975. -/
theorem rows113 : run test 216968 8 = true := by decide +kernel
/-- Rows 216976 to 216983. -/
theorem rows114 : run test 216976 8 = true := by decide +kernel
/-- Rows 216984 to 216991. -/
theorem rows115 : run test 216984 8 = true := by decide +kernel
/-- Rows 216992 to 216999. -/
theorem rows116 : run test 216992 8 = true := by decide +kernel
/-- Rows 217000 to 217007. -/
theorem rows117 : run test 217000 8 = true := by decide +kernel
/-- Rows 217008 to 217015. -/
theorem rows118 : run test 217008 8 = true := by decide +kernel
/-- Rows 217016 to 217023. -/
theorem rows119 : run test 217016 8 = true := by decide +kernel
/-- Rows 217024 to 217031. -/
theorem rows120 : run test 217024 8 = true := by decide +kernel
/-- Rows 217032 to 217039. -/
theorem rows121 : run test 217032 8 = true := by decide +kernel
/-- Rows 217040 to 217047. -/
theorem rows122 : run test 217040 8 = true := by decide +kernel
/-- Rows 217048 to 217055. -/
theorem rows123 : run test 217048 8 = true := by decide +kernel
/-- Rows 217056 to 217063. -/
theorem rows124 : run test 217056 8 = true := by decide +kernel
/-- Rows 217064 to 217071. -/
theorem rows125 : run test 217064 8 = true := by decide +kernel
/-- Rows 217072 to 217079. -/
theorem rows126 : run test 217072 8 = true := by decide +kernel
/-- Rows 217080 to 217087. -/
theorem rows127 : run test 217080 8 = true := by decide +kernel

/-- Rows 216064 to 216191 pass. -/
theorem upto0016 : Upto test 216064 128 :=
  Upto.nil (p := test) (a := 216064) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 216064 to 216319 pass. -/
theorem upto0032 : Upto test 216064 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 216064 to 216447 pass. -/
theorem upto0048 : Upto test 216064 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 216064 to 216575 pass. -/
theorem upto0064 : Upto test 216064 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 216064 to 216703 pass. -/
theorem upto0080 : Upto test 216064 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 216064 to 216831 pass. -/
theorem upto0096 : Upto test 216064 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 216064 to 216959 pass. -/
theorem upto0112 : Upto test 216064 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 216064 to 217087 pass. -/
theorem rows : Upto test 216064 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part211

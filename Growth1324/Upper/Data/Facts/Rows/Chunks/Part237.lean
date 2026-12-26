import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part154
import Growth1324.Upper.Data.Rows.Outputs.Part156

/-! Rows 242688 to 243711 of the row test, window 237 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part237` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part237
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[428,429,430,431,450,746,748,755,925,926,927,935,946,947,948,949,950,
    951],[237],[53,56,93,94,115,116,118,119],[6019,6020,6021,6022,6023,6024,6025,6078,6079,6080,6081,6082,6083,6084,
    6085,6360,6361,6362,10158,10159,10160,10161,10162,10163,10164,10165,10171,10172,10173,10174,10175,10176,10177,
    10178,10179,10226,10227,10228,10229,12013,12014,12015,12016,12024,12027,12028,12029,12030,12031,12078,12175,12181,
    12182,12183,12184,12185,12186,12187,12188,12189,12190,12191,12192,12193,12194,12195,12196,12197,12198,12199,12200,
    12201,12202,12203,12204,12205,12206,12207,12208,12209,12210],[53,56,93,94,115,116,118,119],[513,514,515,519,520,
    721,723,822,823,825],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 925 (.fork 450 (.fork 430 (.fork 429 (.fork 428 (.one 428 Edges.chunk00428) (.one 429
    Edges.chunk00429)) (.one 430 Edges.chunk00430)) (.fork 431 (.one 431 Edges.chunk00431) (.one 450
    Edges.chunk00450))) (.fork 748 (.fork 746 (.one 746 Edges.chunk00746) (.one 748 Edges.chunk00748)) (.fork 755
    (.one 755 Edges.chunk00755) (.one 925 Edges.chunk00925)))) (.fork 947 (.fork 935 (.fork 927 (.fork 926 (.one 926
    Edges.chunk00926) (.one 927 Edges.chunk00927)) (.one 935 Edges.chunk00935)) (.fork 946 (.one 946
    Edges.chunk00946) (.one 947 Edges.chunk00947))) (.fork 949 (.fork 948 (.one 948 Edges.chunk00948) (.one 949
    Edges.chunk00949)) (.fork 950 (.one 950 Edges.chunk00950) (.one 951 Edges.chunk00951)))))
  gauge := ChunkTree.get (.one 237 Gauges.chunk00237)
  start := ChunkTree.get (.fork 94 (.fork 56 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 56
    OutputStarts.chunk00056)) (.fork 93 (.one 93 OutputStarts.chunk00093) (.one 94 OutputStarts.chunk00094)))
    (.fork 116 (.fork 115 (.one 115 OutputStarts.chunk00115) (.one 116 OutputStarts.chunk00116)) (.fork 118 (.one 118
    OutputStarts.chunk00118) (.one 119 OutputStarts.chunk00119))))
  out := ChunkTree.get (.fork 12014 (.fork 10160 (.fork 6081 (.fork 6024 (.fork 6021 (.fork 6020 (.fork 6019
    (.one 6019 Outputs.chunk06019) (.one 6020 Outputs.chunk06020)) (.one 6021 Outputs.chunk06021)) (.fork 6023
    (.fork 6022 (.one 6022 Outputs.chunk06022) (.one 6023 Outputs.chunk06023)) (.one 6024 Outputs.chunk06024)))
    (.fork 6079 (.fork 6078 (.fork 6025 (.one 6025 Outputs.chunk06025) (.one 6078 Outputs.chunk06078)) (.one 6079
    Outputs.chunk06079)) (.fork 6080 (.one 6080 Outputs.chunk06080) (.one 6081 Outputs.chunk06081)))) (.fork 6360
    (.fork 6084 (.fork 6083 (.fork 6082 (.one 6082 Outputs.chunk06082) (.one 6083 Outputs.chunk06083)) (.one 6084
    Outputs.chunk06084)) (.fork 6085 (.one 6085 Outputs.chunk06085) (.one 6360 Outputs.chunk06360))) (.fork 10158
    (.fork 6362 (.fork 6361 (.one 6361 Outputs.chunk06361) (.one 6362 Outputs.chunk06362)) (.one 10158
    Outputs.chunk10158)) (.fork 10159 (.one 10159 Outputs.chunk10159) (.one 10160 Outputs.chunk10160)))))
    (.fork 10175 (.fork 10165 (.fork 10163 (.fork 10162 (.fork 10161 (.one 10161 Outputs.chunk10161) (.one 10162
    Outputs.chunk10162)) (.one 10163 Outputs.chunk10163)) (.fork 10164 (.one 10164 Outputs.chunk10164) (.one 10165
    Outputs.chunk10165))) (.fork 10173 (.fork 10172 (.fork 10171 (.one 10171 Outputs.chunk10171) (.one 10172
    Outputs.chunk10172)) (.one 10173 Outputs.chunk10173)) (.fork 10174 (.one 10174 Outputs.chunk10174) (.one 10175
    Outputs.chunk10175)))) (.fork 10226 (.fork 10178 (.fork 10177 (.fork 10176 (.one 10176 Outputs.chunk10176)
    (.one 10177 Outputs.chunk10177)) (.one 10178 Outputs.chunk10178)) (.fork 10179 (.one 10179 Outputs.chunk10179)
    (.one 10226 Outputs.chunk10226))) (.fork 10229 (.fork 10228 (.fork 10227 (.one 10227 Outputs.chunk10227)
    (.one 10228 Outputs.chunk10228)) (.one 10229 Outputs.chunk10229)) (.fork 12013 (.one 12013 Outputs.chunk12013)
    (.one 12014 Outputs.chunk12014)))))) (.fork 12190 (.fork 12175 (.fork 12028 (.fork 12024 (.fork 12016
    (.fork 12015 (.one 12015 Outputs.chunk12015) (.one 12016 Outputs.chunk12016)) (.one 12024 Outputs.chunk12024))
    (.fork 12027 (.one 12027 Outputs.chunk12027) (.one 12028 Outputs.chunk12028))) (.fork 12031 (.fork 12030
    (.fork 12029 (.one 12029 Outputs.chunk12029) (.one 12030 Outputs.chunk12030)) (.one 12031 Outputs.chunk12031))
    (.fork 12078 (.one 12078 Outputs.chunk12078) (.one 12175 Outputs.chunk12175)))) (.fork 12185 (.fork 12183
    (.fork 12182 (.fork 12181 (.one 12181 Outputs.chunk12181) (.one 12182 Outputs.chunk12182)) (.one 12183
    Outputs.chunk12183)) (.fork 12184 (.one 12184 Outputs.chunk12184) (.one 12185 Outputs.chunk12185))) (.fork 12188
    (.fork 12187 (.fork 12186 (.one 12186 Outputs.chunk12186) (.one 12187 Outputs.chunk12187)) (.one 12188
    Outputs.chunk12188)) (.fork 12189 (.one 12189 Outputs.chunk12189) (.one 12190 Outputs.chunk12190)))))
    (.fork 12200 (.fork 12195 (.fork 12193 (.fork 12192 (.fork 12191 (.one 12191 Outputs.chunk12191) (.one 12192
    Outputs.chunk12192)) (.one 12193 Outputs.chunk12193)) (.fork 12194 (.one 12194 Outputs.chunk12194) (.one 12195
    Outputs.chunk12195))) (.fork 12198 (.fork 12197 (.fork 12196 (.one 12196 Outputs.chunk12196) (.one 12197
    Outputs.chunk12197)) (.one 12198 Outputs.chunk12198)) (.fork 12199 (.one 12199 Outputs.chunk12199) (.one 12200
    Outputs.chunk12200)))) (.fork 12205 (.fork 12203 (.fork 12202 (.fork 12201 (.one 12201 Outputs.chunk12201)
    (.one 12202 Outputs.chunk12202)) (.one 12203 Outputs.chunk12203)) (.fork 12204 (.one 12204 Outputs.chunk12204)
    (.one 12205 Outputs.chunk12205))) (.fork 12208 (.fork 12207 (.fork 12206 (.one 12206 Outputs.chunk12206)
    (.one 12207 Outputs.chunk12207)) (.one 12208 Outputs.chunk12208)) (.fork 12209 (.one 12209 Outputs.chunk12209)
    (.one 12210 Outputs.chunk12210)))))))
  cstart := ChunkTree.get (.fork 94 (.fork 56 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 56
    CopyStarts.chunk00056)) (.fork 93 (.one 93 CopyStarts.chunk00093) (.one 94 CopyStarts.chunk00094))) (.fork 116
    (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 116 CopyStarts.chunk00116)) (.fork 118 (.one 118
    CopyStarts.chunk00118) (.one 119 CopyStarts.chunk00119))))
  copy := ChunkTree.get (.fork 520 (.fork 515 (.fork 514 (.fork 513 (.one 513 Copies.chunk00513) (.one 514
    Copies.chunk00514)) (.one 515 Copies.chunk00515)) (.fork 519 (.one 519 Copies.chunk00519) (.one 520
    Copies.chunk00520))) (.fork 822 (.fork 723 (.fork 721 (.one 721 Copies.chunk00721) (.one 723 Copies.chunk00723))
    (.one 822 Copies.chunk00822)) (.fork 823 (.one 823 Copies.chunk00823) (.one 825 Copies.chunk00825))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 242688 to 242695. -/
theorem rows000 : run test 242688 8 = true := by decide +kernel
/-- Rows 242696 to 242703. -/
theorem rows001 : run test 242696 8 = true := by decide +kernel
/-- Rows 242704 to 242711. -/
theorem rows002 : run test 242704 8 = true := by decide +kernel
/-- Rows 242712 to 242719. -/
theorem rows003 : run test 242712 8 = true := by decide +kernel
/-- Rows 242720 to 242727. -/
theorem rows004 : run test 242720 8 = true := by decide +kernel
/-- Rows 242728 to 242735. -/
theorem rows005 : run test 242728 8 = true := by decide +kernel
/-- Rows 242736 to 242743. -/
theorem rows006 : run test 242736 8 = true := by decide +kernel
/-- Rows 242744 to 242751. -/
theorem rows007 : run test 242744 8 = true := by decide +kernel
/-- Rows 242752 to 242759. -/
theorem rows008 : run test 242752 8 = true := by decide +kernel
/-- Rows 242760 to 242767. -/
theorem rows009 : run test 242760 8 = true := by decide +kernel
/-- Rows 242768 to 242775. -/
theorem rows010 : run test 242768 8 = true := by decide +kernel
/-- Rows 242776 to 242783. -/
theorem rows011 : run test 242776 8 = true := by decide +kernel
/-- Rows 242784 to 242791. -/
theorem rows012 : run test 242784 8 = true := by decide +kernel
/-- Rows 242792 to 242799. -/
theorem rows013 : run test 242792 8 = true := by decide +kernel
/-- Rows 242800 to 242807. -/
theorem rows014 : run test 242800 8 = true := by decide +kernel
/-- Rows 242808 to 242815. -/
theorem rows015 : run test 242808 8 = true := by decide +kernel
/-- Rows 242816 to 242823. -/
theorem rows016 : run test 242816 8 = true := by decide +kernel
/-- Rows 242824 to 242831. -/
theorem rows017 : run test 242824 8 = true := by decide +kernel
/-- Rows 242832 to 242839. -/
theorem rows018 : run test 242832 8 = true := by decide +kernel
/-- Rows 242840 to 242847. -/
theorem rows019 : run test 242840 8 = true := by decide +kernel
/-- Rows 242848 to 242855. -/
theorem rows020 : run test 242848 8 = true := by decide +kernel
/-- Rows 242856 to 242863. -/
theorem rows021 : run test 242856 8 = true := by decide +kernel
/-- Rows 242864 to 242871. -/
theorem rows022 : run test 242864 8 = true := by decide +kernel
/-- Rows 242872 to 242879. -/
theorem rows023 : run test 242872 8 = true := by decide +kernel
/-- Rows 242880 to 242887. -/
theorem rows024 : run test 242880 8 = true := by decide +kernel
/-- Rows 242888 to 242895. -/
theorem rows025 : run test 242888 8 = true := by decide +kernel
/-- Rows 242896 to 242903. -/
theorem rows026 : run test 242896 8 = true := by decide +kernel
/-- Rows 242904 to 242911. -/
theorem rows027 : run test 242904 8 = true := by decide +kernel
/-- Rows 242912 to 242919. -/
theorem rows028 : run test 242912 8 = true := by decide +kernel
/-- Rows 242920 to 242927. -/
theorem rows029 : run test 242920 8 = true := by decide +kernel
/-- Rows 242928 to 242935. -/
theorem rows030 : run test 242928 8 = true := by decide +kernel
/-- Rows 242936 to 242943. -/
theorem rows031 : run test 242936 8 = true := by decide +kernel
/-- Rows 242944 to 242951. -/
theorem rows032 : run test 242944 8 = true := by decide +kernel
/-- Rows 242952 to 242959. -/
theorem rows033 : run test 242952 8 = true := by decide +kernel
/-- Rows 242960 to 242967. -/
theorem rows034 : run test 242960 8 = true := by decide +kernel
/-- Rows 242968 to 242975. -/
theorem rows035 : run test 242968 8 = true := by decide +kernel
/-- Rows 242976 to 242983. -/
theorem rows036 : run test 242976 8 = true := by decide +kernel
/-- Rows 242984 to 242991. -/
theorem rows037 : run test 242984 8 = true := by decide +kernel
/-- Rows 242992 to 242999. -/
theorem rows038 : run test 242992 8 = true := by decide +kernel
/-- Rows 243000 to 243007. -/
theorem rows039 : run test 243000 8 = true := by decide +kernel
/-- Rows 243008 to 243015. -/
theorem rows040 : run test 243008 8 = true := by decide +kernel
/-- Rows 243016 to 243023. -/
theorem rows041 : run test 243016 8 = true := by decide +kernel
/-- Rows 243024 to 243031. -/
theorem rows042 : run test 243024 8 = true := by decide +kernel
/-- Rows 243032 to 243039. -/
theorem rows043 : run test 243032 8 = true := by decide +kernel
/-- Rows 243040 to 243047. -/
theorem rows044 : run test 243040 8 = true := by decide +kernel
/-- Rows 243048 to 243055. -/
theorem rows045 : run test 243048 8 = true := by decide +kernel
/-- Rows 243056 to 243063. -/
theorem rows046 : run test 243056 8 = true := by decide +kernel
/-- Rows 243064 to 243071. -/
theorem rows047 : run test 243064 8 = true := by decide +kernel
/-- Rows 243072 to 243079. -/
theorem rows048 : run test 243072 8 = true := by decide +kernel
/-- Rows 243080 to 243087. -/
theorem rows049 : run test 243080 8 = true := by decide +kernel
/-- Rows 243088 to 243095. -/
theorem rows050 : run test 243088 8 = true := by decide +kernel
/-- Rows 243096 to 243103. -/
theorem rows051 : run test 243096 8 = true := by decide +kernel
/-- Rows 243104 to 243111. -/
theorem rows052 : run test 243104 8 = true := by decide +kernel
/-- Rows 243112 to 243119. -/
theorem rows053 : run test 243112 8 = true := by decide +kernel
/-- Rows 243120 to 243127. -/
theorem rows054 : run test 243120 8 = true := by decide +kernel
/-- Rows 243128 to 243135. -/
theorem rows055 : run test 243128 8 = true := by decide +kernel
/-- Rows 243136 to 243143. -/
theorem rows056 : run test 243136 8 = true := by decide +kernel
/-- Rows 243144 to 243151. -/
theorem rows057 : run test 243144 8 = true := by decide +kernel
/-- Rows 243152 to 243159. -/
theorem rows058 : run test 243152 8 = true := by decide +kernel
/-- Rows 243160 to 243167. -/
theorem rows059 : run test 243160 8 = true := by decide +kernel
/-- Rows 243168 to 243175. -/
theorem rows060 : run test 243168 8 = true := by decide +kernel
/-- Rows 243176 to 243183. -/
theorem rows061 : run test 243176 8 = true := by decide +kernel
/-- Rows 243184 to 243191. -/
theorem rows062 : run test 243184 8 = true := by decide +kernel
/-- Rows 243192 to 243199. -/
theorem rows063 : run test 243192 8 = true := by decide +kernel
/-- Rows 243200 to 243207. -/
theorem rows064 : run test 243200 8 = true := by decide +kernel
/-- Rows 243208 to 243215. -/
theorem rows065 : run test 243208 8 = true := by decide +kernel
/-- Rows 243216 to 243223. -/
theorem rows066 : run test 243216 8 = true := by decide +kernel
/-- Rows 243224 to 243231. -/
theorem rows067 : run test 243224 8 = true := by decide +kernel
/-- Rows 243232 to 243239. -/
theorem rows068 : run test 243232 8 = true := by decide +kernel
/-- Rows 243240 to 243247. -/
theorem rows069 : run test 243240 8 = true := by decide +kernel
/-- Rows 243248 to 243255. -/
theorem rows070 : run test 243248 8 = true := by decide +kernel
/-- Rows 243256 to 243263. -/
theorem rows071 : run test 243256 8 = true := by decide +kernel
/-- Rows 243264 to 243271. -/
theorem rows072 : run test 243264 8 = true := by decide +kernel
/-- Rows 243272 to 243279. -/
theorem rows073 : run test 243272 8 = true := by decide +kernel
/-- Rows 243280 to 243287. -/
theorem rows074 : run test 243280 8 = true := by decide +kernel
/-- Rows 243288 to 243295. -/
theorem rows075 : run test 243288 8 = true := by decide +kernel
/-- Rows 243296 to 243303. -/
theorem rows076 : run test 243296 8 = true := by decide +kernel
/-- Rows 243304 to 243311. -/
theorem rows077 : run test 243304 8 = true := by decide +kernel
/-- Rows 243312 to 243319. -/
theorem rows078 : run test 243312 8 = true := by decide +kernel
/-- Rows 243320 to 243327. -/
theorem rows079 : run test 243320 8 = true := by decide +kernel
/-- Rows 243328 to 243335. -/
theorem rows080 : run test 243328 8 = true := by decide +kernel
/-- Rows 243336 to 243343. -/
theorem rows081 : run test 243336 8 = true := by decide +kernel
/-- Rows 243344 to 243351. -/
theorem rows082 : run test 243344 8 = true := by decide +kernel
/-- Rows 243352 to 243359. -/
theorem rows083 : run test 243352 8 = true := by decide +kernel
/-- Rows 243360 to 243367. -/
theorem rows084 : run test 243360 8 = true := by decide +kernel
/-- Rows 243368 to 243375. -/
theorem rows085 : run test 243368 8 = true := by decide +kernel
/-- Rows 243376 to 243383. -/
theorem rows086 : run test 243376 8 = true := by decide +kernel
/-- Rows 243384 to 243391. -/
theorem rows087 : run test 243384 8 = true := by decide +kernel
/-- Rows 243392 to 243399. -/
theorem rows088 : run test 243392 8 = true := by decide +kernel
/-- Rows 243400 to 243407. -/
theorem rows089 : run test 243400 8 = true := by decide +kernel
/-- Rows 243408 to 243415. -/
theorem rows090 : run test 243408 8 = true := by decide +kernel
/-- Rows 243416 to 243423. -/
theorem rows091 : run test 243416 8 = true := by decide +kernel
/-- Rows 243424 to 243431. -/
theorem rows092 : run test 243424 8 = true := by decide +kernel
/-- Rows 243432 to 243439. -/
theorem rows093 : run test 243432 8 = true := by decide +kernel
/-- Rows 243440 to 243447. -/
theorem rows094 : run test 243440 8 = true := by decide +kernel
/-- Rows 243448 to 243455. -/
theorem rows095 : run test 243448 8 = true := by decide +kernel
/-- Rows 243456 to 243463. -/
theorem rows096 : run test 243456 8 = true := by decide +kernel
/-- Rows 243464 to 243471. -/
theorem rows097 : run test 243464 8 = true := by decide +kernel
/-- Rows 243472 to 243479. -/
theorem rows098 : run test 243472 8 = true := by decide +kernel
/-- Rows 243480 to 243487. -/
theorem rows099 : run test 243480 8 = true := by decide +kernel
/-- Rows 243488 to 243495. -/
theorem rows100 : run test 243488 8 = true := by decide +kernel
/-- Rows 243496 to 243503. -/
theorem rows101 : run test 243496 8 = true := by decide +kernel
/-- Rows 243504 to 243511. -/
theorem rows102 : run test 243504 8 = true := by decide +kernel
/-- Rows 243512 to 243519. -/
theorem rows103 : run test 243512 8 = true := by decide +kernel
/-- Rows 243520 to 243527. -/
theorem rows104 : run test 243520 8 = true := by decide +kernel
/-- Rows 243528 to 243535. -/
theorem rows105 : run test 243528 8 = true := by decide +kernel
/-- Rows 243536 to 243543. -/
theorem rows106 : run test 243536 8 = true := by decide +kernel
/-- Rows 243544 to 243551. -/
theorem rows107 : run test 243544 8 = true := by decide +kernel
/-- Rows 243552 to 243559. -/
theorem rows108 : run test 243552 8 = true := by decide +kernel
/-- Rows 243560 to 243567. -/
theorem rows109 : run test 243560 8 = true := by decide +kernel
/-- Rows 243568 to 243575. -/
theorem rows110 : run test 243568 8 = true := by decide +kernel
/-- Rows 243576 to 243583. -/
theorem rows111 : run test 243576 8 = true := by decide +kernel
/-- Rows 243584 to 243591. -/
theorem rows112 : run test 243584 8 = true := by decide +kernel
/-- Rows 243592 to 243599. -/
theorem rows113 : run test 243592 8 = true := by decide +kernel
/-- Rows 243600 to 243607. -/
theorem rows114 : run test 243600 8 = true := by decide +kernel
/-- Rows 243608 to 243615. -/
theorem rows115 : run test 243608 8 = true := by decide +kernel
/-- Rows 243616 to 243623. -/
theorem rows116 : run test 243616 8 = true := by decide +kernel
/-- Rows 243624 to 243631. -/
theorem rows117 : run test 243624 8 = true := by decide +kernel
/-- Rows 243632 to 243639. -/
theorem rows118 : run test 243632 8 = true := by decide +kernel
/-- Rows 243640 to 243647. -/
theorem rows119 : run test 243640 8 = true := by decide +kernel
/-- Rows 243648 to 243655. -/
theorem rows120 : run test 243648 8 = true := by decide +kernel
/-- Rows 243656 to 243663. -/
theorem rows121 : run test 243656 8 = true := by decide +kernel
/-- Rows 243664 to 243671. -/
theorem rows122 : run test 243664 8 = true := by decide +kernel
/-- Rows 243672 to 243679. -/
theorem rows123 : run test 243672 8 = true := by decide +kernel
/-- Rows 243680 to 243687. -/
theorem rows124 : run test 243680 8 = true := by decide +kernel
/-- Rows 243688 to 243695. -/
theorem rows125 : run test 243688 8 = true := by decide +kernel
/-- Rows 243696 to 243703. -/
theorem rows126 : run test 243696 8 = true := by decide +kernel
/-- Rows 243704 to 243711. -/
theorem rows127 : run test 243704 8 = true := by decide +kernel

/-- Rows 242688 to 242815 pass. -/
theorem upto0016 : Upto test 242688 128 :=
  Upto.nil (p := test) (a := 242688) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 242688 to 242943 pass. -/
theorem upto0032 : Upto test 242688 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 242688 to 243071 pass. -/
theorem upto0048 : Upto test 242688 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 242688 to 243199 pass. -/
theorem upto0064 : Upto test 242688 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 242688 to 243327 pass. -/
theorem upto0080 : Upto test 242688 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 242688 to 243455 pass. -/
theorem upto0096 : Upto test 242688 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 242688 to 243583 pass. -/
theorem upto0112 : Upto test 242688 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 242688 to 243711 pass. -/
theorem rows : Upto test 242688 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part237

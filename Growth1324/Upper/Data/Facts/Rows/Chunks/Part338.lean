import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part145
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part193

/-! Rows 346112 to 347135 of the row test, window 338 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part338` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part338
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[850,851,853,854,856,866,1091,1092,1192,1193,1194,1196,1228,1229,1305,
    1306,1307,1351,1352,1353,1354,1355],[338],[106,107,108,136,149,153,163,168,169],[11205,11206,11214,11222,11243,
    11244,11252,11260,11261,11269,11290,11291,11383,11384,13231,13233,13234,13235,13236,13238,13239,13240,13241,13243,
    13244,13245,13246,13248,13249,14081,14082,14083,14084,14085,14086,14087,14089,14090,14091,14092,14093,14095,14104,
    14105,14318,14319,14320,14321,14322,14323,14324,14325,14326,14327,14328,14798,14800,14802,14804,14807,14809,14811,
    14813,15073,15074,15075,15076,15077,15078,15079,15080,15081,15082,15083,15084,15085,15086,15087,15088,15089,15090,
    15091,15092,15093,15094,15095,15096],[106,107,108,136,149,153,169],[782,783,784,785,786,787,789,790,892,893,894,
    895,896,987,988,989,990,1014,1015],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1194 (.fork 866 (.fork 853 (.fork 851 (.fork 850 (.one 850 Edges.chunk00850) (.one 851
    Edges.chunk00851)) (.one 853 Edges.chunk00853)) (.fork 856 (.fork 854 (.one 854 Edges.chunk00854) (.one 856
    Edges.chunk00856)) (.one 866 Edges.chunk00866))) (.fork 1192 (.fork 1092 (.fork 1091 (.one 1091 Edges.chunk01091)
    (.one 1092 Edges.chunk01092)) (.one 1192 Edges.chunk01192)) (.fork 1193 (.one 1193 Edges.chunk01193) (.one 1194
    Edges.chunk01194)))) (.fork 1307 (.fork 1229 (.fork 1228 (.fork 1196 (.one 1196 Edges.chunk01196) (.one 1228
    Edges.chunk01228)) (.one 1229 Edges.chunk01229)) (.fork 1306 (.fork 1305 (.one 1305 Edges.chunk01305) (.one 1306
    Edges.chunk01306)) (.one 1307 Edges.chunk01307))) (.fork 1353 (.fork 1352 (.fork 1351 (.one 1351
    Edges.chunk01351) (.one 1352 Edges.chunk01352)) (.one 1353 Edges.chunk01353)) (.fork 1354 (.one 1354
    Edges.chunk01354) (.one 1355 Edges.chunk01355)))))
  gauge := ChunkTree.get (.one 338 Gauges.chunk00338)
  start := ChunkTree.get (.fork 149 (.fork 108 (.fork 107 (.fork 106 (.one 106 OutputStarts.chunk00106) (.one 107
    OutputStarts.chunk00107)) (.one 108 OutputStarts.chunk00108)) (.fork 136 (.one 136 OutputStarts.chunk00136)
    (.one 149 OutputStarts.chunk00149))) (.fork 163 (.fork 153 (.one 153 OutputStarts.chunk00153) (.one 163
    OutputStarts.chunk00163)) (.fork 168 (.one 168 OutputStarts.chunk00168) (.one 169 OutputStarts.chunk00169))))
  out := ChunkTree.get (.fork 14105 (.fork 13240 (.fork 11290 (.fork 11244 (.fork 11214 (.fork 11206 (.fork 11205
    (.one 11205 Outputs.chunk11205) (.one 11206 Outputs.chunk11206)) (.one 11214 Outputs.chunk11214)) (.fork 11243
    (.fork 11222 (.one 11222 Outputs.chunk11222) (.one 11243 Outputs.chunk11243)) (.one 11244 Outputs.chunk11244)))
    (.fork 11261 (.fork 11260 (.fork 11252 (.one 11252 Outputs.chunk11252) (.one 11260 Outputs.chunk11260))
    (.one 11261 Outputs.chunk11261)) (.fork 11269 (.one 11269 Outputs.chunk11269) (.one 11290 Outputs.chunk11290))))
    (.fork 13234 (.fork 11384 (.fork 11383 (.fork 11291 (.one 11291 Outputs.chunk11291) (.one 11383
    Outputs.chunk11383)) (.one 11384 Outputs.chunk11384)) (.fork 13233 (.fork 13231 (.one 13231 Outputs.chunk13231)
    (.one 13233 Outputs.chunk13233)) (.one 13234 Outputs.chunk13234))) (.fork 13238 (.fork 13236 (.fork 13235
    (.one 13235 Outputs.chunk13235) (.one 13236 Outputs.chunk13236)) (.one 13238 Outputs.chunk13238)) (.fork 13239
    (.one 13239 Outputs.chunk13239) (.one 13240 Outputs.chunk13240))))) (.fork 14084 (.fork 13248 (.fork 13244
    (.fork 13243 (.fork 13241 (.one 13241 Outputs.chunk13241) (.one 13243 Outputs.chunk13243)) (.one 13244
    Outputs.chunk13244)) (.fork 13246 (.fork 13245 (.one 13245 Outputs.chunk13245) (.one 13246 Outputs.chunk13246))
    (.one 13248 Outputs.chunk13248))) (.fork 14082 (.fork 14081 (.fork 13249 (.one 13249 Outputs.chunk13249)
    (.one 14081 Outputs.chunk14081)) (.one 14082 Outputs.chunk14082)) (.fork 14083 (.one 14083 Outputs.chunk14083)
    (.one 14084 Outputs.chunk14084)))) (.fork 14091 (.fork 14087 (.fork 14086 (.fork 14085 (.one 14085
    Outputs.chunk14085) (.one 14086 Outputs.chunk14086)) (.one 14087 Outputs.chunk14087)) (.fork 14090 (.fork 14089
    (.one 14089 Outputs.chunk14089) (.one 14090 Outputs.chunk14090)) (.one 14091 Outputs.chunk14091))) (.fork 14095
    (.fork 14093 (.fork 14092 (.one 14092 Outputs.chunk14092) (.one 14093 Outputs.chunk14093)) (.one 14095
    Outputs.chunk14095)) (.fork 14104 (.one 14104 Outputs.chunk14104) (.one 14105 Outputs.chunk14105))))))
    (.fork 15075 (.fork 14328 (.fork 14323 (.fork 14320 (.fork 14319 (.fork 14318 (.one 14318 Outputs.chunk14318)
    (.one 14319 Outputs.chunk14319)) (.one 14320 Outputs.chunk14320)) (.fork 14322 (.fork 14321 (.one 14321
    Outputs.chunk14321) (.one 14322 Outputs.chunk14322)) (.one 14323 Outputs.chunk14323))) (.fork 14326 (.fork 14325
    (.fork 14324 (.one 14324 Outputs.chunk14324) (.one 14325 Outputs.chunk14325)) (.one 14326 Outputs.chunk14326))
    (.fork 14327 (.one 14327 Outputs.chunk14327) (.one 14328 Outputs.chunk14328)))) (.fork 14809 (.fork 14802
    (.fork 14800 (.fork 14798 (.one 14798 Outputs.chunk14798) (.one 14800 Outputs.chunk14800)) (.one 14802
    Outputs.chunk14802)) (.fork 14807 (.fork 14804 (.one 14804 Outputs.chunk14804) (.one 14807 Outputs.chunk14807))
    (.one 14809 Outputs.chunk14809))) (.fork 15073 (.fork 14813 (.fork 14811 (.one 14811 Outputs.chunk14811)
    (.one 14813 Outputs.chunk14813)) (.one 15073 Outputs.chunk15073)) (.fork 15074 (.one 15074 Outputs.chunk15074)
    (.one 15075 Outputs.chunk15075))))) (.fork 15086 (.fork 15081 (.fork 15078 (.fork 15077 (.fork 15076 (.one 15076
    Outputs.chunk15076) (.one 15077 Outputs.chunk15077)) (.one 15078 Outputs.chunk15078)) (.fork 15080 (.fork 15079
    (.one 15079 Outputs.chunk15079) (.one 15080 Outputs.chunk15080)) (.one 15081 Outputs.chunk15081))) (.fork 15084
    (.fork 15083 (.fork 15082 (.one 15082 Outputs.chunk15082) (.one 15083 Outputs.chunk15083)) (.one 15084
    Outputs.chunk15084)) (.fork 15085 (.one 15085 Outputs.chunk15085) (.one 15086 Outputs.chunk15086)))) (.fork 15091
    (.fork 15089 (.fork 15088 (.fork 15087 (.one 15087 Outputs.chunk15087) (.one 15088 Outputs.chunk15088))
    (.one 15089 Outputs.chunk15089)) (.fork 15090 (.one 15090 Outputs.chunk15090) (.one 15091 Outputs.chunk15091)))
    (.fork 15094 (.fork 15093 (.fork 15092 (.one 15092 Outputs.chunk15092) (.one 15093 Outputs.chunk15093))
    (.one 15094 Outputs.chunk15094)) (.fork 15095 (.one 15095 Outputs.chunk15095) (.one 15096
    Outputs.chunk15096)))))))
  cstart := ChunkTree.get (.fork 136 (.fork 107 (.fork 106 (.one 106 CopyStarts.chunk00106) (.one 107
    CopyStarts.chunk00107)) (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 136 CopyStarts.chunk00136))) (.fork 153
    (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 153 CopyStarts.chunk00153)) (.one 169 CopyStarts.chunk00169)))
  copy := ChunkTree.get (.fork 893 (.fork 786 (.fork 784 (.fork 783 (.fork 782 (.one 782 Copies.chunk00782) (.one 783
    Copies.chunk00783)) (.one 784 Copies.chunk00784)) (.fork 785 (.one 785 Copies.chunk00785) (.one 786
    Copies.chunk00786))) (.fork 790 (.fork 789 (.fork 787 (.one 787 Copies.chunk00787) (.one 789 Copies.chunk00789))
    (.one 790 Copies.chunk00790)) (.fork 892 (.one 892 Copies.chunk00892) (.one 893 Copies.chunk00893)))) (.fork 988
    (.fork 896 (.fork 895 (.fork 894 (.one 894 Copies.chunk00894) (.one 895 Copies.chunk00895)) (.one 896
    Copies.chunk00896)) (.fork 987 (.one 987 Copies.chunk00987) (.one 988 Copies.chunk00988))) (.fork 990 (.fork 989
    (.one 989 Copies.chunk00989) (.one 990 Copies.chunk00990)) (.fork 1014 (.one 1014 Copies.chunk01014) (.one 1015
    Copies.chunk01015)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 346112 to 346119. -/
theorem rows000 : run test 346112 8 = true := by decide +kernel
/-- Rows 346120 to 346127. -/
theorem rows001 : run test 346120 8 = true := by decide +kernel
/-- Rows 346128 to 346135. -/
theorem rows002 : run test 346128 8 = true := by decide +kernel
/-- Rows 346136 to 346143. -/
theorem rows003 : run test 346136 8 = true := by decide +kernel
/-- Rows 346144 to 346151. -/
theorem rows004 : run test 346144 8 = true := by decide +kernel
/-- Rows 346152 to 346159. -/
theorem rows005 : run test 346152 8 = true := by decide +kernel
/-- Rows 346160 to 346167. -/
theorem rows006 : run test 346160 8 = true := by decide +kernel
/-- Rows 346168 to 346175. -/
theorem rows007 : run test 346168 8 = true := by decide +kernel
/-- Rows 346176 to 346183. -/
theorem rows008 : run test 346176 8 = true := by decide +kernel
/-- Rows 346184 to 346191. -/
theorem rows009 : run test 346184 8 = true := by decide +kernel
/-- Rows 346192 to 346199. -/
theorem rows010 : run test 346192 8 = true := by decide +kernel
/-- Rows 346200 to 346207. -/
theorem rows011 : run test 346200 8 = true := by decide +kernel
/-- Rows 346208 to 346215. -/
theorem rows012 : run test 346208 8 = true := by decide +kernel
/-- Rows 346216 to 346223. -/
theorem rows013 : run test 346216 8 = true := by decide +kernel
/-- Rows 346224 to 346231. -/
theorem rows014 : run test 346224 8 = true := by decide +kernel
/-- Rows 346232 to 346239. -/
theorem rows015 : run test 346232 8 = true := by decide +kernel
/-- Rows 346240 to 346247. -/
theorem rows016 : run test 346240 8 = true := by decide +kernel
/-- Rows 346248 to 346255. -/
theorem rows017 : run test 346248 8 = true := by decide +kernel
/-- Rows 346256 to 346263. -/
theorem rows018 : run test 346256 8 = true := by decide +kernel
/-- Rows 346264 to 346271. -/
theorem rows019 : run test 346264 8 = true := by decide +kernel
/-- Rows 346272 to 346279. -/
theorem rows020 : run test 346272 8 = true := by decide +kernel
/-- Rows 346280 to 346287. -/
theorem rows021 : run test 346280 8 = true := by decide +kernel
/-- Rows 346288 to 346295. -/
theorem rows022 : run test 346288 8 = true := by decide +kernel
/-- Rows 346296 to 346303. -/
theorem rows023 : run test 346296 8 = true := by decide +kernel
/-- Rows 346304 to 346311. -/
theorem rows024 : run test 346304 8 = true := by decide +kernel
/-- Rows 346312 to 346319. -/
theorem rows025 : run test 346312 8 = true := by decide +kernel
/-- Rows 346320 to 346327. -/
theorem rows026 : run test 346320 8 = true := by decide +kernel
/-- Rows 346328 to 346335. -/
theorem rows027 : run test 346328 8 = true := by decide +kernel
/-- Rows 346336 to 346343. -/
theorem rows028 : run test 346336 8 = true := by decide +kernel
/-- Rows 346344 to 346351. -/
theorem rows029 : run test 346344 8 = true := by decide +kernel
/-- Rows 346352 to 346359. -/
theorem rows030 : run test 346352 8 = true := by decide +kernel
/-- Rows 346360 to 346367. -/
theorem rows031 : run test 346360 8 = true := by decide +kernel
/-- Rows 346368 to 346375. -/
theorem rows032 : run test 346368 8 = true := by decide +kernel
/-- Rows 346376 to 346383. -/
theorem rows033 : run test 346376 8 = true := by decide +kernel
/-- Rows 346384 to 346391. -/
theorem rows034 : run test 346384 8 = true := by decide +kernel
/-- Rows 346392 to 346399. -/
theorem rows035 : run test 346392 8 = true := by decide +kernel
/-- Rows 346400 to 346407. -/
theorem rows036 : run test 346400 8 = true := by decide +kernel
/-- Rows 346408 to 346415. -/
theorem rows037 : run test 346408 8 = true := by decide +kernel
/-- Rows 346416 to 346423. -/
theorem rows038 : run test 346416 8 = true := by decide +kernel
/-- Rows 346424 to 346431. -/
theorem rows039 : run test 346424 8 = true := by decide +kernel
/-- Rows 346432 to 346439. -/
theorem rows040 : run test 346432 8 = true := by decide +kernel
/-- Rows 346440 to 346447. -/
theorem rows041 : run test 346440 8 = true := by decide +kernel
/-- Rows 346448 to 346455. -/
theorem rows042 : run test 346448 8 = true := by decide +kernel
/-- Rows 346456 to 346463. -/
theorem rows043 : run test 346456 8 = true := by decide +kernel
/-- Rows 346464 to 346471. -/
theorem rows044 : run test 346464 8 = true := by decide +kernel
/-- Rows 346472 to 346479. -/
theorem rows045 : run test 346472 8 = true := by decide +kernel
/-- Rows 346480 to 346487. -/
theorem rows046 : run test 346480 8 = true := by decide +kernel
/-- Rows 346488 to 346495. -/
theorem rows047 : run test 346488 8 = true := by decide +kernel
/-- Rows 346496 to 346503. -/
theorem rows048 : run test 346496 8 = true := by decide +kernel
/-- Rows 346504 to 346511. -/
theorem rows049 : run test 346504 8 = true := by decide +kernel
/-- Rows 346512 to 346519. -/
theorem rows050 : run test 346512 8 = true := by decide +kernel
/-- Rows 346520 to 346527. -/
theorem rows051 : run test 346520 8 = true := by decide +kernel
/-- Rows 346528 to 346535. -/
theorem rows052 : run test 346528 8 = true := by decide +kernel
/-- Rows 346536 to 346543. -/
theorem rows053 : run test 346536 8 = true := by decide +kernel
/-- Rows 346544 to 346551. -/
theorem rows054 : run test 346544 8 = true := by decide +kernel
/-- Rows 346552 to 346559. -/
theorem rows055 : run test 346552 8 = true := by decide +kernel
/-- Rows 346560 to 346567. -/
theorem rows056 : run test 346560 8 = true := by decide +kernel
/-- Rows 346568 to 346575. -/
theorem rows057 : run test 346568 8 = true := by decide +kernel
/-- Rows 346576 to 346583. -/
theorem rows058 : run test 346576 8 = true := by decide +kernel
/-- Rows 346584 to 346591. -/
theorem rows059 : run test 346584 8 = true := by decide +kernel
/-- Rows 346592 to 346599. -/
theorem rows060 : run test 346592 8 = true := by decide +kernel
/-- Rows 346600 to 346607. -/
theorem rows061 : run test 346600 8 = true := by decide +kernel
/-- Rows 346608 to 346615. -/
theorem rows062 : run test 346608 8 = true := by decide +kernel
/-- Rows 346616 to 346623. -/
theorem rows063 : run test 346616 8 = true := by decide +kernel
/-- Rows 346624 to 346631. -/
theorem rows064 : run test 346624 8 = true := by decide +kernel
/-- Rows 346632 to 346639. -/
theorem rows065 : run test 346632 8 = true := by decide +kernel
/-- Rows 346640 to 346647. -/
theorem rows066 : run test 346640 8 = true := by decide +kernel
/-- Rows 346648 to 346655. -/
theorem rows067 : run test 346648 8 = true := by decide +kernel
/-- Rows 346656 to 346663. -/
theorem rows068 : run test 346656 8 = true := by decide +kernel
/-- Rows 346664 to 346671. -/
theorem rows069 : run test 346664 8 = true := by decide +kernel
/-- Rows 346672 to 346679. -/
theorem rows070 : run test 346672 8 = true := by decide +kernel
/-- Rows 346680 to 346687. -/
theorem rows071 : run test 346680 8 = true := by decide +kernel
/-- Rows 346688 to 346695. -/
theorem rows072 : run test 346688 8 = true := by decide +kernel
/-- Rows 346696 to 346703. -/
theorem rows073 : run test 346696 8 = true := by decide +kernel
/-- Rows 346704 to 346711. -/
theorem rows074 : run test 346704 8 = true := by decide +kernel
/-- Rows 346712 to 346719. -/
theorem rows075 : run test 346712 8 = true := by decide +kernel
/-- Rows 346720 to 346727. -/
theorem rows076 : run test 346720 8 = true := by decide +kernel
/-- Rows 346728 to 346735. -/
theorem rows077 : run test 346728 8 = true := by decide +kernel
/-- Rows 346736 to 346743. -/
theorem rows078 : run test 346736 8 = true := by decide +kernel
/-- Rows 346744 to 346751. -/
theorem rows079 : run test 346744 8 = true := by decide +kernel
/-- Rows 346752 to 346759. -/
theorem rows080 : run test 346752 8 = true := by decide +kernel
/-- Rows 346760 to 346767. -/
theorem rows081 : run test 346760 8 = true := by decide +kernel
/-- Rows 346768 to 346775. -/
theorem rows082 : run test 346768 8 = true := by decide +kernel
/-- Rows 346776 to 346783. -/
theorem rows083 : run test 346776 8 = true := by decide +kernel
/-- Rows 346784 to 346791. -/
theorem rows084 : run test 346784 8 = true := by decide +kernel
/-- Rows 346792 to 346799. -/
theorem rows085 : run test 346792 8 = true := by decide +kernel
/-- Rows 346800 to 346807. -/
theorem rows086 : run test 346800 8 = true := by decide +kernel
/-- Rows 346808 to 346815. -/
theorem rows087 : run test 346808 8 = true := by decide +kernel
/-- Rows 346816 to 346823. -/
theorem rows088 : run test 346816 8 = true := by decide +kernel
/-- Rows 346824 to 346831. -/
theorem rows089 : run test 346824 8 = true := by decide +kernel
/-- Rows 346832 to 346839. -/
theorem rows090 : run test 346832 8 = true := by decide +kernel
/-- Rows 346840 to 346847. -/
theorem rows091 : run test 346840 8 = true := by decide +kernel
/-- Rows 346848 to 346855. -/
theorem rows092 : run test 346848 8 = true := by decide +kernel
/-- Rows 346856 to 346863. -/
theorem rows093 : run test 346856 8 = true := by decide +kernel
/-- Rows 346864 to 346871. -/
theorem rows094 : run test 346864 8 = true := by decide +kernel
/-- Rows 346872 to 346879. -/
theorem rows095 : run test 346872 8 = true := by decide +kernel
/-- Rows 346880 to 346887. -/
theorem rows096 : run test 346880 8 = true := by decide +kernel
/-- Rows 346888 to 346895. -/
theorem rows097 : run test 346888 8 = true := by decide +kernel
/-- Rows 346896 to 346903. -/
theorem rows098 : run test 346896 8 = true := by decide +kernel
/-- Rows 346904 to 346911. -/
theorem rows099 : run test 346904 8 = true := by decide +kernel
/-- Rows 346912 to 346919. -/
theorem rows100 : run test 346912 8 = true := by decide +kernel
/-- Rows 346920 to 346927. -/
theorem rows101 : run test 346920 8 = true := by decide +kernel
/-- Rows 346928 to 346935. -/
theorem rows102 : run test 346928 8 = true := by decide +kernel
/-- Rows 346936 to 346943. -/
theorem rows103 : run test 346936 8 = true := by decide +kernel
/-- Rows 346944 to 346951. -/
theorem rows104 : run test 346944 8 = true := by decide +kernel
/-- Rows 346952 to 346959. -/
theorem rows105 : run test 346952 8 = true := by decide +kernel
/-- Rows 346960 to 346967. -/
theorem rows106 : run test 346960 8 = true := by decide +kernel
/-- Rows 346968 to 346975. -/
theorem rows107 : run test 346968 8 = true := by decide +kernel
/-- Rows 346976 to 346983. -/
theorem rows108 : run test 346976 8 = true := by decide +kernel
/-- Rows 346984 to 346991. -/
theorem rows109 : run test 346984 8 = true := by decide +kernel
/-- Rows 346992 to 346999. -/
theorem rows110 : run test 346992 8 = true := by decide +kernel
/-- Rows 347000 to 347007. -/
theorem rows111 : run test 347000 8 = true := by decide +kernel
/-- Rows 347008 to 347015. -/
theorem rows112 : run test 347008 8 = true := by decide +kernel
/-- Rows 347016 to 347023. -/
theorem rows113 : run test 347016 8 = true := by decide +kernel
/-- Rows 347024 to 347031. -/
theorem rows114 : run test 347024 8 = true := by decide +kernel
/-- Rows 347032 to 347039. -/
theorem rows115 : run test 347032 8 = true := by decide +kernel
/-- Rows 347040 to 347047. -/
theorem rows116 : run test 347040 8 = true := by decide +kernel
/-- Rows 347048 to 347055. -/
theorem rows117 : run test 347048 8 = true := by decide +kernel
/-- Rows 347056 to 347063. -/
theorem rows118 : run test 347056 8 = true := by decide +kernel
/-- Rows 347064 to 347071. -/
theorem rows119 : run test 347064 8 = true := by decide +kernel
/-- Rows 347072 to 347079. -/
theorem rows120 : run test 347072 8 = true := by decide +kernel
/-- Rows 347080 to 347087. -/
theorem rows121 : run test 347080 8 = true := by decide +kernel
/-- Rows 347088 to 347095. -/
theorem rows122 : run test 347088 8 = true := by decide +kernel
/-- Rows 347096 to 347103. -/
theorem rows123 : run test 347096 8 = true := by decide +kernel
/-- Rows 347104 to 347111. -/
theorem rows124 : run test 347104 8 = true := by decide +kernel
/-- Rows 347112 to 347119. -/
theorem rows125 : run test 347112 8 = true := by decide +kernel
/-- Rows 347120 to 347127. -/
theorem rows126 : run test 347120 8 = true := by decide +kernel
/-- Rows 347128 to 347135. -/
theorem rows127 : run test 347128 8 = true := by decide +kernel

/-- Rows 346112 to 346239 pass. -/
theorem upto0016 : Upto test 346112 128 :=
  Upto.nil (p := test) (a := 346112) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 346112 to 346367 pass. -/
theorem upto0032 : Upto test 346112 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 346112 to 346495 pass. -/
theorem upto0048 : Upto test 346112 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 346112 to 346623 pass. -/
theorem upto0064 : Upto test 346112 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 346112 to 346751 pass. -/
theorem upto0080 : Upto test 346112 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 346112 to 346879 pass. -/
theorem upto0096 : Upto test 346112 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 346112 to 347007 pass. -/
theorem upto0112 : Upto test 346112 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 346112 to 347135 pass. -/
theorem rows : Upto test 346112 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part338

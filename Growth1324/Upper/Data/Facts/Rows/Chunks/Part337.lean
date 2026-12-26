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
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part169
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part183
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part192
import Growth1324.Upper.Data.Rows.Outputs.Part193

/-! Rows 345088 to 346111 of the row test, window 337 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part337` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part337
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[837,839,840,842,849,850,1090,1091,1189,1190,1191,1192,1227,1228,1302,
    1303,1304,1305,1347,1348,1349,1350,1351],[337],[104,105,106,136,148,149,153,162,163,168,169],[11057,11065,11087,
    11095,11096,11104,11125,11180,11188,11189,11197,13211,13213,13214,13216,13217,13218,13219,13221,13222,13223,13224,
    13226,13227,13228,13229,13230,14059,14061,14062,14063,14065,14066,14067,14068,14069,14070,14072,14073,14074,14078,
    14079,14307,14308,14309,14310,14311,14312,14313,14314,14315,14316,14317,14777,14779,14781,14783,14785,14787,14790,
    14792,14797,15051,15052,15053,15054,15055,15056,15057,15058,15059,15060,15061,15062,15063,15064,15065,15066,15067,
    15068,15069,15070,15071,15072,15073,15074],[104,105,106,136,148,149,153,168,169],[776,777,778,779,780,781,782,886,
    887,888,889,890,891,892,986,987,1012,1013,1014],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1192 (.fork 850 (.fork 840 (.fork 839 (.fork 837 (.one 837 Edges.chunk00837) (.one 839
    Edges.chunk00839)) (.one 840 Edges.chunk00840)) (.fork 849 (.fork 842 (.one 842 Edges.chunk00842) (.one 849
    Edges.chunk00849)) (.one 850 Edges.chunk00850))) (.fork 1189 (.fork 1091 (.fork 1090 (.one 1090 Edges.chunk01090)
    (.one 1091 Edges.chunk01091)) (.one 1189 Edges.chunk01189)) (.fork 1191 (.fork 1190 (.one 1190 Edges.chunk01190)
    (.one 1191 Edges.chunk01191)) (.one 1192 Edges.chunk01192)))) (.fork 1305 (.fork 1302 (.fork 1228 (.fork 1227
    (.one 1227 Edges.chunk01227) (.one 1228 Edges.chunk01228)) (.one 1302 Edges.chunk01302)) (.fork 1304 (.fork 1303
    (.one 1303 Edges.chunk01303) (.one 1304 Edges.chunk01304)) (.one 1305 Edges.chunk01305))) (.fork 1349 (.fork 1348
    (.fork 1347 (.one 1347 Edges.chunk01347) (.one 1348 Edges.chunk01348)) (.one 1349 Edges.chunk01349)) (.fork 1350
    (.one 1350 Edges.chunk01350) (.one 1351 Edges.chunk01351)))))
  gauge := ChunkTree.get (.one 337 Gauges.chunk00337)
  start := ChunkTree.get (.fork 149 (.fork 106 (.fork 105 (.fork 104 (.one 104 OutputStarts.chunk00104) (.one 105
    OutputStarts.chunk00105)) (.one 106 OutputStarts.chunk00106)) (.fork 148 (.fork 136 (.one 136
    OutputStarts.chunk00136) (.one 148 OutputStarts.chunk00148)) (.one 149 OutputStarts.chunk00149))) (.fork 163
    (.fork 162 (.fork 153 (.one 153 OutputStarts.chunk00153) (.one 162 OutputStarts.chunk00162)) (.one 163
    OutputStarts.chunk00163)) (.fork 168 (.one 168 OutputStarts.chunk00168) (.one 169 OutputStarts.chunk00169))))
  out := ChunkTree.get (.fork 14307 (.fork 13224 (.fork 11197 (.fork 11104 (.fork 11087 (.fork 11065 (.fork 11057
    (.one 11057 Outputs.chunk11057) (.one 11065 Outputs.chunk11065)) (.one 11087 Outputs.chunk11087)) (.fork 11096
    (.fork 11095 (.one 11095 Outputs.chunk11095) (.one 11096 Outputs.chunk11096)) (.one 11104 Outputs.chunk11104)))
    (.fork 11188 (.fork 11180 (.fork 11125 (.one 11125 Outputs.chunk11125) (.one 11180 Outputs.chunk11180))
    (.one 11188 Outputs.chunk11188)) (.fork 11189 (.one 11189 Outputs.chunk11189) (.one 11197 Outputs.chunk11197))))
    (.fork 13218 (.fork 13214 (.fork 13213 (.fork 13211 (.one 13211 Outputs.chunk13211) (.one 13213
    Outputs.chunk13213)) (.one 13214 Outputs.chunk13214)) (.fork 13217 (.fork 13216 (.one 13216 Outputs.chunk13216)
    (.one 13217 Outputs.chunk13217)) (.one 13218 Outputs.chunk13218))) (.fork 13222 (.fork 13221 (.fork 13219
    (.one 13219 Outputs.chunk13219) (.one 13221 Outputs.chunk13221)) (.one 13222 Outputs.chunk13222)) (.fork 13223
    (.one 13223 Outputs.chunk13223) (.one 13224 Outputs.chunk13224))))) (.fork 14066 (.fork 14059 (.fork 13228
    (.fork 13227 (.fork 13226 (.one 13226 Outputs.chunk13226) (.one 13227 Outputs.chunk13227)) (.one 13228
    Outputs.chunk13228)) (.fork 13230 (.fork 13229 (.one 13229 Outputs.chunk13229) (.one 13230 Outputs.chunk13230))
    (.one 14059 Outputs.chunk14059))) (.fork 14063 (.fork 14062 (.fork 14061 (.one 14061 Outputs.chunk14061)
    (.one 14062 Outputs.chunk14062)) (.one 14063 Outputs.chunk14063)) (.fork 14065 (.one 14065 Outputs.chunk14065)
    (.one 14066 Outputs.chunk14066)))) (.fork 14072 (.fork 14069 (.fork 14068 (.fork 14067 (.one 14067
    Outputs.chunk14067) (.one 14068 Outputs.chunk14068)) (.one 14069 Outputs.chunk14069)) (.fork 14070 (.one 14070
    Outputs.chunk14070) (.one 14072 Outputs.chunk14072))) (.fork 14078 (.fork 14074 (.fork 14073 (.one 14073
    Outputs.chunk14073) (.one 14074 Outputs.chunk14074)) (.one 14078 Outputs.chunk14078)) (.fork 14079 (.one 14079
    Outputs.chunk14079) (.one 14307 Outputs.chunk14307)))))) (.fork 15053 (.fork 14777 (.fork 14313 (.fork 14310
    (.fork 14309 (.fork 14308 (.one 14308 Outputs.chunk14308) (.one 14309 Outputs.chunk14309)) (.one 14310
    Outputs.chunk14310)) (.fork 14312 (.fork 14311 (.one 14311 Outputs.chunk14311) (.one 14312 Outputs.chunk14312))
    (.one 14313 Outputs.chunk14313))) (.fork 14316 (.fork 14315 (.fork 14314 (.one 14314 Outputs.chunk14314)
    (.one 14315 Outputs.chunk14315)) (.one 14316 Outputs.chunk14316)) (.fork 14317 (.one 14317 Outputs.chunk14317)
    (.one 14777 Outputs.chunk14777)))) (.fork 14790 (.fork 14783 (.fork 14781 (.fork 14779 (.one 14779
    Outputs.chunk14779) (.one 14781 Outputs.chunk14781)) (.one 14783 Outputs.chunk14783)) (.fork 14787 (.fork 14785
    (.one 14785 Outputs.chunk14785) (.one 14787 Outputs.chunk14787)) (.one 14790 Outputs.chunk14790))) (.fork 15051
    (.fork 14797 (.fork 14792 (.one 14792 Outputs.chunk14792) (.one 14797 Outputs.chunk14797)) (.one 15051
    Outputs.chunk15051)) (.fork 15052 (.one 15052 Outputs.chunk15052) (.one 15053 Outputs.chunk15053)))))
    (.fork 15064 (.fork 15059 (.fork 15056 (.fork 15055 (.fork 15054 (.one 15054 Outputs.chunk15054) (.one 15055
    Outputs.chunk15055)) (.one 15056 Outputs.chunk15056)) (.fork 15058 (.fork 15057 (.one 15057 Outputs.chunk15057)
    (.one 15058 Outputs.chunk15058)) (.one 15059 Outputs.chunk15059))) (.fork 15062 (.fork 15061 (.fork 15060
    (.one 15060 Outputs.chunk15060) (.one 15061 Outputs.chunk15061)) (.one 15062 Outputs.chunk15062)) (.fork 15063
    (.one 15063 Outputs.chunk15063) (.one 15064 Outputs.chunk15064)))) (.fork 15069 (.fork 15067 (.fork 15066
    (.fork 15065 (.one 15065 Outputs.chunk15065) (.one 15066 Outputs.chunk15066)) (.one 15067 Outputs.chunk15067))
    (.fork 15068 (.one 15068 Outputs.chunk15068) (.one 15069 Outputs.chunk15069))) (.fork 15072 (.fork 15071
    (.fork 15070 (.one 15070 Outputs.chunk15070) (.one 15071 Outputs.chunk15071)) (.one 15072 Outputs.chunk15072))
    (.fork 15073 (.one 15073 Outputs.chunk15073) (.one 15074 Outputs.chunk15074)))))))
  cstart := ChunkTree.get (.fork 148 (.fork 106 (.fork 105 (.fork 104 (.one 104 CopyStarts.chunk00104) (.one 105
    CopyStarts.chunk00105)) (.one 106 CopyStarts.chunk00106)) (.fork 136 (.one 136 CopyStarts.chunk00136) (.one 148
    CopyStarts.chunk00148))) (.fork 153 (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 153 CopyStarts.chunk00153))
    (.fork 168 (.one 168 CopyStarts.chunk00168) (.one 169 CopyStarts.chunk00169))))
  copy := ChunkTree.get (.fork 888 (.fork 780 (.fork 778 (.fork 777 (.fork 776 (.one 776 Copies.chunk00776) (.one 777
    Copies.chunk00777)) (.one 778 Copies.chunk00778)) (.fork 779 (.one 779 Copies.chunk00779) (.one 780
    Copies.chunk00780))) (.fork 886 (.fork 782 (.fork 781 (.one 781 Copies.chunk00781) (.one 782 Copies.chunk00782))
    (.one 886 Copies.chunk00886)) (.fork 887 (.one 887 Copies.chunk00887) (.one 888 Copies.chunk00888)))) (.fork 986
    (.fork 891 (.fork 890 (.fork 889 (.one 889 Copies.chunk00889) (.one 890 Copies.chunk00890)) (.one 891
    Copies.chunk00891)) (.fork 892 (.one 892 Copies.chunk00892) (.one 986 Copies.chunk00986))) (.fork 1012 (.fork 987
    (.one 987 Copies.chunk00987) (.one 1012 Copies.chunk01012)) (.fork 1013 (.one 1013 Copies.chunk01013) (.one 1014
    Copies.chunk01014)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 345088 to 345095. -/
theorem rows000 : run test 345088 8 = true := by decide +kernel
/-- Rows 345096 to 345103. -/
theorem rows001 : run test 345096 8 = true := by decide +kernel
/-- Rows 345104 to 345111. -/
theorem rows002 : run test 345104 8 = true := by decide +kernel
/-- Rows 345112 to 345119. -/
theorem rows003 : run test 345112 8 = true := by decide +kernel
/-- Rows 345120 to 345127. -/
theorem rows004 : run test 345120 8 = true := by decide +kernel
/-- Rows 345128 to 345135. -/
theorem rows005 : run test 345128 8 = true := by decide +kernel
/-- Rows 345136 to 345143. -/
theorem rows006 : run test 345136 8 = true := by decide +kernel
/-- Rows 345144 to 345151. -/
theorem rows007 : run test 345144 8 = true := by decide +kernel
/-- Rows 345152 to 345159. -/
theorem rows008 : run test 345152 8 = true := by decide +kernel
/-- Rows 345160 to 345167. -/
theorem rows009 : run test 345160 8 = true := by decide +kernel
/-- Rows 345168 to 345175. -/
theorem rows010 : run test 345168 8 = true := by decide +kernel
/-- Rows 345176 to 345183. -/
theorem rows011 : run test 345176 8 = true := by decide +kernel
/-- Rows 345184 to 345191. -/
theorem rows012 : run test 345184 8 = true := by decide +kernel
/-- Rows 345192 to 345199. -/
theorem rows013 : run test 345192 8 = true := by decide +kernel
/-- Rows 345200 to 345207. -/
theorem rows014 : run test 345200 8 = true := by decide +kernel
/-- Rows 345208 to 345215. -/
theorem rows015 : run test 345208 8 = true := by decide +kernel
/-- Rows 345216 to 345223. -/
theorem rows016 : run test 345216 8 = true := by decide +kernel
/-- Rows 345224 to 345231. -/
theorem rows017 : run test 345224 8 = true := by decide +kernel
/-- Rows 345232 to 345239. -/
theorem rows018 : run test 345232 8 = true := by decide +kernel
/-- Rows 345240 to 345247. -/
theorem rows019 : run test 345240 8 = true := by decide +kernel
/-- Rows 345248 to 345255. -/
theorem rows020 : run test 345248 8 = true := by decide +kernel
/-- Rows 345256 to 345263. -/
theorem rows021 : run test 345256 8 = true := by decide +kernel
/-- Rows 345264 to 345271. -/
theorem rows022 : run test 345264 8 = true := by decide +kernel
/-- Rows 345272 to 345279. -/
theorem rows023 : run test 345272 8 = true := by decide +kernel
/-- Rows 345280 to 345287. -/
theorem rows024 : run test 345280 8 = true := by decide +kernel
/-- Rows 345288 to 345295. -/
theorem rows025 : run test 345288 8 = true := by decide +kernel
/-- Rows 345296 to 345303. -/
theorem rows026 : run test 345296 8 = true := by decide +kernel
/-- Rows 345304 to 345311. -/
theorem rows027 : run test 345304 8 = true := by decide +kernel
/-- Rows 345312 to 345319. -/
theorem rows028 : run test 345312 8 = true := by decide +kernel
/-- Rows 345320 to 345327. -/
theorem rows029 : run test 345320 8 = true := by decide +kernel
/-- Rows 345328 to 345335. -/
theorem rows030 : run test 345328 8 = true := by decide +kernel
/-- Rows 345336 to 345343. -/
theorem rows031 : run test 345336 8 = true := by decide +kernel
/-- Rows 345344 to 345351. -/
theorem rows032 : run test 345344 8 = true := by decide +kernel
/-- Rows 345352 to 345359. -/
theorem rows033 : run test 345352 8 = true := by decide +kernel
/-- Rows 345360 to 345367. -/
theorem rows034 : run test 345360 8 = true := by decide +kernel
/-- Rows 345368 to 345375. -/
theorem rows035 : run test 345368 8 = true := by decide +kernel
/-- Rows 345376 to 345383. -/
theorem rows036 : run test 345376 8 = true := by decide +kernel
/-- Rows 345384 to 345391. -/
theorem rows037 : run test 345384 8 = true := by decide +kernel
/-- Rows 345392 to 345399. -/
theorem rows038 : run test 345392 8 = true := by decide +kernel
/-- Rows 345400 to 345407. -/
theorem rows039 : run test 345400 8 = true := by decide +kernel
/-- Rows 345408 to 345415. -/
theorem rows040 : run test 345408 8 = true := by decide +kernel
/-- Rows 345416 to 345423. -/
theorem rows041 : run test 345416 8 = true := by decide +kernel
/-- Rows 345424 to 345431. -/
theorem rows042 : run test 345424 8 = true := by decide +kernel
/-- Rows 345432 to 345439. -/
theorem rows043 : run test 345432 8 = true := by decide +kernel
/-- Rows 345440 to 345447. -/
theorem rows044 : run test 345440 8 = true := by decide +kernel
/-- Rows 345448 to 345455. -/
theorem rows045 : run test 345448 8 = true := by decide +kernel
/-- Rows 345456 to 345463. -/
theorem rows046 : run test 345456 8 = true := by decide +kernel
/-- Rows 345464 to 345471. -/
theorem rows047 : run test 345464 8 = true := by decide +kernel
/-- Rows 345472 to 345479. -/
theorem rows048 : run test 345472 8 = true := by decide +kernel
/-- Rows 345480 to 345487. -/
theorem rows049 : run test 345480 8 = true := by decide +kernel
/-- Rows 345488 to 345495. -/
theorem rows050 : run test 345488 8 = true := by decide +kernel
/-- Rows 345496 to 345503. -/
theorem rows051 : run test 345496 8 = true := by decide +kernel
/-- Rows 345504 to 345511. -/
theorem rows052 : run test 345504 8 = true := by decide +kernel
/-- Rows 345512 to 345519. -/
theorem rows053 : run test 345512 8 = true := by decide +kernel
/-- Rows 345520 to 345527. -/
theorem rows054 : run test 345520 8 = true := by decide +kernel
/-- Rows 345528 to 345535. -/
theorem rows055 : run test 345528 8 = true := by decide +kernel
/-- Rows 345536 to 345543. -/
theorem rows056 : run test 345536 8 = true := by decide +kernel
/-- Rows 345544 to 345551. -/
theorem rows057 : run test 345544 8 = true := by decide +kernel
/-- Rows 345552 to 345559. -/
theorem rows058 : run test 345552 8 = true := by decide +kernel
/-- Rows 345560 to 345567. -/
theorem rows059 : run test 345560 8 = true := by decide +kernel
/-- Rows 345568 to 345575. -/
theorem rows060 : run test 345568 8 = true := by decide +kernel
/-- Rows 345576 to 345583. -/
theorem rows061 : run test 345576 8 = true := by decide +kernel
/-- Rows 345584 to 345591. -/
theorem rows062 : run test 345584 8 = true := by decide +kernel
/-- Rows 345592 to 345599. -/
theorem rows063 : run test 345592 8 = true := by decide +kernel
/-- Rows 345600 to 345607. -/
theorem rows064 : run test 345600 8 = true := by decide +kernel
/-- Rows 345608 to 345615. -/
theorem rows065 : run test 345608 8 = true := by decide +kernel
/-- Rows 345616 to 345623. -/
theorem rows066 : run test 345616 8 = true := by decide +kernel
/-- Rows 345624 to 345631. -/
theorem rows067 : run test 345624 8 = true := by decide +kernel
/-- Rows 345632 to 345639. -/
theorem rows068 : run test 345632 8 = true := by decide +kernel
/-- Rows 345640 to 345647. -/
theorem rows069 : run test 345640 8 = true := by decide +kernel
/-- Rows 345648 to 345655. -/
theorem rows070 : run test 345648 8 = true := by decide +kernel
/-- Rows 345656 to 345663. -/
theorem rows071 : run test 345656 8 = true := by decide +kernel
/-- Rows 345664 to 345671. -/
theorem rows072 : run test 345664 8 = true := by decide +kernel
/-- Rows 345672 to 345679. -/
theorem rows073 : run test 345672 8 = true := by decide +kernel
/-- Rows 345680 to 345687. -/
theorem rows074 : run test 345680 8 = true := by decide +kernel
/-- Rows 345688 to 345695. -/
theorem rows075 : run test 345688 8 = true := by decide +kernel
/-- Rows 345696 to 345703. -/
theorem rows076 : run test 345696 8 = true := by decide +kernel
/-- Rows 345704 to 345711. -/
theorem rows077 : run test 345704 8 = true := by decide +kernel
/-- Rows 345712 to 345719. -/
theorem rows078 : run test 345712 8 = true := by decide +kernel
/-- Rows 345720 to 345727. -/
theorem rows079 : run test 345720 8 = true := by decide +kernel
/-- Rows 345728 to 345735. -/
theorem rows080 : run test 345728 8 = true := by decide +kernel
/-- Rows 345736 to 345743. -/
theorem rows081 : run test 345736 8 = true := by decide +kernel
/-- Rows 345744 to 345751. -/
theorem rows082 : run test 345744 8 = true := by decide +kernel
/-- Rows 345752 to 345759. -/
theorem rows083 : run test 345752 8 = true := by decide +kernel
/-- Rows 345760 to 345767. -/
theorem rows084 : run test 345760 8 = true := by decide +kernel
/-- Rows 345768 to 345775. -/
theorem rows085 : run test 345768 8 = true := by decide +kernel
/-- Rows 345776 to 345783. -/
theorem rows086 : run test 345776 8 = true := by decide +kernel
/-- Rows 345784 to 345791. -/
theorem rows087 : run test 345784 8 = true := by decide +kernel
/-- Rows 345792 to 345799. -/
theorem rows088 : run test 345792 8 = true := by decide +kernel
/-- Rows 345800 to 345807. -/
theorem rows089 : run test 345800 8 = true := by decide +kernel
/-- Rows 345808 to 345815. -/
theorem rows090 : run test 345808 8 = true := by decide +kernel
/-- Rows 345816 to 345823. -/
theorem rows091 : run test 345816 8 = true := by decide +kernel
/-- Rows 345824 to 345831. -/
theorem rows092 : run test 345824 8 = true := by decide +kernel
/-- Rows 345832 to 345839. -/
theorem rows093 : run test 345832 8 = true := by decide +kernel
/-- Rows 345840 to 345847. -/
theorem rows094 : run test 345840 8 = true := by decide +kernel
/-- Rows 345848 to 345855. -/
theorem rows095 : run test 345848 8 = true := by decide +kernel
/-- Rows 345856 to 345863. -/
theorem rows096 : run test 345856 8 = true := by decide +kernel
/-- Rows 345864 to 345871. -/
theorem rows097 : run test 345864 8 = true := by decide +kernel
/-- Rows 345872 to 345879. -/
theorem rows098 : run test 345872 8 = true := by decide +kernel
/-- Rows 345880 to 345887. -/
theorem rows099 : run test 345880 8 = true := by decide +kernel
/-- Rows 345888 to 345895. -/
theorem rows100 : run test 345888 8 = true := by decide +kernel
/-- Rows 345896 to 345903. -/
theorem rows101 : run test 345896 8 = true := by decide +kernel
/-- Rows 345904 to 345911. -/
theorem rows102 : run test 345904 8 = true := by decide +kernel
/-- Rows 345912 to 345919. -/
theorem rows103 : run test 345912 8 = true := by decide +kernel
/-- Rows 345920 to 345927. -/
theorem rows104 : run test 345920 8 = true := by decide +kernel
/-- Rows 345928 to 345935. -/
theorem rows105 : run test 345928 8 = true := by decide +kernel
/-- Rows 345936 to 345943. -/
theorem rows106 : run test 345936 8 = true := by decide +kernel
/-- Rows 345944 to 345951. -/
theorem rows107 : run test 345944 8 = true := by decide +kernel
/-- Rows 345952 to 345959. -/
theorem rows108 : run test 345952 8 = true := by decide +kernel
/-- Rows 345960 to 345967. -/
theorem rows109 : run test 345960 8 = true := by decide +kernel
/-- Rows 345968 to 345975. -/
theorem rows110 : run test 345968 8 = true := by decide +kernel
/-- Rows 345976 to 345983. -/
theorem rows111 : run test 345976 8 = true := by decide +kernel
/-- Rows 345984 to 345991. -/
theorem rows112 : run test 345984 8 = true := by decide +kernel
/-- Rows 345992 to 345999. -/
theorem rows113 : run test 345992 8 = true := by decide +kernel
/-- Rows 346000 to 346007. -/
theorem rows114 : run test 346000 8 = true := by decide +kernel
/-- Rows 346008 to 346015. -/
theorem rows115 : run test 346008 8 = true := by decide +kernel
/-- Rows 346016 to 346023. -/
theorem rows116 : run test 346016 8 = true := by decide +kernel
/-- Rows 346024 to 346031. -/
theorem rows117 : run test 346024 8 = true := by decide +kernel
/-- Rows 346032 to 346039. -/
theorem rows118 : run test 346032 8 = true := by decide +kernel
/-- Rows 346040 to 346047. -/
theorem rows119 : run test 346040 8 = true := by decide +kernel
/-- Rows 346048 to 346055. -/
theorem rows120 : run test 346048 8 = true := by decide +kernel
/-- Rows 346056 to 346063. -/
theorem rows121 : run test 346056 8 = true := by decide +kernel
/-- Rows 346064 to 346071. -/
theorem rows122 : run test 346064 8 = true := by decide +kernel
/-- Rows 346072 to 346079. -/
theorem rows123 : run test 346072 8 = true := by decide +kernel
/-- Rows 346080 to 346087. -/
theorem rows124 : run test 346080 8 = true := by decide +kernel
/-- Rows 346088 to 346095. -/
theorem rows125 : run test 346088 8 = true := by decide +kernel
/-- Rows 346096 to 346103. -/
theorem rows126 : run test 346096 8 = true := by decide +kernel
/-- Rows 346104 to 346111. -/
theorem rows127 : run test 346104 8 = true := by decide +kernel

/-- Rows 345088 to 345215 pass. -/
theorem upto0016 : Upto test 345088 128 :=
  Upto.nil (p := test) (a := 345088) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 345088 to 345343 pass. -/
theorem upto0032 : Upto test 345088 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 345088 to 345471 pass. -/
theorem upto0048 : Upto test 345088 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 345088 to 345599 pass. -/
theorem upto0064 : Upto test 345088 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 345088 to 345727 pass. -/
theorem upto0080 : Upto test 345088 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 345088 to 345855 pass. -/
theorem upto0096 : Upto test 345088 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 345088 to 345983 pass. -/
theorem upto0112 : Upto test 345088 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 345088 to 346111 pass. -/
theorem rows : Upto test 345088 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part337

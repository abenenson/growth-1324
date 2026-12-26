import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part138
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part140
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part179
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part192

/-! Rows 340992 to 342015 of the row test, window 333 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part333` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part333
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[761,763,764,766,768,769,776,814,828,829,1172,1173,1174,1175,1180,
    1184,1317,1318,1319,1320,1321,1325,1331,1332,1333,1334,1335],[333],[95,96,97,101,103,146,147,148,164,165,166,167],
    [10302,10303,10324,10333,10341,10349,10371,10379,10388,10409,10464,10472,10473,10781,10789,10790,10915,10916,
    10918,10920,10921,10922,10923,10924,10925,13947,13948,13949,13950,13952,13954,13956,13958,13960,13961,13962,13963,
    13964,13965,13967,13968,13969,13995,13996,13997,13998,14024,14025,14026,14027,14028,14029,14030,14874,14876,14878,
    14880,14882,14884,14887,14889,14891,14894,14896,14922,14924,14958,14959,14960,14961,14962,14963,14964,14965,14966,
    14967,14968,14969,14970,14971,14972,14973,14974,14975,14976,14977,14978,14979],[95,96,97,101,103,146,147,148,166,
    167],[731,732,733,734,735,736,737,738,739,751,752,753,766,767,768,769,973,974,975,976,979,980,983,984],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1175 (.fork 776 (.fork 766 (.fork 763 (.fork 761 (.one 761 Edges.chunk00761) (.one 763
    Edges.chunk00763)) (.fork 764 (.one 764 Edges.chunk00764) (.one 766 Edges.chunk00766))) (.fork 769 (.fork 768
    (.one 768 Edges.chunk00768) (.one 769 Edges.chunk00769)) (.one 776 Edges.chunk00776))) (.fork 1172 (.fork 828
    (.fork 814 (.one 814 Edges.chunk00814) (.one 828 Edges.chunk00828)) (.fork 829 (.one 829 Edges.chunk00829)
    (.one 1172 Edges.chunk01172))) (.fork 1174 (.fork 1173 (.one 1173 Edges.chunk01173) (.one 1174 Edges.chunk01174))
    (.one 1175 Edges.chunk01175)))) (.fork 1321 (.fork 1318 (.fork 1184 (.fork 1180 (.one 1180 Edges.chunk01180)
    (.one 1184 Edges.chunk01184)) (.fork 1317 (.one 1317 Edges.chunk01317) (.one 1318 Edges.chunk01318))) (.fork 1320
    (.fork 1319 (.one 1319 Edges.chunk01319) (.one 1320 Edges.chunk01320)) (.one 1321 Edges.chunk01321))) (.fork 1332
    (.fork 1331 (.fork 1325 (.one 1325 Edges.chunk01325) (.one 1331 Edges.chunk01331)) (.one 1332 Edges.chunk01332))
    (.fork 1334 (.fork 1333 (.one 1333 Edges.chunk01333) (.one 1334 Edges.chunk01334)) (.one 1335
    Edges.chunk01335)))))
  gauge := ChunkTree.get (.one 333 Gauges.chunk00333)
  start := ChunkTree.get (.fork 146 (.fork 97 (.fork 96 (.fork 95 (.one 95 OutputStarts.chunk00095) (.one 96
    OutputStarts.chunk00096)) (.one 97 OutputStarts.chunk00097)) (.fork 103 (.fork 101 (.one 101
    OutputStarts.chunk00101) (.one 103 OutputStarts.chunk00103)) (.one 146 OutputStarts.chunk00146))) (.fork 164
    (.fork 148 (.fork 147 (.one 147 OutputStarts.chunk00147) (.one 148 OutputStarts.chunk00148)) (.one 164
    OutputStarts.chunk00164)) (.fork 166 (.fork 165 (.one 165 OutputStarts.chunk00165) (.one 166
    OutputStarts.chunk00166)) (.one 167 OutputStarts.chunk00167))))
  out := ChunkTree.get (.fork 13996 (.fork 10922 (.fork 10464 (.fork 10349 (.fork 10324 (.fork 10303 (.fork 10302
    (.one 10302 Outputs.chunk10302) (.one 10303 Outputs.chunk10303)) (.one 10324 Outputs.chunk10324)) (.fork 10341
    (.fork 10333 (.one 10333 Outputs.chunk10333) (.one 10341 Outputs.chunk10341)) (.one 10349 Outputs.chunk10349)))
    (.fork 10388 (.fork 10379 (.fork 10371 (.one 10371 Outputs.chunk10371) (.one 10379 Outputs.chunk10379))
    (.one 10388 Outputs.chunk10388)) (.fork 10409 (.one 10409 Outputs.chunk10409) (.one 10464 Outputs.chunk10464))))
    (.fork 10915 (.fork 10781 (.fork 10473 (.fork 10472 (.one 10472 Outputs.chunk10472) (.one 10473
    Outputs.chunk10473)) (.one 10781 Outputs.chunk10781)) (.fork 10790 (.fork 10789 (.one 10789 Outputs.chunk10789)
    (.one 10790 Outputs.chunk10790)) (.one 10915 Outputs.chunk10915))) (.fork 10920 (.fork 10918 (.fork 10916
    (.one 10916 Outputs.chunk10916) (.one 10918 Outputs.chunk10918)) (.one 10920 Outputs.chunk10920)) (.fork 10921
    (.one 10921 Outputs.chunk10921) (.one 10922 Outputs.chunk10922))))) (.fork 13958 (.fork 13949 (.fork 10925
    (.fork 10924 (.fork 10923 (.one 10923 Outputs.chunk10923) (.one 10924 Outputs.chunk10924)) (.one 10925
    Outputs.chunk10925)) (.fork 13948 (.fork 13947 (.one 13947 Outputs.chunk13947) (.one 13948 Outputs.chunk13948))
    (.one 13949 Outputs.chunk13949))) (.fork 13954 (.fork 13952 (.fork 13950 (.one 13950 Outputs.chunk13950)
    (.one 13952 Outputs.chunk13952)) (.one 13954 Outputs.chunk13954)) (.fork 13956 (.one 13956 Outputs.chunk13956)
    (.one 13958 Outputs.chunk13958)))) (.fork 13965 (.fork 13962 (.fork 13961 (.fork 13960 (.one 13960
    Outputs.chunk13960) (.one 13961 Outputs.chunk13961)) (.one 13962 Outputs.chunk13962)) (.fork 13964 (.fork 13963
    (.one 13963 Outputs.chunk13963) (.one 13964 Outputs.chunk13964)) (.one 13965 Outputs.chunk13965))) (.fork 13969
    (.fork 13968 (.fork 13967 (.one 13967 Outputs.chunk13967) (.one 13968 Outputs.chunk13968)) (.one 13969
    Outputs.chunk13969)) (.fork 13995 (.one 13995 Outputs.chunk13995) (.one 13996 Outputs.chunk13996))))))
    (.fork 14924 (.fork 14876 (.fork 14027 (.fork 14024 (.fork 13998 (.fork 13997 (.one 13997 Outputs.chunk13997)
    (.one 13998 Outputs.chunk13998)) (.one 14024 Outputs.chunk14024)) (.fork 14026 (.fork 14025 (.one 14025
    Outputs.chunk14025) (.one 14026 Outputs.chunk14026)) (.one 14027 Outputs.chunk14027))) (.fork 14030 (.fork 14029
    (.fork 14028 (.one 14028 Outputs.chunk14028) (.one 14029 Outputs.chunk14029)) (.one 14030 Outputs.chunk14030))
    (.fork 14874 (.one 14874 Outputs.chunk14874) (.one 14876 Outputs.chunk14876)))) (.fork 14889 (.fork 14882
    (.fork 14880 (.fork 14878 (.one 14878 Outputs.chunk14878) (.one 14880 Outputs.chunk14880)) (.one 14882
    Outputs.chunk14882)) (.fork 14887 (.fork 14884 (.one 14884 Outputs.chunk14884) (.one 14887 Outputs.chunk14887))
    (.one 14889 Outputs.chunk14889))) (.fork 14896 (.fork 14894 (.fork 14891 (.one 14891 Outputs.chunk14891)
    (.one 14894 Outputs.chunk14894)) (.one 14896 Outputs.chunk14896)) (.fork 14922 (.one 14922 Outputs.chunk14922)
    (.one 14924 Outputs.chunk14924))))) (.fork 14968 (.fork 14963 (.fork 14960 (.fork 14959 (.fork 14958 (.one 14958
    Outputs.chunk14958) (.one 14959 Outputs.chunk14959)) (.one 14960 Outputs.chunk14960)) (.fork 14962 (.fork 14961
    (.one 14961 Outputs.chunk14961) (.one 14962 Outputs.chunk14962)) (.one 14963 Outputs.chunk14963))) (.fork 14966
    (.fork 14965 (.fork 14964 (.one 14964 Outputs.chunk14964) (.one 14965 Outputs.chunk14965)) (.one 14966
    Outputs.chunk14966)) (.fork 14967 (.one 14967 Outputs.chunk14967) (.one 14968 Outputs.chunk14968)))) (.fork 14974
    (.fork 14971 (.fork 14970 (.fork 14969 (.one 14969 Outputs.chunk14969) (.one 14970 Outputs.chunk14970))
    (.one 14971 Outputs.chunk14971)) (.fork 14973 (.fork 14972 (.one 14972 Outputs.chunk14972) (.one 14973
    Outputs.chunk14973)) (.one 14974 Outputs.chunk14974))) (.fork 14977 (.fork 14976 (.fork 14975 (.one 14975
    Outputs.chunk14975) (.one 14976 Outputs.chunk14976)) (.one 14977 Outputs.chunk14977)) (.fork 14978 (.one 14978
    Outputs.chunk14978) (.one 14979 Outputs.chunk14979)))))))
  cstart := ChunkTree.get (.fork 103 (.fork 97 (.fork 96 (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 96
    CopyStarts.chunk00096)) (.one 97 CopyStarts.chunk00097)) (.fork 101 (.one 101 CopyStarts.chunk00101) (.one 103
    CopyStarts.chunk00103))) (.fork 148 (.fork 147 (.fork 146 (.one 146 CopyStarts.chunk00146) (.one 147
    CopyStarts.chunk00147)) (.one 148 CopyStarts.chunk00148)) (.fork 166 (.one 166 CopyStarts.chunk00166) (.one 167
    CopyStarts.chunk00167))))
  copy := ChunkTree.get (.fork 753 (.fork 736 (.fork 733 (.fork 732 (.fork 731 (.one 731 Copies.chunk00731) (.one 732
    Copies.chunk00732)) (.one 733 Copies.chunk00733)) (.fork 735 (.fork 734 (.one 734 Copies.chunk00734) (.one 735
    Copies.chunk00735)) (.one 736 Copies.chunk00736))) (.fork 739 (.fork 738 (.fork 737 (.one 737 Copies.chunk00737)
    (.one 738 Copies.chunk00738)) (.one 739 Copies.chunk00739)) (.fork 752 (.fork 751 (.one 751 Copies.chunk00751)
    (.one 752 Copies.chunk00752)) (.one 753 Copies.chunk00753)))) (.fork 974 (.fork 768 (.fork 767 (.fork 766
    (.one 766 Copies.chunk00766) (.one 767 Copies.chunk00767)) (.one 768 Copies.chunk00768)) (.fork 973 (.fork 769
    (.one 769 Copies.chunk00769) (.one 973 Copies.chunk00973)) (.one 974 Copies.chunk00974))) (.fork 979 (.fork 976
    (.fork 975 (.one 975 Copies.chunk00975) (.one 976 Copies.chunk00976)) (.one 979 Copies.chunk00979)) (.fork 983
    (.fork 980 (.one 980 Copies.chunk00980) (.one 983 Copies.chunk00983)) (.one 984 Copies.chunk00984)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 340992 to 340999. -/
theorem rows000 : run test 340992 8 = true := by decide +kernel
/-- Rows 341000 to 341007. -/
theorem rows001 : run test 341000 8 = true := by decide +kernel
/-- Rows 341008 to 341015. -/
theorem rows002 : run test 341008 8 = true := by decide +kernel
/-- Rows 341016 to 341023. -/
theorem rows003 : run test 341016 8 = true := by decide +kernel
/-- Rows 341024 to 341031. -/
theorem rows004 : run test 341024 8 = true := by decide +kernel
/-- Rows 341032 to 341039. -/
theorem rows005 : run test 341032 8 = true := by decide +kernel
/-- Rows 341040 to 341047. -/
theorem rows006 : run test 341040 8 = true := by decide +kernel
/-- Rows 341048 to 341055. -/
theorem rows007 : run test 341048 8 = true := by decide +kernel
/-- Rows 341056 to 341063. -/
theorem rows008 : run test 341056 8 = true := by decide +kernel
/-- Rows 341064 to 341071. -/
theorem rows009 : run test 341064 8 = true := by decide +kernel
/-- Rows 341072 to 341079. -/
theorem rows010 : run test 341072 8 = true := by decide +kernel
/-- Rows 341080 to 341087. -/
theorem rows011 : run test 341080 8 = true := by decide +kernel
/-- Rows 341088 to 341095. -/
theorem rows012 : run test 341088 8 = true := by decide +kernel
/-- Rows 341096 to 341103. -/
theorem rows013 : run test 341096 8 = true := by decide +kernel
/-- Rows 341104 to 341111. -/
theorem rows014 : run test 341104 8 = true := by decide +kernel
/-- Rows 341112 to 341119. -/
theorem rows015 : run test 341112 8 = true := by decide +kernel
/-- Rows 341120 to 341127. -/
theorem rows016 : run test 341120 8 = true := by decide +kernel
/-- Rows 341128 to 341135. -/
theorem rows017 : run test 341128 8 = true := by decide +kernel
/-- Rows 341136 to 341143. -/
theorem rows018 : run test 341136 8 = true := by decide +kernel
/-- Rows 341144 to 341151. -/
theorem rows019 : run test 341144 8 = true := by decide +kernel
/-- Rows 341152 to 341159. -/
theorem rows020 : run test 341152 8 = true := by decide +kernel
/-- Rows 341160 to 341167. -/
theorem rows021 : run test 341160 8 = true := by decide +kernel
/-- Rows 341168 to 341175. -/
theorem rows022 : run test 341168 8 = true := by decide +kernel
/-- Rows 341176 to 341183. -/
theorem rows023 : run test 341176 8 = true := by decide +kernel
/-- Rows 341184 to 341191. -/
theorem rows024 : run test 341184 8 = true := by decide +kernel
/-- Rows 341192 to 341199. -/
theorem rows025 : run test 341192 8 = true := by decide +kernel
/-- Rows 341200 to 341207. -/
theorem rows026 : run test 341200 8 = true := by decide +kernel
/-- Rows 341208 to 341215. -/
theorem rows027 : run test 341208 8 = true := by decide +kernel
/-- Rows 341216 to 341223. -/
theorem rows028 : run test 341216 8 = true := by decide +kernel
/-- Rows 341224 to 341231. -/
theorem rows029 : run test 341224 8 = true := by decide +kernel
/-- Rows 341232 to 341239. -/
theorem rows030 : run test 341232 8 = true := by decide +kernel
/-- Rows 341240 to 341247. -/
theorem rows031 : run test 341240 8 = true := by decide +kernel
/-- Rows 341248 to 341255. -/
theorem rows032 : run test 341248 8 = true := by decide +kernel
/-- Rows 341256 to 341263. -/
theorem rows033 : run test 341256 8 = true := by decide +kernel
/-- Rows 341264 to 341271. -/
theorem rows034 : run test 341264 8 = true := by decide +kernel
/-- Rows 341272 to 341279. -/
theorem rows035 : run test 341272 8 = true := by decide +kernel
/-- Rows 341280 to 341287. -/
theorem rows036 : run test 341280 8 = true := by decide +kernel
/-- Rows 341288 to 341295. -/
theorem rows037 : run test 341288 8 = true := by decide +kernel
/-- Rows 341296 to 341303. -/
theorem rows038 : run test 341296 8 = true := by decide +kernel
/-- Rows 341304 to 341311. -/
theorem rows039 : run test 341304 8 = true := by decide +kernel
/-- Rows 341312 to 341319. -/
theorem rows040 : run test 341312 8 = true := by decide +kernel
/-- Rows 341320 to 341327. -/
theorem rows041 : run test 341320 8 = true := by decide +kernel
/-- Rows 341328 to 341335. -/
theorem rows042 : run test 341328 8 = true := by decide +kernel
/-- Rows 341336 to 341343. -/
theorem rows043 : run test 341336 8 = true := by decide +kernel
/-- Rows 341344 to 341351. -/
theorem rows044 : run test 341344 8 = true := by decide +kernel
/-- Rows 341352 to 341359. -/
theorem rows045 : run test 341352 8 = true := by decide +kernel
/-- Rows 341360 to 341367. -/
theorem rows046 : run test 341360 8 = true := by decide +kernel
/-- Rows 341368 to 341375. -/
theorem rows047 : run test 341368 8 = true := by decide +kernel
/-- Rows 341376 to 341383. -/
theorem rows048 : run test 341376 8 = true := by decide +kernel
/-- Rows 341384 to 341391. -/
theorem rows049 : run test 341384 8 = true := by decide +kernel
/-- Rows 341392 to 341399. -/
theorem rows050 : run test 341392 8 = true := by decide +kernel
/-- Rows 341400 to 341407. -/
theorem rows051 : run test 341400 8 = true := by decide +kernel
/-- Rows 341408 to 341415. -/
theorem rows052 : run test 341408 8 = true := by decide +kernel
/-- Rows 341416 to 341423. -/
theorem rows053 : run test 341416 8 = true := by decide +kernel
/-- Rows 341424 to 341431. -/
theorem rows054 : run test 341424 8 = true := by decide +kernel
/-- Rows 341432 to 341439. -/
theorem rows055 : run test 341432 8 = true := by decide +kernel
/-- Rows 341440 to 341447. -/
theorem rows056 : run test 341440 8 = true := by decide +kernel
/-- Rows 341448 to 341455. -/
theorem rows057 : run test 341448 8 = true := by decide +kernel
/-- Rows 341456 to 341463. -/
theorem rows058 : run test 341456 8 = true := by decide +kernel
/-- Rows 341464 to 341471. -/
theorem rows059 : run test 341464 8 = true := by decide +kernel
/-- Rows 341472 to 341479. -/
theorem rows060 : run test 341472 8 = true := by decide +kernel
/-- Rows 341480 to 341487. -/
theorem rows061 : run test 341480 8 = true := by decide +kernel
/-- Rows 341488 to 341495. -/
theorem rows062 : run test 341488 8 = true := by decide +kernel
/-- Rows 341496 to 341503. -/
theorem rows063 : run test 341496 8 = true := by decide +kernel
/-- Rows 341504 to 341511. -/
theorem rows064 : run test 341504 8 = true := by decide +kernel
/-- Rows 341512 to 341519. -/
theorem rows065 : run test 341512 8 = true := by decide +kernel
/-- Rows 341520 to 341527. -/
theorem rows066 : run test 341520 8 = true := by decide +kernel
/-- Rows 341528 to 341535. -/
theorem rows067 : run test 341528 8 = true := by decide +kernel
/-- Rows 341536 to 341543. -/
theorem rows068 : run test 341536 8 = true := by decide +kernel
/-- Rows 341544 to 341551. -/
theorem rows069 : run test 341544 8 = true := by decide +kernel
/-- Rows 341552 to 341559. -/
theorem rows070 : run test 341552 8 = true := by decide +kernel
/-- Rows 341560 to 341567. -/
theorem rows071 : run test 341560 8 = true := by decide +kernel
/-- Rows 341568 to 341575. -/
theorem rows072 : run test 341568 8 = true := by decide +kernel
/-- Rows 341576 to 341583. -/
theorem rows073 : run test 341576 8 = true := by decide +kernel
/-- Rows 341584 to 341591. -/
theorem rows074 : run test 341584 8 = true := by decide +kernel
/-- Rows 341592 to 341599. -/
theorem rows075 : run test 341592 8 = true := by decide +kernel
/-- Rows 341600 to 341607. -/
theorem rows076 : run test 341600 8 = true := by decide +kernel
/-- Rows 341608 to 341615. -/
theorem rows077 : run test 341608 8 = true := by decide +kernel
/-- Rows 341616 to 341623. -/
theorem rows078 : run test 341616 8 = true := by decide +kernel
/-- Rows 341624 to 341631. -/
theorem rows079 : run test 341624 8 = true := by decide +kernel
/-- Rows 341632 to 341639. -/
theorem rows080 : run test 341632 8 = true := by decide +kernel
/-- Rows 341640 to 341647. -/
theorem rows081 : run test 341640 8 = true := by decide +kernel
/-- Rows 341648 to 341655. -/
theorem rows082 : run test 341648 8 = true := by decide +kernel
/-- Rows 341656 to 341663. -/
theorem rows083 : run test 341656 8 = true := by decide +kernel
/-- Rows 341664 to 341671. -/
theorem rows084 : run test 341664 8 = true := by decide +kernel
/-- Rows 341672 to 341679. -/
theorem rows085 : run test 341672 8 = true := by decide +kernel
/-- Rows 341680 to 341687. -/
theorem rows086 : run test 341680 8 = true := by decide +kernel
/-- Rows 341688 to 341695. -/
theorem rows087 : run test 341688 8 = true := by decide +kernel
/-- Rows 341696 to 341703. -/
theorem rows088 : run test 341696 8 = true := by decide +kernel
/-- Rows 341704 to 341711. -/
theorem rows089 : run test 341704 8 = true := by decide +kernel
/-- Rows 341712 to 341719. -/
theorem rows090 : run test 341712 8 = true := by decide +kernel
/-- Rows 341720 to 341727. -/
theorem rows091 : run test 341720 8 = true := by decide +kernel
/-- Rows 341728 to 341735. -/
theorem rows092 : run test 341728 8 = true := by decide +kernel
/-- Rows 341736 to 341743. -/
theorem rows093 : run test 341736 8 = true := by decide +kernel
/-- Rows 341744 to 341751. -/
theorem rows094 : run test 341744 8 = true := by decide +kernel
/-- Rows 341752 to 341759. -/
theorem rows095 : run test 341752 8 = true := by decide +kernel
/-- Rows 341760 to 341767. -/
theorem rows096 : run test 341760 8 = true := by decide +kernel
/-- Rows 341768 to 341775. -/
theorem rows097 : run test 341768 8 = true := by decide +kernel
/-- Rows 341776 to 341783. -/
theorem rows098 : run test 341776 8 = true := by decide +kernel
/-- Rows 341784 to 341791. -/
theorem rows099 : run test 341784 8 = true := by decide +kernel
/-- Rows 341792 to 341799. -/
theorem rows100 : run test 341792 8 = true := by decide +kernel
/-- Rows 341800 to 341807. -/
theorem rows101 : run test 341800 8 = true := by decide +kernel
/-- Rows 341808 to 341815. -/
theorem rows102 : run test 341808 8 = true := by decide +kernel
/-- Rows 341816 to 341823. -/
theorem rows103 : run test 341816 8 = true := by decide +kernel
/-- Rows 341824 to 341831. -/
theorem rows104 : run test 341824 8 = true := by decide +kernel
/-- Rows 341832 to 341839. -/
theorem rows105 : run test 341832 8 = true := by decide +kernel
/-- Rows 341840 to 341847. -/
theorem rows106 : run test 341840 8 = true := by decide +kernel
/-- Rows 341848 to 341855. -/
theorem rows107 : run test 341848 8 = true := by decide +kernel
/-- Rows 341856 to 341863. -/
theorem rows108 : run test 341856 8 = true := by decide +kernel
/-- Rows 341864 to 341871. -/
theorem rows109 : run test 341864 8 = true := by decide +kernel
/-- Rows 341872 to 341879. -/
theorem rows110 : run test 341872 8 = true := by decide +kernel
/-- Rows 341880 to 341887. -/
theorem rows111 : run test 341880 8 = true := by decide +kernel
/-- Rows 341888 to 341895. -/
theorem rows112 : run test 341888 8 = true := by decide +kernel
/-- Rows 341896 to 341903. -/
theorem rows113 : run test 341896 8 = true := by decide +kernel
/-- Rows 341904 to 341911. -/
theorem rows114 : run test 341904 8 = true := by decide +kernel
/-- Rows 341912 to 341919. -/
theorem rows115 : run test 341912 8 = true := by decide +kernel
/-- Rows 341920 to 341927. -/
theorem rows116 : run test 341920 8 = true := by decide +kernel
/-- Rows 341928 to 341935. -/
theorem rows117 : run test 341928 8 = true := by decide +kernel
/-- Rows 341936 to 341943. -/
theorem rows118 : run test 341936 8 = true := by decide +kernel
/-- Rows 341944 to 341951. -/
theorem rows119 : run test 341944 8 = true := by decide +kernel
/-- Rows 341952 to 341959. -/
theorem rows120 : run test 341952 8 = true := by decide +kernel
/-- Rows 341960 to 341967. -/
theorem rows121 : run test 341960 8 = true := by decide +kernel
/-- Rows 341968 to 341975. -/
theorem rows122 : run test 341968 8 = true := by decide +kernel
/-- Rows 341976 to 341983. -/
theorem rows123 : run test 341976 8 = true := by decide +kernel
/-- Rows 341984 to 341991. -/
theorem rows124 : run test 341984 8 = true := by decide +kernel
/-- Rows 341992 to 341999. -/
theorem rows125 : run test 341992 8 = true := by decide +kernel
/-- Rows 342000 to 342007. -/
theorem rows126 : run test 342000 8 = true := by decide +kernel
/-- Rows 342008 to 342015. -/
theorem rows127 : run test 342008 8 = true := by decide +kernel

/-- Rows 340992 to 341119 pass. -/
theorem upto0016 : Upto test 340992 128 :=
  Upto.nil (p := test) (a := 340992) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 340992 to 341247 pass. -/
theorem upto0032 : Upto test 340992 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 340992 to 341375 pass. -/
theorem upto0048 : Upto test 340992 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 340992 to 341503 pass. -/
theorem upto0064 : Upto test 340992 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 340992 to 341631 pass. -/
theorem upto0080 : Upto test 340992 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 340992 to 341759 pass. -/
theorem upto0096 : Upto test 340992 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 340992 to 341887 pass. -/
theorem upto0112 : Upto test 340992 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 340992 to 342015 pass. -/
theorem rows : Upto test 340992 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part333

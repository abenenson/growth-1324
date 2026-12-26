import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part145
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part147
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part180
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part193

/-! Rows 347136 to 348159 of the row test, window 339 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part339` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part339
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[856,858,866,867,869,870,872,879,903,904,905,1195,1196,1197,1198,1199,
    1200,1201,1308,1309,1310,1311,1312,1313,1314,1315,1355,1356,1357,1358,1359],[339],[107,108,109,113,149,150,163,
    164,169,170],[11299,11307,11329,11384,11392,11400,11401,11409,11417,11439,11447,11456,11477,11532,11540,11701,
    11709,11717,11718,11726,11734,14098,14100,14102,14105,14106,14107,14111,14113,14115,14117,14119,14120,14121,14122,
    14123,14124,14126,14128,14132,14133,14134,14135,14136,14137,14139,14141,14816,14818,14819,14822,14824,14829,14831,
    14833,14835,14837,14841,14844,14846,14850,14852,14854,14857,14859,15095,15096,15097,15098,15099,15100,15101,15102,
    15103,15104,15105,15106,15107,15108,15109,15110,15111,15112],[107,108,109,112,113,149,150,169,170],[787,788,789,
    790,791,792,793,794,795,796,797,798,799,801,802,803,804,989,990,991,992,993,994],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1199 (.fork 879 (.fork 867 (.fork 858 (.fork 856 (.one 856 Edges.chunk00856) (.one 858
    Edges.chunk00858)) (.fork 866 (.one 866 Edges.chunk00866) (.one 867 Edges.chunk00867))) (.fork 870 (.fork 869
    (.one 869 Edges.chunk00869) (.one 870 Edges.chunk00870)) (.fork 872 (.one 872 Edges.chunk00872) (.one 879
    Edges.chunk00879)))) (.fork 1195 (.fork 904 (.fork 903 (.one 903 Edges.chunk00903) (.one 904 Edges.chunk00904))
    (.fork 905 (.one 905 Edges.chunk00905) (.one 1195 Edges.chunk01195))) (.fork 1197 (.fork 1196 (.one 1196
    Edges.chunk01196) (.one 1197 Edges.chunk01197)) (.fork 1198 (.one 1198 Edges.chunk01198) (.one 1199
    Edges.chunk01199))))) (.fork 1313 (.fork 1309 (.fork 1201 (.fork 1200 (.one 1200 Edges.chunk01200) (.one 1201
    Edges.chunk01201)) (.fork 1308 (.one 1308 Edges.chunk01308) (.one 1309 Edges.chunk01309))) (.fork 1311
    (.fork 1310 (.one 1310 Edges.chunk01310) (.one 1311 Edges.chunk01311)) (.fork 1312 (.one 1312 Edges.chunk01312)
    (.one 1313 Edges.chunk01313)))) (.fork 1356 (.fork 1315 (.fork 1314 (.one 1314 Edges.chunk01314) (.one 1315
    Edges.chunk01315)) (.fork 1355 (.one 1355 Edges.chunk01355) (.one 1356 Edges.chunk01356))) (.fork 1358
    (.fork 1357 (.one 1357 Edges.chunk01357) (.one 1358 Edges.chunk01358)) (.one 1359 Edges.chunk01359)))))
  gauge := ChunkTree.get (.one 339 Gauges.chunk00339)
  start := ChunkTree.get (.fork 149 (.fork 109 (.fork 108 (.fork 107 (.one 107 OutputStarts.chunk00107) (.one 108
    OutputStarts.chunk00108)) (.one 109 OutputStarts.chunk00109)) (.fork 113 (.one 113 OutputStarts.chunk00113)
    (.one 149 OutputStarts.chunk00149))) (.fork 164 (.fork 163 (.fork 150 (.one 150 OutputStarts.chunk00150)
    (.one 163 OutputStarts.chunk00163)) (.one 164 OutputStarts.chunk00164)) (.fork 169 (.one 169
    OutputStarts.chunk00169) (.one 170 OutputStarts.chunk00170))))
  out := ChunkTree.get (.fork 14134 (.fork 11734 (.fork 11447 (.fork 11400 (.fork 11329 (.fork 11307 (.fork 11299
    (.one 11299 Outputs.chunk11299) (.one 11307 Outputs.chunk11307)) (.one 11329 Outputs.chunk11329)) (.fork 11392
    (.fork 11384 (.one 11384 Outputs.chunk11384) (.one 11392 Outputs.chunk11392)) (.one 11400 Outputs.chunk11400)))
    (.fork 11417 (.fork 11409 (.fork 11401 (.one 11401 Outputs.chunk11401) (.one 11409 Outputs.chunk11409))
    (.one 11417 Outputs.chunk11417)) (.fork 11439 (.one 11439 Outputs.chunk11439) (.one 11447 Outputs.chunk11447))))
    (.fork 11701 (.fork 11532 (.fork 11477 (.fork 11456 (.one 11456 Outputs.chunk11456) (.one 11477
    Outputs.chunk11477)) (.one 11532 Outputs.chunk11532)) (.fork 11540 (.one 11540 Outputs.chunk11540) (.one 11701
    Outputs.chunk11701))) (.fork 11718 (.fork 11717 (.fork 11709 (.one 11709 Outputs.chunk11709) (.one 11717
    Outputs.chunk11717)) (.one 11718 Outputs.chunk11718)) (.fork 11726 (.one 11726 Outputs.chunk11726) (.one 11734
    Outputs.chunk11734))))) (.fork 14119 (.fork 14107 (.fork 14102 (.fork 14100 (.fork 14098 (.one 14098
    Outputs.chunk14098) (.one 14100 Outputs.chunk14100)) (.one 14102 Outputs.chunk14102)) (.fork 14106 (.fork 14105
    (.one 14105 Outputs.chunk14105) (.one 14106 Outputs.chunk14106)) (.one 14107 Outputs.chunk14107))) (.fork 14115
    (.fork 14113 (.fork 14111 (.one 14111 Outputs.chunk14111) (.one 14113 Outputs.chunk14113)) (.one 14115
    Outputs.chunk14115)) (.fork 14117 (.one 14117 Outputs.chunk14117) (.one 14119 Outputs.chunk14119)))) (.fork 14124
    (.fork 14122 (.fork 14121 (.fork 14120 (.one 14120 Outputs.chunk14120) (.one 14121 Outputs.chunk14121))
    (.one 14122 Outputs.chunk14122)) (.fork 14123 (.one 14123 Outputs.chunk14123) (.one 14124 Outputs.chunk14124)))
    (.fork 14132 (.fork 14128 (.fork 14126 (.one 14126 Outputs.chunk14126) (.one 14128 Outputs.chunk14128))
    (.one 14132 Outputs.chunk14132)) (.fork 14133 (.one 14133 Outputs.chunk14133) (.one 14134
    Outputs.chunk14134)))))) (.fork 14854 (.fork 14829 (.fork 14816 (.fork 14137 (.fork 14136 (.fork 14135
    (.one 14135 Outputs.chunk14135) (.one 14136 Outputs.chunk14136)) (.one 14137 Outputs.chunk14137)) (.fork 14141
    (.fork 14139 (.one 14139 Outputs.chunk14139) (.one 14141 Outputs.chunk14141)) (.one 14816 Outputs.chunk14816)))
    (.fork 14822 (.fork 14819 (.fork 14818 (.one 14818 Outputs.chunk14818) (.one 14819 Outputs.chunk14819))
    (.one 14822 Outputs.chunk14822)) (.fork 14824 (.one 14824 Outputs.chunk14824) (.one 14829 Outputs.chunk14829))))
    (.fork 14841 (.fork 14835 (.fork 14833 (.fork 14831 (.one 14831 Outputs.chunk14831) (.one 14833
    Outputs.chunk14833)) (.one 14835 Outputs.chunk14835)) (.fork 14837 (.one 14837 Outputs.chunk14837) (.one 14841
    Outputs.chunk14841))) (.fork 14850 (.fork 14846 (.fork 14844 (.one 14844 Outputs.chunk14844) (.one 14846
    Outputs.chunk14846)) (.one 14850 Outputs.chunk14850)) (.fork 14852 (.one 14852 Outputs.chunk14852) (.one 14854
    Outputs.chunk14854))))) (.fork 15102 (.fork 15097 (.fork 15095 (.fork 14859 (.fork 14857 (.one 14857
    Outputs.chunk14857) (.one 14859 Outputs.chunk14859)) (.one 15095 Outputs.chunk15095)) (.fork 15096 (.one 15096
    Outputs.chunk15096) (.one 15097 Outputs.chunk15097))) (.fork 15100 (.fork 15099 (.fork 15098 (.one 15098
    Outputs.chunk15098) (.one 15099 Outputs.chunk15099)) (.one 15100 Outputs.chunk15100)) (.fork 15101 (.one 15101
    Outputs.chunk15101) (.one 15102 Outputs.chunk15102)))) (.fork 15107 (.fork 15105 (.fork 15104 (.fork 15103
    (.one 15103 Outputs.chunk15103) (.one 15104 Outputs.chunk15104)) (.one 15105 Outputs.chunk15105)) (.fork 15106
    (.one 15106 Outputs.chunk15106) (.one 15107 Outputs.chunk15107))) (.fork 15110 (.fork 15109 (.fork 15108
    (.one 15108 Outputs.chunk15108) (.one 15109 Outputs.chunk15109)) (.one 15110 Outputs.chunk15110)) (.fork 15111
    (.one 15111 Outputs.chunk15111) (.one 15112 Outputs.chunk15112)))))))
  cstart := ChunkTree.get (.fork 113 (.fork 109 (.fork 108 (.fork 107 (.one 107 CopyStarts.chunk00107) (.one 108
    CopyStarts.chunk00108)) (.one 109 CopyStarts.chunk00109)) (.fork 112 (.one 112 CopyStarts.chunk00112) (.one 113
    CopyStarts.chunk00113))) (.fork 150 (.fork 149 (.one 149 CopyStarts.chunk00149) (.one 150 CopyStarts.chunk00150))
    (.fork 169 (.one 169 CopyStarts.chunk00169) (.one 170 CopyStarts.chunk00170))))
  copy := ChunkTree.get (.fork 798 (.fork 792 (.fork 789 (.fork 788 (.fork 787 (.one 787 Copies.chunk00787) (.one 788
    Copies.chunk00788)) (.one 789 Copies.chunk00789)) (.fork 791 (.fork 790 (.one 790 Copies.chunk00790) (.one 791
    Copies.chunk00791)) (.one 792 Copies.chunk00792))) (.fork 795 (.fork 794 (.fork 793 (.one 793 Copies.chunk00793)
    (.one 794 Copies.chunk00794)) (.one 795 Copies.chunk00795)) (.fork 797 (.fork 796 (.one 796 Copies.chunk00796)
    (.one 797 Copies.chunk00797)) (.one 798 Copies.chunk00798)))) (.fork 989 (.fork 802 (.fork 801 (.fork 799
    (.one 799 Copies.chunk00799) (.one 801 Copies.chunk00801)) (.one 802 Copies.chunk00802)) (.fork 804 (.fork 803
    (.one 803 Copies.chunk00803) (.one 804 Copies.chunk00804)) (.one 989 Copies.chunk00989))) (.fork 992 (.fork 991
    (.fork 990 (.one 990 Copies.chunk00990) (.one 991 Copies.chunk00991)) (.one 992 Copies.chunk00992)) (.fork 993
    (.one 993 Copies.chunk00993) (.one 994 Copies.chunk00994)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 347136 to 347143. -/
theorem rows000 : run test 347136 8 = true := by decide +kernel
/-- Rows 347144 to 347151. -/
theorem rows001 : run test 347144 8 = true := by decide +kernel
/-- Rows 347152 to 347159. -/
theorem rows002 : run test 347152 8 = true := by decide +kernel
/-- Rows 347160 to 347167. -/
theorem rows003 : run test 347160 8 = true := by decide +kernel
/-- Rows 347168 to 347175. -/
theorem rows004 : run test 347168 8 = true := by decide +kernel
/-- Rows 347176 to 347183. -/
theorem rows005 : run test 347176 8 = true := by decide +kernel
/-- Rows 347184 to 347191. -/
theorem rows006 : run test 347184 8 = true := by decide +kernel
/-- Rows 347192 to 347199. -/
theorem rows007 : run test 347192 8 = true := by decide +kernel
/-- Rows 347200 to 347207. -/
theorem rows008 : run test 347200 8 = true := by decide +kernel
/-- Rows 347208 to 347215. -/
theorem rows009 : run test 347208 8 = true := by decide +kernel
/-- Rows 347216 to 347223. -/
theorem rows010 : run test 347216 8 = true := by decide +kernel
/-- Rows 347224 to 347231. -/
theorem rows011 : run test 347224 8 = true := by decide +kernel
/-- Rows 347232 to 347239. -/
theorem rows012 : run test 347232 8 = true := by decide +kernel
/-- Rows 347240 to 347247. -/
theorem rows013 : run test 347240 8 = true := by decide +kernel
/-- Rows 347248 to 347255. -/
theorem rows014 : run test 347248 8 = true := by decide +kernel
/-- Rows 347256 to 347263. -/
theorem rows015 : run test 347256 8 = true := by decide +kernel
/-- Rows 347264 to 347271. -/
theorem rows016 : run test 347264 8 = true := by decide +kernel
/-- Rows 347272 to 347279. -/
theorem rows017 : run test 347272 8 = true := by decide +kernel
/-- Rows 347280 to 347287. -/
theorem rows018 : run test 347280 8 = true := by decide +kernel
/-- Rows 347288 to 347295. -/
theorem rows019 : run test 347288 8 = true := by decide +kernel
/-- Rows 347296 to 347303. -/
theorem rows020 : run test 347296 8 = true := by decide +kernel
/-- Rows 347304 to 347311. -/
theorem rows021 : run test 347304 8 = true := by decide +kernel
/-- Rows 347312 to 347319. -/
theorem rows022 : run test 347312 8 = true := by decide +kernel
/-- Rows 347320 to 347327. -/
theorem rows023 : run test 347320 8 = true := by decide +kernel
/-- Rows 347328 to 347335. -/
theorem rows024 : run test 347328 8 = true := by decide +kernel
/-- Rows 347336 to 347343. -/
theorem rows025 : run test 347336 8 = true := by decide +kernel
/-- Rows 347344 to 347351. -/
theorem rows026 : run test 347344 8 = true := by decide +kernel
/-- Rows 347352 to 347359. -/
theorem rows027 : run test 347352 8 = true := by decide +kernel
/-- Rows 347360 to 347367. -/
theorem rows028 : run test 347360 8 = true := by decide +kernel
/-- Rows 347368 to 347375. -/
theorem rows029 : run test 347368 8 = true := by decide +kernel
/-- Rows 347376 to 347383. -/
theorem rows030 : run test 347376 8 = true := by decide +kernel
/-- Rows 347384 to 347391. -/
theorem rows031 : run test 347384 8 = true := by decide +kernel
/-- Rows 347392 to 347399. -/
theorem rows032 : run test 347392 8 = true := by decide +kernel
/-- Rows 347400 to 347407. -/
theorem rows033 : run test 347400 8 = true := by decide +kernel
/-- Rows 347408 to 347415. -/
theorem rows034 : run test 347408 8 = true := by decide +kernel
/-- Rows 347416 to 347423. -/
theorem rows035 : run test 347416 8 = true := by decide +kernel
/-- Rows 347424 to 347431. -/
theorem rows036 : run test 347424 8 = true := by decide +kernel
/-- Rows 347432 to 347439. -/
theorem rows037 : run test 347432 8 = true := by decide +kernel
/-- Rows 347440 to 347447. -/
theorem rows038 : run test 347440 8 = true := by decide +kernel
/-- Rows 347448 to 347455. -/
theorem rows039 : run test 347448 8 = true := by decide +kernel
/-- Rows 347456 to 347463. -/
theorem rows040 : run test 347456 8 = true := by decide +kernel
/-- Rows 347464 to 347471. -/
theorem rows041 : run test 347464 8 = true := by decide +kernel
/-- Rows 347472 to 347479. -/
theorem rows042 : run test 347472 8 = true := by decide +kernel
/-- Rows 347480 to 347487. -/
theorem rows043 : run test 347480 8 = true := by decide +kernel
/-- Rows 347488 to 347495. -/
theorem rows044 : run test 347488 8 = true := by decide +kernel
/-- Rows 347496 to 347503. -/
theorem rows045 : run test 347496 8 = true := by decide +kernel
/-- Rows 347504 to 347511. -/
theorem rows046 : run test 347504 8 = true := by decide +kernel
/-- Rows 347512 to 347519. -/
theorem rows047 : run test 347512 8 = true := by decide +kernel
/-- Rows 347520 to 347527. -/
theorem rows048 : run test 347520 8 = true := by decide +kernel
/-- Rows 347528 to 347535. -/
theorem rows049 : run test 347528 8 = true := by decide +kernel
/-- Rows 347536 to 347543. -/
theorem rows050 : run test 347536 8 = true := by decide +kernel
/-- Rows 347544 to 347551. -/
theorem rows051 : run test 347544 8 = true := by decide +kernel
/-- Rows 347552 to 347559. -/
theorem rows052 : run test 347552 8 = true := by decide +kernel
/-- Rows 347560 to 347567. -/
theorem rows053 : run test 347560 8 = true := by decide +kernel
/-- Rows 347568 to 347575. -/
theorem rows054 : run test 347568 8 = true := by decide +kernel
/-- Rows 347576 to 347583. -/
theorem rows055 : run test 347576 8 = true := by decide +kernel
/-- Rows 347584 to 347591. -/
theorem rows056 : run test 347584 8 = true := by decide +kernel
/-- Rows 347592 to 347599. -/
theorem rows057 : run test 347592 8 = true := by decide +kernel
/-- Rows 347600 to 347607. -/
theorem rows058 : run test 347600 8 = true := by decide +kernel
/-- Rows 347608 to 347615. -/
theorem rows059 : run test 347608 8 = true := by decide +kernel
/-- Rows 347616 to 347623. -/
theorem rows060 : run test 347616 8 = true := by decide +kernel
/-- Rows 347624 to 347631. -/
theorem rows061 : run test 347624 8 = true := by decide +kernel
/-- Rows 347632 to 347639. -/
theorem rows062 : run test 347632 8 = true := by decide +kernel
/-- Rows 347640 to 347647. -/
theorem rows063 : run test 347640 8 = true := by decide +kernel
/-- Rows 347648 to 347655. -/
theorem rows064 : run test 347648 8 = true := by decide +kernel
/-- Rows 347656 to 347663. -/
theorem rows065 : run test 347656 8 = true := by decide +kernel
/-- Rows 347664 to 347671. -/
theorem rows066 : run test 347664 8 = true := by decide +kernel
/-- Rows 347672 to 347679. -/
theorem rows067 : run test 347672 8 = true := by decide +kernel
/-- Rows 347680 to 347687. -/
theorem rows068 : run test 347680 8 = true := by decide +kernel
/-- Rows 347688 to 347695. -/
theorem rows069 : run test 347688 8 = true := by decide +kernel
/-- Rows 347696 to 347703. -/
theorem rows070 : run test 347696 8 = true := by decide +kernel
/-- Rows 347704 to 347711. -/
theorem rows071 : run test 347704 8 = true := by decide +kernel
/-- Rows 347712 to 347719. -/
theorem rows072 : run test 347712 8 = true := by decide +kernel
/-- Rows 347720 to 347727. -/
theorem rows073 : run test 347720 8 = true := by decide +kernel
/-- Rows 347728 to 347735. -/
theorem rows074 : run test 347728 8 = true := by decide +kernel
/-- Rows 347736 to 347743. -/
theorem rows075 : run test 347736 8 = true := by decide +kernel
/-- Rows 347744 to 347751. -/
theorem rows076 : run test 347744 8 = true := by decide +kernel
/-- Rows 347752 to 347759. -/
theorem rows077 : run test 347752 8 = true := by decide +kernel
/-- Rows 347760 to 347767. -/
theorem rows078 : run test 347760 8 = true := by decide +kernel
/-- Rows 347768 to 347775. -/
theorem rows079 : run test 347768 8 = true := by decide +kernel
/-- Rows 347776 to 347783. -/
theorem rows080 : run test 347776 8 = true := by decide +kernel
/-- Rows 347784 to 347791. -/
theorem rows081 : run test 347784 8 = true := by decide +kernel
/-- Rows 347792 to 347799. -/
theorem rows082 : run test 347792 8 = true := by decide +kernel
/-- Rows 347800 to 347807. -/
theorem rows083 : run test 347800 8 = true := by decide +kernel
/-- Rows 347808 to 347815. -/
theorem rows084 : run test 347808 8 = true := by decide +kernel
/-- Rows 347816 to 347823. -/
theorem rows085 : run test 347816 8 = true := by decide +kernel
/-- Rows 347824 to 347831. -/
theorem rows086 : run test 347824 8 = true := by decide +kernel
/-- Rows 347832 to 347839. -/
theorem rows087 : run test 347832 8 = true := by decide +kernel
/-- Rows 347840 to 347847. -/
theorem rows088 : run test 347840 8 = true := by decide +kernel
/-- Rows 347848 to 347855. -/
theorem rows089 : run test 347848 8 = true := by decide +kernel
/-- Rows 347856 to 347863. -/
theorem rows090 : run test 347856 8 = true := by decide +kernel
/-- Rows 347864 to 347871. -/
theorem rows091 : run test 347864 8 = true := by decide +kernel
/-- Rows 347872 to 347879. -/
theorem rows092 : run test 347872 8 = true := by decide +kernel
/-- Rows 347880 to 347887. -/
theorem rows093 : run test 347880 8 = true := by decide +kernel
/-- Rows 347888 to 347895. -/
theorem rows094 : run test 347888 8 = true := by decide +kernel
/-- Rows 347896 to 347903. -/
theorem rows095 : run test 347896 8 = true := by decide +kernel
/-- Rows 347904 to 347911. -/
theorem rows096 : run test 347904 8 = true := by decide +kernel
/-- Rows 347912 to 347919. -/
theorem rows097 : run test 347912 8 = true := by decide +kernel
/-- Rows 347920 to 347927. -/
theorem rows098 : run test 347920 8 = true := by decide +kernel
/-- Rows 347928 to 347935. -/
theorem rows099 : run test 347928 8 = true := by decide +kernel
/-- Rows 347936 to 347943. -/
theorem rows100 : run test 347936 8 = true := by decide +kernel
/-- Rows 347944 to 347951. -/
theorem rows101 : run test 347944 8 = true := by decide +kernel
/-- Rows 347952 to 347959. -/
theorem rows102 : run test 347952 8 = true := by decide +kernel
/-- Rows 347960 to 347967. -/
theorem rows103 : run test 347960 8 = true := by decide +kernel
/-- Rows 347968 to 347975. -/
theorem rows104 : run test 347968 8 = true := by decide +kernel
/-- Rows 347976 to 347983. -/
theorem rows105 : run test 347976 8 = true := by decide +kernel
/-- Rows 347984 to 347991. -/
theorem rows106 : run test 347984 8 = true := by decide +kernel
/-- Rows 347992 to 347999. -/
theorem rows107 : run test 347992 8 = true := by decide +kernel
/-- Rows 348000 to 348007. -/
theorem rows108 : run test 348000 8 = true := by decide +kernel
/-- Rows 348008 to 348015. -/
theorem rows109 : run test 348008 8 = true := by decide +kernel
/-- Rows 348016 to 348023. -/
theorem rows110 : run test 348016 8 = true := by decide +kernel
/-- Rows 348024 to 348031. -/
theorem rows111 : run test 348024 8 = true := by decide +kernel
/-- Rows 348032 to 348039. -/
theorem rows112 : run test 348032 8 = true := by decide +kernel
/-- Rows 348040 to 348047. -/
theorem rows113 : run test 348040 8 = true := by decide +kernel
/-- Rows 348048 to 348055. -/
theorem rows114 : run test 348048 8 = true := by decide +kernel
/-- Rows 348056 to 348063. -/
theorem rows115 : run test 348056 8 = true := by decide +kernel
/-- Rows 348064 to 348071. -/
theorem rows116 : run test 348064 8 = true := by decide +kernel
/-- Rows 348072 to 348079. -/
theorem rows117 : run test 348072 8 = true := by decide +kernel
/-- Rows 348080 to 348087. -/
theorem rows118 : run test 348080 8 = true := by decide +kernel
/-- Rows 348088 to 348095. -/
theorem rows119 : run test 348088 8 = true := by decide +kernel
/-- Rows 348096 to 348103. -/
theorem rows120 : run test 348096 8 = true := by decide +kernel
/-- Rows 348104 to 348111. -/
theorem rows121 : run test 348104 8 = true := by decide +kernel
/-- Rows 348112 to 348119. -/
theorem rows122 : run test 348112 8 = true := by decide +kernel
/-- Rows 348120 to 348127. -/
theorem rows123 : run test 348120 8 = true := by decide +kernel
/-- Rows 348128 to 348135. -/
theorem rows124 : run test 348128 8 = true := by decide +kernel
/-- Rows 348136 to 348143. -/
theorem rows125 : run test 348136 8 = true := by decide +kernel
/-- Rows 348144 to 348151. -/
theorem rows126 : run test 348144 8 = true := by decide +kernel
/-- Rows 348152 to 348159. -/
theorem rows127 : run test 348152 8 = true := by decide +kernel

/-- Rows 347136 to 347263 pass. -/
theorem upto0016 : Upto test 347136 128 :=
  Upto.nil (p := test) (a := 347136) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 347136 to 347391 pass. -/
theorem upto0032 : Upto test 347136 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 347136 to 347519 pass. -/
theorem upto0048 : Upto test 347136 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 347136 to 347647 pass. -/
theorem upto0064 : Upto test 347136 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 347136 to 347775 pass. -/
theorem upto0080 : Upto test 347136 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 347136 to 347903 pass. -/
theorem upto0096 : Upto test 347136 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 347136 to 348031 pass. -/
theorem upto0112 : Upto test 347136 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 347136 to 348159 pass. -/
theorem rows : Upto test 347136 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part339

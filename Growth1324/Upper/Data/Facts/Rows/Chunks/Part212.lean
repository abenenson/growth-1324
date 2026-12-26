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
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part144

/-! Rows 217088 to 218111 of the row test, window 212 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part212` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part212
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[307,313,314,695,698,699,840,842,844,846,847,848,849,850,851],[212],
    [38,39,86,87,105,106],[3487,3488,3489,3490,3491,3492,3493,3494,3603,3604,3608,3609,3613,3614,3617,3618,3621,3622,
    3626,3631,3632,3636,3637,3638,9488,9489,9490,9491,9492,9493,9494,9495,9516,9517,9519,9521,9522,9524,9526,9527,
    9528,9529,9531,9532,9533,11113,11114,11115,11116,11117,11118,11135,11136,11137,11138,11139,11140,11150,11151,
    11152,11153,11154,11162,11163,11164,11165,11166,11167,11173,11174,11175,11176,11177,11178,11179,11180,11181,11182,
    11183,11184,11185,11186,11187,11188,11189,11190,11191,11192,11193,11194,11195,11196,11197,11198,11199,11200,11201,
    11202,11203,11204,11205,11206,11207,11208,11209,11210,11211,11212,11213,11214,11215,11216,11217,11218,11219,11220,
    11221,11222,11223,11224,11225,11226,11227,11228,11229,11230,11231,11232,11233,11234,11235,11236,11237,11238,
    11239],[39,87,105,106],[332,333,335,336,338,340,341,343,345,346,347,660,661,662,663,779,780,781],[35,36],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 842 (.fork 695 (.fork 313 (.fork 307 (.one 307 Edges.chunk00307) (.one 313
    Edges.chunk00313)) (.fork 314 (.one 314 Edges.chunk00314) (.one 695 Edges.chunk00695))) (.fork 699 (.fork 698
    (.one 698 Edges.chunk00698) (.one 699 Edges.chunk00699)) (.fork 840 (.one 840 Edges.chunk00840) (.one 842
    Edges.chunk00842)))) (.fork 848 (.fork 846 (.fork 844 (.one 844 Edges.chunk00844) (.one 846 Edges.chunk00846))
    (.fork 847 (.one 847 Edges.chunk00847) (.one 848 Edges.chunk00848))) (.fork 850 (.fork 849 (.one 849
    Edges.chunk00849) (.one 850 Edges.chunk00850)) (.one 851 Edges.chunk00851))))
  gauge := ChunkTree.get (.one 212 Gauges.chunk00212)
  start := ChunkTree.get (.fork 86 (.fork 39 (.fork 38 (.one 38 OutputStarts.chunk00038) (.one 39
    OutputStarts.chunk00039)) (.one 86 OutputStarts.chunk00086)) (.fork 105 (.fork 87 (.one 87
    OutputStarts.chunk00087) (.one 105 OutputStarts.chunk00105)) (.one 106 OutputStarts.chunk00106)))
  out := ChunkTree.get (.fork 11167 (.fork 9517 (.fork 3621 (.fork 3603 (.fork 3491 (.fork 3489 (.fork 3488
    (.fork 3487 (.one 3487 Outputs.chunk03487) (.one 3488 Outputs.chunk03488)) (.one 3489 Outputs.chunk03489))
    (.fork 3490 (.one 3490 Outputs.chunk03490) (.one 3491 Outputs.chunk03491))) (.fork 3493 (.fork 3492 (.one 3492
    Outputs.chunk03492) (.one 3493 Outputs.chunk03493)) (.fork 3494 (.one 3494 Outputs.chunk03494) (.one 3603
    Outputs.chunk03603)))) (.fork 3613 (.fork 3608 (.fork 3604 (.one 3604 Outputs.chunk03604) (.one 3608
    Outputs.chunk03608)) (.fork 3609 (.one 3609 Outputs.chunk03609) (.one 3613 Outputs.chunk03613))) (.fork 3617
    (.fork 3614 (.one 3614 Outputs.chunk03614) (.one 3617 Outputs.chunk03617)) (.fork 3618 (.one 3618
    Outputs.chunk03618) (.one 3621 Outputs.chunk03621))))) (.fork 9489 (.fork 3636 (.fork 3631 (.fork 3626
    (.fork 3622 (.one 3622 Outputs.chunk03622) (.one 3626 Outputs.chunk03626)) (.one 3631 Outputs.chunk03631))
    (.fork 3632 (.one 3632 Outputs.chunk03632) (.one 3636 Outputs.chunk03636))) (.fork 3638 (.fork 3637 (.one 3637
    Outputs.chunk03637) (.one 3638 Outputs.chunk03638)) (.fork 9488 (.one 9488 Outputs.chunk09488) (.one 9489
    Outputs.chunk09489)))) (.fork 9493 (.fork 9491 (.fork 9490 (.one 9490 Outputs.chunk09490) (.one 9491
    Outputs.chunk09491)) (.fork 9492 (.one 9492 Outputs.chunk09492) (.one 9493 Outputs.chunk09493))) (.fork 9495
    (.fork 9494 (.one 9494 Outputs.chunk09494) (.one 9495 Outputs.chunk09495)) (.fork 9516 (.one 9516
    Outputs.chunk09516) (.one 9517 Outputs.chunk09517)))))) (.fork 11118 (.fork 9531 (.fork 9526 (.fork 9522
    (.fork 9521 (.fork 9519 (.one 9519 Outputs.chunk09519) (.one 9521 Outputs.chunk09521)) (.one 9522
    Outputs.chunk09522)) (.fork 9524 (.one 9524 Outputs.chunk09524) (.one 9526 Outputs.chunk09526))) (.fork 9528
    (.fork 9527 (.one 9527 Outputs.chunk09527) (.one 9528 Outputs.chunk09528)) (.fork 9529 (.one 9529
    Outputs.chunk09529) (.one 9531 Outputs.chunk09531)))) (.fork 11114 (.fork 9533 (.fork 9532 (.one 9532
    Outputs.chunk09532) (.one 9533 Outputs.chunk09533)) (.fork 11113 (.one 11113 Outputs.chunk11113) (.one 11114
    Outputs.chunk11114))) (.fork 11116 (.fork 11115 (.one 11115 Outputs.chunk11115) (.one 11116 Outputs.chunk11116))
    (.fork 11117 (.one 11117 Outputs.chunk11117) (.one 11118 Outputs.chunk11118))))) (.fork 11152 (.fork 11139
    (.fork 11137 (.fork 11136 (.fork 11135 (.one 11135 Outputs.chunk11135) (.one 11136 Outputs.chunk11136))
    (.one 11137 Outputs.chunk11137)) (.fork 11138 (.one 11138 Outputs.chunk11138) (.one 11139 Outputs.chunk11139)))
    (.fork 11150 (.fork 11140 (.one 11140 Outputs.chunk11140) (.one 11150 Outputs.chunk11150)) (.fork 11151
    (.one 11151 Outputs.chunk11151) (.one 11152 Outputs.chunk11152)))) (.fork 11163 (.fork 11154 (.fork 11153
    (.one 11153 Outputs.chunk11153) (.one 11154 Outputs.chunk11154)) (.fork 11162 (.one 11162 Outputs.chunk11162)
    (.one 11163 Outputs.chunk11163))) (.fork 11165 (.fork 11164 (.one 11164 Outputs.chunk11164) (.one 11165
    Outputs.chunk11165)) (.fork 11166 (.one 11166 Outputs.chunk11166) (.one 11167 Outputs.chunk11167)))))))
    (.fork 11206 (.fork 11189 (.fork 11181 (.fork 11177 (.fork 11175 (.fork 11174 (.fork 11173 (.one 11173
    Outputs.chunk11173) (.one 11174 Outputs.chunk11174)) (.one 11175 Outputs.chunk11175)) (.fork 11176 (.one 11176
    Outputs.chunk11176) (.one 11177 Outputs.chunk11177))) (.fork 11179 (.fork 11178 (.one 11178 Outputs.chunk11178)
    (.one 11179 Outputs.chunk11179)) (.fork 11180 (.one 11180 Outputs.chunk11180) (.one 11181 Outputs.chunk11181))))
    (.fork 11185 (.fork 11183 (.fork 11182 (.one 11182 Outputs.chunk11182) (.one 11183 Outputs.chunk11183))
    (.fork 11184 (.one 11184 Outputs.chunk11184) (.one 11185 Outputs.chunk11185))) (.fork 11187 (.fork 11186
    (.one 11186 Outputs.chunk11186) (.one 11187 Outputs.chunk11187)) (.fork 11188 (.one 11188 Outputs.chunk11188)
    (.one 11189 Outputs.chunk11189))))) (.fork 11198 (.fork 11194 (.fork 11192 (.fork 11191 (.fork 11190 (.one 11190
    Outputs.chunk11190) (.one 11191 Outputs.chunk11191)) (.one 11192 Outputs.chunk11192)) (.fork 11193 (.one 11193
    Outputs.chunk11193) (.one 11194 Outputs.chunk11194))) (.fork 11196 (.fork 11195 (.one 11195 Outputs.chunk11195)
    (.one 11196 Outputs.chunk11196)) (.fork 11197 (.one 11197 Outputs.chunk11197) (.one 11198 Outputs.chunk11198))))
    (.fork 11202 (.fork 11200 (.fork 11199 (.one 11199 Outputs.chunk11199) (.one 11200 Outputs.chunk11200))
    (.fork 11201 (.one 11201 Outputs.chunk11201) (.one 11202 Outputs.chunk11202))) (.fork 11204 (.fork 11203
    (.one 11203 Outputs.chunk11203) (.one 11204 Outputs.chunk11204)) (.fork 11205 (.one 11205 Outputs.chunk11205)
    (.one 11206 Outputs.chunk11206)))))) (.fork 11223 (.fork 11215 (.fork 11211 (.fork 11209 (.fork 11208
    (.fork 11207 (.one 11207 Outputs.chunk11207) (.one 11208 Outputs.chunk11208)) (.one 11209 Outputs.chunk11209))
    (.fork 11210 (.one 11210 Outputs.chunk11210) (.one 11211 Outputs.chunk11211))) (.fork 11213 (.fork 11212
    (.one 11212 Outputs.chunk11212) (.one 11213 Outputs.chunk11213)) (.fork 11214 (.one 11214 Outputs.chunk11214)
    (.one 11215 Outputs.chunk11215)))) (.fork 11219 (.fork 11217 (.fork 11216 (.one 11216 Outputs.chunk11216)
    (.one 11217 Outputs.chunk11217)) (.fork 11218 (.one 11218 Outputs.chunk11218) (.one 11219 Outputs.chunk11219)))
    (.fork 11221 (.fork 11220 (.one 11220 Outputs.chunk11220) (.one 11221 Outputs.chunk11221)) (.fork 11222
    (.one 11222 Outputs.chunk11222) (.one 11223 Outputs.chunk11223))))) (.fork 11231 (.fork 11227 (.fork 11225
    (.fork 11224 (.one 11224 Outputs.chunk11224) (.one 11225 Outputs.chunk11225)) (.fork 11226 (.one 11226
    Outputs.chunk11226) (.one 11227 Outputs.chunk11227))) (.fork 11229 (.fork 11228 (.one 11228 Outputs.chunk11228)
    (.one 11229 Outputs.chunk11229)) (.fork 11230 (.one 11230 Outputs.chunk11230) (.one 11231 Outputs.chunk11231))))
    (.fork 11235 (.fork 11233 (.fork 11232 (.one 11232 Outputs.chunk11232) (.one 11233 Outputs.chunk11233))
    (.fork 11234 (.one 11234 Outputs.chunk11234) (.one 11235 Outputs.chunk11235))) (.fork 11237 (.fork 11236
    (.one 11236 Outputs.chunk11236) (.one 11237 Outputs.chunk11237)) (.fork 11238 (.one 11238 Outputs.chunk11238)
    (.one 11239 Outputs.chunk11239))))))))
  cstart := ChunkTree.get (.fork 87 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 87 CopyStarts.chunk00087))
    (.fork 105 (.one 105 CopyStarts.chunk00105) (.one 106 CopyStarts.chunk00106)))
  copy := ChunkTree.get (.fork 345 (.fork 338 (.fork 335 (.fork 333 (.fork 332 (.one 332 Copies.chunk00332) (.one 333
    Copies.chunk00333)) (.one 335 Copies.chunk00335)) (.fork 336 (.one 336 Copies.chunk00336) (.one 338
    Copies.chunk00338))) (.fork 341 (.fork 340 (.one 340 Copies.chunk00340) (.one 341 Copies.chunk00341)) (.fork 343
    (.one 343 Copies.chunk00343) (.one 345 Copies.chunk00345)))) (.fork 662 (.fork 660 (.fork 347 (.fork 346
    (.one 346 Copies.chunk00346) (.one 347 Copies.chunk00347)) (.one 660 Copies.chunk00660)) (.fork 661 (.one 661
    Copies.chunk00661) (.one 662 Copies.chunk00662))) (.fork 779 (.fork 663 (.one 663 Copies.chunk00663) (.one 779
    Copies.chunk00779)) (.fork 780 (.one 780 Copies.chunk00780) (.one 781 Copies.chunk00781)))))
  label := ChunkTree.get (.fork 35 (.one 35 Labels.chunk00035) (.one 36 Labels.chunk00036))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 217088 to 217095. -/
theorem rows000 : run test 217088 8 = true := by decide +kernel
/-- Rows 217096 to 217103. -/
theorem rows001 : run test 217096 8 = true := by decide +kernel
/-- Rows 217104 to 217111. -/
theorem rows002 : run test 217104 8 = true := by decide +kernel
/-- Rows 217112 to 217119. -/
theorem rows003 : run test 217112 8 = true := by decide +kernel
/-- Rows 217120 to 217127. -/
theorem rows004 : run test 217120 8 = true := by decide +kernel
/-- Rows 217128 to 217135. -/
theorem rows005 : run test 217128 8 = true := by decide +kernel
/-- Rows 217136 to 217143. -/
theorem rows006 : run test 217136 8 = true := by decide +kernel
/-- Rows 217144 to 217151. -/
theorem rows007 : run test 217144 8 = true := by decide +kernel
/-- Rows 217152 to 217159. -/
theorem rows008 : run test 217152 8 = true := by decide +kernel
/-- Rows 217160 to 217167. -/
theorem rows009 : run test 217160 8 = true := by decide +kernel
/-- Rows 217168 to 217175. -/
theorem rows010 : run test 217168 8 = true := by decide +kernel
/-- Rows 217176 to 217183. -/
theorem rows011 : run test 217176 8 = true := by decide +kernel
/-- Rows 217184 to 217191. -/
theorem rows012 : run test 217184 8 = true := by decide +kernel
/-- Rows 217192 to 217199. -/
theorem rows013 : run test 217192 8 = true := by decide +kernel
/-- Rows 217200 to 217207. -/
theorem rows014 : run test 217200 8 = true := by decide +kernel
/-- Rows 217208 to 217215. -/
theorem rows015 : run test 217208 8 = true := by decide +kernel
/-- Rows 217216 to 217223. -/
theorem rows016 : run test 217216 8 = true := by decide +kernel
/-- Rows 217224 to 217231. -/
theorem rows017 : run test 217224 8 = true := by decide +kernel
/-- Rows 217232 to 217239. -/
theorem rows018 : run test 217232 8 = true := by decide +kernel
/-- Rows 217240 to 217247. -/
theorem rows019 : run test 217240 8 = true := by decide +kernel
/-- Rows 217248 to 217255. -/
theorem rows020 : run test 217248 8 = true := by decide +kernel
/-- Rows 217256 to 217263. -/
theorem rows021 : run test 217256 8 = true := by decide +kernel
/-- Rows 217264 to 217271. -/
theorem rows022 : run test 217264 8 = true := by decide +kernel
/-- Rows 217272 to 217279. -/
theorem rows023 : run test 217272 8 = true := by decide +kernel
/-- Rows 217280 to 217287. -/
theorem rows024 : run test 217280 8 = true := by decide +kernel
/-- Rows 217288 to 217295. -/
theorem rows025 : run test 217288 8 = true := by decide +kernel
/-- Rows 217296 to 217303. -/
theorem rows026 : run test 217296 8 = true := by decide +kernel
/-- Rows 217304 to 217311. -/
theorem rows027 : run test 217304 8 = true := by decide +kernel
/-- Rows 217312 to 217319. -/
theorem rows028 : run test 217312 8 = true := by decide +kernel
/-- Rows 217320 to 217327. -/
theorem rows029 : run test 217320 8 = true := by decide +kernel
/-- Rows 217328 to 217335. -/
theorem rows030 : run test 217328 8 = true := by decide +kernel
/-- Rows 217336 to 217343. -/
theorem rows031 : run test 217336 8 = true := by decide +kernel
/-- Rows 217344 to 217351. -/
theorem rows032 : run test 217344 8 = true := by decide +kernel
/-- Rows 217352 to 217359. -/
theorem rows033 : run test 217352 8 = true := by decide +kernel
/-- Rows 217360 to 217367. -/
theorem rows034 : run test 217360 8 = true := by decide +kernel
/-- Rows 217368 to 217375. -/
theorem rows035 : run test 217368 8 = true := by decide +kernel
/-- Rows 217376 to 217383. -/
theorem rows036 : run test 217376 8 = true := by decide +kernel
/-- Rows 217384 to 217391. -/
theorem rows037 : run test 217384 8 = true := by decide +kernel
/-- Rows 217392 to 217399. -/
theorem rows038 : run test 217392 8 = true := by decide +kernel
/-- Rows 217400 to 217407. -/
theorem rows039 : run test 217400 8 = true := by decide +kernel
/-- Rows 217408 to 217415. -/
theorem rows040 : run test 217408 8 = true := by decide +kernel
/-- Rows 217416 to 217423. -/
theorem rows041 : run test 217416 8 = true := by decide +kernel
/-- Rows 217424 to 217431. -/
theorem rows042 : run test 217424 8 = true := by decide +kernel
/-- Rows 217432 to 217439. -/
theorem rows043 : run test 217432 8 = true := by decide +kernel
/-- Rows 217440 to 217447. -/
theorem rows044 : run test 217440 8 = true := by decide +kernel
/-- Rows 217448 to 217455. -/
theorem rows045 : run test 217448 8 = true := by decide +kernel
/-- Rows 217456 to 217463. -/
theorem rows046 : run test 217456 8 = true := by decide +kernel
/-- Rows 217464 to 217471. -/
theorem rows047 : run test 217464 8 = true := by decide +kernel
/-- Rows 217472 to 217479. -/
theorem rows048 : run test 217472 8 = true := by decide +kernel
/-- Rows 217480 to 217487. -/
theorem rows049 : run test 217480 8 = true := by decide +kernel
/-- Rows 217488 to 217495. -/
theorem rows050 : run test 217488 8 = true := by decide +kernel
/-- Rows 217496 to 217503. -/
theorem rows051 : run test 217496 8 = true := by decide +kernel
/-- Rows 217504 to 217511. -/
theorem rows052 : run test 217504 8 = true := by decide +kernel
/-- Rows 217512 to 217519. -/
theorem rows053 : run test 217512 8 = true := by decide +kernel
/-- Rows 217520 to 217527. -/
theorem rows054 : run test 217520 8 = true := by decide +kernel
/-- Rows 217528 to 217535. -/
theorem rows055 : run test 217528 8 = true := by decide +kernel
/-- Rows 217536 to 217543. -/
theorem rows056 : run test 217536 8 = true := by decide +kernel
/-- Rows 217544 to 217551. -/
theorem rows057 : run test 217544 8 = true := by decide +kernel
/-- Rows 217552 to 217559. -/
theorem rows058 : run test 217552 8 = true := by decide +kernel
/-- Rows 217560 to 217567. -/
theorem rows059 : run test 217560 8 = true := by decide +kernel
/-- Rows 217568 to 217575. -/
theorem rows060 : run test 217568 8 = true := by decide +kernel
/-- Rows 217576 to 217583. -/
theorem rows061 : run test 217576 8 = true := by decide +kernel
/-- Rows 217584 to 217591. -/
theorem rows062 : run test 217584 8 = true := by decide +kernel
/-- Rows 217592 to 217599. -/
theorem rows063 : run test 217592 8 = true := by decide +kernel
/-- Rows 217600 to 217607. -/
theorem rows064 : run test 217600 8 = true := by decide +kernel
/-- Rows 217608 to 217615. -/
theorem rows065 : run test 217608 8 = true := by decide +kernel
/-- Rows 217616 to 217623. -/
theorem rows066 : run test 217616 8 = true := by decide +kernel
/-- Rows 217624 to 217631. -/
theorem rows067 : run test 217624 8 = true := by decide +kernel
/-- Rows 217632 to 217639. -/
theorem rows068 : run test 217632 8 = true := by decide +kernel
/-- Rows 217640 to 217647. -/
theorem rows069 : run test 217640 8 = true := by decide +kernel
/-- Rows 217648 to 217655. -/
theorem rows070 : run test 217648 8 = true := by decide +kernel
/-- Rows 217656 to 217663. -/
theorem rows071 : run test 217656 8 = true := by decide +kernel
/-- Rows 217664 to 217671. -/
theorem rows072 : run test 217664 8 = true := by decide +kernel
/-- Rows 217672 to 217679. -/
theorem rows073 : run test 217672 8 = true := by decide +kernel
/-- Rows 217680 to 217687. -/
theorem rows074 : run test 217680 8 = true := by decide +kernel
/-- Rows 217688 to 217695. -/
theorem rows075 : run test 217688 8 = true := by decide +kernel
/-- Rows 217696 to 217703. -/
theorem rows076 : run test 217696 8 = true := by decide +kernel
/-- Rows 217704 to 217711. -/
theorem rows077 : run test 217704 8 = true := by decide +kernel
/-- Rows 217712 to 217719. -/
theorem rows078 : run test 217712 8 = true := by decide +kernel
/-- Rows 217720 to 217727. -/
theorem rows079 : run test 217720 8 = true := by decide +kernel
/-- Rows 217728 to 217735. -/
theorem rows080 : run test 217728 8 = true := by decide +kernel
/-- Rows 217736 to 217743. -/
theorem rows081 : run test 217736 8 = true := by decide +kernel
/-- Rows 217744 to 217751. -/
theorem rows082 : run test 217744 8 = true := by decide +kernel
/-- Rows 217752 to 217759. -/
theorem rows083 : run test 217752 8 = true := by decide +kernel
/-- Rows 217760 to 217767. -/
theorem rows084 : run test 217760 8 = true := by decide +kernel
/-- Rows 217768 to 217775. -/
theorem rows085 : run test 217768 8 = true := by decide +kernel
/-- Rows 217776 to 217783. -/
theorem rows086 : run test 217776 8 = true := by decide +kernel
/-- Rows 217784 to 217791. -/
theorem rows087 : run test 217784 8 = true := by decide +kernel
/-- Rows 217792 to 217799. -/
theorem rows088 : run test 217792 8 = true := by decide +kernel
/-- Rows 217800 to 217807. -/
theorem rows089 : run test 217800 8 = true := by decide +kernel
/-- Rows 217808 to 217815. -/
theorem rows090 : run test 217808 8 = true := by decide +kernel
/-- Rows 217816 to 217823. -/
theorem rows091 : run test 217816 8 = true := by decide +kernel
/-- Rows 217824 to 217831. -/
theorem rows092 : run test 217824 8 = true := by decide +kernel
/-- Rows 217832 to 217839. -/
theorem rows093 : run test 217832 8 = true := by decide +kernel
/-- Rows 217840 to 217847. -/
theorem rows094 : run test 217840 8 = true := by decide +kernel
/-- Rows 217848 to 217855. -/
theorem rows095 : run test 217848 8 = true := by decide +kernel
/-- Rows 217856 to 217863. -/
theorem rows096 : run test 217856 8 = true := by decide +kernel
/-- Rows 217864 to 217871. -/
theorem rows097 : run test 217864 8 = true := by decide +kernel
/-- Rows 217872 to 217879. -/
theorem rows098 : run test 217872 8 = true := by decide +kernel
/-- Rows 217880 to 217887. -/
theorem rows099 : run test 217880 8 = true := by decide +kernel
/-- Rows 217888 to 217895. -/
theorem rows100 : run test 217888 8 = true := by decide +kernel
/-- Rows 217896 to 217903. -/
theorem rows101 : run test 217896 8 = true := by decide +kernel
/-- Rows 217904 to 217911. -/
theorem rows102 : run test 217904 8 = true := by decide +kernel
/-- Rows 217912 to 217919. -/
theorem rows103 : run test 217912 8 = true := by decide +kernel
/-- Rows 217920 to 217927. -/
theorem rows104 : run test 217920 8 = true := by decide +kernel
/-- Rows 217928 to 217935. -/
theorem rows105 : run test 217928 8 = true := by decide +kernel
/-- Rows 217936 to 217943. -/
theorem rows106 : run test 217936 8 = true := by decide +kernel
/-- Rows 217944 to 217951. -/
theorem rows107 : run test 217944 8 = true := by decide +kernel
/-- Rows 217952 to 217959. -/
theorem rows108 : run test 217952 8 = true := by decide +kernel
/-- Rows 217960 to 217967. -/
theorem rows109 : run test 217960 8 = true := by decide +kernel
/-- Rows 217968 to 217975. -/
theorem rows110 : run test 217968 8 = true := by decide +kernel
/-- Rows 217976 to 217983. -/
theorem rows111 : run test 217976 8 = true := by decide +kernel
/-- Rows 217984 to 217991. -/
theorem rows112 : run test 217984 8 = true := by decide +kernel
/-- Rows 217992 to 217999. -/
theorem rows113 : run test 217992 8 = true := by decide +kernel
/-- Rows 218000 to 218007. -/
theorem rows114 : run test 218000 8 = true := by decide +kernel
/-- Rows 218008 to 218015. -/
theorem rows115 : run test 218008 8 = true := by decide +kernel
/-- Rows 218016 to 218023. -/
theorem rows116 : run test 218016 8 = true := by decide +kernel
/-- Rows 218024 to 218031. -/
theorem rows117 : run test 218024 8 = true := by decide +kernel
/-- Rows 218032 to 218039. -/
theorem rows118 : run test 218032 8 = true := by decide +kernel
/-- Rows 218040 to 218047. -/
theorem rows119 : run test 218040 8 = true := by decide +kernel
/-- Rows 218048 to 218055. -/
theorem rows120 : run test 218048 8 = true := by decide +kernel
/-- Rows 218056 to 218063. -/
theorem rows121 : run test 218056 8 = true := by decide +kernel
/-- Rows 218064 to 218071. -/
theorem rows122 : run test 218064 8 = true := by decide +kernel
/-- Rows 218072 to 218079. -/
theorem rows123 : run test 218072 8 = true := by decide +kernel
/-- Rows 218080 to 218087. -/
theorem rows124 : run test 218080 8 = true := by decide +kernel
/-- Rows 218088 to 218095. -/
theorem rows125 : run test 218088 8 = true := by decide +kernel
/-- Rows 218096 to 218103. -/
theorem rows126 : run test 218096 8 = true := by decide +kernel
/-- Rows 218104 to 218111. -/
theorem rows127 : run test 218104 8 = true := by decide +kernel

/-- Rows 217088 to 217215 pass. -/
theorem upto0016 : Upto test 217088 128 :=
  Upto.nil (p := test) (a := 217088) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 217088 to 217343 pass. -/
theorem upto0032 : Upto test 217088 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 217088 to 217471 pass. -/
theorem upto0048 : Upto test 217088 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 217088 to 217599 pass. -/
theorem upto0064 : Upto test 217088 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 217088 to 217727 pass. -/
theorem upto0080 : Upto test 217088 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 217088 to 217855 pass. -/
theorem upto0096 : Upto test 217088 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 217088 to 217983 pass. -/
theorem upto0112 : Upto test 217088 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 217088 to 218111 pass. -/
theorem rows : Upto test 217088 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part212

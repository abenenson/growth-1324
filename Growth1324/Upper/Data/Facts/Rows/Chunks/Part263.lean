import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part141
import Growth1324.Upper.Data.Rows.Outputs.Part142
import Growth1324.Upper.Data.Rows.Outputs.Part143
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part166

/-! Rows 269312 to 270335 of the row test, window 263 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part263` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part263
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[837,839,840,842,844,846,849,850,851,853,1051,1052,1053,1054,1055],
    [263],[104,105,106,131,132],[11073,11074,11075,11076,11077,11078,11079,11080,11095,11096,11097,11098,11099,11100,
    11101,11102,11103,11104,11105,11106,11107,11108,11109,11110,11111,11112,11113,11114,11115,11116,11117,11118,11125,
    11126,11127,11128,11129,11130,11131,11132,11133,11134,11135,11136,11137,11138,11139,11140,11147,11148,11149,11150,
    11151,11152,11153,11160,11161,11162,11163,11164,11165,11166,11167,11180,11181,11182,11183,11184,11185,11186,11187,
    11188,11189,11190,11191,11192,11193,11194,11195,11196,11197,11198,11199,11200,11201,11202,11203,11204,11205,11206,
    11207,11208,11209,11210,11211,11212,11213,11214,11215,11216,11217,11218,11219,11220,11221,11222,11223,11224,11225,
    11226,11227,11228,11229,11230,11231,11232,11233,11234,11235,11236,11237,11243,11244,11245,11246,11247,11248,11249,
    11250,11251,11252,11253,12936,12939,12940,12941,12942,12943,12944,12945,12946,12947,12948,12949,12950,12951,12952,
    12953,12954,12955,12956,12957,12958,12959,12960,12961,12962,12963,12964],[104,105,106,131,132],[777,778,779,780,
    781,782,783,784,785,853],[41,42],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 850 (.fork 842 (.fork 839 (.fork 837 (.one 837 Edges.chunk00837) (.one 839
    Edges.chunk00839)) (.fork 840 (.one 840 Edges.chunk00840) (.one 842 Edges.chunk00842))) (.fork 846 (.fork 844
    (.one 844 Edges.chunk00844) (.one 846 Edges.chunk00846)) (.fork 849 (.one 849 Edges.chunk00849) (.one 850
    Edges.chunk00850)))) (.fork 1052 (.fork 853 (.fork 851 (.one 851 Edges.chunk00851) (.one 853 Edges.chunk00853))
    (.fork 1051 (.one 1051 Edges.chunk01051) (.one 1052 Edges.chunk01052))) (.fork 1054 (.fork 1053 (.one 1053
    Edges.chunk01053) (.one 1054 Edges.chunk01054)) (.one 1055 Edges.chunk01055))))
  gauge := ChunkTree.get (.one 263 Gauges.chunk00263)
  start := ChunkTree.get (.fork 106 (.fork 105 (.fork 104 (.one 104 OutputStarts.chunk00104) (.one 105
    OutputStarts.chunk00105)) (.one 106 OutputStarts.chunk00106)) (.fork 131 (.one 131 OutputStarts.chunk00131)
    (.one 132 OutputStarts.chunk00132)))
  out := ChunkTree.get (.fork 11196 (.fork 11132 (.fork 11106 (.fork 11096 (.fork 11077 (.fork 11075 (.fork 11074
    (.fork 11073 (.one 11073 Outputs.chunk11073) (.one 11074 Outputs.chunk11074)) (.one 11075 Outputs.chunk11075))
    (.fork 11076 (.one 11076 Outputs.chunk11076) (.one 11077 Outputs.chunk11077))) (.fork 11080 (.fork 11079
    (.fork 11078 (.one 11078 Outputs.chunk11078) (.one 11079 Outputs.chunk11079)) (.one 11080 Outputs.chunk11080))
    (.fork 11095 (.one 11095 Outputs.chunk11095) (.one 11096 Outputs.chunk11096)))) (.fork 11101 (.fork 11099
    (.fork 11098 (.fork 11097 (.one 11097 Outputs.chunk11097) (.one 11098 Outputs.chunk11098)) (.one 11099
    Outputs.chunk11099)) (.fork 11100 (.one 11100 Outputs.chunk11100) (.one 11101 Outputs.chunk11101))) (.fork 11104
    (.fork 11103 (.fork 11102 (.one 11102 Outputs.chunk11102) (.one 11103 Outputs.chunk11103)) (.one 11104
    Outputs.chunk11104)) (.fork 11105 (.one 11105 Outputs.chunk11105) (.one 11106 Outputs.chunk11106)))))
    (.fork 11116 (.fork 11111 (.fork 11109 (.fork 11108 (.fork 11107 (.one 11107 Outputs.chunk11107) (.one 11108
    Outputs.chunk11108)) (.one 11109 Outputs.chunk11109)) (.fork 11110 (.one 11110 Outputs.chunk11110) (.one 11111
    Outputs.chunk11111))) (.fork 11114 (.fork 11113 (.fork 11112 (.one 11112 Outputs.chunk11112) (.one 11113
    Outputs.chunk11113)) (.one 11114 Outputs.chunk11114)) (.fork 11115 (.one 11115 Outputs.chunk11115) (.one 11116
    Outputs.chunk11116)))) (.fork 11127 (.fork 11125 (.fork 11118 (.fork 11117 (.one 11117 Outputs.chunk11117)
    (.one 11118 Outputs.chunk11118)) (.one 11125 Outputs.chunk11125)) (.fork 11126 (.one 11126 Outputs.chunk11126)
    (.one 11127 Outputs.chunk11127))) (.fork 11130 (.fork 11129 (.fork 11128 (.one 11128 Outputs.chunk11128)
    (.one 11129 Outputs.chunk11129)) (.one 11130 Outputs.chunk11130)) (.fork 11131 (.one 11131 Outputs.chunk11131)
    (.one 11132 Outputs.chunk11132)))))) (.fork 11164 (.fork 11148 (.fork 11137 (.fork 11135 (.fork 11134
    (.fork 11133 (.one 11133 Outputs.chunk11133) (.one 11134 Outputs.chunk11134)) (.one 11135 Outputs.chunk11135))
    (.fork 11136 (.one 11136 Outputs.chunk11136) (.one 11137 Outputs.chunk11137))) (.fork 11140 (.fork 11139
    (.fork 11138 (.one 11138 Outputs.chunk11138) (.one 11139 Outputs.chunk11139)) (.one 11140 Outputs.chunk11140))
    (.fork 11147 (.one 11147 Outputs.chunk11147) (.one 11148 Outputs.chunk11148)))) (.fork 11153 (.fork 11151
    (.fork 11150 (.fork 11149 (.one 11149 Outputs.chunk11149) (.one 11150 Outputs.chunk11150)) (.one 11151
    Outputs.chunk11151)) (.fork 11152 (.one 11152 Outputs.chunk11152) (.one 11153 Outputs.chunk11153))) (.fork 11162
    (.fork 11161 (.fork 11160 (.one 11160 Outputs.chunk11160) (.one 11161 Outputs.chunk11161)) (.one 11162
    Outputs.chunk11162)) (.fork 11163 (.one 11163 Outputs.chunk11163) (.one 11164 Outputs.chunk11164)))))
    (.fork 11186 (.fork 11181 (.fork 11167 (.fork 11166 (.fork 11165 (.one 11165 Outputs.chunk11165) (.one 11166
    Outputs.chunk11166)) (.one 11167 Outputs.chunk11167)) (.fork 11180 (.one 11180 Outputs.chunk11180) (.one 11181
    Outputs.chunk11181))) (.fork 11184 (.fork 11183 (.fork 11182 (.one 11182 Outputs.chunk11182) (.one 11183
    Outputs.chunk11183)) (.one 11184 Outputs.chunk11184)) (.fork 11185 (.one 11185 Outputs.chunk11185) (.one 11186
    Outputs.chunk11186)))) (.fork 11191 (.fork 11189 (.fork 11188 (.fork 11187 (.one 11187 Outputs.chunk11187)
    (.one 11188 Outputs.chunk11188)) (.one 11189 Outputs.chunk11189)) (.fork 11190 (.one 11190 Outputs.chunk11190)
    (.one 11191 Outputs.chunk11191))) (.fork 11194 (.fork 11193 (.fork 11192 (.one 11192 Outputs.chunk11192)
    (.one 11193 Outputs.chunk11193)) (.one 11194 Outputs.chunk11194)) (.fork 11195 (.one 11195 Outputs.chunk11195)
    (.one 11196 Outputs.chunk11196))))))) (.fork 11236 (.fork 11216 (.fork 11206 (.fork 11201 (.fork 11199
    (.fork 11198 (.fork 11197 (.one 11197 Outputs.chunk11197) (.one 11198 Outputs.chunk11198)) (.one 11199
    Outputs.chunk11199)) (.fork 11200 (.one 11200 Outputs.chunk11200) (.one 11201 Outputs.chunk11201))) (.fork 11204
    (.fork 11203 (.fork 11202 (.one 11202 Outputs.chunk11202) (.one 11203 Outputs.chunk11203)) (.one 11204
    Outputs.chunk11204)) (.fork 11205 (.one 11205 Outputs.chunk11205) (.one 11206 Outputs.chunk11206)))) (.fork 11211
    (.fork 11209 (.fork 11208 (.fork 11207 (.one 11207 Outputs.chunk11207) (.one 11208 Outputs.chunk11208))
    (.one 11209 Outputs.chunk11209)) (.fork 11210 (.one 11210 Outputs.chunk11210) (.one 11211 Outputs.chunk11211)))
    (.fork 11214 (.fork 11213 (.fork 11212 (.one 11212 Outputs.chunk11212) (.one 11213 Outputs.chunk11213))
    (.one 11214 Outputs.chunk11214)) (.fork 11215 (.one 11215 Outputs.chunk11215) (.one 11216 Outputs.chunk11216)))))
    (.fork 11226 (.fork 11221 (.fork 11219 (.fork 11218 (.fork 11217 (.one 11217 Outputs.chunk11217) (.one 11218
    Outputs.chunk11218)) (.one 11219 Outputs.chunk11219)) (.fork 11220 (.one 11220 Outputs.chunk11220) (.one 11221
    Outputs.chunk11221))) (.fork 11224 (.fork 11223 (.fork 11222 (.one 11222 Outputs.chunk11222) (.one 11223
    Outputs.chunk11223)) (.one 11224 Outputs.chunk11224)) (.fork 11225 (.one 11225 Outputs.chunk11225) (.one 11226
    Outputs.chunk11226)))) (.fork 11231 (.fork 11229 (.fork 11228 (.fork 11227 (.one 11227 Outputs.chunk11227)
    (.one 11228 Outputs.chunk11228)) (.one 11229 Outputs.chunk11229)) (.fork 11230 (.one 11230 Outputs.chunk11230)
    (.one 11231 Outputs.chunk11231))) (.fork 11234 (.fork 11233 (.fork 11232 (.one 11232 Outputs.chunk11232)
    (.one 11233 Outputs.chunk11233)) (.one 11234 Outputs.chunk11234)) (.fork 11235 (.one 11235 Outputs.chunk11235)
    (.one 11236 Outputs.chunk11236)))))) (.fork 12945 (.fork 11251 (.fork 11246 (.fork 11244 (.fork 11243
    (.fork 11237 (.one 11237 Outputs.chunk11237) (.one 11243 Outputs.chunk11243)) (.one 11244 Outputs.chunk11244))
    (.fork 11245 (.one 11245 Outputs.chunk11245) (.one 11246 Outputs.chunk11246))) (.fork 11249 (.fork 11248
    (.fork 11247 (.one 11247 Outputs.chunk11247) (.one 11248 Outputs.chunk11248)) (.one 11249 Outputs.chunk11249))
    (.fork 11250 (.one 11250 Outputs.chunk11250) (.one 11251 Outputs.chunk11251)))) (.fork 12940 (.fork 12936
    (.fork 11253 (.fork 11252 (.one 11252 Outputs.chunk11252) (.one 11253 Outputs.chunk11253)) (.one 12936
    Outputs.chunk12936)) (.fork 12939 (.one 12939 Outputs.chunk12939) (.one 12940 Outputs.chunk12940))) (.fork 12943
    (.fork 12942 (.fork 12941 (.one 12941 Outputs.chunk12941) (.one 12942 Outputs.chunk12942)) (.one 12943
    Outputs.chunk12943)) (.fork 12944 (.one 12944 Outputs.chunk12944) (.one 12945 Outputs.chunk12945)))))
    (.fork 12955 (.fork 12950 (.fork 12948 (.fork 12947 (.fork 12946 (.one 12946 Outputs.chunk12946) (.one 12947
    Outputs.chunk12947)) (.one 12948 Outputs.chunk12948)) (.fork 12949 (.one 12949 Outputs.chunk12949) (.one 12950
    Outputs.chunk12950))) (.fork 12953 (.fork 12952 (.fork 12951 (.one 12951 Outputs.chunk12951) (.one 12952
    Outputs.chunk12952)) (.one 12953 Outputs.chunk12953)) (.fork 12954 (.one 12954 Outputs.chunk12954) (.one 12955
    Outputs.chunk12955)))) (.fork 12960 (.fork 12958 (.fork 12957 (.fork 12956 (.one 12956 Outputs.chunk12956)
    (.one 12957 Outputs.chunk12957)) (.one 12958 Outputs.chunk12958)) (.fork 12959 (.one 12959 Outputs.chunk12959)
    (.one 12960 Outputs.chunk12960))) (.fork 12962 (.fork 12961 (.one 12961 Outputs.chunk12961) (.one 12962
    Outputs.chunk12962)) (.fork 12963 (.one 12963 Outputs.chunk12963) (.one 12964 Outputs.chunk12964))))))))
  cstart := ChunkTree.get (.fork 106 (.fork 105 (.fork 104 (.one 104 CopyStarts.chunk00104) (.one 105
    CopyStarts.chunk00105)) (.one 106 CopyStarts.chunk00106)) (.fork 131 (.one 131 CopyStarts.chunk00131) (.one 132
    CopyStarts.chunk00132)))
  copy := ChunkTree.get (.fork 781 (.fork 779 (.fork 778 (.fork 777 (.one 777 Copies.chunk00777) (.one 778
    Copies.chunk00778)) (.one 779 Copies.chunk00779)) (.fork 780 (.one 780 Copies.chunk00780) (.one 781
    Copies.chunk00781))) (.fork 784 (.fork 783 (.fork 782 (.one 782 Copies.chunk00782) (.one 783 Copies.chunk00783))
    (.one 784 Copies.chunk00784)) (.fork 785 (.one 785 Copies.chunk00785) (.one 853 Copies.chunk00853))))
  label := ChunkTree.get (.fork 41 (.one 41 Labels.chunk00041) (.one 42 Labels.chunk00042))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 269312 to 269319. -/
theorem rows000 : run test 269312 8 = true := by decide +kernel
/-- Rows 269320 to 269327. -/
theorem rows001 : run test 269320 8 = true := by decide +kernel
/-- Rows 269328 to 269335. -/
theorem rows002 : run test 269328 8 = true := by decide +kernel
/-- Rows 269336 to 269343. -/
theorem rows003 : run test 269336 8 = true := by decide +kernel
/-- Rows 269344 to 269351. -/
theorem rows004 : run test 269344 8 = true := by decide +kernel
/-- Rows 269352 to 269359. -/
theorem rows005 : run test 269352 8 = true := by decide +kernel
/-- Rows 269360 to 269367. -/
theorem rows006 : run test 269360 8 = true := by decide +kernel
/-- Rows 269368 to 269375. -/
theorem rows007 : run test 269368 8 = true := by decide +kernel
/-- Rows 269376 to 269383. -/
theorem rows008 : run test 269376 8 = true := by decide +kernel
/-- Rows 269384 to 269391. -/
theorem rows009 : run test 269384 8 = true := by decide +kernel
/-- Rows 269392 to 269399. -/
theorem rows010 : run test 269392 8 = true := by decide +kernel
/-- Rows 269400 to 269407. -/
theorem rows011 : run test 269400 8 = true := by decide +kernel
/-- Rows 269408 to 269415. -/
theorem rows012 : run test 269408 8 = true := by decide +kernel
/-- Rows 269416 to 269423. -/
theorem rows013 : run test 269416 8 = true := by decide +kernel
/-- Rows 269424 to 269431. -/
theorem rows014 : run test 269424 8 = true := by decide +kernel
/-- Rows 269432 to 269439. -/
theorem rows015 : run test 269432 8 = true := by decide +kernel
/-- Rows 269440 to 269447. -/
theorem rows016 : run test 269440 8 = true := by decide +kernel
/-- Rows 269448 to 269455. -/
theorem rows017 : run test 269448 8 = true := by decide +kernel
/-- Rows 269456 to 269463. -/
theorem rows018 : run test 269456 8 = true := by decide +kernel
/-- Rows 269464 to 269471. -/
theorem rows019 : run test 269464 8 = true := by decide +kernel
/-- Rows 269472 to 269479. -/
theorem rows020 : run test 269472 8 = true := by decide +kernel
/-- Rows 269480 to 269487. -/
theorem rows021 : run test 269480 8 = true := by decide +kernel
/-- Rows 269488 to 269495. -/
theorem rows022 : run test 269488 8 = true := by decide +kernel
/-- Rows 269496 to 269503. -/
theorem rows023 : run test 269496 8 = true := by decide +kernel
/-- Rows 269504 to 269511. -/
theorem rows024 : run test 269504 8 = true := by decide +kernel
/-- Rows 269512 to 269519. -/
theorem rows025 : run test 269512 8 = true := by decide +kernel
/-- Rows 269520 to 269527. -/
theorem rows026 : run test 269520 8 = true := by decide +kernel
/-- Rows 269528 to 269535. -/
theorem rows027 : run test 269528 8 = true := by decide +kernel
/-- Rows 269536 to 269543. -/
theorem rows028 : run test 269536 8 = true := by decide +kernel
/-- Rows 269544 to 269551. -/
theorem rows029 : run test 269544 8 = true := by decide +kernel
/-- Rows 269552 to 269559. -/
theorem rows030 : run test 269552 8 = true := by decide +kernel
/-- Rows 269560 to 269567. -/
theorem rows031 : run test 269560 8 = true := by decide +kernel
/-- Rows 269568 to 269575. -/
theorem rows032 : run test 269568 8 = true := by decide +kernel
/-- Rows 269576 to 269583. -/
theorem rows033 : run test 269576 8 = true := by decide +kernel
/-- Rows 269584 to 269591. -/
theorem rows034 : run test 269584 8 = true := by decide +kernel
/-- Rows 269592 to 269599. -/
theorem rows035 : run test 269592 8 = true := by decide +kernel
/-- Rows 269600 to 269607. -/
theorem rows036 : run test 269600 8 = true := by decide +kernel
/-- Rows 269608 to 269615. -/
theorem rows037 : run test 269608 8 = true := by decide +kernel
/-- Rows 269616 to 269623. -/
theorem rows038 : run test 269616 8 = true := by decide +kernel
/-- Rows 269624 to 269631. -/
theorem rows039 : run test 269624 8 = true := by decide +kernel
/-- Rows 269632 to 269639. -/
theorem rows040 : run test 269632 8 = true := by decide +kernel
/-- Rows 269640 to 269647. -/
theorem rows041 : run test 269640 8 = true := by decide +kernel
/-- Rows 269648 to 269655. -/
theorem rows042 : run test 269648 8 = true := by decide +kernel
/-- Rows 269656 to 269663. -/
theorem rows043 : run test 269656 8 = true := by decide +kernel
/-- Rows 269664 to 269671. -/
theorem rows044 : run test 269664 8 = true := by decide +kernel
/-- Rows 269672 to 269679. -/
theorem rows045 : run test 269672 8 = true := by decide +kernel
/-- Rows 269680 to 269687. -/
theorem rows046 : run test 269680 8 = true := by decide +kernel
/-- Rows 269688 to 269695. -/
theorem rows047 : run test 269688 8 = true := by decide +kernel
/-- Rows 269696 to 269703. -/
theorem rows048 : run test 269696 8 = true := by decide +kernel
/-- Rows 269704 to 269711. -/
theorem rows049 : run test 269704 8 = true := by decide +kernel
/-- Rows 269712 to 269719. -/
theorem rows050 : run test 269712 8 = true := by decide +kernel
/-- Rows 269720 to 269727. -/
theorem rows051 : run test 269720 8 = true := by decide +kernel
/-- Rows 269728 to 269735. -/
theorem rows052 : run test 269728 8 = true := by decide +kernel
/-- Rows 269736 to 269743. -/
theorem rows053 : run test 269736 8 = true := by decide +kernel
/-- Rows 269744 to 269751. -/
theorem rows054 : run test 269744 8 = true := by decide +kernel
/-- Rows 269752 to 269759. -/
theorem rows055 : run test 269752 8 = true := by decide +kernel
/-- Rows 269760 to 269767. -/
theorem rows056 : run test 269760 8 = true := by decide +kernel
/-- Rows 269768 to 269775. -/
theorem rows057 : run test 269768 8 = true := by decide +kernel
/-- Rows 269776 to 269783. -/
theorem rows058 : run test 269776 8 = true := by decide +kernel
/-- Rows 269784 to 269791. -/
theorem rows059 : run test 269784 8 = true := by decide +kernel
/-- Rows 269792 to 269799. -/
theorem rows060 : run test 269792 8 = true := by decide +kernel
/-- Rows 269800 to 269807. -/
theorem rows061 : run test 269800 8 = true := by decide +kernel
/-- Rows 269808 to 269815. -/
theorem rows062 : run test 269808 8 = true := by decide +kernel
/-- Rows 269816 to 269823. -/
theorem rows063 : run test 269816 8 = true := by decide +kernel
/-- Rows 269824 to 269831. -/
theorem rows064 : run test 269824 8 = true := by decide +kernel
/-- Rows 269832 to 269839. -/
theorem rows065 : run test 269832 8 = true := by decide +kernel
/-- Rows 269840 to 269847. -/
theorem rows066 : run test 269840 8 = true := by decide +kernel
/-- Rows 269848 to 269855. -/
theorem rows067 : run test 269848 8 = true := by decide +kernel
/-- Rows 269856 to 269863. -/
theorem rows068 : run test 269856 8 = true := by decide +kernel
/-- Rows 269864 to 269871. -/
theorem rows069 : run test 269864 8 = true := by decide +kernel
/-- Rows 269872 to 269879. -/
theorem rows070 : run test 269872 8 = true := by decide +kernel
/-- Rows 269880 to 269887. -/
theorem rows071 : run test 269880 8 = true := by decide +kernel
/-- Rows 269888 to 269895. -/
theorem rows072 : run test 269888 8 = true := by decide +kernel
/-- Rows 269896 to 269903. -/
theorem rows073 : run test 269896 8 = true := by decide +kernel
/-- Rows 269904 to 269911. -/
theorem rows074 : run test 269904 8 = true := by decide +kernel
/-- Rows 269912 to 269919. -/
theorem rows075 : run test 269912 8 = true := by decide +kernel
/-- Rows 269920 to 269927. -/
theorem rows076 : run test 269920 8 = true := by decide +kernel
/-- Rows 269928 to 269935. -/
theorem rows077 : run test 269928 8 = true := by decide +kernel
/-- Rows 269936 to 269943. -/
theorem rows078 : run test 269936 8 = true := by decide +kernel
/-- Rows 269944 to 269951. -/
theorem rows079 : run test 269944 8 = true := by decide +kernel
/-- Rows 269952 to 269959. -/
theorem rows080 : run test 269952 8 = true := by decide +kernel
/-- Rows 269960 to 269967. -/
theorem rows081 : run test 269960 8 = true := by decide +kernel
/-- Rows 269968 to 269975. -/
theorem rows082 : run test 269968 8 = true := by decide +kernel
/-- Rows 269976 to 269983. -/
theorem rows083 : run test 269976 8 = true := by decide +kernel
/-- Rows 269984 to 269991. -/
theorem rows084 : run test 269984 8 = true := by decide +kernel
/-- Rows 269992 to 269999. -/
theorem rows085 : run test 269992 8 = true := by decide +kernel
/-- Rows 270000 to 270007. -/
theorem rows086 : run test 270000 8 = true := by decide +kernel
/-- Rows 270008 to 270015. -/
theorem rows087 : run test 270008 8 = true := by decide +kernel
/-- Rows 270016 to 270023. -/
theorem rows088 : run test 270016 8 = true := by decide +kernel
/-- Rows 270024 to 270031. -/
theorem rows089 : run test 270024 8 = true := by decide +kernel
/-- Rows 270032 to 270039. -/
theorem rows090 : run test 270032 8 = true := by decide +kernel
/-- Rows 270040 to 270047. -/
theorem rows091 : run test 270040 8 = true := by decide +kernel
/-- Rows 270048 to 270055. -/
theorem rows092 : run test 270048 8 = true := by decide +kernel
/-- Rows 270056 to 270063. -/
theorem rows093 : run test 270056 8 = true := by decide +kernel
/-- Rows 270064 to 270071. -/
theorem rows094 : run test 270064 8 = true := by decide +kernel
/-- Rows 270072 to 270079. -/
theorem rows095 : run test 270072 8 = true := by decide +kernel
/-- Rows 270080 to 270087. -/
theorem rows096 : run test 270080 8 = true := by decide +kernel
/-- Rows 270088 to 270095. -/
theorem rows097 : run test 270088 8 = true := by decide +kernel
/-- Rows 270096 to 270103. -/
theorem rows098 : run test 270096 8 = true := by decide +kernel
/-- Rows 270104 to 270111. -/
theorem rows099 : run test 270104 8 = true := by decide +kernel
/-- Rows 270112 to 270119. -/
theorem rows100 : run test 270112 8 = true := by decide +kernel
/-- Rows 270120 to 270127. -/
theorem rows101 : run test 270120 8 = true := by decide +kernel
/-- Rows 270128 to 270135. -/
theorem rows102 : run test 270128 8 = true := by decide +kernel
/-- Rows 270136 to 270143. -/
theorem rows103 : run test 270136 8 = true := by decide +kernel
/-- Rows 270144 to 270151. -/
theorem rows104 : run test 270144 8 = true := by decide +kernel
/-- Rows 270152 to 270159. -/
theorem rows105 : run test 270152 8 = true := by decide +kernel
/-- Rows 270160 to 270167. -/
theorem rows106 : run test 270160 8 = true := by decide +kernel
/-- Rows 270168 to 270175. -/
theorem rows107 : run test 270168 8 = true := by decide +kernel
/-- Rows 270176 to 270183. -/
theorem rows108 : run test 270176 8 = true := by decide +kernel
/-- Rows 270184 to 270191. -/
theorem rows109 : run test 270184 8 = true := by decide +kernel
/-- Rows 270192 to 270199. -/
theorem rows110 : run test 270192 8 = true := by decide +kernel
/-- Rows 270200 to 270207. -/
theorem rows111 : run test 270200 8 = true := by decide +kernel
/-- Rows 270208 to 270215. -/
theorem rows112 : run test 270208 8 = true := by decide +kernel
/-- Rows 270216 to 270223. -/
theorem rows113 : run test 270216 8 = true := by decide +kernel
/-- Rows 270224 to 270231. -/
theorem rows114 : run test 270224 8 = true := by decide +kernel
/-- Rows 270232 to 270239. -/
theorem rows115 : run test 270232 8 = true := by decide +kernel
/-- Rows 270240 to 270247. -/
theorem rows116 : run test 270240 8 = true := by decide +kernel
/-- Rows 270248 to 270255. -/
theorem rows117 : run test 270248 8 = true := by decide +kernel
/-- Rows 270256 to 270263. -/
theorem rows118 : run test 270256 8 = true := by decide +kernel
/-- Rows 270264 to 270271. -/
theorem rows119 : run test 270264 8 = true := by decide +kernel
/-- Rows 270272 to 270279. -/
theorem rows120 : run test 270272 8 = true := by decide +kernel
/-- Rows 270280 to 270287. -/
theorem rows121 : run test 270280 8 = true := by decide +kernel
/-- Rows 270288 to 270295. -/
theorem rows122 : run test 270288 8 = true := by decide +kernel
/-- Rows 270296 to 270303. -/
theorem rows123 : run test 270296 8 = true := by decide +kernel
/-- Rows 270304 to 270311. -/
theorem rows124 : run test 270304 8 = true := by decide +kernel
/-- Rows 270312 to 270319. -/
theorem rows125 : run test 270312 8 = true := by decide +kernel
/-- Rows 270320 to 270327. -/
theorem rows126 : run test 270320 8 = true := by decide +kernel
/-- Rows 270328 to 270335. -/
theorem rows127 : run test 270328 8 = true := by decide +kernel

/-- Rows 269312 to 269439 pass. -/
theorem upto0016 : Upto test 269312 128 :=
  Upto.nil (p := test) (a := 269312) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 269312 to 269567 pass. -/
theorem upto0032 : Upto test 269312 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 269312 to 269695 pass. -/
theorem upto0048 : Upto test 269312 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 269312 to 269823 pass. -/
theorem upto0064 : Upto test 269312 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 269312 to 269951 pass. -/
theorem upto0080 : Upto test 269312 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 269312 to 270079 pass. -/
theorem upto0096 : Upto test 269312 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 269312 to 270207 pass. -/
theorem upto0112 : Upto test 269312 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 269312 to 270335 pass. -/
theorem rows : Upto test 269312 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part263

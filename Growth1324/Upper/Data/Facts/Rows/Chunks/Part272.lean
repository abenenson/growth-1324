import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part166
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part169

/-! Rows 278528 to 279551 of the row test, window 272 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part272` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part272
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1047,1048,1049,1050,1051,1052,1053,1054,1087,1088,1089,1090,1091],
    [272],[130,131,135,136],[12908,12909,12910,12911,12912,12913,12914,12915,12916,12917,12918,12921,12923,12924,
    12925,12927,12928,12929,12931,12932,12933,12934,12935,12936,12937,12938,12940,12942,12944,12946,12947,12948,12949,
    12953,12954,12955,12956,13155,13156,13157,13158,13159,13160,13161,13162,13163,13164,13165,13166,13167,13168,13169,
    13170,13171,13172,13173,13174,13175,13176,13177,13178,13179,13180,13181,13182,13183,13184,13185,13186,13187,13188,
    13189,13190,13191,13192,13193,13194,13195,13196,13197,13198,13199,13200,13201,13202,13203,13204,13205,13206,13207,
    13208,13209,13210,13211,13212,13213,13214,13215,13216,13217,13218,13219,13220,13221,13222,13223,13224,13225,13226,
    13227,13228,13229,13230,13231,13232,13233,13234,13235,13236],[130,131,136],[850,851,852,853,871,872,873,874,875,
    876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893],[20,21,27,31,33,34,37,39,40,42,43,49,53,
    55,56,60,62,63,65,66,69,71,72,74,76,81,85,87,88,92,94,95,97],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1053 (.fork 1050 (.fork 1048 (.fork 1047 (.one 1047 Edges.chunk01047) (.one 1048
    Edges.chunk01048)) (.fork 1049 (.one 1049 Edges.chunk01049) (.one 1050 Edges.chunk01050))) (.fork 1052
    (.fork 1051 (.one 1051 Edges.chunk01051) (.one 1052 Edges.chunk01052)) (.one 1053 Edges.chunk01053))) (.fork 1088
    (.fork 1087 (.fork 1054 (.one 1054 Edges.chunk01054) (.one 1087 Edges.chunk01087)) (.one 1088 Edges.chunk01088))
    (.fork 1090 (.fork 1089 (.one 1089 Edges.chunk01089) (.one 1090 Edges.chunk01090)) (.one 1091 Edges.chunk01091))))
  gauge := ChunkTree.get (.one 272 Gauges.chunk00272)
  start := ChunkTree.get (.fork 131 (.fork 130 (.one 130 OutputStarts.chunk00130) (.one 131 OutputStarts.chunk00131))
    (.fork 135 (.one 135 OutputStarts.chunk00135) (.one 136 OutputStarts.chunk00136)))
  out := ChunkTree.get (.fork 13177 (.fork 12946 (.fork 12925 (.fork 12915 (.fork 12911 (.fork 12909 (.fork 12908
    (.one 12908 Outputs.chunk12908) (.one 12909 Outputs.chunk12909)) (.fork 12910 (.one 12910 Outputs.chunk12910)
    (.one 12911 Outputs.chunk12911))) (.fork 12913 (.fork 12912 (.one 12912 Outputs.chunk12912) (.one 12913
    Outputs.chunk12913)) (.fork 12914 (.one 12914 Outputs.chunk12914) (.one 12915 Outputs.chunk12915)))) (.fork 12921
    (.fork 12917 (.fork 12916 (.one 12916 Outputs.chunk12916) (.one 12917 Outputs.chunk12917)) (.fork 12918
    (.one 12918 Outputs.chunk12918) (.one 12921 Outputs.chunk12921))) (.fork 12924 (.fork 12923 (.one 12923
    Outputs.chunk12923) (.one 12924 Outputs.chunk12924)) (.one 12925 Outputs.chunk12925)))) (.fork 12935 (.fork 12931
    (.fork 12928 (.fork 12927 (.one 12927 Outputs.chunk12927) (.one 12928 Outputs.chunk12928)) (.fork 12929
    (.one 12929 Outputs.chunk12929) (.one 12931 Outputs.chunk12931))) (.fork 12933 (.fork 12932 (.one 12932
    Outputs.chunk12932) (.one 12933 Outputs.chunk12933)) (.fork 12934 (.one 12934 Outputs.chunk12934) (.one 12935
    Outputs.chunk12935)))) (.fork 12940 (.fork 12937 (.fork 12936 (.one 12936 Outputs.chunk12936) (.one 12937
    Outputs.chunk12937)) (.fork 12938 (.one 12938 Outputs.chunk12938) (.one 12940 Outputs.chunk12940))) (.fork 12944
    (.fork 12942 (.one 12942 Outputs.chunk12942) (.one 12944 Outputs.chunk12944)) (.one 12946 Outputs.chunk12946)))))
    (.fork 13162 (.fork 13155 (.fork 12953 (.fork 12948 (.fork 12947 (.one 12947 Outputs.chunk12947) (.one 12948
    Outputs.chunk12948)) (.fork 12949 (.one 12949 Outputs.chunk12949) (.one 12953 Outputs.chunk12953))) (.fork 12955
    (.fork 12954 (.one 12954 Outputs.chunk12954) (.one 12955 Outputs.chunk12955)) (.fork 12956 (.one 12956
    Outputs.chunk12956) (.one 13155 Outputs.chunk13155)))) (.fork 13159 (.fork 13157 (.fork 13156 (.one 13156
    Outputs.chunk13156) (.one 13157 Outputs.chunk13157)) (.fork 13158 (.one 13158 Outputs.chunk13158) (.one 13159
    Outputs.chunk13159))) (.fork 13161 (.fork 13160 (.one 13160 Outputs.chunk13160) (.one 13161 Outputs.chunk13161))
    (.one 13162 Outputs.chunk13162)))) (.fork 13170 (.fork 13166 (.fork 13164 (.fork 13163 (.one 13163
    Outputs.chunk13163) (.one 13164 Outputs.chunk13164)) (.fork 13165 (.one 13165 Outputs.chunk13165) (.one 13166
    Outputs.chunk13166))) (.fork 13168 (.fork 13167 (.one 13167 Outputs.chunk13167) (.one 13168 Outputs.chunk13168))
    (.fork 13169 (.one 13169 Outputs.chunk13169) (.one 13170 Outputs.chunk13170)))) (.fork 13174 (.fork 13172
    (.fork 13171 (.one 13171 Outputs.chunk13171) (.one 13172 Outputs.chunk13172)) (.fork 13173 (.one 13173
    Outputs.chunk13173) (.one 13174 Outputs.chunk13174))) (.fork 13176 (.fork 13175 (.one 13175 Outputs.chunk13175)
    (.one 13176 Outputs.chunk13176)) (.one 13177 Outputs.chunk13177)))))) (.fork 13207 (.fork 13192 (.fork 13185
    (.fork 13181 (.fork 13179 (.fork 13178 (.one 13178 Outputs.chunk13178) (.one 13179 Outputs.chunk13179))
    (.fork 13180 (.one 13180 Outputs.chunk13180) (.one 13181 Outputs.chunk13181))) (.fork 13183 (.fork 13182
    (.one 13182 Outputs.chunk13182) (.one 13183 Outputs.chunk13183)) (.fork 13184 (.one 13184 Outputs.chunk13184)
    (.one 13185 Outputs.chunk13185)))) (.fork 13189 (.fork 13187 (.fork 13186 (.one 13186 Outputs.chunk13186)
    (.one 13187 Outputs.chunk13187)) (.fork 13188 (.one 13188 Outputs.chunk13188) (.one 13189 Outputs.chunk13189)))
    (.fork 13191 (.fork 13190 (.one 13190 Outputs.chunk13190) (.one 13191 Outputs.chunk13191)) (.one 13192
    Outputs.chunk13192)))) (.fork 13200 (.fork 13196 (.fork 13194 (.fork 13193 (.one 13193 Outputs.chunk13193)
    (.one 13194 Outputs.chunk13194)) (.fork 13195 (.one 13195 Outputs.chunk13195) (.one 13196 Outputs.chunk13196)))
    (.fork 13198 (.fork 13197 (.one 13197 Outputs.chunk13197) (.one 13198 Outputs.chunk13198)) (.fork 13199
    (.one 13199 Outputs.chunk13199) (.one 13200 Outputs.chunk13200)))) (.fork 13204 (.fork 13202 (.fork 13201
    (.one 13201 Outputs.chunk13201) (.one 13202 Outputs.chunk13202)) (.fork 13203 (.one 13203 Outputs.chunk13203)
    (.one 13204 Outputs.chunk13204))) (.fork 13206 (.fork 13205 (.one 13205 Outputs.chunk13205) (.one 13206
    Outputs.chunk13206)) (.one 13207 Outputs.chunk13207))))) (.fork 13222 (.fork 13215 (.fork 13211 (.fork 13209
    (.fork 13208 (.one 13208 Outputs.chunk13208) (.one 13209 Outputs.chunk13209)) (.fork 13210 (.one 13210
    Outputs.chunk13210) (.one 13211 Outputs.chunk13211))) (.fork 13213 (.fork 13212 (.one 13212 Outputs.chunk13212)
    (.one 13213 Outputs.chunk13213)) (.fork 13214 (.one 13214 Outputs.chunk13214) (.one 13215 Outputs.chunk13215))))
    (.fork 13219 (.fork 13217 (.fork 13216 (.one 13216 Outputs.chunk13216) (.one 13217 Outputs.chunk13217))
    (.fork 13218 (.one 13218 Outputs.chunk13218) (.one 13219 Outputs.chunk13219))) (.fork 13221 (.fork 13220
    (.one 13220 Outputs.chunk13220) (.one 13221 Outputs.chunk13221)) (.one 13222 Outputs.chunk13222)))) (.fork 13229
    (.fork 13226 (.fork 13224 (.fork 13223 (.one 13223 Outputs.chunk13223) (.one 13224 Outputs.chunk13224))
    (.fork 13225 (.one 13225 Outputs.chunk13225) (.one 13226 Outputs.chunk13226))) (.fork 13228 (.fork 13227
    (.one 13227 Outputs.chunk13227) (.one 13228 Outputs.chunk13228)) (.one 13229 Outputs.chunk13229))) (.fork 13233
    (.fork 13231 (.fork 13230 (.one 13230 Outputs.chunk13230) (.one 13231 Outputs.chunk13231)) (.fork 13232
    (.one 13232 Outputs.chunk13232) (.one 13233 Outputs.chunk13233))) (.fork 13235 (.fork 13234 (.one 13234
    Outputs.chunk13234) (.one 13235 Outputs.chunk13235)) (.one 13236 Outputs.chunk13236)))))))
  cstart := ChunkTree.get (.fork 131 (.fork 130 (.one 130 CopyStarts.chunk00130) (.one 131 CopyStarts.chunk00131))
    (.one 136 CopyStarts.chunk00136))
  copy := ChunkTree.get (.fork 880 (.fork 873 (.fork 853 (.fork 851 (.fork 850 (.one 850 Copies.chunk00850) (.one 851
    Copies.chunk00851)) (.fork 852 (.one 852 Copies.chunk00852) (.one 853 Copies.chunk00853))) (.fork 872 (.fork 871
    (.one 871 Copies.chunk00871) (.one 872 Copies.chunk00872)) (.one 873 Copies.chunk00873))) (.fork 877 (.fork 875
    (.fork 874 (.one 874 Copies.chunk00874) (.one 875 Copies.chunk00875)) (.fork 876 (.one 876 Copies.chunk00876)
    (.one 877 Copies.chunk00877))) (.fork 879 (.fork 878 (.one 878 Copies.chunk00878) (.one 879 Copies.chunk00879))
    (.one 880 Copies.chunk00880)))) (.fork 887 (.fork 884 (.fork 882 (.fork 881 (.one 881 Copies.chunk00881)
    (.one 882 Copies.chunk00882)) (.fork 883 (.one 883 Copies.chunk00883) (.one 884 Copies.chunk00884))) (.fork 886
    (.fork 885 (.one 885 Copies.chunk00885) (.one 886 Copies.chunk00886)) (.one 887 Copies.chunk00887))) (.fork 890
    (.fork 889 (.fork 888 (.one 888 Copies.chunk00888) (.one 889 Copies.chunk00889)) (.one 890 Copies.chunk00890))
    (.fork 892 (.fork 891 (.one 891 Copies.chunk00891) (.one 892 Copies.chunk00892)) (.one 893 Copies.chunk00893)))))
  label := ChunkTree.get (.fork 62 (.fork 40 (.fork 33 (.fork 27 (.fork 21 (.fork 20 (.one 20 Labels.chunk00020)
    (.one 21 Labels.chunk00021)) (.one 27 Labels.chunk00027)) (.fork 31 (.one 31 Labels.chunk00031) (.one 33
    Labels.chunk00033))) (.fork 37 (.fork 34 (.one 34 Labels.chunk00034) (.one 37 Labels.chunk00037)) (.fork 39
    (.one 39 Labels.chunk00039) (.one 40 Labels.chunk00040)))) (.fork 53 (.fork 43 (.fork 42 (.one 42
    Labels.chunk00042) (.one 43 Labels.chunk00043)) (.fork 49 (.one 49 Labels.chunk00049) (.one 53
    Labels.chunk00053))) (.fork 56 (.fork 55 (.one 55 Labels.chunk00055) (.one 56 Labels.chunk00056)) (.fork 60
    (.one 60 Labels.chunk00060) (.one 62 Labels.chunk00062))))) (.fork 76 (.fork 69 (.fork 65 (.fork 63 (.one 63
    Labels.chunk00063) (.one 65 Labels.chunk00065)) (.fork 66 (.one 66 Labels.chunk00066) (.one 69
    Labels.chunk00069))) (.fork 72 (.fork 71 (.one 71 Labels.chunk00071) (.one 72 Labels.chunk00072)) (.fork 74
    (.one 74 Labels.chunk00074) (.one 76 Labels.chunk00076)))) (.fork 88 (.fork 85 (.fork 81 (.one 81
    Labels.chunk00081) (.one 85 Labels.chunk00085)) (.fork 87 (.one 87 Labels.chunk00087) (.one 88
    Labels.chunk00088))) (.fork 94 (.fork 92 (.one 92 Labels.chunk00092) (.one 94 Labels.chunk00094)) (.fork 95
    (.one 95 Labels.chunk00095) (.one 97 Labels.chunk00097))))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 278528 to 278535. -/
theorem rows000 : run test 278528 8 = true := by decide +kernel
/-- Rows 278536 to 278543. -/
theorem rows001 : run test 278536 8 = true := by decide +kernel
/-- Rows 278544 to 278551. -/
theorem rows002 : run test 278544 8 = true := by decide +kernel
/-- Rows 278552 to 278559. -/
theorem rows003 : run test 278552 8 = true := by decide +kernel
/-- Rows 278560 to 278567. -/
theorem rows004 : run test 278560 8 = true := by decide +kernel
/-- Rows 278568 to 278575. -/
theorem rows005 : run test 278568 8 = true := by decide +kernel
/-- Rows 278576 to 278583. -/
theorem rows006 : run test 278576 8 = true := by decide +kernel
/-- Rows 278584 to 278591. -/
theorem rows007 : run test 278584 8 = true := by decide +kernel
/-- Rows 278592 to 278599. -/
theorem rows008 : run test 278592 8 = true := by decide +kernel
/-- Rows 278600 to 278607. -/
theorem rows009 : run test 278600 8 = true := by decide +kernel
/-- Rows 278608 to 278615. -/
theorem rows010 : run test 278608 8 = true := by decide +kernel
/-- Rows 278616 to 278623. -/
theorem rows011 : run test 278616 8 = true := by decide +kernel
/-- Rows 278624 to 278631. -/
theorem rows012 : run test 278624 8 = true := by decide +kernel
/-- Rows 278632 to 278639. -/
theorem rows013 : run test 278632 8 = true := by decide +kernel
/-- Rows 278640 to 278647. -/
theorem rows014 : run test 278640 8 = true := by decide +kernel
/-- Rows 278648 to 278655. -/
theorem rows015 : run test 278648 8 = true := by decide +kernel
/-- Rows 278656 to 278663. -/
theorem rows016 : run test 278656 8 = true := by decide +kernel
/-- Rows 278664 to 278671. -/
theorem rows017 : run test 278664 8 = true := by decide +kernel
/-- Rows 278672 to 278679. -/
theorem rows018 : run test 278672 8 = true := by decide +kernel
/-- Rows 278680 to 278687. -/
theorem rows019 : run test 278680 8 = true := by decide +kernel
/-- Rows 278688 to 278695. -/
theorem rows020 : run test 278688 8 = true := by decide +kernel
/-- Rows 278696 to 278703. -/
theorem rows021 : run test 278696 8 = true := by decide +kernel
/-- Rows 278704 to 278711. -/
theorem rows022 : run test 278704 8 = true := by decide +kernel
/-- Rows 278712 to 278719. -/
theorem rows023 : run test 278712 8 = true := by decide +kernel
/-- Rows 278720 to 278727. -/
theorem rows024 : run test 278720 8 = true := by decide +kernel
/-- Rows 278728 to 278735. -/
theorem rows025 : run test 278728 8 = true := by decide +kernel
/-- Rows 278736 to 278743. -/
theorem rows026 : run test 278736 8 = true := by decide +kernel
/-- Rows 278744 to 278751. -/
theorem rows027 : run test 278744 8 = true := by decide +kernel
/-- Rows 278752 to 278759. -/
theorem rows028 : run test 278752 8 = true := by decide +kernel
/-- Rows 278760 to 278767. -/
theorem rows029 : run test 278760 8 = true := by decide +kernel
/-- Rows 278768 to 278775. -/
theorem rows030 : run test 278768 8 = true := by decide +kernel
/-- Rows 278776 to 278783. -/
theorem rows031 : run test 278776 8 = true := by decide +kernel
/-- Rows 278784 to 278791. -/
theorem rows032 : run test 278784 8 = true := by decide +kernel
/-- Rows 278792 to 278799. -/
theorem rows033 : run test 278792 8 = true := by decide +kernel
/-- Rows 278800 to 278807. -/
theorem rows034 : run test 278800 8 = true := by decide +kernel
/-- Rows 278808 to 278815. -/
theorem rows035 : run test 278808 8 = true := by decide +kernel
/-- Rows 278816 to 278823. -/
theorem rows036 : run test 278816 8 = true := by decide +kernel
/-- Rows 278824 to 278831. -/
theorem rows037 : run test 278824 8 = true := by decide +kernel
/-- Rows 278832 to 278839. -/
theorem rows038 : run test 278832 8 = true := by decide +kernel
/-- Rows 278840 to 278847. -/
theorem rows039 : run test 278840 8 = true := by decide +kernel
/-- Rows 278848 to 278855. -/
theorem rows040 : run test 278848 8 = true := by decide +kernel
/-- Rows 278856 to 278863. -/
theorem rows041 : run test 278856 8 = true := by decide +kernel
/-- Rows 278864 to 278871. -/
theorem rows042 : run test 278864 8 = true := by decide +kernel
/-- Rows 278872 to 278879. -/
theorem rows043 : run test 278872 8 = true := by decide +kernel
/-- Rows 278880 to 278887. -/
theorem rows044 : run test 278880 8 = true := by decide +kernel
/-- Rows 278888 to 278895. -/
theorem rows045 : run test 278888 8 = true := by decide +kernel
/-- Rows 278896 to 278903. -/
theorem rows046 : run test 278896 8 = true := by decide +kernel
/-- Rows 278904 to 278911. -/
theorem rows047 : run test 278904 8 = true := by decide +kernel
/-- Rows 278912 to 278919. -/
theorem rows048 : run test 278912 8 = true := by decide +kernel
/-- Rows 278920 to 278927. -/
theorem rows049 : run test 278920 8 = true := by decide +kernel
/-- Rows 278928 to 278935. -/
theorem rows050 : run test 278928 8 = true := by decide +kernel
/-- Rows 278936 to 278943. -/
theorem rows051 : run test 278936 8 = true := by decide +kernel
/-- Rows 278944 to 278951. -/
theorem rows052 : run test 278944 8 = true := by decide +kernel
/-- Rows 278952 to 278959. -/
theorem rows053 : run test 278952 8 = true := by decide +kernel
/-- Rows 278960 to 278967. -/
theorem rows054 : run test 278960 8 = true := by decide +kernel
/-- Rows 278968 to 278975. -/
theorem rows055 : run test 278968 8 = true := by decide +kernel
/-- Rows 278976 to 278983. -/
theorem rows056 : run test 278976 8 = true := by decide +kernel
/-- Rows 278984 to 278991. -/
theorem rows057 : run test 278984 8 = true := by decide +kernel
/-- Rows 278992 to 278999. -/
theorem rows058 : run test 278992 8 = true := by decide +kernel
/-- Rows 279000 to 279007. -/
theorem rows059 : run test 279000 8 = true := by decide +kernel
/-- Rows 279008 to 279015. -/
theorem rows060 : run test 279008 8 = true := by decide +kernel
/-- Rows 279016 to 279023. -/
theorem rows061 : run test 279016 8 = true := by decide +kernel
/-- Rows 279024 to 279031. -/
theorem rows062 : run test 279024 8 = true := by decide +kernel
/-- Rows 279032 to 279039. -/
theorem rows063 : run test 279032 8 = true := by decide +kernel
/-- Rows 279040 to 279047. -/
theorem rows064 : run test 279040 8 = true := by decide +kernel
/-- Rows 279048 to 279055. -/
theorem rows065 : run test 279048 8 = true := by decide +kernel
/-- Rows 279056 to 279063. -/
theorem rows066 : run test 279056 8 = true := by decide +kernel
/-- Rows 279064 to 279071. -/
theorem rows067 : run test 279064 8 = true := by decide +kernel
/-- Rows 279072 to 279079. -/
theorem rows068 : run test 279072 8 = true := by decide +kernel
/-- Rows 279080 to 279087. -/
theorem rows069 : run test 279080 8 = true := by decide +kernel
/-- Rows 279088 to 279095. -/
theorem rows070 : run test 279088 8 = true := by decide +kernel
/-- Rows 279096 to 279103. -/
theorem rows071 : run test 279096 8 = true := by decide +kernel
/-- Rows 279104 to 279111. -/
theorem rows072 : run test 279104 8 = true := by decide +kernel
/-- Rows 279112 to 279119. -/
theorem rows073 : run test 279112 8 = true := by decide +kernel
/-- Rows 279120 to 279127. -/
theorem rows074 : run test 279120 8 = true := by decide +kernel
/-- Rows 279128 to 279135. -/
theorem rows075 : run test 279128 8 = true := by decide +kernel
/-- Rows 279136 to 279143. -/
theorem rows076 : run test 279136 8 = true := by decide +kernel
/-- Rows 279144 to 279151. -/
theorem rows077 : run test 279144 8 = true := by decide +kernel
/-- Rows 279152 to 279159. -/
theorem rows078 : run test 279152 8 = true := by decide +kernel
/-- Rows 279160 to 279167. -/
theorem rows079 : run test 279160 8 = true := by decide +kernel
/-- Rows 279168 to 279175. -/
theorem rows080 : run test 279168 8 = true := by decide +kernel
/-- Rows 279176 to 279183. -/
theorem rows081 : run test 279176 8 = true := by decide +kernel
/-- Rows 279184 to 279191. -/
theorem rows082 : run test 279184 8 = true := by decide +kernel
/-- Rows 279192 to 279199. -/
theorem rows083 : run test 279192 8 = true := by decide +kernel
/-- Rows 279200 to 279207. -/
theorem rows084 : run test 279200 8 = true := by decide +kernel
/-- Rows 279208 to 279215. -/
theorem rows085 : run test 279208 8 = true := by decide +kernel
/-- Rows 279216 to 279223. -/
theorem rows086 : run test 279216 8 = true := by decide +kernel
/-- Rows 279224 to 279231. -/
theorem rows087 : run test 279224 8 = true := by decide +kernel
/-- Rows 279232 to 279239. -/
theorem rows088 : run test 279232 8 = true := by decide +kernel
/-- Rows 279240 to 279247. -/
theorem rows089 : run test 279240 8 = true := by decide +kernel
/-- Rows 279248 to 279255. -/
theorem rows090 : run test 279248 8 = true := by decide +kernel
/-- Rows 279256 to 279263. -/
theorem rows091 : run test 279256 8 = true := by decide +kernel
/-- Rows 279264 to 279271. -/
theorem rows092 : run test 279264 8 = true := by decide +kernel
/-- Rows 279272 to 279279. -/
theorem rows093 : run test 279272 8 = true := by decide +kernel
/-- Rows 279280 to 279287. -/
theorem rows094 : run test 279280 8 = true := by decide +kernel
/-- Rows 279288 to 279295. -/
theorem rows095 : run test 279288 8 = true := by decide +kernel
/-- Rows 279296 to 279303. -/
theorem rows096 : run test 279296 8 = true := by decide +kernel
/-- Rows 279304 to 279311. -/
theorem rows097 : run test 279304 8 = true := by decide +kernel
/-- Rows 279312 to 279319. -/
theorem rows098 : run test 279312 8 = true := by decide +kernel
/-- Rows 279320 to 279327. -/
theorem rows099 : run test 279320 8 = true := by decide +kernel
/-- Rows 279328 to 279335. -/
theorem rows100 : run test 279328 8 = true := by decide +kernel
/-- Rows 279336 to 279343. -/
theorem rows101 : run test 279336 8 = true := by decide +kernel
/-- Rows 279344 to 279351. -/
theorem rows102 : run test 279344 8 = true := by decide +kernel
/-- Rows 279352 to 279359. -/
theorem rows103 : run test 279352 8 = true := by decide +kernel
/-- Rows 279360 to 279367. -/
theorem rows104 : run test 279360 8 = true := by decide +kernel
/-- Rows 279368 to 279375. -/
theorem rows105 : run test 279368 8 = true := by decide +kernel
/-- Rows 279376 to 279383. -/
theorem rows106 : run test 279376 8 = true := by decide +kernel
/-- Rows 279384 to 279391. -/
theorem rows107 : run test 279384 8 = true := by decide +kernel
/-- Rows 279392 to 279399. -/
theorem rows108 : run test 279392 8 = true := by decide +kernel
/-- Rows 279400 to 279407. -/
theorem rows109 : run test 279400 8 = true := by decide +kernel
/-- Rows 279408 to 279415. -/
theorem rows110 : run test 279408 8 = true := by decide +kernel
/-- Rows 279416 to 279423. -/
theorem rows111 : run test 279416 8 = true := by decide +kernel
/-- Rows 279424 to 279431. -/
theorem rows112 : run test 279424 8 = true := by decide +kernel
/-- Rows 279432 to 279439. -/
theorem rows113 : run test 279432 8 = true := by decide +kernel
/-- Rows 279440 to 279447. -/
theorem rows114 : run test 279440 8 = true := by decide +kernel
/-- Rows 279448 to 279455. -/
theorem rows115 : run test 279448 8 = true := by decide +kernel
/-- Rows 279456 to 279463. -/
theorem rows116 : run test 279456 8 = true := by decide +kernel
/-- Rows 279464 to 279471. -/
theorem rows117 : run test 279464 8 = true := by decide +kernel
/-- Rows 279472 to 279479. -/
theorem rows118 : run test 279472 8 = true := by decide +kernel
/-- Rows 279480 to 279487. -/
theorem rows119 : run test 279480 8 = true := by decide +kernel
/-- Rows 279488 to 279495. -/
theorem rows120 : run test 279488 8 = true := by decide +kernel
/-- Rows 279496 to 279503. -/
theorem rows121 : run test 279496 8 = true := by decide +kernel
/-- Rows 279504 to 279511. -/
theorem rows122 : run test 279504 8 = true := by decide +kernel
/-- Rows 279512 to 279519. -/
theorem rows123 : run test 279512 8 = true := by decide +kernel
/-- Rows 279520 to 279527. -/
theorem rows124 : run test 279520 8 = true := by decide +kernel
/-- Rows 279528 to 279535. -/
theorem rows125 : run test 279528 8 = true := by decide +kernel
/-- Rows 279536 to 279543. -/
theorem rows126 : run test 279536 8 = true := by decide +kernel
/-- Rows 279544 to 279551. -/
theorem rows127 : run test 279544 8 = true := by decide +kernel

/-- Rows 278528 to 278655 pass. -/
theorem upto0016 : Upto test 278528 128 :=
  Upto.nil (p := test) (a := 278528) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 278528 to 278783 pass. -/
theorem upto0032 : Upto test 278528 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 278528 to 278911 pass. -/
theorem upto0048 : Upto test 278528 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 278528 to 279039 pass. -/
theorem upto0064 : Upto test 278528 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 278528 to 279167 pass. -/
theorem upto0080 : Upto test 278528 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 278528 to 279295 pass. -/
theorem upto0096 : Upto test 278528 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 278528 to 279423 pass. -/
theorem upto0112 : Upto test 278528 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 278528 to 279551 pass. -/
theorem rows : Upto test 278528 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part272

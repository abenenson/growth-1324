import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part165
import Growth1324.Upper.Data.Rows.Outputs.Part181
import Growth1324.Upper.Data.Rows.Outputs.Part182
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191
import Growth1324.Upper.Data.Rows.Outputs.Part193
import Growth1324.Upper.Data.Rows.Outputs.Part194

/-! Rows 349184 to 350207 of the row test, window 341 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part341` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part341
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[909,911,912,914,921,922,925,959,960,1046,1205,1206,1207,1208,1209,
    1212,1213,1220,1318,1319,1320,1321,1322,1325,1326,1333,1363,1364,1365,1366,1367],[341],[113,114,115,119,120,130,
    150,151,152,164,165,166,170,171],[11807,11815,11836,11837,11845,11853,11875,11930,11938,11947,11955,11985,12247,
    12255,12263,12264,12272,12280,12889,12897,12898,14161,14162,14163,14165,14166,14167,14169,14170,14171,14173,14176,
    14178,14182,14183,14184,14185,14188,14204,14206,14207,14208,14211,14212,14213,14249,14250,14251,14252,14878,14880,
    14882,14884,14887,14889,14891,14894,14896,14900,14902,14922,14924,14926,14928,14930,14967,14969,15127,15128,15129,
    15130,15131,15132,15133,15134,15135,15136,15137,15138,15139,15140,15141,15142,15143,15144],[113,114,115,119,120,
    130,150,151,152,170,171],[809,810,811,812,813,814,815,816,817,818,819,820,830,831,832,833,849,850,995,996,997,998,
    999,1002,1003,1005],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1212 (.fork 959 (.fork 914 (.fork 911 (.fork 909 (.one 909 Edges.chunk00909) (.one 911
    Edges.chunk00911)) (.fork 912 (.one 912 Edges.chunk00912) (.one 914 Edges.chunk00914))) (.fork 922 (.fork 921
    (.one 921 Edges.chunk00921) (.one 922 Edges.chunk00922)) (.fork 925 (.one 925 Edges.chunk00925) (.one 959
    Edges.chunk00959)))) (.fork 1206 (.fork 1046 (.fork 960 (.one 960 Edges.chunk00960) (.one 1046 Edges.chunk01046))
    (.fork 1205 (.one 1205 Edges.chunk01205) (.one 1206 Edges.chunk01206))) (.fork 1208 (.fork 1207 (.one 1207
    Edges.chunk01207) (.one 1208 Edges.chunk01208)) (.fork 1209 (.one 1209 Edges.chunk01209) (.one 1212
    Edges.chunk01212))))) (.fork 1325 (.fork 1319 (.fork 1220 (.fork 1213 (.one 1213 Edges.chunk01213) (.one 1220
    Edges.chunk01220)) (.fork 1318 (.one 1318 Edges.chunk01318) (.one 1319 Edges.chunk01319))) (.fork 1321
    (.fork 1320 (.one 1320 Edges.chunk01320) (.one 1321 Edges.chunk01321)) (.fork 1322 (.one 1322 Edges.chunk01322)
    (.one 1325 Edges.chunk01325)))) (.fork 1364 (.fork 1333 (.fork 1326 (.one 1326 Edges.chunk01326) (.one 1333
    Edges.chunk01333)) (.fork 1363 (.one 1363 Edges.chunk01363) (.one 1364 Edges.chunk01364))) (.fork 1366
    (.fork 1365 (.one 1365 Edges.chunk01365) (.one 1366 Edges.chunk01366)) (.one 1367 Edges.chunk01367)))))
  gauge := ChunkTree.get (.one 341 Gauges.chunk00341)
  start := ChunkTree.get (.fork 150 (.fork 119 (.fork 114 (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 114
    OutputStarts.chunk00114)) (.fork 115 (.one 115 OutputStarts.chunk00115) (.one 119 OutputStarts.chunk00119)))
    (.fork 130 (.fork 120 (.one 120 OutputStarts.chunk00120) (.one 130 OutputStarts.chunk00130)) (.one 150
    OutputStarts.chunk00150))) (.fork 165 (.fork 152 (.fork 151 (.one 151 OutputStarts.chunk00151) (.one 152
    OutputStarts.chunk00152)) (.fork 164 (.one 164 OutputStarts.chunk00164) (.one 165 OutputStarts.chunk00165)))
    (.fork 170 (.fork 166 (.one 166 OutputStarts.chunk00166) (.one 170 OutputStarts.chunk00170)) (.one 171
    OutputStarts.chunk00171))))
  out := ChunkTree.get (.fork 14211 (.fork 14161 (.fork 11955 (.fork 11853 (.fork 11836 (.fork 11815 (.fork 11807
    (.one 11807 Outputs.chunk11807) (.one 11815 Outputs.chunk11815)) (.one 11836 Outputs.chunk11836)) (.fork 11845
    (.fork 11837 (.one 11837 Outputs.chunk11837) (.one 11845 Outputs.chunk11845)) (.one 11853 Outputs.chunk11853)))
    (.fork 11938 (.fork 11930 (.fork 11875 (.one 11875 Outputs.chunk11875) (.one 11930 Outputs.chunk11930))
    (.one 11938 Outputs.chunk11938)) (.fork 11947 (.one 11947 Outputs.chunk11947) (.one 11955 Outputs.chunk11955))))
    (.fork 12272 (.fork 12255 (.fork 12247 (.fork 11985 (.one 11985 Outputs.chunk11985) (.one 12247
    Outputs.chunk12247)) (.one 12255 Outputs.chunk12255)) (.fork 12264 (.fork 12263 (.one 12263 Outputs.chunk12263)
    (.one 12264 Outputs.chunk12264)) (.one 12272 Outputs.chunk12272))) (.fork 12897 (.fork 12889 (.fork 12280
    (.one 12280 Outputs.chunk12280) (.one 12889 Outputs.chunk12889)) (.one 12897 Outputs.chunk12897)) (.fork 12898
    (.one 12898 Outputs.chunk12898) (.one 14161 Outputs.chunk14161))))) (.fork 14178 (.fork 14169 (.fork 14165
    (.fork 14163 (.fork 14162 (.one 14162 Outputs.chunk14162) (.one 14163 Outputs.chunk14163)) (.one 14165
    Outputs.chunk14165)) (.fork 14167 (.fork 14166 (.one 14166 Outputs.chunk14166) (.one 14167 Outputs.chunk14167))
    (.one 14169 Outputs.chunk14169))) (.fork 14173 (.fork 14171 (.fork 14170 (.one 14170 Outputs.chunk14170)
    (.one 14171 Outputs.chunk14171)) (.one 14173 Outputs.chunk14173)) (.fork 14176 (.one 14176 Outputs.chunk14176)
    (.one 14178 Outputs.chunk14178)))) (.fork 14188 (.fork 14184 (.fork 14183 (.fork 14182 (.one 14182
    Outputs.chunk14182) (.one 14183 Outputs.chunk14183)) (.one 14184 Outputs.chunk14184)) (.fork 14185 (.one 14185
    Outputs.chunk14185) (.one 14188 Outputs.chunk14188))) (.fork 14207 (.fork 14206 (.fork 14204 (.one 14204
    Outputs.chunk14204) (.one 14206 Outputs.chunk14206)) (.one 14207 Outputs.chunk14207)) (.fork 14208 (.one 14208
    Outputs.chunk14208) (.one 14211 Outputs.chunk14211)))))) (.fork 14928 (.fork 14887 (.fork 14252 (.fork 14249
    (.fork 14213 (.fork 14212 (.one 14212 Outputs.chunk14212) (.one 14213 Outputs.chunk14213)) (.one 14249
    Outputs.chunk14249)) (.fork 14251 (.fork 14250 (.one 14250 Outputs.chunk14250) (.one 14251 Outputs.chunk14251))
    (.one 14252 Outputs.chunk14252))) (.fork 14882 (.fork 14880 (.fork 14878 (.one 14878 Outputs.chunk14878)
    (.one 14880 Outputs.chunk14880)) (.one 14882 Outputs.chunk14882)) (.fork 14884 (.one 14884 Outputs.chunk14884)
    (.one 14887 Outputs.chunk14887)))) (.fork 14900 (.fork 14894 (.fork 14891 (.fork 14889 (.one 14889
    Outputs.chunk14889) (.one 14891 Outputs.chunk14891)) (.one 14894 Outputs.chunk14894)) (.fork 14896 (.one 14896
    Outputs.chunk14896) (.one 14900 Outputs.chunk14900))) (.fork 14924 (.fork 14922 (.fork 14902 (.one 14902
    Outputs.chunk14902) (.one 14922 Outputs.chunk14922)) (.one 14924 Outputs.chunk14924)) (.fork 14926 (.one 14926
    Outputs.chunk14926) (.one 14928 Outputs.chunk14928))))) (.fork 15134 (.fork 15129 (.fork 14969 (.fork 14967
    (.fork 14930 (.one 14930 Outputs.chunk14930) (.one 14967 Outputs.chunk14967)) (.one 14969 Outputs.chunk14969))
    (.fork 15128 (.fork 15127 (.one 15127 Outputs.chunk15127) (.one 15128 Outputs.chunk15128)) (.one 15129
    Outputs.chunk15129))) (.fork 15132 (.fork 15131 (.fork 15130 (.one 15130 Outputs.chunk15130) (.one 15131
    Outputs.chunk15131)) (.one 15132 Outputs.chunk15132)) (.fork 15133 (.one 15133 Outputs.chunk15133) (.one 15134
    Outputs.chunk15134)))) (.fork 15139 (.fork 15137 (.fork 15136 (.fork 15135 (.one 15135 Outputs.chunk15135)
    (.one 15136 Outputs.chunk15136)) (.one 15137 Outputs.chunk15137)) (.fork 15138 (.one 15138 Outputs.chunk15138)
    (.one 15139 Outputs.chunk15139))) (.fork 15142 (.fork 15141 (.fork 15140 (.one 15140 Outputs.chunk15140)
    (.one 15141 Outputs.chunk15141)) (.one 15142 Outputs.chunk15142)) (.fork 15143 (.one 15143 Outputs.chunk15143)
    (.one 15144 Outputs.chunk15144)))))))
  cstart := ChunkTree.get (.fork 130 (.fork 115 (.fork 114 (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 114
    CopyStarts.chunk00114)) (.one 115 CopyStarts.chunk00115)) (.fork 120 (.fork 119 (.one 119 CopyStarts.chunk00119)
    (.one 120 CopyStarts.chunk00120)) (.one 130 CopyStarts.chunk00130))) (.fork 152 (.fork 151 (.fork 150 (.one 150
    CopyStarts.chunk00150) (.one 151 CopyStarts.chunk00151)) (.one 152 CopyStarts.chunk00152)) (.fork 170 (.one 170
    CopyStarts.chunk00170) (.one 171 CopyStarts.chunk00171))))
  copy := ChunkTree.get (.fork 830 (.fork 815 (.fork 812 (.fork 810 (.fork 809 (.one 809 Copies.chunk00809) (.one 810
    Copies.chunk00810)) (.fork 811 (.one 811 Copies.chunk00811) (.one 812 Copies.chunk00812))) (.fork 814 (.fork 813
    (.one 813 Copies.chunk00813) (.one 814 Copies.chunk00814)) (.one 815 Copies.chunk00815))) (.fork 818 (.fork 817
    (.fork 816 (.one 816 Copies.chunk00816) (.one 817 Copies.chunk00817)) (.one 818 Copies.chunk00818)) (.fork 820
    (.fork 819 (.one 819 Copies.chunk00819) (.one 820 Copies.chunk00820)) (.one 830 Copies.chunk00830)))) (.fork 996
    (.fork 849 (.fork 832 (.fork 831 (.one 831 Copies.chunk00831) (.one 832 Copies.chunk00832)) (.fork 833 (.one 833
    Copies.chunk00833) (.one 849 Copies.chunk00849))) (.fork 995 (.fork 850 (.one 850 Copies.chunk00850) (.one 995
    Copies.chunk00995)) (.one 996 Copies.chunk00996))) (.fork 999 (.fork 998 (.fork 997 (.one 997 Copies.chunk00997)
    (.one 998 Copies.chunk00998)) (.one 999 Copies.chunk00999)) (.fork 1003 (.fork 1002 (.one 1002 Copies.chunk01002)
    (.one 1003 Copies.chunk01003)) (.one 1005 Copies.chunk01005)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 349184 to 349191. -/
theorem rows000 : run test 349184 8 = true := by decide +kernel
/-- Rows 349192 to 349199. -/
theorem rows001 : run test 349192 8 = true := by decide +kernel
/-- Rows 349200 to 349207. -/
theorem rows002 : run test 349200 8 = true := by decide +kernel
/-- Rows 349208 to 349215. -/
theorem rows003 : run test 349208 8 = true := by decide +kernel
/-- Rows 349216 to 349223. -/
theorem rows004 : run test 349216 8 = true := by decide +kernel
/-- Rows 349224 to 349231. -/
theorem rows005 : run test 349224 8 = true := by decide +kernel
/-- Rows 349232 to 349239. -/
theorem rows006 : run test 349232 8 = true := by decide +kernel
/-- Rows 349240 to 349247. -/
theorem rows007 : run test 349240 8 = true := by decide +kernel
/-- Rows 349248 to 349255. -/
theorem rows008 : run test 349248 8 = true := by decide +kernel
/-- Rows 349256 to 349263. -/
theorem rows009 : run test 349256 8 = true := by decide +kernel
/-- Rows 349264 to 349271. -/
theorem rows010 : run test 349264 8 = true := by decide +kernel
/-- Rows 349272 to 349279. -/
theorem rows011 : run test 349272 8 = true := by decide +kernel
/-- Rows 349280 to 349287. -/
theorem rows012 : run test 349280 8 = true := by decide +kernel
/-- Rows 349288 to 349295. -/
theorem rows013 : run test 349288 8 = true := by decide +kernel
/-- Rows 349296 to 349303. -/
theorem rows014 : run test 349296 8 = true := by decide +kernel
/-- Rows 349304 to 349311. -/
theorem rows015 : run test 349304 8 = true := by decide +kernel
/-- Rows 349312 to 349319. -/
theorem rows016 : run test 349312 8 = true := by decide +kernel
/-- Rows 349320 to 349327. -/
theorem rows017 : run test 349320 8 = true := by decide +kernel
/-- Rows 349328 to 349335. -/
theorem rows018 : run test 349328 8 = true := by decide +kernel
/-- Rows 349336 to 349343. -/
theorem rows019 : run test 349336 8 = true := by decide +kernel
/-- Rows 349344 to 349351. -/
theorem rows020 : run test 349344 8 = true := by decide +kernel
/-- Rows 349352 to 349359. -/
theorem rows021 : run test 349352 8 = true := by decide +kernel
/-- Rows 349360 to 349367. -/
theorem rows022 : run test 349360 8 = true := by decide +kernel
/-- Rows 349368 to 349375. -/
theorem rows023 : run test 349368 8 = true := by decide +kernel
/-- Rows 349376 to 349383. -/
theorem rows024 : run test 349376 8 = true := by decide +kernel
/-- Rows 349384 to 349391. -/
theorem rows025 : run test 349384 8 = true := by decide +kernel
/-- Rows 349392 to 349399. -/
theorem rows026 : run test 349392 8 = true := by decide +kernel
/-- Rows 349400 to 349407. -/
theorem rows027 : run test 349400 8 = true := by decide +kernel
/-- Rows 349408 to 349415. -/
theorem rows028 : run test 349408 8 = true := by decide +kernel
/-- Rows 349416 to 349423. -/
theorem rows029 : run test 349416 8 = true := by decide +kernel
/-- Rows 349424 to 349431. -/
theorem rows030 : run test 349424 8 = true := by decide +kernel
/-- Rows 349432 to 349439. -/
theorem rows031 : run test 349432 8 = true := by decide +kernel
/-- Rows 349440 to 349447. -/
theorem rows032 : run test 349440 8 = true := by decide +kernel
/-- Rows 349448 to 349455. -/
theorem rows033 : run test 349448 8 = true := by decide +kernel
/-- Rows 349456 to 349463. -/
theorem rows034 : run test 349456 8 = true := by decide +kernel
/-- Rows 349464 to 349471. -/
theorem rows035 : run test 349464 8 = true := by decide +kernel
/-- Rows 349472 to 349479. -/
theorem rows036 : run test 349472 8 = true := by decide +kernel
/-- Rows 349480 to 349487. -/
theorem rows037 : run test 349480 8 = true := by decide +kernel
/-- Rows 349488 to 349495. -/
theorem rows038 : run test 349488 8 = true := by decide +kernel
/-- Rows 349496 to 349503. -/
theorem rows039 : run test 349496 8 = true := by decide +kernel
/-- Rows 349504 to 349511. -/
theorem rows040 : run test 349504 8 = true := by decide +kernel
/-- Rows 349512 to 349519. -/
theorem rows041 : run test 349512 8 = true := by decide +kernel
/-- Rows 349520 to 349527. -/
theorem rows042 : run test 349520 8 = true := by decide +kernel
/-- Rows 349528 to 349535. -/
theorem rows043 : run test 349528 8 = true := by decide +kernel
/-- Rows 349536 to 349543. -/
theorem rows044 : run test 349536 8 = true := by decide +kernel
/-- Rows 349544 to 349551. -/
theorem rows045 : run test 349544 8 = true := by decide +kernel
/-- Rows 349552 to 349559. -/
theorem rows046 : run test 349552 8 = true := by decide +kernel
/-- Rows 349560 to 349567. -/
theorem rows047 : run test 349560 8 = true := by decide +kernel
/-- Rows 349568 to 349575. -/
theorem rows048 : run test 349568 8 = true := by decide +kernel
/-- Rows 349576 to 349583. -/
theorem rows049 : run test 349576 8 = true := by decide +kernel
/-- Rows 349584 to 349591. -/
theorem rows050 : run test 349584 8 = true := by decide +kernel
/-- Rows 349592 to 349599. -/
theorem rows051 : run test 349592 8 = true := by decide +kernel
/-- Rows 349600 to 349607. -/
theorem rows052 : run test 349600 8 = true := by decide +kernel
/-- Rows 349608 to 349615. -/
theorem rows053 : run test 349608 8 = true := by decide +kernel
/-- Rows 349616 to 349623. -/
theorem rows054 : run test 349616 8 = true := by decide +kernel
/-- Rows 349624 to 349631. -/
theorem rows055 : run test 349624 8 = true := by decide +kernel
/-- Rows 349632 to 349639. -/
theorem rows056 : run test 349632 8 = true := by decide +kernel
/-- Rows 349640 to 349647. -/
theorem rows057 : run test 349640 8 = true := by decide +kernel
/-- Rows 349648 to 349655. -/
theorem rows058 : run test 349648 8 = true := by decide +kernel
/-- Rows 349656 to 349663. -/
theorem rows059 : run test 349656 8 = true := by decide +kernel
/-- Rows 349664 to 349671. -/
theorem rows060 : run test 349664 8 = true := by decide +kernel
/-- Rows 349672 to 349679. -/
theorem rows061 : run test 349672 8 = true := by decide +kernel
/-- Rows 349680 to 349687. -/
theorem rows062 : run test 349680 8 = true := by decide +kernel
/-- Rows 349688 to 349695. -/
theorem rows063 : run test 349688 8 = true := by decide +kernel
/-- Rows 349696 to 349703. -/
theorem rows064 : run test 349696 8 = true := by decide +kernel
/-- Rows 349704 to 349711. -/
theorem rows065 : run test 349704 8 = true := by decide +kernel
/-- Rows 349712 to 349719. -/
theorem rows066 : run test 349712 8 = true := by decide +kernel
/-- Rows 349720 to 349727. -/
theorem rows067 : run test 349720 8 = true := by decide +kernel
/-- Rows 349728 to 349735. -/
theorem rows068 : run test 349728 8 = true := by decide +kernel
/-- Rows 349736 to 349743. -/
theorem rows069 : run test 349736 8 = true := by decide +kernel
/-- Rows 349744 to 349751. -/
theorem rows070 : run test 349744 8 = true := by decide +kernel
/-- Rows 349752 to 349759. -/
theorem rows071 : run test 349752 8 = true := by decide +kernel
/-- Rows 349760 to 349767. -/
theorem rows072 : run test 349760 8 = true := by decide +kernel
/-- Rows 349768 to 349775. -/
theorem rows073 : run test 349768 8 = true := by decide +kernel
/-- Rows 349776 to 349783. -/
theorem rows074 : run test 349776 8 = true := by decide +kernel
/-- Rows 349784 to 349791. -/
theorem rows075 : run test 349784 8 = true := by decide +kernel
/-- Rows 349792 to 349799. -/
theorem rows076 : run test 349792 8 = true := by decide +kernel
/-- Rows 349800 to 349807. -/
theorem rows077 : run test 349800 8 = true := by decide +kernel
/-- Rows 349808 to 349815. -/
theorem rows078 : run test 349808 8 = true := by decide +kernel
/-- Rows 349816 to 349823. -/
theorem rows079 : run test 349816 8 = true := by decide +kernel
/-- Rows 349824 to 349831. -/
theorem rows080 : run test 349824 8 = true := by decide +kernel
/-- Rows 349832 to 349839. -/
theorem rows081 : run test 349832 8 = true := by decide +kernel
/-- Rows 349840 to 349847. -/
theorem rows082 : run test 349840 8 = true := by decide +kernel
/-- Rows 349848 to 349855. -/
theorem rows083 : run test 349848 8 = true := by decide +kernel
/-- Rows 349856 to 349863. -/
theorem rows084 : run test 349856 8 = true := by decide +kernel
/-- Rows 349864 to 349871. -/
theorem rows085 : run test 349864 8 = true := by decide +kernel
/-- Rows 349872 to 349879. -/
theorem rows086 : run test 349872 8 = true := by decide +kernel
/-- Rows 349880 to 349887. -/
theorem rows087 : run test 349880 8 = true := by decide +kernel
/-- Rows 349888 to 349895. -/
theorem rows088 : run test 349888 8 = true := by decide +kernel
/-- Rows 349896 to 349903. -/
theorem rows089 : run test 349896 8 = true := by decide +kernel
/-- Rows 349904 to 349911. -/
theorem rows090 : run test 349904 8 = true := by decide +kernel
/-- Rows 349912 to 349919. -/
theorem rows091 : run test 349912 8 = true := by decide +kernel
/-- Rows 349920 to 349927. -/
theorem rows092 : run test 349920 8 = true := by decide +kernel
/-- Rows 349928 to 349935. -/
theorem rows093 : run test 349928 8 = true := by decide +kernel
/-- Rows 349936 to 349943. -/
theorem rows094 : run test 349936 8 = true := by decide +kernel
/-- Rows 349944 to 349951. -/
theorem rows095 : run test 349944 8 = true := by decide +kernel
/-- Rows 349952 to 349959. -/
theorem rows096 : run test 349952 8 = true := by decide +kernel
/-- Rows 349960 to 349967. -/
theorem rows097 : run test 349960 8 = true := by decide +kernel
/-- Rows 349968 to 349975. -/
theorem rows098 : run test 349968 8 = true := by decide +kernel
/-- Rows 349976 to 349983. -/
theorem rows099 : run test 349976 8 = true := by decide +kernel
/-- Rows 349984 to 349991. -/
theorem rows100 : run test 349984 8 = true := by decide +kernel
/-- Rows 349992 to 349999. -/
theorem rows101 : run test 349992 8 = true := by decide +kernel
/-- Rows 350000 to 350007. -/
theorem rows102 : run test 350000 8 = true := by decide +kernel
/-- Rows 350008 to 350015. -/
theorem rows103 : run test 350008 8 = true := by decide +kernel
/-- Rows 350016 to 350023. -/
theorem rows104 : run test 350016 8 = true := by decide +kernel
/-- Rows 350024 to 350031. -/
theorem rows105 : run test 350024 8 = true := by decide +kernel
/-- Rows 350032 to 350039. -/
theorem rows106 : run test 350032 8 = true := by decide +kernel
/-- Rows 350040 to 350047. -/
theorem rows107 : run test 350040 8 = true := by decide +kernel
/-- Rows 350048 to 350055. -/
theorem rows108 : run test 350048 8 = true := by decide +kernel
/-- Rows 350056 to 350063. -/
theorem rows109 : run test 350056 8 = true := by decide +kernel
/-- Rows 350064 to 350071. -/
theorem rows110 : run test 350064 8 = true := by decide +kernel
/-- Rows 350072 to 350079. -/
theorem rows111 : run test 350072 8 = true := by decide +kernel
/-- Rows 350080 to 350087. -/
theorem rows112 : run test 350080 8 = true := by decide +kernel
/-- Rows 350088 to 350095. -/
theorem rows113 : run test 350088 8 = true := by decide +kernel
/-- Rows 350096 to 350103. -/
theorem rows114 : run test 350096 8 = true := by decide +kernel
/-- Rows 350104 to 350111. -/
theorem rows115 : run test 350104 8 = true := by decide +kernel
/-- Rows 350112 to 350119. -/
theorem rows116 : run test 350112 8 = true := by decide +kernel
/-- Rows 350120 to 350127. -/
theorem rows117 : run test 350120 8 = true := by decide +kernel
/-- Rows 350128 to 350135. -/
theorem rows118 : run test 350128 8 = true := by decide +kernel
/-- Rows 350136 to 350143. -/
theorem rows119 : run test 350136 8 = true := by decide +kernel
/-- Rows 350144 to 350151. -/
theorem rows120 : run test 350144 8 = true := by decide +kernel
/-- Rows 350152 to 350159. -/
theorem rows121 : run test 350152 8 = true := by decide +kernel
/-- Rows 350160 to 350167. -/
theorem rows122 : run test 350160 8 = true := by decide +kernel
/-- Rows 350168 to 350175. -/
theorem rows123 : run test 350168 8 = true := by decide +kernel
/-- Rows 350176 to 350183. -/
theorem rows124 : run test 350176 8 = true := by decide +kernel
/-- Rows 350184 to 350191. -/
theorem rows125 : run test 350184 8 = true := by decide +kernel
/-- Rows 350192 to 350199. -/
theorem rows126 : run test 350192 8 = true := by decide +kernel
/-- Rows 350200 to 350207. -/
theorem rows127 : run test 350200 8 = true := by decide +kernel

/-- Rows 349184 to 349311 pass. -/
theorem upto0016 : Upto test 349184 128 :=
  Upto.nil (p := test) (a := 349184) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 349184 to 349439 pass. -/
theorem upto0032 : Upto test 349184 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 349184 to 349567 pass. -/
theorem upto0048 : Upto test 349184 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 349184 to 349695 pass. -/
theorem upto0064 : Upto test 349184 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 349184 to 349823 pass. -/
theorem upto0080 : Upto test 349184 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 349184 to 349951 pass. -/
theorem upto0096 : Upto test 349184 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 349184 to 350079 pass. -/
theorem upto0112 : Upto test 349184 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 349184 to 350207 pass. -/
theorem rows : Upto test 349184 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part341

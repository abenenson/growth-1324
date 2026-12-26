import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part002
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part011
import Growth1324.Upper.Data.Rows.Outputs.Part012
import Growth1324.Upper.Data.Rows.Outputs.Part029

/-! Rows 21504 to 22527 of the row test, window 21 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part021` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part021
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[5,6,22,23,27,30,83,84,85,86,87],[21],[0,2,3,10,11],[177,178,179,180,
    181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,720,721,722,723,724,725,726,727,728,729,730,731,732,
    733,734,735,736,737,738,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,971,978,985,2282,
    2283,2284,2285,2286,2287,2288,2289,2290,2291,2292,2293,2294,2295,2296,2297,2298,2299,2300,2301],[10,11],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 30 (.fork 22 (.fork 6 (.fork 5 (.one 5 Edges.chunk00005) (.one 6 Edges.chunk00006))
    (.one 22 Edges.chunk00022)) (.fork 27 (.fork 23 (.one 23 Edges.chunk00023) (.one 27 Edges.chunk00027)) (.one 30
    Edges.chunk00030))) (.fork 85 (.fork 84 (.fork 83 (.one 83 Edges.chunk00083) (.one 84 Edges.chunk00084)) (.one 85
    Edges.chunk00085)) (.fork 86 (.one 86 Edges.chunk00086) (.one 87 Edges.chunk00087))))
  gauge := ChunkTree.get (.one 21 Gauges.chunk00021)
  start := ChunkTree.get (.fork 3 (.fork 2 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 2
    OutputStarts.chunk00002)) (.one 3 OutputStarts.chunk00003)) (.fork 10 (.one 10 OutputStarts.chunk00010) (.one 11
    OutputStarts.chunk00011)))
  out := ChunkTree.get (.fork 867 (.fork 720 (.fork 186 (.fork 181 (.fork 179 (.fork 178 (.fork 177 (.one 177
    Outputs.chunk00177) (.one 178 Outputs.chunk00178)) (.one 179 Outputs.chunk00179)) (.fork 180 (.one 180
    Outputs.chunk00180) (.one 181 Outputs.chunk00181))) (.fork 184 (.fork 183 (.fork 182 (.one 182
    Outputs.chunk00182) (.one 183 Outputs.chunk00183)) (.one 184 Outputs.chunk00184)) (.fork 185 (.one 185
    Outputs.chunk00185) (.one 186 Outputs.chunk00186)))) (.fork 191 (.fork 189 (.fork 188 (.fork 187 (.one 187
    Outputs.chunk00187) (.one 188 Outputs.chunk00188)) (.one 189 Outputs.chunk00189)) (.fork 190 (.one 190
    Outputs.chunk00190) (.one 191 Outputs.chunk00191))) (.fork 194 (.fork 193 (.fork 192 (.one 192
    Outputs.chunk00192) (.one 193 Outputs.chunk00193)) (.one 194 Outputs.chunk00194)) (.fork 195 (.one 195
    Outputs.chunk00195) (.one 720 Outputs.chunk00720))))) (.fork 730 (.fork 725 (.fork 723 (.fork 722 (.fork 721
    (.one 721 Outputs.chunk00721) (.one 722 Outputs.chunk00722)) (.one 723 Outputs.chunk00723)) (.fork 724 (.one 724
    Outputs.chunk00724) (.one 725 Outputs.chunk00725))) (.fork 728 (.fork 727 (.fork 726 (.one 726
    Outputs.chunk00726) (.one 727 Outputs.chunk00727)) (.one 728 Outputs.chunk00728)) (.fork 729 (.one 729
    Outputs.chunk00729) (.one 730 Outputs.chunk00730)))) (.fork 735 (.fork 733 (.fork 732 (.fork 731 (.one 731
    Outputs.chunk00731) (.one 732 Outputs.chunk00732)) (.one 733 Outputs.chunk00733)) (.fork 734 (.one 734
    Outputs.chunk00734) (.one 735 Outputs.chunk00735))) (.fork 738 (.fork 737 (.fork 736 (.one 736
    Outputs.chunk00736) (.one 737 Outputs.chunk00737)) (.one 738 Outputs.chunk00738)) (.fork 866 (.one 866
    Outputs.chunk00866) (.one 867 Outputs.chunk00867)))))) (.fork 2282 (.fork 877 (.fork 872 (.fork 870 (.fork 869
    (.fork 868 (.one 868 Outputs.chunk00868) (.one 869 Outputs.chunk00869)) (.one 870 Outputs.chunk00870)) (.fork 871
    (.one 871 Outputs.chunk00871) (.one 872 Outputs.chunk00872))) (.fork 875 (.fork 874 (.fork 873 (.one 873
    Outputs.chunk00873) (.one 874 Outputs.chunk00874)) (.one 875 Outputs.chunk00875)) (.fork 876 (.one 876
    Outputs.chunk00876) (.one 877 Outputs.chunk00877)))) (.fork 882 (.fork 880 (.fork 879 (.fork 878 (.one 878
    Outputs.chunk00878) (.one 879 Outputs.chunk00879)) (.one 880 Outputs.chunk00880)) (.fork 881 (.one 881
    Outputs.chunk00881) (.one 882 Outputs.chunk00882))) (.fork 978 (.fork 971 (.fork 883 (.one 883
    Outputs.chunk00883) (.one 971 Outputs.chunk00971)) (.one 978 Outputs.chunk00978)) (.fork 985 (.one 985
    Outputs.chunk00985) (.one 2282 Outputs.chunk02282))))) (.fork 2292 (.fork 2287 (.fork 2285 (.fork 2284
    (.fork 2283 (.one 2283 Outputs.chunk02283) (.one 2284 Outputs.chunk02284)) (.one 2285 Outputs.chunk02285))
    (.fork 2286 (.one 2286 Outputs.chunk02286) (.one 2287 Outputs.chunk02287))) (.fork 2290 (.fork 2289 (.fork 2288
    (.one 2288 Outputs.chunk02288) (.one 2289 Outputs.chunk02289)) (.one 2290 Outputs.chunk02290)) (.fork 2291
    (.one 2291 Outputs.chunk02291) (.one 2292 Outputs.chunk02292)))) (.fork 2297 (.fork 2295 (.fork 2294 (.fork 2293
    (.one 2293 Outputs.chunk02293) (.one 2294 Outputs.chunk02294)) (.one 2295 Outputs.chunk02295)) (.fork 2296
    (.one 2296 Outputs.chunk02296) (.one 2297 Outputs.chunk02297))) (.fork 2299 (.fork 2298 (.one 2298
    Outputs.chunk02298) (.one 2299 Outputs.chunk02299)) (.fork 2300 (.one 2300 Outputs.chunk02300) (.one 2301
    Outputs.chunk02301)))))))
  cstart := ChunkTree.get (.fork 10 (.one 10 CopyStarts.chunk00010) (.one 11 CopyStarts.chunk00011))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 21504 to 21511. -/
theorem rows000 : run test 21504 8 = true := by decide +kernel
/-- Rows 21512 to 21519. -/
theorem rows001 : run test 21512 8 = true := by decide +kernel
/-- Rows 21520 to 21527. -/
theorem rows002 : run test 21520 8 = true := by decide +kernel
/-- Rows 21528 to 21535. -/
theorem rows003 : run test 21528 8 = true := by decide +kernel
/-- Rows 21536 to 21543. -/
theorem rows004 : run test 21536 8 = true := by decide +kernel
/-- Rows 21544 to 21551. -/
theorem rows005 : run test 21544 8 = true := by decide +kernel
/-- Rows 21552 to 21559. -/
theorem rows006 : run test 21552 8 = true := by decide +kernel
/-- Rows 21560 to 21567. -/
theorem rows007 : run test 21560 8 = true := by decide +kernel
/-- Rows 21568 to 21575. -/
theorem rows008 : run test 21568 8 = true := by decide +kernel
/-- Rows 21576 to 21583. -/
theorem rows009 : run test 21576 8 = true := by decide +kernel
/-- Rows 21584 to 21591. -/
theorem rows010 : run test 21584 8 = true := by decide +kernel
/-- Rows 21592 to 21599. -/
theorem rows011 : run test 21592 8 = true := by decide +kernel
/-- Rows 21600 to 21607. -/
theorem rows012 : run test 21600 8 = true := by decide +kernel
/-- Rows 21608 to 21615. -/
theorem rows013 : run test 21608 8 = true := by decide +kernel
/-- Rows 21616 to 21623. -/
theorem rows014 : run test 21616 8 = true := by decide +kernel
/-- Rows 21624 to 21631. -/
theorem rows015 : run test 21624 8 = true := by decide +kernel
/-- Rows 21632 to 21639. -/
theorem rows016 : run test 21632 8 = true := by decide +kernel
/-- Rows 21640 to 21647. -/
theorem rows017 : run test 21640 8 = true := by decide +kernel
/-- Rows 21648 to 21655. -/
theorem rows018 : run test 21648 8 = true := by decide +kernel
/-- Rows 21656 to 21663. -/
theorem rows019 : run test 21656 8 = true := by decide +kernel
/-- Rows 21664 to 21671. -/
theorem rows020 : run test 21664 8 = true := by decide +kernel
/-- Rows 21672 to 21679. -/
theorem rows021 : run test 21672 8 = true := by decide +kernel
/-- Rows 21680 to 21687. -/
theorem rows022 : run test 21680 8 = true := by decide +kernel
/-- Rows 21688 to 21695. -/
theorem rows023 : run test 21688 8 = true := by decide +kernel
/-- Rows 21696 to 21703. -/
theorem rows024 : run test 21696 8 = true := by decide +kernel
/-- Rows 21704 to 21711. -/
theorem rows025 : run test 21704 8 = true := by decide +kernel
/-- Rows 21712 to 21719. -/
theorem rows026 : run test 21712 8 = true := by decide +kernel
/-- Rows 21720 to 21727. -/
theorem rows027 : run test 21720 8 = true := by decide +kernel
/-- Rows 21728 to 21735. -/
theorem rows028 : run test 21728 8 = true := by decide +kernel
/-- Rows 21736 to 21743. -/
theorem rows029 : run test 21736 8 = true := by decide +kernel
/-- Rows 21744 to 21751. -/
theorem rows030 : run test 21744 8 = true := by decide +kernel
/-- Rows 21752 to 21759. -/
theorem rows031 : run test 21752 8 = true := by decide +kernel
/-- Rows 21760 to 21767. -/
theorem rows032 : run test 21760 8 = true := by decide +kernel
/-- Rows 21768 to 21775. -/
theorem rows033 : run test 21768 8 = true := by decide +kernel
/-- Rows 21776 to 21783. -/
theorem rows034 : run test 21776 8 = true := by decide +kernel
/-- Rows 21784 to 21791. -/
theorem rows035 : run test 21784 8 = true := by decide +kernel
/-- Rows 21792 to 21799. -/
theorem rows036 : run test 21792 8 = true := by decide +kernel
/-- Rows 21800 to 21807. -/
theorem rows037 : run test 21800 8 = true := by decide +kernel
/-- Rows 21808 to 21815. -/
theorem rows038 : run test 21808 8 = true := by decide +kernel
/-- Rows 21816 to 21823. -/
theorem rows039 : run test 21816 8 = true := by decide +kernel
/-- Rows 21824 to 21831. -/
theorem rows040 : run test 21824 8 = true := by decide +kernel
/-- Rows 21832 to 21839. -/
theorem rows041 : run test 21832 8 = true := by decide +kernel
/-- Rows 21840 to 21847. -/
theorem rows042 : run test 21840 8 = true := by decide +kernel
/-- Rows 21848 to 21855. -/
theorem rows043 : run test 21848 8 = true := by decide +kernel
/-- Rows 21856 to 21863. -/
theorem rows044 : run test 21856 8 = true := by decide +kernel
/-- Rows 21864 to 21871. -/
theorem rows045 : run test 21864 8 = true := by decide +kernel
/-- Rows 21872 to 21879. -/
theorem rows046 : run test 21872 8 = true := by decide +kernel
/-- Rows 21880 to 21887. -/
theorem rows047 : run test 21880 8 = true := by decide +kernel
/-- Rows 21888 to 21895. -/
theorem rows048 : run test 21888 8 = true := by decide +kernel
/-- Rows 21896 to 21903. -/
theorem rows049 : run test 21896 8 = true := by decide +kernel
/-- Rows 21904 to 21911. -/
theorem rows050 : run test 21904 8 = true := by decide +kernel
/-- Rows 21912 to 21919. -/
theorem rows051 : run test 21912 8 = true := by decide +kernel
/-- Rows 21920 to 21927. -/
theorem rows052 : run test 21920 8 = true := by decide +kernel
/-- Rows 21928 to 21935. -/
theorem rows053 : run test 21928 8 = true := by decide +kernel
/-- Rows 21936 to 21943. -/
theorem rows054 : run test 21936 8 = true := by decide +kernel
/-- Rows 21944 to 21951. -/
theorem rows055 : run test 21944 8 = true := by decide +kernel
/-- Rows 21952 to 21959. -/
theorem rows056 : run test 21952 8 = true := by decide +kernel
/-- Rows 21960 to 21967. -/
theorem rows057 : run test 21960 8 = true := by decide +kernel
/-- Rows 21968 to 21975. -/
theorem rows058 : run test 21968 8 = true := by decide +kernel
/-- Rows 21976 to 21983. -/
theorem rows059 : run test 21976 8 = true := by decide +kernel
/-- Rows 21984 to 21991. -/
theorem rows060 : run test 21984 8 = true := by decide +kernel
/-- Rows 21992 to 21999. -/
theorem rows061 : run test 21992 8 = true := by decide +kernel
/-- Rows 22000 to 22007. -/
theorem rows062 : run test 22000 8 = true := by decide +kernel
/-- Rows 22008 to 22015. -/
theorem rows063 : run test 22008 8 = true := by decide +kernel
/-- Rows 22016 to 22023. -/
theorem rows064 : run test 22016 8 = true := by decide +kernel
/-- Rows 22024 to 22031. -/
theorem rows065 : run test 22024 8 = true := by decide +kernel
/-- Rows 22032 to 22039. -/
theorem rows066 : run test 22032 8 = true := by decide +kernel
/-- Rows 22040 to 22047. -/
theorem rows067 : run test 22040 8 = true := by decide +kernel
/-- Rows 22048 to 22055. -/
theorem rows068 : run test 22048 8 = true := by decide +kernel
/-- Rows 22056 to 22063. -/
theorem rows069 : run test 22056 8 = true := by decide +kernel
/-- Rows 22064 to 22071. -/
theorem rows070 : run test 22064 8 = true := by decide +kernel
/-- Rows 22072 to 22079. -/
theorem rows071 : run test 22072 8 = true := by decide +kernel
/-- Rows 22080 to 22087. -/
theorem rows072 : run test 22080 8 = true := by decide +kernel
/-- Rows 22088 to 22095. -/
theorem rows073 : run test 22088 8 = true := by decide +kernel
/-- Rows 22096 to 22103. -/
theorem rows074 : run test 22096 8 = true := by decide +kernel
/-- Rows 22104 to 22111. -/
theorem rows075 : run test 22104 8 = true := by decide +kernel
/-- Rows 22112 to 22119. -/
theorem rows076 : run test 22112 8 = true := by decide +kernel
/-- Rows 22120 to 22127. -/
theorem rows077 : run test 22120 8 = true := by decide +kernel
/-- Rows 22128 to 22135. -/
theorem rows078 : run test 22128 8 = true := by decide +kernel
/-- Rows 22136 to 22143. -/
theorem rows079 : run test 22136 8 = true := by decide +kernel
/-- Rows 22144 to 22151. -/
theorem rows080 : run test 22144 8 = true := by decide +kernel
/-- Rows 22152 to 22159. -/
theorem rows081 : run test 22152 8 = true := by decide +kernel
/-- Rows 22160 to 22167. -/
theorem rows082 : run test 22160 8 = true := by decide +kernel
/-- Rows 22168 to 22175. -/
theorem rows083 : run test 22168 8 = true := by decide +kernel
/-- Rows 22176 to 22183. -/
theorem rows084 : run test 22176 8 = true := by decide +kernel
/-- Rows 22184 to 22191. -/
theorem rows085 : run test 22184 8 = true := by decide +kernel
/-- Rows 22192 to 22199. -/
theorem rows086 : run test 22192 8 = true := by decide +kernel
/-- Rows 22200 to 22207. -/
theorem rows087 : run test 22200 8 = true := by decide +kernel
/-- Rows 22208 to 22215. -/
theorem rows088 : run test 22208 8 = true := by decide +kernel
/-- Rows 22216 to 22223. -/
theorem rows089 : run test 22216 8 = true := by decide +kernel
/-- Rows 22224 to 22231. -/
theorem rows090 : run test 22224 8 = true := by decide +kernel
/-- Rows 22232 to 22239. -/
theorem rows091 : run test 22232 8 = true := by decide +kernel
/-- Rows 22240 to 22247. -/
theorem rows092 : run test 22240 8 = true := by decide +kernel
/-- Rows 22248 to 22255. -/
theorem rows093 : run test 22248 8 = true := by decide +kernel
/-- Rows 22256 to 22263. -/
theorem rows094 : run test 22256 8 = true := by decide +kernel
/-- Rows 22264 to 22271. -/
theorem rows095 : run test 22264 8 = true := by decide +kernel
/-- Rows 22272 to 22279. -/
theorem rows096 : run test 22272 8 = true := by decide +kernel
/-- Rows 22280 to 22287. -/
theorem rows097 : run test 22280 8 = true := by decide +kernel
/-- Rows 22288 to 22295. -/
theorem rows098 : run test 22288 8 = true := by decide +kernel
/-- Rows 22296 to 22303. -/
theorem rows099 : run test 22296 8 = true := by decide +kernel
/-- Rows 22304 to 22311. -/
theorem rows100 : run test 22304 8 = true := by decide +kernel
/-- Rows 22312 to 22319. -/
theorem rows101 : run test 22312 8 = true := by decide +kernel
/-- Rows 22320 to 22327. -/
theorem rows102 : run test 22320 8 = true := by decide +kernel
/-- Rows 22328 to 22335. -/
theorem rows103 : run test 22328 8 = true := by decide +kernel
/-- Rows 22336 to 22343. -/
theorem rows104 : run test 22336 8 = true := by decide +kernel
/-- Rows 22344 to 22351. -/
theorem rows105 : run test 22344 8 = true := by decide +kernel
/-- Rows 22352 to 22359. -/
theorem rows106 : run test 22352 8 = true := by decide +kernel
/-- Rows 22360 to 22367. -/
theorem rows107 : run test 22360 8 = true := by decide +kernel
/-- Rows 22368 to 22375. -/
theorem rows108 : run test 22368 8 = true := by decide +kernel
/-- Rows 22376 to 22383. -/
theorem rows109 : run test 22376 8 = true := by decide +kernel
/-- Rows 22384 to 22391. -/
theorem rows110 : run test 22384 8 = true := by decide +kernel
/-- Rows 22392 to 22399. -/
theorem rows111 : run test 22392 8 = true := by decide +kernel
/-- Rows 22400 to 22407. -/
theorem rows112 : run test 22400 8 = true := by decide +kernel
/-- Rows 22408 to 22415. -/
theorem rows113 : run test 22408 8 = true := by decide +kernel
/-- Rows 22416 to 22423. -/
theorem rows114 : run test 22416 8 = true := by decide +kernel
/-- Rows 22424 to 22431. -/
theorem rows115 : run test 22424 8 = true := by decide +kernel
/-- Rows 22432 to 22439. -/
theorem rows116 : run test 22432 8 = true := by decide +kernel
/-- Rows 22440 to 22447. -/
theorem rows117 : run test 22440 8 = true := by decide +kernel
/-- Rows 22448 to 22455. -/
theorem rows118 : run test 22448 8 = true := by decide +kernel
/-- Rows 22456 to 22463. -/
theorem rows119 : run test 22456 8 = true := by decide +kernel
/-- Rows 22464 to 22471. -/
theorem rows120 : run test 22464 8 = true := by decide +kernel
/-- Rows 22472 to 22479. -/
theorem rows121 : run test 22472 8 = true := by decide +kernel
/-- Rows 22480 to 22487. -/
theorem rows122 : run test 22480 8 = true := by decide +kernel
/-- Rows 22488 to 22495. -/
theorem rows123 : run test 22488 8 = true := by decide +kernel
/-- Rows 22496 to 22503. -/
theorem rows124 : run test 22496 8 = true := by decide +kernel
/-- Rows 22504 to 22511. -/
theorem rows125 : run test 22504 8 = true := by decide +kernel
/-- Rows 22512 to 22519. -/
theorem rows126 : run test 22512 8 = true := by decide +kernel
/-- Rows 22520 to 22527. -/
theorem rows127 : run test 22520 8 = true := by decide +kernel

/-- Rows 21504 to 21631 pass. -/
theorem upto0016 : Upto test 21504 128 :=
  Upto.nil (p := test) (a := 21504) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 21504 to 21759 pass. -/
theorem upto0032 : Upto test 21504 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 21504 to 21887 pass. -/
theorem upto0048 : Upto test 21504 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 21504 to 22015 pass. -/
theorem upto0064 : Upto test 21504 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 21504 to 22143 pass. -/
theorem upto0080 : Upto test 21504 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 21504 to 22271 pass. -/
theorem upto0096 : Upto test 21504 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 21504 to 22399 pass. -/
theorem upto0112 : Upto test 21504 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 21504 to 22527 pass. -/
theorem rows : Upto test 21504 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part021

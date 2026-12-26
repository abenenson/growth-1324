import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part144
import Growth1324.Upper.Data.Rows.Outputs.Part146
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part194
import Growth1324.Upper.Data.Rows.Outputs.Part199
import Growth1324.Upper.Data.Rows.Outputs.Part201
import Growth1324.Upper.Data.Rows.Outputs.Part204
import Growth1324.Upper.Data.Rows.Outputs.Part205

/-! Rows 381952 to 382975 of the row test, window 373 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part373` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part373
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[850,851,853,854,856,858,866,867,869,870,872,879,904,905,906,908,909,
    911,912,914,921,922,925,927,935,959,960,1042,1043,1044,1045,1046,1091,1092,1094,1095,1369,1370,1371,1372,1416,
    1417,1418,1419,1420,1422,1423,1425,1446,1447,1492,1493,1494,1495],[373],[107,108,114,115,119,171,177,178,180,186,
    187],[11307,11308,11456,11854,11964,12002,12255,12256,15149,15150,15151,15156,15158,15178,15531,15532,15533,15534,
    15535,15536,15537,15538,15539,15540,15541,15542,15543,15544,15545,15546,15547,15548,15549,15550,15551,15552,15553,
    15554,15555,15568,15569,15570,15571,15572,15580,15581,15582,15583,15696,15697,15698,15699,15700,15701,15702,15703,
    15704,15705,15988,15989,15990,15991,15992,15993,15994,15995,15996,15997,15998,15999,16000,16001,16002,16003,
    16004],[106,107,108,109,113,114,115,116,119,120,130,136,171,186,187],[782,783,784,785,786,787,788,789,790,791,792,
    793,794,795,796,797,798,799,802,803,804,805,806,807,808,809,810,811,812,813,814,816,817,818,819,820,821,822,823,
    825,826,830,831,832,833,841,842,843,844,845,846,847,848,849,850,888,889,890,891,892,893,894,895,896,897,898,899,
    1078,1079,1080,1081,1082,1083,1084,1085,1086,1087,1088,1089,1090],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 960 (.fork 905 (.fork 866 (.fork 854 (.fork 851 (.fork 850 (.one 850 Edges.chunk00850)
    (.one 851 Edges.chunk00851)) (.fork 853 (.one 853 Edges.chunk00853) (.one 854 Edges.chunk00854))) (.fork 858
    (.fork 856 (.one 856 Edges.chunk00856) (.one 858 Edges.chunk00858)) (.one 866 Edges.chunk00866))) (.fork 872
    (.fork 869 (.fork 867 (.one 867 Edges.chunk00867) (.one 869 Edges.chunk00869)) (.fork 870 (.one 870
    Edges.chunk00870) (.one 872 Edges.chunk00872))) (.fork 904 (.fork 879 (.one 879 Edges.chunk00879) (.one 904
    Edges.chunk00904)) (.one 905 Edges.chunk00905)))) (.fork 921 (.fork 911 (.fork 908 (.fork 906 (.one 906
    Edges.chunk00906) (.one 908 Edges.chunk00908)) (.fork 909 (.one 909 Edges.chunk00909) (.one 911
    Edges.chunk00911))) (.fork 914 (.fork 912 (.one 912 Edges.chunk00912) (.one 914 Edges.chunk00914)) (.one 921
    Edges.chunk00921))) (.fork 927 (.fork 925 (.fork 922 (.one 922 Edges.chunk00922) (.one 925 Edges.chunk00925))
    (.one 927 Edges.chunk00927)) (.fork 959 (.fork 935 (.one 935 Edges.chunk00935) (.one 959 Edges.chunk00959))
    (.one 960 Edges.chunk00960))))) (.fork 1416 (.fork 1092 (.fork 1045 (.fork 1043 (.fork 1042 (.one 1042
    Edges.chunk01042) (.one 1043 Edges.chunk01043)) (.fork 1044 (.one 1044 Edges.chunk01044) (.one 1045
    Edges.chunk01045))) (.fork 1091 (.fork 1046 (.one 1046 Edges.chunk01046) (.one 1091 Edges.chunk01091)) (.one 1092
    Edges.chunk01092))) (.fork 1370 (.fork 1095 (.fork 1094 (.one 1094 Edges.chunk01094) (.one 1095
    Edges.chunk01095)) (.fork 1369 (.one 1369 Edges.chunk01369) (.one 1370 Edges.chunk01370))) (.fork 1372
    (.fork 1371 (.one 1371 Edges.chunk01371) (.one 1372 Edges.chunk01372)) (.one 1416 Edges.chunk01416))))
    (.fork 1425 (.fork 1420 (.fork 1418 (.fork 1417 (.one 1417 Edges.chunk01417) (.one 1418 Edges.chunk01418))
    (.fork 1419 (.one 1419 Edges.chunk01419) (.one 1420 Edges.chunk01420))) (.fork 1423 (.fork 1422 (.one 1422
    Edges.chunk01422) (.one 1423 Edges.chunk01423)) (.one 1425 Edges.chunk01425))) (.fork 1492 (.fork 1447
    (.fork 1446 (.one 1446 Edges.chunk01446) (.one 1447 Edges.chunk01447)) (.one 1492 Edges.chunk01492)) (.fork 1494
    (.fork 1493 (.one 1493 Edges.chunk01493) (.one 1494 Edges.chunk01494)) (.one 1495 Edges.chunk01495))))))
  gauge := ChunkTree.get (.one 373 Gauges.chunk00373)
  start := ChunkTree.get (.fork 171 (.fork 114 (.fork 108 (.fork 107 (.one 107 OutputStarts.chunk00107) (.one 108
    OutputStarts.chunk00108)) (.one 114 OutputStarts.chunk00114)) (.fork 119 (.fork 115 (.one 115
    OutputStarts.chunk00115) (.one 119 OutputStarts.chunk00119)) (.one 171 OutputStarts.chunk00171))) (.fork 180
    (.fork 178 (.fork 177 (.one 177 OutputStarts.chunk00177) (.one 178 OutputStarts.chunk00178)) (.one 180
    OutputStarts.chunk00180)) (.fork 186 (.one 186 OutputStarts.chunk00186) (.one 187 OutputStarts.chunk00187))))
  out := ChunkTree.get (.fork 15554 (.fork 15535 (.fork 15150 (.fork 11964 (.fork 11456 (.fork 11308 (.fork 11307
    (.one 11307 Outputs.chunk11307) (.one 11308 Outputs.chunk11308)) (.one 11456 Outputs.chunk11456)) (.fork 11854
    (.one 11854 Outputs.chunk11854) (.one 11964 Outputs.chunk11964))) (.fork 12256 (.fork 12255 (.fork 12002
    (.one 12002 Outputs.chunk12002) (.one 12255 Outputs.chunk12255)) (.one 12256 Outputs.chunk12256)) (.fork 15149
    (.one 15149 Outputs.chunk15149) (.one 15150 Outputs.chunk15150)))) (.fork 15531 (.fork 15158 (.fork 15156
    (.fork 15151 (.one 15151 Outputs.chunk15151) (.one 15156 Outputs.chunk15156)) (.one 15158 Outputs.chunk15158))
    (.fork 15178 (.one 15178 Outputs.chunk15178) (.one 15531 Outputs.chunk15531))) (.fork 15533 (.fork 15532
    (.one 15532 Outputs.chunk15532) (.one 15533 Outputs.chunk15533)) (.fork 15534 (.one 15534 Outputs.chunk15534)
    (.one 15535 Outputs.chunk15535))))) (.fork 15545 (.fork 15540 (.fork 15538 (.fork 15537 (.fork 15536 (.one 15536
    Outputs.chunk15536) (.one 15537 Outputs.chunk15537)) (.one 15538 Outputs.chunk15538)) (.fork 15539 (.one 15539
    Outputs.chunk15539) (.one 15540 Outputs.chunk15540))) (.fork 15543 (.fork 15542 (.fork 15541 (.one 15541
    Outputs.chunk15541) (.one 15542 Outputs.chunk15542)) (.one 15543 Outputs.chunk15543)) (.fork 15544 (.one 15544
    Outputs.chunk15544) (.one 15545 Outputs.chunk15545)))) (.fork 15550 (.fork 15548 (.fork 15547 (.fork 15546
    (.one 15546 Outputs.chunk15546) (.one 15547 Outputs.chunk15547)) (.one 15548 Outputs.chunk15548)) (.fork 15549
    (.one 15549 Outputs.chunk15549) (.one 15550 Outputs.chunk15550))) (.fork 15552 (.fork 15551 (.one 15551
    Outputs.chunk15551) (.one 15552 Outputs.chunk15552)) (.fork 15553 (.one 15553 Outputs.chunk15553) (.one 15554
    Outputs.chunk15554)))))) (.fork 15704 (.fork 15583 (.fork 15571 (.fork 15569 (.fork 15568 (.fork 15555
    (.one 15555 Outputs.chunk15555) (.one 15568 Outputs.chunk15568)) (.one 15569 Outputs.chunk15569)) (.fork 15570
    (.one 15570 Outputs.chunk15570) (.one 15571 Outputs.chunk15571))) (.fork 15581 (.fork 15580 (.fork 15572
    (.one 15572 Outputs.chunk15572) (.one 15580 Outputs.chunk15580)) (.one 15581 Outputs.chunk15581)) (.fork 15582
    (.one 15582 Outputs.chunk15582) (.one 15583 Outputs.chunk15583)))) (.fork 15700 (.fork 15698 (.fork 15697
    (.fork 15696 (.one 15696 Outputs.chunk15696) (.one 15697 Outputs.chunk15697)) (.one 15698 Outputs.chunk15698))
    (.fork 15699 (.one 15699 Outputs.chunk15699) (.one 15700 Outputs.chunk15700))) (.fork 15702 (.fork 15701
    (.one 15701 Outputs.chunk15701) (.one 15702 Outputs.chunk15702)) (.fork 15703 (.one 15703 Outputs.chunk15703)
    (.one 15704 Outputs.chunk15704))))) (.fork 15995 (.fork 15991 (.fork 15989 (.fork 15988 (.fork 15705 (.one 15705
    Outputs.chunk15705) (.one 15988 Outputs.chunk15988)) (.one 15989 Outputs.chunk15989)) (.fork 15990 (.one 15990
    Outputs.chunk15990) (.one 15991 Outputs.chunk15991))) (.fork 15993 (.fork 15992 (.one 15992 Outputs.chunk15992)
    (.one 15993 Outputs.chunk15993)) (.fork 15994 (.one 15994 Outputs.chunk15994) (.one 15995 Outputs.chunk15995))))
    (.fork 16000 (.fork 15998 (.fork 15997 (.fork 15996 (.one 15996 Outputs.chunk15996) (.one 15997
    Outputs.chunk15997)) (.one 15998 Outputs.chunk15998)) (.fork 15999 (.one 15999 Outputs.chunk15999) (.one 16000
    Outputs.chunk16000))) (.fork 16002 (.fork 16001 (.one 16001 Outputs.chunk16001) (.one 16002 Outputs.chunk16002))
    (.fork 16003 (.one 16003 Outputs.chunk16003) (.one 16004 Outputs.chunk16004)))))))
  cstart := ChunkTree.get (.fork 116 (.fork 109 (.fork 107 (.fork 106 (.one 106 CopyStarts.chunk00106) (.one 107
    CopyStarts.chunk00107)) (.fork 108 (.one 108 CopyStarts.chunk00108) (.one 109 CopyStarts.chunk00109))) (.fork 114
    (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 114 CopyStarts.chunk00114)) (.fork 115 (.one 115
    CopyStarts.chunk00115) (.one 116 CopyStarts.chunk00116)))) (.fork 136 (.fork 120 (.fork 119 (.one 119
    CopyStarts.chunk00119) (.one 120 CopyStarts.chunk00120)) (.fork 130 (.one 130 CopyStarts.chunk00130) (.one 136
    CopyStarts.chunk00136))) (.fork 186 (.fork 171 (.one 171 CopyStarts.chunk00171) (.one 186 CopyStarts.chunk00186))
    (.one 187 CopyStarts.chunk00187))))
  copy := ChunkTree.get (.fork 825 (.fork 803 (.fork 791 (.fork 786 (.fork 784 (.fork 783 (.fork 782 (.one 782
    Copies.chunk00782) (.one 783 Copies.chunk00783)) (.one 784 Copies.chunk00784)) (.fork 785 (.one 785
    Copies.chunk00785) (.one 786 Copies.chunk00786))) (.fork 789 (.fork 788 (.fork 787 (.one 787 Copies.chunk00787)
    (.one 788 Copies.chunk00788)) (.one 789 Copies.chunk00789)) (.fork 790 (.one 790 Copies.chunk00790) (.one 791
    Copies.chunk00791)))) (.fork 796 (.fork 794 (.fork 793 (.fork 792 (.one 792 Copies.chunk00792) (.one 793
    Copies.chunk00793)) (.one 794 Copies.chunk00794)) (.fork 795 (.one 795 Copies.chunk00795) (.one 796
    Copies.chunk00796))) (.fork 799 (.fork 798 (.fork 797 (.one 797 Copies.chunk00797) (.one 798 Copies.chunk00798))
    (.one 799 Copies.chunk00799)) (.fork 802 (.one 802 Copies.chunk00802) (.one 803 Copies.chunk00803))))) (.fork 813
    (.fork 808 (.fork 806 (.fork 805 (.fork 804 (.one 804 Copies.chunk00804) (.one 805 Copies.chunk00805)) (.one 806
    Copies.chunk00806)) (.fork 807 (.one 807 Copies.chunk00807) (.one 808 Copies.chunk00808))) (.fork 811 (.fork 810
    (.fork 809 (.one 809 Copies.chunk00809) (.one 810 Copies.chunk00810)) (.one 811 Copies.chunk00811)) (.fork 812
    (.one 812 Copies.chunk00812) (.one 813 Copies.chunk00813)))) (.fork 819 (.fork 817 (.fork 816 (.fork 814
    (.one 814 Copies.chunk00814) (.one 816 Copies.chunk00816)) (.one 817 Copies.chunk00817)) (.fork 818 (.one 818
    Copies.chunk00818) (.one 819 Copies.chunk00819))) (.fork 822 (.fork 821 (.fork 820 (.one 820 Copies.chunk00820)
    (.one 821 Copies.chunk00821)) (.one 822 Copies.chunk00822)) (.fork 823 (.one 823 Copies.chunk00823) (.one 825
    Copies.chunk00825)))))) (.fork 892 (.fork 845 (.fork 833 (.fork 831 (.fork 830 (.fork 826 (.one 826
    Copies.chunk00826) (.one 830 Copies.chunk00830)) (.one 831 Copies.chunk00831)) (.fork 832 (.one 832
    Copies.chunk00832) (.one 833 Copies.chunk00833))) (.fork 843 (.fork 842 (.fork 841 (.one 841 Copies.chunk00841)
    (.one 842 Copies.chunk00842)) (.one 843 Copies.chunk00843)) (.fork 844 (.one 844 Copies.chunk00844) (.one 845
    Copies.chunk00845)))) (.fork 850 (.fork 848 (.fork 847 (.fork 846 (.one 846 Copies.chunk00846) (.one 847
    Copies.chunk00847)) (.one 848 Copies.chunk00848)) (.fork 849 (.one 849 Copies.chunk00849) (.one 850
    Copies.chunk00850))) (.fork 890 (.fork 889 (.fork 888 (.one 888 Copies.chunk00888) (.one 889 Copies.chunk00889))
    (.one 890 Copies.chunk00890)) (.fork 891 (.one 891 Copies.chunk00891) (.one 892 Copies.chunk00892)))))
    (.fork 1080 (.fork 897 (.fork 895 (.fork 894 (.fork 893 (.one 893 Copies.chunk00893) (.one 894
    Copies.chunk00894)) (.one 895 Copies.chunk00895)) (.fork 896 (.one 896 Copies.chunk00896) (.one 897
    Copies.chunk00897))) (.fork 1078 (.fork 899 (.fork 898 (.one 898 Copies.chunk00898) (.one 899 Copies.chunk00899))
    (.one 1078 Copies.chunk01078)) (.fork 1079 (.one 1079 Copies.chunk01079) (.one 1080 Copies.chunk01080))))
    (.fork 1085 (.fork 1083 (.fork 1082 (.fork 1081 (.one 1081 Copies.chunk01081) (.one 1082 Copies.chunk01082))
    (.one 1083 Copies.chunk01083)) (.fork 1084 (.one 1084 Copies.chunk01084) (.one 1085 Copies.chunk01085)))
    (.fork 1088 (.fork 1087 (.fork 1086 (.one 1086 Copies.chunk01086) (.one 1087 Copies.chunk01087)) (.one 1088
    Copies.chunk01088)) (.fork 1089 (.one 1089 Copies.chunk01089) (.one 1090 Copies.chunk01090)))))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 381952 to 381959. -/
theorem rows000 : run test 381952 8 = true := by decide +kernel
/-- Rows 381960 to 381967. -/
theorem rows001 : run test 381960 8 = true := by decide +kernel
/-- Rows 381968 to 381975. -/
theorem rows002 : run test 381968 8 = true := by decide +kernel
/-- Rows 381976 to 381983. -/
theorem rows003 : run test 381976 8 = true := by decide +kernel
/-- Rows 381984 to 381991. -/
theorem rows004 : run test 381984 8 = true := by decide +kernel
/-- Rows 381992 to 381999. -/
theorem rows005 : run test 381992 8 = true := by decide +kernel
/-- Rows 382000 to 382007. -/
theorem rows006 : run test 382000 8 = true := by decide +kernel
/-- Rows 382008 to 382015. -/
theorem rows007 : run test 382008 8 = true := by decide +kernel
/-- Rows 382016 to 382023. -/
theorem rows008 : run test 382016 8 = true := by decide +kernel
/-- Rows 382024 to 382031. -/
theorem rows009 : run test 382024 8 = true := by decide +kernel
/-- Rows 382032 to 382039. -/
theorem rows010 : run test 382032 8 = true := by decide +kernel
/-- Rows 382040 to 382047. -/
theorem rows011 : run test 382040 8 = true := by decide +kernel
/-- Rows 382048 to 382055. -/
theorem rows012 : run test 382048 8 = true := by decide +kernel
/-- Rows 382056 to 382063. -/
theorem rows013 : run test 382056 8 = true := by decide +kernel
/-- Rows 382064 to 382071. -/
theorem rows014 : run test 382064 8 = true := by decide +kernel
/-- Rows 382072 to 382079. -/
theorem rows015 : run test 382072 8 = true := by decide +kernel
/-- Rows 382080 to 382087. -/
theorem rows016 : run test 382080 8 = true := by decide +kernel
/-- Rows 382088 to 382095. -/
theorem rows017 : run test 382088 8 = true := by decide +kernel
/-- Rows 382096 to 382103. -/
theorem rows018 : run test 382096 8 = true := by decide +kernel
/-- Rows 382104 to 382111. -/
theorem rows019 : run test 382104 8 = true := by decide +kernel
/-- Rows 382112 to 382119. -/
theorem rows020 : run test 382112 8 = true := by decide +kernel
/-- Rows 382120 to 382127. -/
theorem rows021 : run test 382120 8 = true := by decide +kernel
/-- Rows 382128 to 382135. -/
theorem rows022 : run test 382128 8 = true := by decide +kernel
/-- Rows 382136 to 382143. -/
theorem rows023 : run test 382136 8 = true := by decide +kernel
/-- Rows 382144 to 382151. -/
theorem rows024 : run test 382144 8 = true := by decide +kernel
/-- Rows 382152 to 382159. -/
theorem rows025 : run test 382152 8 = true := by decide +kernel
/-- Rows 382160 to 382167. -/
theorem rows026 : run test 382160 8 = true := by decide +kernel
/-- Rows 382168 to 382175. -/
theorem rows027 : run test 382168 8 = true := by decide +kernel
/-- Rows 382176 to 382183. -/
theorem rows028 : run test 382176 8 = true := by decide +kernel
/-- Rows 382184 to 382191. -/
theorem rows029 : run test 382184 8 = true := by decide +kernel
/-- Rows 382192 to 382199. -/
theorem rows030 : run test 382192 8 = true := by decide +kernel
/-- Rows 382200 to 382207. -/
theorem rows031 : run test 382200 8 = true := by decide +kernel
/-- Rows 382208 to 382215. -/
theorem rows032 : run test 382208 8 = true := by decide +kernel
/-- Rows 382216 to 382223. -/
theorem rows033 : run test 382216 8 = true := by decide +kernel
/-- Rows 382224 to 382231. -/
theorem rows034 : run test 382224 8 = true := by decide +kernel
/-- Rows 382232 to 382239. -/
theorem rows035 : run test 382232 8 = true := by decide +kernel
/-- Rows 382240 to 382247. -/
theorem rows036 : run test 382240 8 = true := by decide +kernel
/-- Rows 382248 to 382255. -/
theorem rows037 : run test 382248 8 = true := by decide +kernel
/-- Rows 382256 to 382263. -/
theorem rows038 : run test 382256 8 = true := by decide +kernel
/-- Rows 382264 to 382271. -/
theorem rows039 : run test 382264 8 = true := by decide +kernel
/-- Rows 382272 to 382279. -/
theorem rows040 : run test 382272 8 = true := by decide +kernel
/-- Rows 382280 to 382287. -/
theorem rows041 : run test 382280 8 = true := by decide +kernel
/-- Rows 382288 to 382295. -/
theorem rows042 : run test 382288 8 = true := by decide +kernel
/-- Rows 382296 to 382303. -/
theorem rows043 : run test 382296 8 = true := by decide +kernel
/-- Rows 382304 to 382311. -/
theorem rows044 : run test 382304 8 = true := by decide +kernel
/-- Rows 382312 to 382319. -/
theorem rows045 : run test 382312 8 = true := by decide +kernel
/-- Rows 382320 to 382327. -/
theorem rows046 : run test 382320 8 = true := by decide +kernel
/-- Rows 382328 to 382335. -/
theorem rows047 : run test 382328 8 = true := by decide +kernel
/-- Rows 382336 to 382343. -/
theorem rows048 : run test 382336 8 = true := by decide +kernel
/-- Rows 382344 to 382351. -/
theorem rows049 : run test 382344 8 = true := by decide +kernel
/-- Rows 382352 to 382359. -/
theorem rows050 : run test 382352 8 = true := by decide +kernel
/-- Rows 382360 to 382367. -/
theorem rows051 : run test 382360 8 = true := by decide +kernel
/-- Rows 382368 to 382375. -/
theorem rows052 : run test 382368 8 = true := by decide +kernel
/-- Rows 382376 to 382383. -/
theorem rows053 : run test 382376 8 = true := by decide +kernel
/-- Rows 382384 to 382391. -/
theorem rows054 : run test 382384 8 = true := by decide +kernel
/-- Rows 382392 to 382399. -/
theorem rows055 : run test 382392 8 = true := by decide +kernel
/-- Rows 382400 to 382407. -/
theorem rows056 : run test 382400 8 = true := by decide +kernel
/-- Rows 382408 to 382415. -/
theorem rows057 : run test 382408 8 = true := by decide +kernel
/-- Rows 382416 to 382423. -/
theorem rows058 : run test 382416 8 = true := by decide +kernel
/-- Rows 382424 to 382431. -/
theorem rows059 : run test 382424 8 = true := by decide +kernel
/-- Rows 382432 to 382439. -/
theorem rows060 : run test 382432 8 = true := by decide +kernel
/-- Rows 382440 to 382447. -/
theorem rows061 : run test 382440 8 = true := by decide +kernel
/-- Rows 382448 to 382455. -/
theorem rows062 : run test 382448 8 = true := by decide +kernel
/-- Rows 382456 to 382463. -/
theorem rows063 : run test 382456 8 = true := by decide +kernel
/-- Rows 382464 to 382471. -/
theorem rows064 : run test 382464 8 = true := by decide +kernel
/-- Rows 382472 to 382479. -/
theorem rows065 : run test 382472 8 = true := by decide +kernel
/-- Rows 382480 to 382487. -/
theorem rows066 : run test 382480 8 = true := by decide +kernel
/-- Rows 382488 to 382495. -/
theorem rows067 : run test 382488 8 = true := by decide +kernel
/-- Rows 382496 to 382503. -/
theorem rows068 : run test 382496 8 = true := by decide +kernel
/-- Rows 382504 to 382511. -/
theorem rows069 : run test 382504 8 = true := by decide +kernel
/-- Rows 382512 to 382519. -/
theorem rows070 : run test 382512 8 = true := by decide +kernel
/-- Rows 382520 to 382527. -/
theorem rows071 : run test 382520 8 = true := by decide +kernel
/-- Rows 382528 to 382535. -/
theorem rows072 : run test 382528 8 = true := by decide +kernel
/-- Rows 382536 to 382543. -/
theorem rows073 : run test 382536 8 = true := by decide +kernel
/-- Rows 382544 to 382551. -/
theorem rows074 : run test 382544 8 = true := by decide +kernel
/-- Rows 382552 to 382559. -/
theorem rows075 : run test 382552 8 = true := by decide +kernel
/-- Rows 382560 to 382567. -/
theorem rows076 : run test 382560 8 = true := by decide +kernel
/-- Rows 382568 to 382575. -/
theorem rows077 : run test 382568 8 = true := by decide +kernel
/-- Rows 382576 to 382583. -/
theorem rows078 : run test 382576 8 = true := by decide +kernel
/-- Rows 382584 to 382591. -/
theorem rows079 : run test 382584 8 = true := by decide +kernel
/-- Rows 382592 to 382599. -/
theorem rows080 : run test 382592 8 = true := by decide +kernel
/-- Rows 382600 to 382607. -/
theorem rows081 : run test 382600 8 = true := by decide +kernel
/-- Rows 382608 to 382615. -/
theorem rows082 : run test 382608 8 = true := by decide +kernel
/-- Rows 382616 to 382623. -/
theorem rows083 : run test 382616 8 = true := by decide +kernel
/-- Rows 382624 to 382631. -/
theorem rows084 : run test 382624 8 = true := by decide +kernel
/-- Rows 382632 to 382639. -/
theorem rows085 : run test 382632 8 = true := by decide +kernel
/-- Rows 382640 to 382647. -/
theorem rows086 : run test 382640 8 = true := by decide +kernel
/-- Rows 382648 to 382655. -/
theorem rows087 : run test 382648 8 = true := by decide +kernel
/-- Rows 382656 to 382663. -/
theorem rows088 : run test 382656 8 = true := by decide +kernel
/-- Rows 382664 to 382671. -/
theorem rows089 : run test 382664 8 = true := by decide +kernel
/-- Rows 382672 to 382679. -/
theorem rows090 : run test 382672 8 = true := by decide +kernel
/-- Rows 382680 to 382687. -/
theorem rows091 : run test 382680 8 = true := by decide +kernel
/-- Rows 382688 to 382695. -/
theorem rows092 : run test 382688 8 = true := by decide +kernel
/-- Rows 382696 to 382703. -/
theorem rows093 : run test 382696 8 = true := by decide +kernel
/-- Rows 382704 to 382711. -/
theorem rows094 : run test 382704 8 = true := by decide +kernel
/-- Rows 382712 to 382719. -/
theorem rows095 : run test 382712 8 = true := by decide +kernel
/-- Rows 382720 to 382727. -/
theorem rows096 : run test 382720 8 = true := by decide +kernel
/-- Rows 382728 to 382735. -/
theorem rows097 : run test 382728 8 = true := by decide +kernel
/-- Rows 382736 to 382743. -/
theorem rows098 : run test 382736 8 = true := by decide +kernel
/-- Rows 382744 to 382751. -/
theorem rows099 : run test 382744 8 = true := by decide +kernel
/-- Rows 382752 to 382759. -/
theorem rows100 : run test 382752 8 = true := by decide +kernel
/-- Rows 382760 to 382767. -/
theorem rows101 : run test 382760 8 = true := by decide +kernel
/-- Rows 382768 to 382775. -/
theorem rows102 : run test 382768 8 = true := by decide +kernel
/-- Rows 382776 to 382783. -/
theorem rows103 : run test 382776 8 = true := by decide +kernel
/-- Rows 382784 to 382791. -/
theorem rows104 : run test 382784 8 = true := by decide +kernel
/-- Rows 382792 to 382799. -/
theorem rows105 : run test 382792 8 = true := by decide +kernel
/-- Rows 382800 to 382807. -/
theorem rows106 : run test 382800 8 = true := by decide +kernel
/-- Rows 382808 to 382815. -/
theorem rows107 : run test 382808 8 = true := by decide +kernel
/-- Rows 382816 to 382823. -/
theorem rows108 : run test 382816 8 = true := by decide +kernel
/-- Rows 382824 to 382831. -/
theorem rows109 : run test 382824 8 = true := by decide +kernel
/-- Rows 382832 to 382839. -/
theorem rows110 : run test 382832 8 = true := by decide +kernel
/-- Rows 382840 to 382847. -/
theorem rows111 : run test 382840 8 = true := by decide +kernel
/-- Rows 382848 to 382855. -/
theorem rows112 : run test 382848 8 = true := by decide +kernel
/-- Rows 382856 to 382863. -/
theorem rows113 : run test 382856 8 = true := by decide +kernel
/-- Rows 382864 to 382871. -/
theorem rows114 : run test 382864 8 = true := by decide +kernel
/-- Rows 382872 to 382879. -/
theorem rows115 : run test 382872 8 = true := by decide +kernel
/-- Rows 382880 to 382887. -/
theorem rows116 : run test 382880 8 = true := by decide +kernel
/-- Rows 382888 to 382895. -/
theorem rows117 : run test 382888 8 = true := by decide +kernel
/-- Rows 382896 to 382903. -/
theorem rows118 : run test 382896 8 = true := by decide +kernel
/-- Rows 382904 to 382911. -/
theorem rows119 : run test 382904 8 = true := by decide +kernel
/-- Rows 382912 to 382919. -/
theorem rows120 : run test 382912 8 = true := by decide +kernel
/-- Rows 382920 to 382927. -/
theorem rows121 : run test 382920 8 = true := by decide +kernel
/-- Rows 382928 to 382935. -/
theorem rows122 : run test 382928 8 = true := by decide +kernel
/-- Rows 382936 to 382943. -/
theorem rows123 : run test 382936 8 = true := by decide +kernel
/-- Rows 382944 to 382951. -/
theorem rows124 : run test 382944 8 = true := by decide +kernel
/-- Rows 382952 to 382959. -/
theorem rows125 : run test 382952 8 = true := by decide +kernel
/-- Rows 382960 to 382967. -/
theorem rows126 : run test 382960 8 = true := by decide +kernel
/-- Rows 382968 to 382975. -/
theorem rows127 : run test 382968 8 = true := by decide +kernel

/-- Rows 381952 to 382079 pass. -/
theorem upto0016 : Upto test 381952 128 :=
  Upto.nil (p := test) (a := 381952) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 381952 to 382207 pass. -/
theorem upto0032 : Upto test 381952 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 381952 to 382335 pass. -/
theorem upto0048 : Upto test 381952 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 381952 to 382463 pass. -/
theorem upto0064 : Upto test 381952 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 381952 to 382591 pass. -/
theorem upto0080 : Upto test 381952 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 381952 to 382719 pass. -/
theorem upto0096 : Upto test 381952 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 381952 to 382847 pass. -/
theorem upto0112 : Upto test 381952 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 381952 to 382975 pass. -/
theorem rows : Upto test 381952 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part373

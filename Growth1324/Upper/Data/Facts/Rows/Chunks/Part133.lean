import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part099
import Growth1324.Upper.Data.Rows.Outputs.Part100

/-! Rows 136192 to 137215 of the row test, window 133 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part133` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part133
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[329,330,425,426,500,529,530,531,532,533,534,535],[133],[41,53,62,66,
    67],[3980,3981,3982,3983,3984,3985,3986,3987,3988,3989,3990,3991,3992,3993,3994,3995,3996,3997,3998,5937,5938,
    5939,5940,5941,5942,5943,5944,5945,5946,5947,5948,5949,5950,5951,5952,5953,5954,5955,7182,7183,7184,7185,7186,
    7187,7188,7189,7190,7191,7192,7193,7194,7195,7196,7197,7198,7744,7751,7758,7801,7808,7815,7822,7829,7836,7837,
    7838,7839,7840,7841,7842,7843,7844,7845,7846,7847,7848,7849,7850,7851,7852,7853,7854,7855,7856,7857,7858,7859],
    [66,67],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 529 (.fork 425 (.fork 330 (.fork 329 (.one 329 Edges.chunk00329) (.one 330
    Edges.chunk00330)) (.one 425 Edges.chunk00425)) (.fork 500 (.fork 426 (.one 426 Edges.chunk00426) (.one 500
    Edges.chunk00500)) (.one 529 Edges.chunk00529))) (.fork 532 (.fork 531 (.fork 530 (.one 530 Edges.chunk00530)
    (.one 531 Edges.chunk00531)) (.one 532 Edges.chunk00532)) (.fork 534 (.fork 533 (.one 533 Edges.chunk00533)
    (.one 534 Edges.chunk00534)) (.one 535 Edges.chunk00535))))
  gauge := ChunkTree.get (.one 133 Gauges.chunk00133)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 66 (.one 66 OutputStarts.chunk00066) (.one 67
    OutputStarts.chunk00067)))
  out := ChunkTree.get (.fork 7187 (.fork 5939 (.fork 3990 (.fork 3985 (.fork 3982 (.fork 3981 (.fork 3980 (.one 3980
    Outputs.chunk03980) (.one 3981 Outputs.chunk03981)) (.one 3982 Outputs.chunk03982)) (.fork 3984 (.fork 3983
    (.one 3983 Outputs.chunk03983) (.one 3984 Outputs.chunk03984)) (.one 3985 Outputs.chunk03985))) (.fork 3988
    (.fork 3987 (.fork 3986 (.one 3986 Outputs.chunk03986) (.one 3987 Outputs.chunk03987)) (.one 3988
    Outputs.chunk03988)) (.fork 3989 (.one 3989 Outputs.chunk03989) (.one 3990 Outputs.chunk03990)))) (.fork 3996
    (.fork 3993 (.fork 3992 (.fork 3991 (.one 3991 Outputs.chunk03991) (.one 3992 Outputs.chunk03992)) (.one 3993
    Outputs.chunk03993)) (.fork 3995 (.fork 3994 (.one 3994 Outputs.chunk03994) (.one 3995 Outputs.chunk03995))
    (.one 3996 Outputs.chunk03996))) (.fork 5937 (.fork 3998 (.fork 3997 (.one 3997 Outputs.chunk03997) (.one 3998
    Outputs.chunk03998)) (.one 5937 Outputs.chunk05937)) (.fork 5938 (.one 5938 Outputs.chunk05938) (.one 5939
    Outputs.chunk05939))))) (.fork 5950 (.fork 5945 (.fork 5942 (.fork 5941 (.fork 5940 (.one 5940
    Outputs.chunk05940) (.one 5941 Outputs.chunk05941)) (.one 5942 Outputs.chunk05942)) (.fork 5944 (.fork 5943
    (.one 5943 Outputs.chunk05943) (.one 5944 Outputs.chunk05944)) (.one 5945 Outputs.chunk05945))) (.fork 5948
    (.fork 5947 (.fork 5946 (.one 5946 Outputs.chunk05946) (.one 5947 Outputs.chunk05947)) (.one 5948
    Outputs.chunk05948)) (.fork 5949 (.one 5949 Outputs.chunk05949) (.one 5950 Outputs.chunk05950)))) (.fork 7182
    (.fork 5953 (.fork 5952 (.fork 5951 (.one 5951 Outputs.chunk05951) (.one 5952 Outputs.chunk05952)) (.one 5953
    Outputs.chunk05953)) (.fork 5955 (.fork 5954 (.one 5954 Outputs.chunk05954) (.one 5955 Outputs.chunk05955))
    (.one 7182 Outputs.chunk07182))) (.fork 7185 (.fork 7184 (.fork 7183 (.one 7183 Outputs.chunk07183) (.one 7184
    Outputs.chunk07184)) (.one 7185 Outputs.chunk07185)) (.fork 7186 (.one 7186 Outputs.chunk07186) (.one 7187
    Outputs.chunk07187)))))) (.fork 7838 (.fork 7198 (.fork 7193 (.fork 7190 (.fork 7189 (.fork 7188 (.one 7188
    Outputs.chunk07188) (.one 7189 Outputs.chunk07189)) (.one 7190 Outputs.chunk07190)) (.fork 7192 (.fork 7191
    (.one 7191 Outputs.chunk07191) (.one 7192 Outputs.chunk07192)) (.one 7193 Outputs.chunk07193))) (.fork 7196
    (.fork 7195 (.fork 7194 (.one 7194 Outputs.chunk07194) (.one 7195 Outputs.chunk07195)) (.one 7196
    Outputs.chunk07196)) (.fork 7197 (.one 7197 Outputs.chunk07197) (.one 7198 Outputs.chunk07198)))) (.fork 7815
    (.fork 7758 (.fork 7751 (.fork 7744 (.one 7744 Outputs.chunk07744) (.one 7751 Outputs.chunk07751)) (.one 7758
    Outputs.chunk07758)) (.fork 7808 (.fork 7801 (.one 7801 Outputs.chunk07801) (.one 7808 Outputs.chunk07808))
    (.one 7815 Outputs.chunk07815))) (.fork 7836 (.fork 7829 (.fork 7822 (.one 7822 Outputs.chunk07822) (.one 7829
    Outputs.chunk07829)) (.one 7836 Outputs.chunk07836)) (.fork 7837 (.one 7837 Outputs.chunk07837) (.one 7838
    Outputs.chunk07838))))) (.fork 7849 (.fork 7844 (.fork 7841 (.fork 7840 (.fork 7839 (.one 7839
    Outputs.chunk07839) (.one 7840 Outputs.chunk07840)) (.one 7841 Outputs.chunk07841)) (.fork 7843 (.fork 7842
    (.one 7842 Outputs.chunk07842) (.one 7843 Outputs.chunk07843)) (.one 7844 Outputs.chunk07844))) (.fork 7847
    (.fork 7846 (.fork 7845 (.one 7845 Outputs.chunk07845) (.one 7846 Outputs.chunk07846)) (.one 7847
    Outputs.chunk07847)) (.fork 7848 (.one 7848 Outputs.chunk07848) (.one 7849 Outputs.chunk07849)))) (.fork 7854
    (.fork 7852 (.fork 7851 (.fork 7850 (.one 7850 Outputs.chunk07850) (.one 7851 Outputs.chunk07851)) (.one 7852
    Outputs.chunk07852)) (.fork 7853 (.one 7853 Outputs.chunk07853) (.one 7854 Outputs.chunk07854))) (.fork 7857
    (.fork 7856 (.fork 7855 (.one 7855 Outputs.chunk07855) (.one 7856 Outputs.chunk07856)) (.one 7857
    Outputs.chunk07857)) (.fork 7858 (.one 7858 Outputs.chunk07858) (.one 7859 Outputs.chunk07859)))))))
  cstart := ChunkTree.get (.fork 66 (.one 66 CopyStarts.chunk00066) (.one 67 CopyStarts.chunk00067))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 136192 to 136199. -/
theorem rows000 : run test 136192 8 = true := by decide +kernel
/-- Rows 136200 to 136207. -/
theorem rows001 : run test 136200 8 = true := by decide +kernel
/-- Rows 136208 to 136215. -/
theorem rows002 : run test 136208 8 = true := by decide +kernel
/-- Rows 136216 to 136223. -/
theorem rows003 : run test 136216 8 = true := by decide +kernel
/-- Rows 136224 to 136231. -/
theorem rows004 : run test 136224 8 = true := by decide +kernel
/-- Rows 136232 to 136239. -/
theorem rows005 : run test 136232 8 = true := by decide +kernel
/-- Rows 136240 to 136247. -/
theorem rows006 : run test 136240 8 = true := by decide +kernel
/-- Rows 136248 to 136255. -/
theorem rows007 : run test 136248 8 = true := by decide +kernel
/-- Rows 136256 to 136263. -/
theorem rows008 : run test 136256 8 = true := by decide +kernel
/-- Rows 136264 to 136271. -/
theorem rows009 : run test 136264 8 = true := by decide +kernel
/-- Rows 136272 to 136279. -/
theorem rows010 : run test 136272 8 = true := by decide +kernel
/-- Rows 136280 to 136287. -/
theorem rows011 : run test 136280 8 = true := by decide +kernel
/-- Rows 136288 to 136295. -/
theorem rows012 : run test 136288 8 = true := by decide +kernel
/-- Rows 136296 to 136303. -/
theorem rows013 : run test 136296 8 = true := by decide +kernel
/-- Rows 136304 to 136311. -/
theorem rows014 : run test 136304 8 = true := by decide +kernel
/-- Rows 136312 to 136319. -/
theorem rows015 : run test 136312 8 = true := by decide +kernel
/-- Rows 136320 to 136327. -/
theorem rows016 : run test 136320 8 = true := by decide +kernel
/-- Rows 136328 to 136335. -/
theorem rows017 : run test 136328 8 = true := by decide +kernel
/-- Rows 136336 to 136343. -/
theorem rows018 : run test 136336 8 = true := by decide +kernel
/-- Rows 136344 to 136351. -/
theorem rows019 : run test 136344 8 = true := by decide +kernel
/-- Rows 136352 to 136359. -/
theorem rows020 : run test 136352 8 = true := by decide +kernel
/-- Rows 136360 to 136367. -/
theorem rows021 : run test 136360 8 = true := by decide +kernel
/-- Rows 136368 to 136375. -/
theorem rows022 : run test 136368 8 = true := by decide +kernel
/-- Rows 136376 to 136383. -/
theorem rows023 : run test 136376 8 = true := by decide +kernel
/-- Rows 136384 to 136391. -/
theorem rows024 : run test 136384 8 = true := by decide +kernel
/-- Rows 136392 to 136399. -/
theorem rows025 : run test 136392 8 = true := by decide +kernel
/-- Rows 136400 to 136407. -/
theorem rows026 : run test 136400 8 = true := by decide +kernel
/-- Rows 136408 to 136415. -/
theorem rows027 : run test 136408 8 = true := by decide +kernel
/-- Rows 136416 to 136423. -/
theorem rows028 : run test 136416 8 = true := by decide +kernel
/-- Rows 136424 to 136431. -/
theorem rows029 : run test 136424 8 = true := by decide +kernel
/-- Rows 136432 to 136439. -/
theorem rows030 : run test 136432 8 = true := by decide +kernel
/-- Rows 136440 to 136447. -/
theorem rows031 : run test 136440 8 = true := by decide +kernel
/-- Rows 136448 to 136455. -/
theorem rows032 : run test 136448 8 = true := by decide +kernel
/-- Rows 136456 to 136463. -/
theorem rows033 : run test 136456 8 = true := by decide +kernel
/-- Rows 136464 to 136471. -/
theorem rows034 : run test 136464 8 = true := by decide +kernel
/-- Rows 136472 to 136479. -/
theorem rows035 : run test 136472 8 = true := by decide +kernel
/-- Rows 136480 to 136487. -/
theorem rows036 : run test 136480 8 = true := by decide +kernel
/-- Rows 136488 to 136495. -/
theorem rows037 : run test 136488 8 = true := by decide +kernel
/-- Rows 136496 to 136503. -/
theorem rows038 : run test 136496 8 = true := by decide +kernel
/-- Rows 136504 to 136511. -/
theorem rows039 : run test 136504 8 = true := by decide +kernel
/-- Rows 136512 to 136519. -/
theorem rows040 : run test 136512 8 = true := by decide +kernel
/-- Rows 136520 to 136527. -/
theorem rows041 : run test 136520 8 = true := by decide +kernel
/-- Rows 136528 to 136535. -/
theorem rows042 : run test 136528 8 = true := by decide +kernel
/-- Rows 136536 to 136543. -/
theorem rows043 : run test 136536 8 = true := by decide +kernel
/-- Rows 136544 to 136551. -/
theorem rows044 : run test 136544 8 = true := by decide +kernel
/-- Rows 136552 to 136559. -/
theorem rows045 : run test 136552 8 = true := by decide +kernel
/-- Rows 136560 to 136567. -/
theorem rows046 : run test 136560 8 = true := by decide +kernel
/-- Rows 136568 to 136575. -/
theorem rows047 : run test 136568 8 = true := by decide +kernel
/-- Rows 136576 to 136583. -/
theorem rows048 : run test 136576 8 = true := by decide +kernel
/-- Rows 136584 to 136591. -/
theorem rows049 : run test 136584 8 = true := by decide +kernel
/-- Rows 136592 to 136599. -/
theorem rows050 : run test 136592 8 = true := by decide +kernel
/-- Rows 136600 to 136607. -/
theorem rows051 : run test 136600 8 = true := by decide +kernel
/-- Rows 136608 to 136615. -/
theorem rows052 : run test 136608 8 = true := by decide +kernel
/-- Rows 136616 to 136623. -/
theorem rows053 : run test 136616 8 = true := by decide +kernel
/-- Rows 136624 to 136631. -/
theorem rows054 : run test 136624 8 = true := by decide +kernel
/-- Rows 136632 to 136639. -/
theorem rows055 : run test 136632 8 = true := by decide +kernel
/-- Rows 136640 to 136647. -/
theorem rows056 : run test 136640 8 = true := by decide +kernel
/-- Rows 136648 to 136655. -/
theorem rows057 : run test 136648 8 = true := by decide +kernel
/-- Rows 136656 to 136663. -/
theorem rows058 : run test 136656 8 = true := by decide +kernel
/-- Rows 136664 to 136671. -/
theorem rows059 : run test 136664 8 = true := by decide +kernel
/-- Rows 136672 to 136679. -/
theorem rows060 : run test 136672 8 = true := by decide +kernel
/-- Rows 136680 to 136687. -/
theorem rows061 : run test 136680 8 = true := by decide +kernel
/-- Rows 136688 to 136695. -/
theorem rows062 : run test 136688 8 = true := by decide +kernel
/-- Rows 136696 to 136703. -/
theorem rows063 : run test 136696 8 = true := by decide +kernel
/-- Rows 136704 to 136711. -/
theorem rows064 : run test 136704 8 = true := by decide +kernel
/-- Rows 136712 to 136719. -/
theorem rows065 : run test 136712 8 = true := by decide +kernel
/-- Rows 136720 to 136727. -/
theorem rows066 : run test 136720 8 = true := by decide +kernel
/-- Rows 136728 to 136735. -/
theorem rows067 : run test 136728 8 = true := by decide +kernel
/-- Rows 136736 to 136743. -/
theorem rows068 : run test 136736 8 = true := by decide +kernel
/-- Rows 136744 to 136751. -/
theorem rows069 : run test 136744 8 = true := by decide +kernel
/-- Rows 136752 to 136759. -/
theorem rows070 : run test 136752 8 = true := by decide +kernel
/-- Rows 136760 to 136767. -/
theorem rows071 : run test 136760 8 = true := by decide +kernel
/-- Rows 136768 to 136775. -/
theorem rows072 : run test 136768 8 = true := by decide +kernel
/-- Rows 136776 to 136783. -/
theorem rows073 : run test 136776 8 = true := by decide +kernel
/-- Rows 136784 to 136791. -/
theorem rows074 : run test 136784 8 = true := by decide +kernel
/-- Rows 136792 to 136799. -/
theorem rows075 : run test 136792 8 = true := by decide +kernel
/-- Rows 136800 to 136807. -/
theorem rows076 : run test 136800 8 = true := by decide +kernel
/-- Rows 136808 to 136815. -/
theorem rows077 : run test 136808 8 = true := by decide +kernel
/-- Rows 136816 to 136823. -/
theorem rows078 : run test 136816 8 = true := by decide +kernel
/-- Rows 136824 to 136831. -/
theorem rows079 : run test 136824 8 = true := by decide +kernel
/-- Rows 136832 to 136839. -/
theorem rows080 : run test 136832 8 = true := by decide +kernel
/-- Rows 136840 to 136847. -/
theorem rows081 : run test 136840 8 = true := by decide +kernel
/-- Rows 136848 to 136855. -/
theorem rows082 : run test 136848 8 = true := by decide +kernel
/-- Rows 136856 to 136863. -/
theorem rows083 : run test 136856 8 = true := by decide +kernel
/-- Rows 136864 to 136871. -/
theorem rows084 : run test 136864 8 = true := by decide +kernel
/-- Rows 136872 to 136879. -/
theorem rows085 : run test 136872 8 = true := by decide +kernel
/-- Rows 136880 to 136887. -/
theorem rows086 : run test 136880 8 = true := by decide +kernel
/-- Rows 136888 to 136895. -/
theorem rows087 : run test 136888 8 = true := by decide +kernel
/-- Rows 136896 to 136903. -/
theorem rows088 : run test 136896 8 = true := by decide +kernel
/-- Rows 136904 to 136911. -/
theorem rows089 : run test 136904 8 = true := by decide +kernel
/-- Rows 136912 to 136919. -/
theorem rows090 : run test 136912 8 = true := by decide +kernel
/-- Rows 136920 to 136927. -/
theorem rows091 : run test 136920 8 = true := by decide +kernel
/-- Rows 136928 to 136935. -/
theorem rows092 : run test 136928 8 = true := by decide +kernel
/-- Rows 136936 to 136943. -/
theorem rows093 : run test 136936 8 = true := by decide +kernel
/-- Rows 136944 to 136951. -/
theorem rows094 : run test 136944 8 = true := by decide +kernel
/-- Rows 136952 to 136959. -/
theorem rows095 : run test 136952 8 = true := by decide +kernel
/-- Rows 136960 to 136967. -/
theorem rows096 : run test 136960 8 = true := by decide +kernel
/-- Rows 136968 to 136975. -/
theorem rows097 : run test 136968 8 = true := by decide +kernel
/-- Rows 136976 to 136983. -/
theorem rows098 : run test 136976 8 = true := by decide +kernel
/-- Rows 136984 to 136991. -/
theorem rows099 : run test 136984 8 = true := by decide +kernel
/-- Rows 136992 to 136999. -/
theorem rows100 : run test 136992 8 = true := by decide +kernel
/-- Rows 137000 to 137007. -/
theorem rows101 : run test 137000 8 = true := by decide +kernel
/-- Rows 137008 to 137015. -/
theorem rows102 : run test 137008 8 = true := by decide +kernel
/-- Rows 137016 to 137023. -/
theorem rows103 : run test 137016 8 = true := by decide +kernel
/-- Rows 137024 to 137031. -/
theorem rows104 : run test 137024 8 = true := by decide +kernel
/-- Rows 137032 to 137039. -/
theorem rows105 : run test 137032 8 = true := by decide +kernel
/-- Rows 137040 to 137047. -/
theorem rows106 : run test 137040 8 = true := by decide +kernel
/-- Rows 137048 to 137055. -/
theorem rows107 : run test 137048 8 = true := by decide +kernel
/-- Rows 137056 to 137063. -/
theorem rows108 : run test 137056 8 = true := by decide +kernel
/-- Rows 137064 to 137071. -/
theorem rows109 : run test 137064 8 = true := by decide +kernel
/-- Rows 137072 to 137079. -/
theorem rows110 : run test 137072 8 = true := by decide +kernel
/-- Rows 137080 to 137087. -/
theorem rows111 : run test 137080 8 = true := by decide +kernel
/-- Rows 137088 to 137095. -/
theorem rows112 : run test 137088 8 = true := by decide +kernel
/-- Rows 137096 to 137103. -/
theorem rows113 : run test 137096 8 = true := by decide +kernel
/-- Rows 137104 to 137111. -/
theorem rows114 : run test 137104 8 = true := by decide +kernel
/-- Rows 137112 to 137119. -/
theorem rows115 : run test 137112 8 = true := by decide +kernel
/-- Rows 137120 to 137127. -/
theorem rows116 : run test 137120 8 = true := by decide +kernel
/-- Rows 137128 to 137135. -/
theorem rows117 : run test 137128 8 = true := by decide +kernel
/-- Rows 137136 to 137143. -/
theorem rows118 : run test 137136 8 = true := by decide +kernel
/-- Rows 137144 to 137151. -/
theorem rows119 : run test 137144 8 = true := by decide +kernel
/-- Rows 137152 to 137159. -/
theorem rows120 : run test 137152 8 = true := by decide +kernel
/-- Rows 137160 to 137167. -/
theorem rows121 : run test 137160 8 = true := by decide +kernel
/-- Rows 137168 to 137175. -/
theorem rows122 : run test 137168 8 = true := by decide +kernel
/-- Rows 137176 to 137183. -/
theorem rows123 : run test 137176 8 = true := by decide +kernel
/-- Rows 137184 to 137191. -/
theorem rows124 : run test 137184 8 = true := by decide +kernel
/-- Rows 137192 to 137199. -/
theorem rows125 : run test 137192 8 = true := by decide +kernel
/-- Rows 137200 to 137207. -/
theorem rows126 : run test 137200 8 = true := by decide +kernel
/-- Rows 137208 to 137215. -/
theorem rows127 : run test 137208 8 = true := by decide +kernel

/-- Rows 136192 to 136319 pass. -/
theorem upto0016 : Upto test 136192 128 :=
  Upto.nil (p := test) (a := 136192) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 136192 to 136447 pass. -/
theorem upto0032 : Upto test 136192 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 136192 to 136575 pass. -/
theorem upto0048 : Upto test 136192 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 136192 to 136703 pass. -/
theorem upto0064 : Upto test 136192 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 136192 to 136831 pass. -/
theorem upto0080 : Upto test 136192 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 136192 to 136959 pass. -/
theorem upto0096 : Upto test 136192 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 136192 to 137087 pass. -/
theorem upto0112 : Upto test 136192 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 136192 to 137215 pass. -/
theorem rows : Upto test 136192 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part133

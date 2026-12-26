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

/-! Rows 137216 to 138239 of the row test, window 134 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part134` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part134
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[330,426,427,500,501,529,535,536,537,538,539],[134],[41,53,62,66,67],
    [3998,3999,4000,4001,4002,4003,4004,4005,4006,4007,4008,4009,4010,4011,4012,4013,4014,4015,4016,5955,5956,5957,
    5958,5959,5960,5961,5962,5963,5964,5965,5966,5967,5968,5969,5970,5971,5972,5973,7199,7200,7201,7202,7203,7204,
    7205,7206,7207,7208,7209,7210,7211,7212,7213,7214,7215,7216,7765,7772,7857,7858,7859,7860,7861,7862,7863,7864,
    7865,7866,7867,7868,7869,7870,7871,7872,7873,7874,7875],[67],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 529 (.fork 427 (.fork 426 (.fork 330 (.one 330 Edges.chunk00330) (.one 426
    Edges.chunk00426)) (.one 427 Edges.chunk00427)) (.fork 501 (.fork 500 (.one 500 Edges.chunk00500) (.one 501
    Edges.chunk00501)) (.one 529 Edges.chunk00529))) (.fork 537 (.fork 536 (.fork 535 (.one 535 Edges.chunk00535)
    (.one 536 Edges.chunk00536)) (.one 537 Edges.chunk00537)) (.fork 538 (.one 538 Edges.chunk00538) (.one 539
    Edges.chunk00539))))
  gauge := ChunkTree.get (.one 134 Gauges.chunk00134)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 66 (.one 66 OutputStarts.chunk00066) (.one 67
    OutputStarts.chunk00067)))
  out := ChunkTree.get (.fork 7199 (.fork 5955 (.fork 4007 (.fork 4002 (.fork 4000 (.fork 3999 (.fork 3998 (.one 3998
    Outputs.chunk03998) (.one 3999 Outputs.chunk03999)) (.one 4000 Outputs.chunk04000)) (.fork 4001 (.one 4001
    Outputs.chunk04001) (.one 4002 Outputs.chunk04002))) (.fork 4005 (.fork 4004 (.fork 4003 (.one 4003
    Outputs.chunk04003) (.one 4004 Outputs.chunk04004)) (.one 4005 Outputs.chunk04005)) (.fork 4006 (.one 4006
    Outputs.chunk04006) (.one 4007 Outputs.chunk04007)))) (.fork 4012 (.fork 4010 (.fork 4009 (.fork 4008 (.one 4008
    Outputs.chunk04008) (.one 4009 Outputs.chunk04009)) (.one 4010 Outputs.chunk04010)) (.fork 4011 (.one 4011
    Outputs.chunk04011) (.one 4012 Outputs.chunk04012))) (.fork 4015 (.fork 4014 (.fork 4013 (.one 4013
    Outputs.chunk04013) (.one 4014 Outputs.chunk04014)) (.one 4015 Outputs.chunk04015)) (.fork 4016 (.one 4016
    Outputs.chunk04016) (.one 5955 Outputs.chunk05955))))) (.fork 5965 (.fork 5960 (.fork 5958 (.fork 5957
    (.fork 5956 (.one 5956 Outputs.chunk05956) (.one 5957 Outputs.chunk05957)) (.one 5958 Outputs.chunk05958))
    (.fork 5959 (.one 5959 Outputs.chunk05959) (.one 5960 Outputs.chunk05960))) (.fork 5963 (.fork 5962 (.fork 5961
    (.one 5961 Outputs.chunk05961) (.one 5962 Outputs.chunk05962)) (.one 5963 Outputs.chunk05963)) (.fork 5964
    (.one 5964 Outputs.chunk05964) (.one 5965 Outputs.chunk05965)))) (.fork 5970 (.fork 5968 (.fork 5967 (.fork 5966
    (.one 5966 Outputs.chunk05966) (.one 5967 Outputs.chunk05967)) (.one 5968 Outputs.chunk05968)) (.fork 5969
    (.one 5969 Outputs.chunk05969) (.one 5970 Outputs.chunk05970))) (.fork 5972 (.fork 5971 (.one 5971
    Outputs.chunk05971) (.one 5972 Outputs.chunk05972)) (.fork 5973 (.one 5973 Outputs.chunk05973) (.one 7199
    Outputs.chunk07199)))))) (.fork 7772 (.fork 7209 (.fork 7204 (.fork 7202 (.fork 7201 (.fork 7200 (.one 7200
    Outputs.chunk07200) (.one 7201 Outputs.chunk07201)) (.one 7202 Outputs.chunk07202)) (.fork 7203 (.one 7203
    Outputs.chunk07203) (.one 7204 Outputs.chunk07204))) (.fork 7207 (.fork 7206 (.fork 7205 (.one 7205
    Outputs.chunk07205) (.one 7206 Outputs.chunk07206)) (.one 7207 Outputs.chunk07207)) (.fork 7208 (.one 7208
    Outputs.chunk07208) (.one 7209 Outputs.chunk07209)))) (.fork 7214 (.fork 7212 (.fork 7211 (.fork 7210 (.one 7210
    Outputs.chunk07210) (.one 7211 Outputs.chunk07211)) (.one 7212 Outputs.chunk07212)) (.fork 7213 (.one 7213
    Outputs.chunk07213) (.one 7214 Outputs.chunk07214))) (.fork 7216 (.fork 7215 (.one 7215 Outputs.chunk07215)
    (.one 7216 Outputs.chunk07216)) (.fork 7765 (.one 7765 Outputs.chunk07765) (.one 7772 Outputs.chunk07772)))))
    (.fork 7866 (.fork 7861 (.fork 7859 (.fork 7858 (.fork 7857 (.one 7857 Outputs.chunk07857) (.one 7858
    Outputs.chunk07858)) (.one 7859 Outputs.chunk07859)) (.fork 7860 (.one 7860 Outputs.chunk07860) (.one 7861
    Outputs.chunk07861))) (.fork 7864 (.fork 7863 (.fork 7862 (.one 7862 Outputs.chunk07862) (.one 7863
    Outputs.chunk07863)) (.one 7864 Outputs.chunk07864)) (.fork 7865 (.one 7865 Outputs.chunk07865) (.one 7866
    Outputs.chunk07866)))) (.fork 7871 (.fork 7869 (.fork 7868 (.fork 7867 (.one 7867 Outputs.chunk07867) (.one 7868
    Outputs.chunk07868)) (.one 7869 Outputs.chunk07869)) (.fork 7870 (.one 7870 Outputs.chunk07870) (.one 7871
    Outputs.chunk07871))) (.fork 7873 (.fork 7872 (.one 7872 Outputs.chunk07872) (.one 7873 Outputs.chunk07873))
    (.fork 7874 (.one 7874 Outputs.chunk07874) (.one 7875 Outputs.chunk07875)))))))
  cstart := ChunkTree.get (.one 67 CopyStarts.chunk00067)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 137216 to 137223. -/
theorem rows000 : run test 137216 8 = true := by decide +kernel
/-- Rows 137224 to 137231. -/
theorem rows001 : run test 137224 8 = true := by decide +kernel
/-- Rows 137232 to 137239. -/
theorem rows002 : run test 137232 8 = true := by decide +kernel
/-- Rows 137240 to 137247. -/
theorem rows003 : run test 137240 8 = true := by decide +kernel
/-- Rows 137248 to 137255. -/
theorem rows004 : run test 137248 8 = true := by decide +kernel
/-- Rows 137256 to 137263. -/
theorem rows005 : run test 137256 8 = true := by decide +kernel
/-- Rows 137264 to 137271. -/
theorem rows006 : run test 137264 8 = true := by decide +kernel
/-- Rows 137272 to 137279. -/
theorem rows007 : run test 137272 8 = true := by decide +kernel
/-- Rows 137280 to 137287. -/
theorem rows008 : run test 137280 8 = true := by decide +kernel
/-- Rows 137288 to 137295. -/
theorem rows009 : run test 137288 8 = true := by decide +kernel
/-- Rows 137296 to 137303. -/
theorem rows010 : run test 137296 8 = true := by decide +kernel
/-- Rows 137304 to 137311. -/
theorem rows011 : run test 137304 8 = true := by decide +kernel
/-- Rows 137312 to 137319. -/
theorem rows012 : run test 137312 8 = true := by decide +kernel
/-- Rows 137320 to 137327. -/
theorem rows013 : run test 137320 8 = true := by decide +kernel
/-- Rows 137328 to 137335. -/
theorem rows014 : run test 137328 8 = true := by decide +kernel
/-- Rows 137336 to 137343. -/
theorem rows015 : run test 137336 8 = true := by decide +kernel
/-- Rows 137344 to 137351. -/
theorem rows016 : run test 137344 8 = true := by decide +kernel
/-- Rows 137352 to 137359. -/
theorem rows017 : run test 137352 8 = true := by decide +kernel
/-- Rows 137360 to 137367. -/
theorem rows018 : run test 137360 8 = true := by decide +kernel
/-- Rows 137368 to 137375. -/
theorem rows019 : run test 137368 8 = true := by decide +kernel
/-- Rows 137376 to 137383. -/
theorem rows020 : run test 137376 8 = true := by decide +kernel
/-- Rows 137384 to 137391. -/
theorem rows021 : run test 137384 8 = true := by decide +kernel
/-- Rows 137392 to 137399. -/
theorem rows022 : run test 137392 8 = true := by decide +kernel
/-- Rows 137400 to 137407. -/
theorem rows023 : run test 137400 8 = true := by decide +kernel
/-- Rows 137408 to 137415. -/
theorem rows024 : run test 137408 8 = true := by decide +kernel
/-- Rows 137416 to 137423. -/
theorem rows025 : run test 137416 8 = true := by decide +kernel
/-- Rows 137424 to 137431. -/
theorem rows026 : run test 137424 8 = true := by decide +kernel
/-- Rows 137432 to 137439. -/
theorem rows027 : run test 137432 8 = true := by decide +kernel
/-- Rows 137440 to 137447. -/
theorem rows028 : run test 137440 8 = true := by decide +kernel
/-- Rows 137448 to 137455. -/
theorem rows029 : run test 137448 8 = true := by decide +kernel
/-- Rows 137456 to 137463. -/
theorem rows030 : run test 137456 8 = true := by decide +kernel
/-- Rows 137464 to 137471. -/
theorem rows031 : run test 137464 8 = true := by decide +kernel
/-- Rows 137472 to 137479. -/
theorem rows032 : run test 137472 8 = true := by decide +kernel
/-- Rows 137480 to 137487. -/
theorem rows033 : run test 137480 8 = true := by decide +kernel
/-- Rows 137488 to 137495. -/
theorem rows034 : run test 137488 8 = true := by decide +kernel
/-- Rows 137496 to 137503. -/
theorem rows035 : run test 137496 8 = true := by decide +kernel
/-- Rows 137504 to 137511. -/
theorem rows036 : run test 137504 8 = true := by decide +kernel
/-- Rows 137512 to 137519. -/
theorem rows037 : run test 137512 8 = true := by decide +kernel
/-- Rows 137520 to 137527. -/
theorem rows038 : run test 137520 8 = true := by decide +kernel
/-- Rows 137528 to 137535. -/
theorem rows039 : run test 137528 8 = true := by decide +kernel
/-- Rows 137536 to 137543. -/
theorem rows040 : run test 137536 8 = true := by decide +kernel
/-- Rows 137544 to 137551. -/
theorem rows041 : run test 137544 8 = true := by decide +kernel
/-- Rows 137552 to 137559. -/
theorem rows042 : run test 137552 8 = true := by decide +kernel
/-- Rows 137560 to 137567. -/
theorem rows043 : run test 137560 8 = true := by decide +kernel
/-- Rows 137568 to 137575. -/
theorem rows044 : run test 137568 8 = true := by decide +kernel
/-- Rows 137576 to 137583. -/
theorem rows045 : run test 137576 8 = true := by decide +kernel
/-- Rows 137584 to 137591. -/
theorem rows046 : run test 137584 8 = true := by decide +kernel
/-- Rows 137592 to 137599. -/
theorem rows047 : run test 137592 8 = true := by decide +kernel
/-- Rows 137600 to 137607. -/
theorem rows048 : run test 137600 8 = true := by decide +kernel
/-- Rows 137608 to 137615. -/
theorem rows049 : run test 137608 8 = true := by decide +kernel
/-- Rows 137616 to 137623. -/
theorem rows050 : run test 137616 8 = true := by decide +kernel
/-- Rows 137624 to 137631. -/
theorem rows051 : run test 137624 8 = true := by decide +kernel
/-- Rows 137632 to 137639. -/
theorem rows052 : run test 137632 8 = true := by decide +kernel
/-- Rows 137640 to 137647. -/
theorem rows053 : run test 137640 8 = true := by decide +kernel
/-- Rows 137648 to 137655. -/
theorem rows054 : run test 137648 8 = true := by decide +kernel
/-- Rows 137656 to 137663. -/
theorem rows055 : run test 137656 8 = true := by decide +kernel
/-- Rows 137664 to 137671. -/
theorem rows056 : run test 137664 8 = true := by decide +kernel
/-- Rows 137672 to 137679. -/
theorem rows057 : run test 137672 8 = true := by decide +kernel
/-- Rows 137680 to 137687. -/
theorem rows058 : run test 137680 8 = true := by decide +kernel
/-- Rows 137688 to 137695. -/
theorem rows059 : run test 137688 8 = true := by decide +kernel
/-- Rows 137696 to 137703. -/
theorem rows060 : run test 137696 8 = true := by decide +kernel
/-- Rows 137704 to 137711. -/
theorem rows061 : run test 137704 8 = true := by decide +kernel
/-- Rows 137712 to 137719. -/
theorem rows062 : run test 137712 8 = true := by decide +kernel
/-- Rows 137720 to 137727. -/
theorem rows063 : run test 137720 8 = true := by decide +kernel
/-- Rows 137728 to 137735. -/
theorem rows064 : run test 137728 8 = true := by decide +kernel
/-- Rows 137736 to 137743. -/
theorem rows065 : run test 137736 8 = true := by decide +kernel
/-- Rows 137744 to 137751. -/
theorem rows066 : run test 137744 8 = true := by decide +kernel
/-- Rows 137752 to 137759. -/
theorem rows067 : run test 137752 8 = true := by decide +kernel
/-- Rows 137760 to 137767. -/
theorem rows068 : run test 137760 8 = true := by decide +kernel
/-- Rows 137768 to 137775. -/
theorem rows069 : run test 137768 8 = true := by decide +kernel
/-- Rows 137776 to 137783. -/
theorem rows070 : run test 137776 8 = true := by decide +kernel
/-- Rows 137784 to 137791. -/
theorem rows071 : run test 137784 8 = true := by decide +kernel
/-- Rows 137792 to 137799. -/
theorem rows072 : run test 137792 8 = true := by decide +kernel
/-- Rows 137800 to 137807. -/
theorem rows073 : run test 137800 8 = true := by decide +kernel
/-- Rows 137808 to 137815. -/
theorem rows074 : run test 137808 8 = true := by decide +kernel
/-- Rows 137816 to 137823. -/
theorem rows075 : run test 137816 8 = true := by decide +kernel
/-- Rows 137824 to 137831. -/
theorem rows076 : run test 137824 8 = true := by decide +kernel
/-- Rows 137832 to 137839. -/
theorem rows077 : run test 137832 8 = true := by decide +kernel
/-- Rows 137840 to 137847. -/
theorem rows078 : run test 137840 8 = true := by decide +kernel
/-- Rows 137848 to 137855. -/
theorem rows079 : run test 137848 8 = true := by decide +kernel
/-- Rows 137856 to 137863. -/
theorem rows080 : run test 137856 8 = true := by decide +kernel
/-- Rows 137864 to 137871. -/
theorem rows081 : run test 137864 8 = true := by decide +kernel
/-- Rows 137872 to 137879. -/
theorem rows082 : run test 137872 8 = true := by decide +kernel
/-- Rows 137880 to 137887. -/
theorem rows083 : run test 137880 8 = true := by decide +kernel
/-- Rows 137888 to 137895. -/
theorem rows084 : run test 137888 8 = true := by decide +kernel
/-- Rows 137896 to 137903. -/
theorem rows085 : run test 137896 8 = true := by decide +kernel
/-- Rows 137904 to 137911. -/
theorem rows086 : run test 137904 8 = true := by decide +kernel
/-- Rows 137912 to 137919. -/
theorem rows087 : run test 137912 8 = true := by decide +kernel
/-- Rows 137920 to 137927. -/
theorem rows088 : run test 137920 8 = true := by decide +kernel
/-- Rows 137928 to 137935. -/
theorem rows089 : run test 137928 8 = true := by decide +kernel
/-- Rows 137936 to 137943. -/
theorem rows090 : run test 137936 8 = true := by decide +kernel
/-- Rows 137944 to 137951. -/
theorem rows091 : run test 137944 8 = true := by decide +kernel
/-- Rows 137952 to 137959. -/
theorem rows092 : run test 137952 8 = true := by decide +kernel
/-- Rows 137960 to 137967. -/
theorem rows093 : run test 137960 8 = true := by decide +kernel
/-- Rows 137968 to 137975. -/
theorem rows094 : run test 137968 8 = true := by decide +kernel
/-- Rows 137976 to 137983. -/
theorem rows095 : run test 137976 8 = true := by decide +kernel
/-- Rows 137984 to 137991. -/
theorem rows096 : run test 137984 8 = true := by decide +kernel
/-- Rows 137992 to 137999. -/
theorem rows097 : run test 137992 8 = true := by decide +kernel
/-- Rows 138000 to 138007. -/
theorem rows098 : run test 138000 8 = true := by decide +kernel
/-- Rows 138008 to 138015. -/
theorem rows099 : run test 138008 8 = true := by decide +kernel
/-- Rows 138016 to 138023. -/
theorem rows100 : run test 138016 8 = true := by decide +kernel
/-- Rows 138024 to 138031. -/
theorem rows101 : run test 138024 8 = true := by decide +kernel
/-- Rows 138032 to 138039. -/
theorem rows102 : run test 138032 8 = true := by decide +kernel
/-- Rows 138040 to 138047. -/
theorem rows103 : run test 138040 8 = true := by decide +kernel
/-- Rows 138048 to 138055. -/
theorem rows104 : run test 138048 8 = true := by decide +kernel
/-- Rows 138056 to 138063. -/
theorem rows105 : run test 138056 8 = true := by decide +kernel
/-- Rows 138064 to 138071. -/
theorem rows106 : run test 138064 8 = true := by decide +kernel
/-- Rows 138072 to 138079. -/
theorem rows107 : run test 138072 8 = true := by decide +kernel
/-- Rows 138080 to 138087. -/
theorem rows108 : run test 138080 8 = true := by decide +kernel
/-- Rows 138088 to 138095. -/
theorem rows109 : run test 138088 8 = true := by decide +kernel
/-- Rows 138096 to 138103. -/
theorem rows110 : run test 138096 8 = true := by decide +kernel
/-- Rows 138104 to 138111. -/
theorem rows111 : run test 138104 8 = true := by decide +kernel
/-- Rows 138112 to 138119. -/
theorem rows112 : run test 138112 8 = true := by decide +kernel
/-- Rows 138120 to 138127. -/
theorem rows113 : run test 138120 8 = true := by decide +kernel
/-- Rows 138128 to 138135. -/
theorem rows114 : run test 138128 8 = true := by decide +kernel
/-- Rows 138136 to 138143. -/
theorem rows115 : run test 138136 8 = true := by decide +kernel
/-- Rows 138144 to 138151. -/
theorem rows116 : run test 138144 8 = true := by decide +kernel
/-- Rows 138152 to 138159. -/
theorem rows117 : run test 138152 8 = true := by decide +kernel
/-- Rows 138160 to 138167. -/
theorem rows118 : run test 138160 8 = true := by decide +kernel
/-- Rows 138168 to 138175. -/
theorem rows119 : run test 138168 8 = true := by decide +kernel
/-- Rows 138176 to 138183. -/
theorem rows120 : run test 138176 8 = true := by decide +kernel
/-- Rows 138184 to 138191. -/
theorem rows121 : run test 138184 8 = true := by decide +kernel
/-- Rows 138192 to 138199. -/
theorem rows122 : run test 138192 8 = true := by decide +kernel
/-- Rows 138200 to 138207. -/
theorem rows123 : run test 138200 8 = true := by decide +kernel
/-- Rows 138208 to 138215. -/
theorem rows124 : run test 138208 8 = true := by decide +kernel
/-- Rows 138216 to 138223. -/
theorem rows125 : run test 138216 8 = true := by decide +kernel
/-- Rows 138224 to 138231. -/
theorem rows126 : run test 138224 8 = true := by decide +kernel
/-- Rows 138232 to 138239. -/
theorem rows127 : run test 138232 8 = true := by decide +kernel

/-- Rows 137216 to 137343 pass. -/
theorem upto0016 : Upto test 137216 128 :=
  Upto.nil (p := test) (a := 137216) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 137216 to 137471 pass. -/
theorem upto0032 : Upto test 137216 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 137216 to 137599 pass. -/
theorem upto0048 : Upto test 137216 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 137216 to 137727 pass. -/
theorem upto0064 : Upto test 137216 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 137216 to 137855 pass. -/
theorem upto0080 : Upto test 137216 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 137216 to 137983 pass. -/
theorem upto0096 : Upto test 137216 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 137216 to 138111 pass. -/
theorem upto0112 : Upto test 137216 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 137216 to 138239 pass. -/
theorem rows : Upto test 137216 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part134

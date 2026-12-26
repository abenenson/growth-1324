import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part155
import Growth1324.Upper.Data.Rows.Outputs.Part156

/-! Rows 241664 to 242687 of the row test, window 236 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part236` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part236
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[425,428,430,743,745,746,923,925,939,943,944,945,946,947],[236],[53,
    92,93,115,117,118],[5936,5937,5938,6000,6001,6002,6003,6004,6005,6006,6007,6008,6009,6010,6011,6012,6013,6014,
    6015,6016,6017,10124,10125,10126,10141,10142,10143,10144,10145,10146,10147,10148,10149,10150,10151,10152,10153,
    10154,10155,10156,10157,11977,11978,11994,11996,11997,11998,11999,12000,12001,12002,12004,12005,12006,12007,12008,
    12009,12128,12149,12150,12151,12152,12153,12154,12155,12156,12157,12158,12159,12160,12161,12162,12163,12164,12165,
    12166,12167,12168,12169,12170,12171,12172,12173,12174,12175,12176,12177,12178,12179,12180,12181],[53,93,115,118],
    [510,511,512,514,719,720,821,822],[39],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 923 (.fork 743 (.fork 428 (.fork 425 (.one 425 Edges.chunk00425) (.one 428
    Edges.chunk00428)) (.fork 430 (.one 430 Edges.chunk00430) (.one 743 Edges.chunk00743))) (.fork 746 (.fork 745
    (.one 745 Edges.chunk00745) (.one 746 Edges.chunk00746)) (.one 923 Edges.chunk00923))) (.fork 944 (.fork 939
    (.fork 925 (.one 925 Edges.chunk00925) (.one 939 Edges.chunk00939)) (.fork 943 (.one 943 Edges.chunk00943)
    (.one 944 Edges.chunk00944))) (.fork 946 (.fork 945 (.one 945 Edges.chunk00945) (.one 946 Edges.chunk00946))
    (.one 947 Edges.chunk00947))))
  gauge := ChunkTree.get (.one 236 Gauges.chunk00236)
  start := ChunkTree.get (.fork 93 (.fork 92 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 92
    OutputStarts.chunk00092)) (.one 93 OutputStarts.chunk00093)) (.fork 117 (.fork 115 (.one 115
    OutputStarts.chunk00115) (.one 117 OutputStarts.chunk00117)) (.one 118 OutputStarts.chunk00118)))
  out := ChunkTree.get (.fork 11997 (.fork 10125 (.fork 6008 (.fork 6002 (.fork 5938 (.fork 5937 (.fork 5936
    (.one 5936 Outputs.chunk05936) (.one 5937 Outputs.chunk05937)) (.one 5938 Outputs.chunk05938)) (.fork 6001
    (.fork 6000 (.one 6000 Outputs.chunk06000) (.one 6001 Outputs.chunk06001)) (.one 6002 Outputs.chunk06002)))
    (.fork 6005 (.fork 6004 (.fork 6003 (.one 6003 Outputs.chunk06003) (.one 6004 Outputs.chunk06004)) (.one 6005
    Outputs.chunk06005)) (.fork 6007 (.fork 6006 (.one 6006 Outputs.chunk06006) (.one 6007 Outputs.chunk06007))
    (.one 6008 Outputs.chunk06008)))) (.fork 6014 (.fork 6011 (.fork 6010 (.fork 6009 (.one 6009 Outputs.chunk06009)
    (.one 6010 Outputs.chunk06010)) (.one 6011 Outputs.chunk06011)) (.fork 6013 (.fork 6012 (.one 6012
    Outputs.chunk06012) (.one 6013 Outputs.chunk06013)) (.one 6014 Outputs.chunk06014))) (.fork 6017 (.fork 6016
    (.fork 6015 (.one 6015 Outputs.chunk06015) (.one 6016 Outputs.chunk06016)) (.one 6017 Outputs.chunk06017))
    (.fork 10124 (.one 10124 Outputs.chunk10124) (.one 10125 Outputs.chunk10125))))) (.fork 10151 (.fork 10145
    (.fork 10142 (.fork 10141 (.fork 10126 (.one 10126 Outputs.chunk10126) (.one 10141 Outputs.chunk10141))
    (.one 10142 Outputs.chunk10142)) (.fork 10144 (.fork 10143 (.one 10143 Outputs.chunk10143) (.one 10144
    Outputs.chunk10144)) (.one 10145 Outputs.chunk10145))) (.fork 10148 (.fork 10147 (.fork 10146 (.one 10146
    Outputs.chunk10146) (.one 10147 Outputs.chunk10147)) (.one 10148 Outputs.chunk10148)) (.fork 10150 (.fork 10149
    (.one 10149 Outputs.chunk10149) (.one 10150 Outputs.chunk10150)) (.one 10151 Outputs.chunk10151)))) (.fork 10157
    (.fork 10154 (.fork 10153 (.fork 10152 (.one 10152 Outputs.chunk10152) (.one 10153 Outputs.chunk10153))
    (.one 10154 Outputs.chunk10154)) (.fork 10156 (.fork 10155 (.one 10155 Outputs.chunk10155) (.one 10156
    Outputs.chunk10156)) (.one 10157 Outputs.chunk10157))) (.fork 11994 (.fork 11978 (.fork 11977 (.one 11977
    Outputs.chunk11977) (.one 11978 Outputs.chunk11978)) (.one 11994 Outputs.chunk11994)) (.fork 11996 (.one 11996
    Outputs.chunk11996) (.one 11997 Outputs.chunk11997)))))) (.fork 12159 (.fork 12128 (.fork 12004 (.fork 12000
    (.fork 11999 (.fork 11998 (.one 11998 Outputs.chunk11998) (.one 11999 Outputs.chunk11999)) (.one 12000
    Outputs.chunk12000)) (.fork 12002 (.fork 12001 (.one 12001 Outputs.chunk12001) (.one 12002 Outputs.chunk12002))
    (.one 12004 Outputs.chunk12004))) (.fork 12007 (.fork 12006 (.fork 12005 (.one 12005 Outputs.chunk12005)
    (.one 12006 Outputs.chunk12006)) (.one 12007 Outputs.chunk12007)) (.fork 12009 (.fork 12008 (.one 12008
    Outputs.chunk12008) (.one 12009 Outputs.chunk12009)) (.one 12128 Outputs.chunk12128)))) (.fork 12154 (.fork 12151
    (.fork 12150 (.fork 12149 (.one 12149 Outputs.chunk12149) (.one 12150 Outputs.chunk12150)) (.one 12151
    Outputs.chunk12151)) (.fork 12153 (.fork 12152 (.one 12152 Outputs.chunk12152) (.one 12153 Outputs.chunk12153))
    (.one 12154 Outputs.chunk12154))) (.fork 12157 (.fork 12156 (.fork 12155 (.one 12155 Outputs.chunk12155)
    (.one 12156 Outputs.chunk12156)) (.one 12157 Outputs.chunk12157)) (.fork 12158 (.one 12158 Outputs.chunk12158)
    (.one 12159 Outputs.chunk12159))))) (.fork 12170 (.fork 12165 (.fork 12162 (.fork 12161 (.fork 12160 (.one 12160
    Outputs.chunk12160) (.one 12161 Outputs.chunk12161)) (.one 12162 Outputs.chunk12162)) (.fork 12164 (.fork 12163
    (.one 12163 Outputs.chunk12163) (.one 12164 Outputs.chunk12164)) (.one 12165 Outputs.chunk12165))) (.fork 12168
    (.fork 12167 (.fork 12166 (.one 12166 Outputs.chunk12166) (.one 12167 Outputs.chunk12167)) (.one 12168
    Outputs.chunk12168)) (.fork 12169 (.one 12169 Outputs.chunk12169) (.one 12170 Outputs.chunk12170)))) (.fork 12176
    (.fork 12173 (.fork 12172 (.fork 12171 (.one 12171 Outputs.chunk12171) (.one 12172 Outputs.chunk12172))
    (.one 12173 Outputs.chunk12173)) (.fork 12175 (.fork 12174 (.one 12174 Outputs.chunk12174) (.one 12175
    Outputs.chunk12175)) (.one 12176 Outputs.chunk12176))) (.fork 12179 (.fork 12178 (.fork 12177 (.one 12177
    Outputs.chunk12177) (.one 12178 Outputs.chunk12178)) (.one 12179 Outputs.chunk12179)) (.fork 12180 (.one 12180
    Outputs.chunk12180) (.one 12181 Outputs.chunk12181)))))))
  cstart := ChunkTree.get (.fork 93 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 93 CopyStarts.chunk00093))
    (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 118 CopyStarts.chunk00118)))
  copy := ChunkTree.get (.fork 514 (.fork 511 (.fork 510 (.one 510 Copies.chunk00510) (.one 511 Copies.chunk00511))
    (.fork 512 (.one 512 Copies.chunk00512) (.one 514 Copies.chunk00514))) (.fork 720 (.fork 719 (.one 719
    Copies.chunk00719) (.one 720 Copies.chunk00720)) (.fork 821 (.one 821 Copies.chunk00821) (.one 822
    Copies.chunk00822))))
  label := ChunkTree.get (.one 39 Labels.chunk00039)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 241664 to 241671. -/
theorem rows000 : run test 241664 8 = true := by decide +kernel
/-- Rows 241672 to 241679. -/
theorem rows001 : run test 241672 8 = true := by decide +kernel
/-- Rows 241680 to 241687. -/
theorem rows002 : run test 241680 8 = true := by decide +kernel
/-- Rows 241688 to 241695. -/
theorem rows003 : run test 241688 8 = true := by decide +kernel
/-- Rows 241696 to 241703. -/
theorem rows004 : run test 241696 8 = true := by decide +kernel
/-- Rows 241704 to 241711. -/
theorem rows005 : run test 241704 8 = true := by decide +kernel
/-- Rows 241712 to 241719. -/
theorem rows006 : run test 241712 8 = true := by decide +kernel
/-- Rows 241720 to 241727. -/
theorem rows007 : run test 241720 8 = true := by decide +kernel
/-- Rows 241728 to 241735. -/
theorem rows008 : run test 241728 8 = true := by decide +kernel
/-- Rows 241736 to 241743. -/
theorem rows009 : run test 241736 8 = true := by decide +kernel
/-- Rows 241744 to 241751. -/
theorem rows010 : run test 241744 8 = true := by decide +kernel
/-- Rows 241752 to 241759. -/
theorem rows011 : run test 241752 8 = true := by decide +kernel
/-- Rows 241760 to 241767. -/
theorem rows012 : run test 241760 8 = true := by decide +kernel
/-- Rows 241768 to 241775. -/
theorem rows013 : run test 241768 8 = true := by decide +kernel
/-- Rows 241776 to 241783. -/
theorem rows014 : run test 241776 8 = true := by decide +kernel
/-- Rows 241784 to 241791. -/
theorem rows015 : run test 241784 8 = true := by decide +kernel
/-- Rows 241792 to 241799. -/
theorem rows016 : run test 241792 8 = true := by decide +kernel
/-- Rows 241800 to 241807. -/
theorem rows017 : run test 241800 8 = true := by decide +kernel
/-- Rows 241808 to 241815. -/
theorem rows018 : run test 241808 8 = true := by decide +kernel
/-- Rows 241816 to 241823. -/
theorem rows019 : run test 241816 8 = true := by decide +kernel
/-- Rows 241824 to 241831. -/
theorem rows020 : run test 241824 8 = true := by decide +kernel
/-- Rows 241832 to 241839. -/
theorem rows021 : run test 241832 8 = true := by decide +kernel
/-- Rows 241840 to 241847. -/
theorem rows022 : run test 241840 8 = true := by decide +kernel
/-- Rows 241848 to 241855. -/
theorem rows023 : run test 241848 8 = true := by decide +kernel
/-- Rows 241856 to 241863. -/
theorem rows024 : run test 241856 8 = true := by decide +kernel
/-- Rows 241864 to 241871. -/
theorem rows025 : run test 241864 8 = true := by decide +kernel
/-- Rows 241872 to 241879. -/
theorem rows026 : run test 241872 8 = true := by decide +kernel
/-- Rows 241880 to 241887. -/
theorem rows027 : run test 241880 8 = true := by decide +kernel
/-- Rows 241888 to 241895. -/
theorem rows028 : run test 241888 8 = true := by decide +kernel
/-- Rows 241896 to 241903. -/
theorem rows029 : run test 241896 8 = true := by decide +kernel
/-- Rows 241904 to 241911. -/
theorem rows030 : run test 241904 8 = true := by decide +kernel
/-- Rows 241912 to 241919. -/
theorem rows031 : run test 241912 8 = true := by decide +kernel
/-- Rows 241920 to 241927. -/
theorem rows032 : run test 241920 8 = true := by decide +kernel
/-- Rows 241928 to 241935. -/
theorem rows033 : run test 241928 8 = true := by decide +kernel
/-- Rows 241936 to 241943. -/
theorem rows034 : run test 241936 8 = true := by decide +kernel
/-- Rows 241944 to 241951. -/
theorem rows035 : run test 241944 8 = true := by decide +kernel
/-- Rows 241952 to 241959. -/
theorem rows036 : run test 241952 8 = true := by decide +kernel
/-- Rows 241960 to 241967. -/
theorem rows037 : run test 241960 8 = true := by decide +kernel
/-- Rows 241968 to 241975. -/
theorem rows038 : run test 241968 8 = true := by decide +kernel
/-- Rows 241976 to 241983. -/
theorem rows039 : run test 241976 8 = true := by decide +kernel
/-- Rows 241984 to 241991. -/
theorem rows040 : run test 241984 8 = true := by decide +kernel
/-- Rows 241992 to 241999. -/
theorem rows041 : run test 241992 8 = true := by decide +kernel
/-- Rows 242000 to 242007. -/
theorem rows042 : run test 242000 8 = true := by decide +kernel
/-- Rows 242008 to 242015. -/
theorem rows043 : run test 242008 8 = true := by decide +kernel
/-- Rows 242016 to 242023. -/
theorem rows044 : run test 242016 8 = true := by decide +kernel
/-- Rows 242024 to 242031. -/
theorem rows045 : run test 242024 8 = true := by decide +kernel
/-- Rows 242032 to 242039. -/
theorem rows046 : run test 242032 8 = true := by decide +kernel
/-- Rows 242040 to 242047. -/
theorem rows047 : run test 242040 8 = true := by decide +kernel
/-- Rows 242048 to 242055. -/
theorem rows048 : run test 242048 8 = true := by decide +kernel
/-- Rows 242056 to 242063. -/
theorem rows049 : run test 242056 8 = true := by decide +kernel
/-- Rows 242064 to 242071. -/
theorem rows050 : run test 242064 8 = true := by decide +kernel
/-- Rows 242072 to 242079. -/
theorem rows051 : run test 242072 8 = true := by decide +kernel
/-- Rows 242080 to 242087. -/
theorem rows052 : run test 242080 8 = true := by decide +kernel
/-- Rows 242088 to 242095. -/
theorem rows053 : run test 242088 8 = true := by decide +kernel
/-- Rows 242096 to 242103. -/
theorem rows054 : run test 242096 8 = true := by decide +kernel
/-- Rows 242104 to 242111. -/
theorem rows055 : run test 242104 8 = true := by decide +kernel
/-- Rows 242112 to 242119. -/
theorem rows056 : run test 242112 8 = true := by decide +kernel
/-- Rows 242120 to 242127. -/
theorem rows057 : run test 242120 8 = true := by decide +kernel
/-- Rows 242128 to 242135. -/
theorem rows058 : run test 242128 8 = true := by decide +kernel
/-- Rows 242136 to 242143. -/
theorem rows059 : run test 242136 8 = true := by decide +kernel
/-- Rows 242144 to 242151. -/
theorem rows060 : run test 242144 8 = true := by decide +kernel
/-- Rows 242152 to 242159. -/
theorem rows061 : run test 242152 8 = true := by decide +kernel
/-- Rows 242160 to 242167. -/
theorem rows062 : run test 242160 8 = true := by decide +kernel
/-- Rows 242168 to 242175. -/
theorem rows063 : run test 242168 8 = true := by decide +kernel
/-- Rows 242176 to 242183. -/
theorem rows064 : run test 242176 8 = true := by decide +kernel
/-- Rows 242184 to 242191. -/
theorem rows065 : run test 242184 8 = true := by decide +kernel
/-- Rows 242192 to 242199. -/
theorem rows066 : run test 242192 8 = true := by decide +kernel
/-- Rows 242200 to 242207. -/
theorem rows067 : run test 242200 8 = true := by decide +kernel
/-- Rows 242208 to 242215. -/
theorem rows068 : run test 242208 8 = true := by decide +kernel
/-- Rows 242216 to 242223. -/
theorem rows069 : run test 242216 8 = true := by decide +kernel
/-- Rows 242224 to 242231. -/
theorem rows070 : run test 242224 8 = true := by decide +kernel
/-- Rows 242232 to 242239. -/
theorem rows071 : run test 242232 8 = true := by decide +kernel
/-- Rows 242240 to 242247. -/
theorem rows072 : run test 242240 8 = true := by decide +kernel
/-- Rows 242248 to 242255. -/
theorem rows073 : run test 242248 8 = true := by decide +kernel
/-- Rows 242256 to 242263. -/
theorem rows074 : run test 242256 8 = true := by decide +kernel
/-- Rows 242264 to 242271. -/
theorem rows075 : run test 242264 8 = true := by decide +kernel
/-- Rows 242272 to 242279. -/
theorem rows076 : run test 242272 8 = true := by decide +kernel
/-- Rows 242280 to 242287. -/
theorem rows077 : run test 242280 8 = true := by decide +kernel
/-- Rows 242288 to 242295. -/
theorem rows078 : run test 242288 8 = true := by decide +kernel
/-- Rows 242296 to 242303. -/
theorem rows079 : run test 242296 8 = true := by decide +kernel
/-- Rows 242304 to 242311. -/
theorem rows080 : run test 242304 8 = true := by decide +kernel
/-- Rows 242312 to 242319. -/
theorem rows081 : run test 242312 8 = true := by decide +kernel
/-- Rows 242320 to 242327. -/
theorem rows082 : run test 242320 8 = true := by decide +kernel
/-- Rows 242328 to 242335. -/
theorem rows083 : run test 242328 8 = true := by decide +kernel
/-- Rows 242336 to 242343. -/
theorem rows084 : run test 242336 8 = true := by decide +kernel
/-- Rows 242344 to 242351. -/
theorem rows085 : run test 242344 8 = true := by decide +kernel
/-- Rows 242352 to 242359. -/
theorem rows086 : run test 242352 8 = true := by decide +kernel
/-- Rows 242360 to 242367. -/
theorem rows087 : run test 242360 8 = true := by decide +kernel
/-- Rows 242368 to 242375. -/
theorem rows088 : run test 242368 8 = true := by decide +kernel
/-- Rows 242376 to 242383. -/
theorem rows089 : run test 242376 8 = true := by decide +kernel
/-- Rows 242384 to 242391. -/
theorem rows090 : run test 242384 8 = true := by decide +kernel
/-- Rows 242392 to 242399. -/
theorem rows091 : run test 242392 8 = true := by decide +kernel
/-- Rows 242400 to 242407. -/
theorem rows092 : run test 242400 8 = true := by decide +kernel
/-- Rows 242408 to 242415. -/
theorem rows093 : run test 242408 8 = true := by decide +kernel
/-- Rows 242416 to 242423. -/
theorem rows094 : run test 242416 8 = true := by decide +kernel
/-- Rows 242424 to 242431. -/
theorem rows095 : run test 242424 8 = true := by decide +kernel
/-- Rows 242432 to 242439. -/
theorem rows096 : run test 242432 8 = true := by decide +kernel
/-- Rows 242440 to 242447. -/
theorem rows097 : run test 242440 8 = true := by decide +kernel
/-- Rows 242448 to 242455. -/
theorem rows098 : run test 242448 8 = true := by decide +kernel
/-- Rows 242456 to 242463. -/
theorem rows099 : run test 242456 8 = true := by decide +kernel
/-- Rows 242464 to 242471. -/
theorem rows100 : run test 242464 8 = true := by decide +kernel
/-- Rows 242472 to 242479. -/
theorem rows101 : run test 242472 8 = true := by decide +kernel
/-- Rows 242480 to 242487. -/
theorem rows102 : run test 242480 8 = true := by decide +kernel
/-- Rows 242488 to 242495. -/
theorem rows103 : run test 242488 8 = true := by decide +kernel
/-- Rows 242496 to 242503. -/
theorem rows104 : run test 242496 8 = true := by decide +kernel
/-- Rows 242504 to 242511. -/
theorem rows105 : run test 242504 8 = true := by decide +kernel
/-- Rows 242512 to 242519. -/
theorem rows106 : run test 242512 8 = true := by decide +kernel
/-- Rows 242520 to 242527. -/
theorem rows107 : run test 242520 8 = true := by decide +kernel
/-- Rows 242528 to 242535. -/
theorem rows108 : run test 242528 8 = true := by decide +kernel
/-- Rows 242536 to 242543. -/
theorem rows109 : run test 242536 8 = true := by decide +kernel
/-- Rows 242544 to 242551. -/
theorem rows110 : run test 242544 8 = true := by decide +kernel
/-- Rows 242552 to 242559. -/
theorem rows111 : run test 242552 8 = true := by decide +kernel
/-- Rows 242560 to 242567. -/
theorem rows112 : run test 242560 8 = true := by decide +kernel
/-- Rows 242568 to 242575. -/
theorem rows113 : run test 242568 8 = true := by decide +kernel
/-- Rows 242576 to 242583. -/
theorem rows114 : run test 242576 8 = true := by decide +kernel
/-- Rows 242584 to 242591. -/
theorem rows115 : run test 242584 8 = true := by decide +kernel
/-- Rows 242592 to 242599. -/
theorem rows116 : run test 242592 8 = true := by decide +kernel
/-- Rows 242600 to 242607. -/
theorem rows117 : run test 242600 8 = true := by decide +kernel
/-- Rows 242608 to 242615. -/
theorem rows118 : run test 242608 8 = true := by decide +kernel
/-- Rows 242616 to 242623. -/
theorem rows119 : run test 242616 8 = true := by decide +kernel
/-- Rows 242624 to 242631. -/
theorem rows120 : run test 242624 8 = true := by decide +kernel
/-- Rows 242632 to 242639. -/
theorem rows121 : run test 242632 8 = true := by decide +kernel
/-- Rows 242640 to 242647. -/
theorem rows122 : run test 242640 8 = true := by decide +kernel
/-- Rows 242648 to 242655. -/
theorem rows123 : run test 242648 8 = true := by decide +kernel
/-- Rows 242656 to 242663. -/
theorem rows124 : run test 242656 8 = true := by decide +kernel
/-- Rows 242664 to 242671. -/
theorem rows125 : run test 242664 8 = true := by decide +kernel
/-- Rows 242672 to 242679. -/
theorem rows126 : run test 242672 8 = true := by decide +kernel
/-- Rows 242680 to 242687. -/
theorem rows127 : run test 242680 8 = true := by decide +kernel

/-- Rows 241664 to 241791 pass. -/
theorem upto0016 : Upto test 241664 128 :=
  Upto.nil (p := test) (a := 241664) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 241664 to 241919 pass. -/
theorem upto0032 : Upto test 241664 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 241664 to 242047 pass. -/
theorem upto0048 : Upto test 241664 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 241664 to 242175 pass. -/
theorem upto0064 : Upto test 241664 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 241664 to 242303 pass. -/
theorem upto0080 : Upto test 241664 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 241664 to 242431 pass. -/
theorem upto0096 : Upto test 241664 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 241664 to 242559 pass. -/
theorem upto0112 : Upto test 241664 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 241664 to 242687 pass. -/
theorem rows : Upto test 241664 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part236

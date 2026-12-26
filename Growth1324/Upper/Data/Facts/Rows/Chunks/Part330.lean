import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part190
import Growth1324.Upper.Data.Rows.Outputs.Part191

/-! Rows 337920 to 338943 of the row test, window 330 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part330` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part330
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[731,732,733,735,736,737,738,1163,1164,1165,1166,1319,1320,1321,1322,
    1323],[330],[91,92,145,164,165],[9941,9942,9943,9944,9946,9955,9956,9958,9959,9967,9988,9989,10003,10004,10005,
    10006,10008,10009,10010,10011,10012,10013,10015,10025,10026,10027,10028,10030,10031,10042,13874,13875,13876,13877,
    13878,13879,13880,13881,13882,13883,13884,13886,13887,13888,13889,13890,13891,13892,13893,13894,13895,13896,13897,
    13898,13899,13901,14886,14887,14888,14889,14890,14891,14892,14893,14894,14895,14896,14897,14898,14899,14900,14901,
    14902,14903,14904,14905,14906,14907,14908,14909,14910,14911,14912,14913],[91,92,145,165],[699,700,701,702,703,704,
    705,706,707,708,709,710,962,963,964,965],[75],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1163 (.fork 735 (.fork 732 (.fork 731 (.one 731 Edges.chunk00731) (.one 732
    Edges.chunk00732)) (.fork 733 (.one 733 Edges.chunk00733) (.one 735 Edges.chunk00735))) (.fork 737 (.fork 736
    (.one 736 Edges.chunk00736) (.one 737 Edges.chunk00737)) (.fork 738 (.one 738 Edges.chunk00738) (.one 1163
    Edges.chunk01163)))) (.fork 1319 (.fork 1165 (.fork 1164 (.one 1164 Edges.chunk01164) (.one 1165
    Edges.chunk01165)) (.fork 1166 (.one 1166 Edges.chunk01166) (.one 1319 Edges.chunk01319))) (.fork 1321
    (.fork 1320 (.one 1320 Edges.chunk01320) (.one 1321 Edges.chunk01321)) (.fork 1322 (.one 1322 Edges.chunk01322)
    (.one 1323 Edges.chunk01323)))))
  gauge := ChunkTree.get (.one 330 Gauges.chunk00330)
  start := ChunkTree.get (.fork 145 (.fork 92 (.fork 91 (.one 91 OutputStarts.chunk00091) (.one 92
    OutputStarts.chunk00092)) (.one 145 OutputStarts.chunk00145)) (.fork 164 (.one 164 OutputStarts.chunk00164)
    (.one 165 OutputStarts.chunk00165)))
  out := ChunkTree.get (.fork 13886 (.fork 10012 (.fork 9988 (.fork 9955 (.fork 9943 (.fork 9942 (.fork 9941
    (.one 9941 Outputs.chunk09941) (.one 9942 Outputs.chunk09942)) (.one 9943 Outputs.chunk09943)) (.fork 9946
    (.fork 9944 (.one 9944 Outputs.chunk09944) (.one 9946 Outputs.chunk09946)) (.one 9955 Outputs.chunk09955)))
    (.fork 9959 (.fork 9958 (.fork 9956 (.one 9956 Outputs.chunk09956) (.one 9958 Outputs.chunk09958)) (.one 9959
    Outputs.chunk09959)) (.fork 9967 (.one 9967 Outputs.chunk09967) (.one 9988 Outputs.chunk09988)))) (.fork 10006
    (.fork 10004 (.fork 10003 (.fork 9989 (.one 9989 Outputs.chunk09989) (.one 10003 Outputs.chunk10003)) (.one 10004
    Outputs.chunk10004)) (.fork 10005 (.one 10005 Outputs.chunk10005) (.one 10006 Outputs.chunk10006))) (.fork 10010
    (.fork 10009 (.fork 10008 (.one 10008 Outputs.chunk10008) (.one 10009 Outputs.chunk10009)) (.one 10010
    Outputs.chunk10010)) (.fork 10011 (.one 10011 Outputs.chunk10011) (.one 10012 Outputs.chunk10012)))))
    (.fork 13875 (.fork 10028 (.fork 10025 (.fork 10015 (.fork 10013 (.one 10013 Outputs.chunk10013) (.one 10015
    Outputs.chunk10015)) (.one 10025 Outputs.chunk10025)) (.fork 10027 (.fork 10026 (.one 10026 Outputs.chunk10026)
    (.one 10027 Outputs.chunk10027)) (.one 10028 Outputs.chunk10028))) (.fork 10042 (.fork 10031 (.fork 10030
    (.one 10030 Outputs.chunk10030) (.one 10031 Outputs.chunk10031)) (.one 10042 Outputs.chunk10042)) (.fork 13874
    (.one 13874 Outputs.chunk13874) (.one 13875 Outputs.chunk13875)))) (.fork 13880 (.fork 13878 (.fork 13877
    (.fork 13876 (.one 13876 Outputs.chunk13876) (.one 13877 Outputs.chunk13877)) (.one 13878 Outputs.chunk13878))
    (.fork 13879 (.one 13879 Outputs.chunk13879) (.one 13880 Outputs.chunk13880))) (.fork 13883 (.fork 13882
    (.fork 13881 (.one 13881 Outputs.chunk13881) (.one 13882 Outputs.chunk13882)) (.one 13883 Outputs.chunk13883))
    (.fork 13884 (.one 13884 Outputs.chunk13884) (.one 13886 Outputs.chunk13886)))))) (.fork 14892 (.fork 13897
    (.fork 13892 (.fork 13889 (.fork 13888 (.fork 13887 (.one 13887 Outputs.chunk13887) (.one 13888
    Outputs.chunk13888)) (.one 13889 Outputs.chunk13889)) (.fork 13891 (.fork 13890 (.one 13890 Outputs.chunk13890)
    (.one 13891 Outputs.chunk13891)) (.one 13892 Outputs.chunk13892))) (.fork 13895 (.fork 13894 (.fork 13893
    (.one 13893 Outputs.chunk13893) (.one 13894 Outputs.chunk13894)) (.one 13895 Outputs.chunk13895)) (.fork 13896
    (.one 13896 Outputs.chunk13896) (.one 13897 Outputs.chunk13897)))) (.fork 14887 (.fork 13901 (.fork 13899
    (.fork 13898 (.one 13898 Outputs.chunk13898) (.one 13899 Outputs.chunk13899)) (.one 13901 Outputs.chunk13901))
    (.fork 14886 (.one 14886 Outputs.chunk14886) (.one 14887 Outputs.chunk14887))) (.fork 14890 (.fork 14889
    (.fork 14888 (.one 14888 Outputs.chunk14888) (.one 14889 Outputs.chunk14889)) (.one 14890 Outputs.chunk14890))
    (.fork 14891 (.one 14891 Outputs.chunk14891) (.one 14892 Outputs.chunk14892))))) (.fork 14903 (.fork 14898
    (.fork 14895 (.fork 14894 (.fork 14893 (.one 14893 Outputs.chunk14893) (.one 14894 Outputs.chunk14894))
    (.one 14895 Outputs.chunk14895)) (.fork 14897 (.fork 14896 (.one 14896 Outputs.chunk14896) (.one 14897
    Outputs.chunk14897)) (.one 14898 Outputs.chunk14898))) (.fork 14901 (.fork 14900 (.fork 14899 (.one 14899
    Outputs.chunk14899) (.one 14900 Outputs.chunk14900)) (.one 14901 Outputs.chunk14901)) (.fork 14902 (.one 14902
    Outputs.chunk14902) (.one 14903 Outputs.chunk14903)))) (.fork 14908 (.fork 14906 (.fork 14905 (.fork 14904
    (.one 14904 Outputs.chunk14904) (.one 14905 Outputs.chunk14905)) (.one 14906 Outputs.chunk14906)) (.fork 14907
    (.one 14907 Outputs.chunk14907) (.one 14908 Outputs.chunk14908))) (.fork 14911 (.fork 14910 (.fork 14909
    (.one 14909 Outputs.chunk14909) (.one 14910 Outputs.chunk14910)) (.one 14911 Outputs.chunk14911)) (.fork 14912
    (.one 14912 Outputs.chunk14912) (.one 14913 Outputs.chunk14913)))))))
  cstart := ChunkTree.get (.fork 92 (.fork 91 (.one 91 CopyStarts.chunk00091) (.one 92 CopyStarts.chunk00092))
    (.fork 145 (.one 145 CopyStarts.chunk00145) (.one 165 CopyStarts.chunk00165)))
  copy := ChunkTree.get (.fork 706 (.fork 702 (.fork 700 (.fork 699 (.one 699 Copies.chunk00699) (.one 700
    Copies.chunk00700)) (.fork 701 (.one 701 Copies.chunk00701) (.one 702 Copies.chunk00702))) (.fork 704 (.fork 703
    (.one 703 Copies.chunk00703) (.one 704 Copies.chunk00704)) (.fork 705 (.one 705 Copies.chunk00705) (.one 706
    Copies.chunk00706)))) (.fork 710 (.fork 708 (.fork 707 (.one 707 Copies.chunk00707) (.one 708 Copies.chunk00708))
    (.fork 709 (.one 709 Copies.chunk00709) (.one 710 Copies.chunk00710))) (.fork 963 (.fork 962 (.one 962
    Copies.chunk00962) (.one 963 Copies.chunk00963)) (.fork 964 (.one 964 Copies.chunk00964) (.one 965
    Copies.chunk00965)))))
  label := ChunkTree.get (.one 75 Labels.chunk00075)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 337920 to 337927. -/
theorem rows000 : run test 337920 8 = true := by decide +kernel
/-- Rows 337928 to 337935. -/
theorem rows001 : run test 337928 8 = true := by decide +kernel
/-- Rows 337936 to 337943. -/
theorem rows002 : run test 337936 8 = true := by decide +kernel
/-- Rows 337944 to 337951. -/
theorem rows003 : run test 337944 8 = true := by decide +kernel
/-- Rows 337952 to 337959. -/
theorem rows004 : run test 337952 8 = true := by decide +kernel
/-- Rows 337960 to 337967. -/
theorem rows005 : run test 337960 8 = true := by decide +kernel
/-- Rows 337968 to 337975. -/
theorem rows006 : run test 337968 8 = true := by decide +kernel
/-- Rows 337976 to 337983. -/
theorem rows007 : run test 337976 8 = true := by decide +kernel
/-- Rows 337984 to 337991. -/
theorem rows008 : run test 337984 8 = true := by decide +kernel
/-- Rows 337992 to 337999. -/
theorem rows009 : run test 337992 8 = true := by decide +kernel
/-- Rows 338000 to 338007. -/
theorem rows010 : run test 338000 8 = true := by decide +kernel
/-- Rows 338008 to 338015. -/
theorem rows011 : run test 338008 8 = true := by decide +kernel
/-- Rows 338016 to 338023. -/
theorem rows012 : run test 338016 8 = true := by decide +kernel
/-- Rows 338024 to 338031. -/
theorem rows013 : run test 338024 8 = true := by decide +kernel
/-- Rows 338032 to 338039. -/
theorem rows014 : run test 338032 8 = true := by decide +kernel
/-- Rows 338040 to 338047. -/
theorem rows015 : run test 338040 8 = true := by decide +kernel
/-- Rows 338048 to 338055. -/
theorem rows016 : run test 338048 8 = true := by decide +kernel
/-- Rows 338056 to 338063. -/
theorem rows017 : run test 338056 8 = true := by decide +kernel
/-- Rows 338064 to 338071. -/
theorem rows018 : run test 338064 8 = true := by decide +kernel
/-- Rows 338072 to 338079. -/
theorem rows019 : run test 338072 8 = true := by decide +kernel
/-- Rows 338080 to 338087. -/
theorem rows020 : run test 338080 8 = true := by decide +kernel
/-- Rows 338088 to 338095. -/
theorem rows021 : run test 338088 8 = true := by decide +kernel
/-- Rows 338096 to 338103. -/
theorem rows022 : run test 338096 8 = true := by decide +kernel
/-- Rows 338104 to 338111. -/
theorem rows023 : run test 338104 8 = true := by decide +kernel
/-- Rows 338112 to 338119. -/
theorem rows024 : run test 338112 8 = true := by decide +kernel
/-- Rows 338120 to 338127. -/
theorem rows025 : run test 338120 8 = true := by decide +kernel
/-- Rows 338128 to 338135. -/
theorem rows026 : run test 338128 8 = true := by decide +kernel
/-- Rows 338136 to 338143. -/
theorem rows027 : run test 338136 8 = true := by decide +kernel
/-- Rows 338144 to 338151. -/
theorem rows028 : run test 338144 8 = true := by decide +kernel
/-- Rows 338152 to 338159. -/
theorem rows029 : run test 338152 8 = true := by decide +kernel
/-- Rows 338160 to 338167. -/
theorem rows030 : run test 338160 8 = true := by decide +kernel
/-- Rows 338168 to 338175. -/
theorem rows031 : run test 338168 8 = true := by decide +kernel
/-- Rows 338176 to 338183. -/
theorem rows032 : run test 338176 8 = true := by decide +kernel
/-- Rows 338184 to 338191. -/
theorem rows033 : run test 338184 8 = true := by decide +kernel
/-- Rows 338192 to 338199. -/
theorem rows034 : run test 338192 8 = true := by decide +kernel
/-- Rows 338200 to 338207. -/
theorem rows035 : run test 338200 8 = true := by decide +kernel
/-- Rows 338208 to 338215. -/
theorem rows036 : run test 338208 8 = true := by decide +kernel
/-- Rows 338216 to 338223. -/
theorem rows037 : run test 338216 8 = true := by decide +kernel
/-- Rows 338224 to 338231. -/
theorem rows038 : run test 338224 8 = true := by decide +kernel
/-- Rows 338232 to 338239. -/
theorem rows039 : run test 338232 8 = true := by decide +kernel
/-- Rows 338240 to 338247. -/
theorem rows040 : run test 338240 8 = true := by decide +kernel
/-- Rows 338248 to 338255. -/
theorem rows041 : run test 338248 8 = true := by decide +kernel
/-- Rows 338256 to 338263. -/
theorem rows042 : run test 338256 8 = true := by decide +kernel
/-- Rows 338264 to 338271. -/
theorem rows043 : run test 338264 8 = true := by decide +kernel
/-- Rows 338272 to 338279. -/
theorem rows044 : run test 338272 8 = true := by decide +kernel
/-- Rows 338280 to 338287. -/
theorem rows045 : run test 338280 8 = true := by decide +kernel
/-- Rows 338288 to 338295. -/
theorem rows046 : run test 338288 8 = true := by decide +kernel
/-- Rows 338296 to 338303. -/
theorem rows047 : run test 338296 8 = true := by decide +kernel
/-- Rows 338304 to 338311. -/
theorem rows048 : run test 338304 8 = true := by decide +kernel
/-- Rows 338312 to 338319. -/
theorem rows049 : run test 338312 8 = true := by decide +kernel
/-- Rows 338320 to 338327. -/
theorem rows050 : run test 338320 8 = true := by decide +kernel
/-- Rows 338328 to 338335. -/
theorem rows051 : run test 338328 8 = true := by decide +kernel
/-- Rows 338336 to 338343. -/
theorem rows052 : run test 338336 8 = true := by decide +kernel
/-- Rows 338344 to 338351. -/
theorem rows053 : run test 338344 8 = true := by decide +kernel
/-- Rows 338352 to 338359. -/
theorem rows054 : run test 338352 8 = true := by decide +kernel
/-- Rows 338360 to 338367. -/
theorem rows055 : run test 338360 8 = true := by decide +kernel
/-- Rows 338368 to 338375. -/
theorem rows056 : run test 338368 8 = true := by decide +kernel
/-- Rows 338376 to 338383. -/
theorem rows057 : run test 338376 8 = true := by decide +kernel
/-- Rows 338384 to 338391. -/
theorem rows058 : run test 338384 8 = true := by decide +kernel
/-- Rows 338392 to 338399. -/
theorem rows059 : run test 338392 8 = true := by decide +kernel
/-- Rows 338400 to 338407. -/
theorem rows060 : run test 338400 8 = true := by decide +kernel
/-- Rows 338408 to 338415. -/
theorem rows061 : run test 338408 8 = true := by decide +kernel
/-- Rows 338416 to 338423. -/
theorem rows062 : run test 338416 8 = true := by decide +kernel
/-- Rows 338424 to 338431. -/
theorem rows063 : run test 338424 8 = true := by decide +kernel
/-- Rows 338432 to 338439. -/
theorem rows064 : run test 338432 8 = true := by decide +kernel
/-- Rows 338440 to 338447. -/
theorem rows065 : run test 338440 8 = true := by decide +kernel
/-- Rows 338448 to 338455. -/
theorem rows066 : run test 338448 8 = true := by decide +kernel
/-- Rows 338456 to 338463. -/
theorem rows067 : run test 338456 8 = true := by decide +kernel
/-- Rows 338464 to 338471. -/
theorem rows068 : run test 338464 8 = true := by decide +kernel
/-- Rows 338472 to 338479. -/
theorem rows069 : run test 338472 8 = true := by decide +kernel
/-- Rows 338480 to 338487. -/
theorem rows070 : run test 338480 8 = true := by decide +kernel
/-- Rows 338488 to 338495. -/
theorem rows071 : run test 338488 8 = true := by decide +kernel
/-- Rows 338496 to 338503. -/
theorem rows072 : run test 338496 8 = true := by decide +kernel
/-- Rows 338504 to 338511. -/
theorem rows073 : run test 338504 8 = true := by decide +kernel
/-- Rows 338512 to 338519. -/
theorem rows074 : run test 338512 8 = true := by decide +kernel
/-- Rows 338520 to 338527. -/
theorem rows075 : run test 338520 8 = true := by decide +kernel
/-- Rows 338528 to 338535. -/
theorem rows076 : run test 338528 8 = true := by decide +kernel
/-- Rows 338536 to 338543. -/
theorem rows077 : run test 338536 8 = true := by decide +kernel
/-- Rows 338544 to 338551. -/
theorem rows078 : run test 338544 8 = true := by decide +kernel
/-- Rows 338552 to 338559. -/
theorem rows079 : run test 338552 8 = true := by decide +kernel
/-- Rows 338560 to 338567. -/
theorem rows080 : run test 338560 8 = true := by decide +kernel
/-- Rows 338568 to 338575. -/
theorem rows081 : run test 338568 8 = true := by decide +kernel
/-- Rows 338576 to 338583. -/
theorem rows082 : run test 338576 8 = true := by decide +kernel
/-- Rows 338584 to 338591. -/
theorem rows083 : run test 338584 8 = true := by decide +kernel
/-- Rows 338592 to 338599. -/
theorem rows084 : run test 338592 8 = true := by decide +kernel
/-- Rows 338600 to 338607. -/
theorem rows085 : run test 338600 8 = true := by decide +kernel
/-- Rows 338608 to 338615. -/
theorem rows086 : run test 338608 8 = true := by decide +kernel
/-- Rows 338616 to 338623. -/
theorem rows087 : run test 338616 8 = true := by decide +kernel
/-- Rows 338624 to 338631. -/
theorem rows088 : run test 338624 8 = true := by decide +kernel
/-- Rows 338632 to 338639. -/
theorem rows089 : run test 338632 8 = true := by decide +kernel
/-- Rows 338640 to 338647. -/
theorem rows090 : run test 338640 8 = true := by decide +kernel
/-- Rows 338648 to 338655. -/
theorem rows091 : run test 338648 8 = true := by decide +kernel
/-- Rows 338656 to 338663. -/
theorem rows092 : run test 338656 8 = true := by decide +kernel
/-- Rows 338664 to 338671. -/
theorem rows093 : run test 338664 8 = true := by decide +kernel
/-- Rows 338672 to 338679. -/
theorem rows094 : run test 338672 8 = true := by decide +kernel
/-- Rows 338680 to 338687. -/
theorem rows095 : run test 338680 8 = true := by decide +kernel
/-- Rows 338688 to 338695. -/
theorem rows096 : run test 338688 8 = true := by decide +kernel
/-- Rows 338696 to 338703. -/
theorem rows097 : run test 338696 8 = true := by decide +kernel
/-- Rows 338704 to 338711. -/
theorem rows098 : run test 338704 8 = true := by decide +kernel
/-- Rows 338712 to 338719. -/
theorem rows099 : run test 338712 8 = true := by decide +kernel
/-- Rows 338720 to 338727. -/
theorem rows100 : run test 338720 8 = true := by decide +kernel
/-- Rows 338728 to 338735. -/
theorem rows101 : run test 338728 8 = true := by decide +kernel
/-- Rows 338736 to 338743. -/
theorem rows102 : run test 338736 8 = true := by decide +kernel
/-- Rows 338744 to 338751. -/
theorem rows103 : run test 338744 8 = true := by decide +kernel
/-- Rows 338752 to 338759. -/
theorem rows104 : run test 338752 8 = true := by decide +kernel
/-- Rows 338760 to 338767. -/
theorem rows105 : run test 338760 8 = true := by decide +kernel
/-- Rows 338768 to 338775. -/
theorem rows106 : run test 338768 8 = true := by decide +kernel
/-- Rows 338776 to 338783. -/
theorem rows107 : run test 338776 8 = true := by decide +kernel
/-- Rows 338784 to 338791. -/
theorem rows108 : run test 338784 8 = true := by decide +kernel
/-- Rows 338792 to 338799. -/
theorem rows109 : run test 338792 8 = true := by decide +kernel
/-- Rows 338800 to 338807. -/
theorem rows110 : run test 338800 8 = true := by decide +kernel
/-- Rows 338808 to 338815. -/
theorem rows111 : run test 338808 8 = true := by decide +kernel
/-- Rows 338816 to 338823. -/
theorem rows112 : run test 338816 8 = true := by decide +kernel
/-- Rows 338824 to 338831. -/
theorem rows113 : run test 338824 8 = true := by decide +kernel
/-- Rows 338832 to 338839. -/
theorem rows114 : run test 338832 8 = true := by decide +kernel
/-- Rows 338840 to 338847. -/
theorem rows115 : run test 338840 8 = true := by decide +kernel
/-- Rows 338848 to 338855. -/
theorem rows116 : run test 338848 8 = true := by decide +kernel
/-- Rows 338856 to 338863. -/
theorem rows117 : run test 338856 8 = true := by decide +kernel
/-- Rows 338864 to 338871. -/
theorem rows118 : run test 338864 8 = true := by decide +kernel
/-- Rows 338872 to 338879. -/
theorem rows119 : run test 338872 8 = true := by decide +kernel
/-- Rows 338880 to 338887. -/
theorem rows120 : run test 338880 8 = true := by decide +kernel
/-- Rows 338888 to 338895. -/
theorem rows121 : run test 338888 8 = true := by decide +kernel
/-- Rows 338896 to 338903. -/
theorem rows122 : run test 338896 8 = true := by decide +kernel
/-- Rows 338904 to 338911. -/
theorem rows123 : run test 338904 8 = true := by decide +kernel
/-- Rows 338912 to 338919. -/
theorem rows124 : run test 338912 8 = true := by decide +kernel
/-- Rows 338920 to 338927. -/
theorem rows125 : run test 338920 8 = true := by decide +kernel
/-- Rows 338928 to 338935. -/
theorem rows126 : run test 338928 8 = true := by decide +kernel
/-- Rows 338936 to 338943. -/
theorem rows127 : run test 338936 8 = true := by decide +kernel

/-- Rows 337920 to 338047 pass. -/
theorem upto0016 : Upto test 337920 128 :=
  Upto.nil (p := test) (a := 337920) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 337920 to 338175 pass. -/
theorem upto0032 : Upto test 337920 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 337920 to 338303 pass. -/
theorem upto0048 : Upto test 337920 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 337920 to 338431 pass. -/
theorem upto0064 : Upto test 337920 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 337920 to 338559 pass. -/
theorem upto0080 : Upto test 337920 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 337920 to 338687 pass. -/
theorem upto0096 : Upto test 337920 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 337920 to 338815 pass. -/
theorem upto0112 : Upto test 337920 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 337920 to 338943 pass. -/
theorem rows : Upto test 337920 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part330

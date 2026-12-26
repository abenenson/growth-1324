import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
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
import Growth1324.Upper.Data.Rows.Outputs.Part101

/-! Rows 138240 to 139263 of the row test, window 135 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part135` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part135
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[330,331,332,427,501,502,530,532,533,535,536,538,539,540,541,542,543],
    [135],[41,53,62,66,67,68],[4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4027,4028,4029,4030,4042,4043,
    4044,4045,4046,5974,5975,5976,5977,5978,5979,5980,5981,5982,5983,5984,5985,5986,5987,5988,5990,5991,5992,5993,
    5994,7217,7218,7219,7220,7221,7222,7223,7224,7226,7227,7228,7229,7230,7231,7232,7235,7779,7786,7793,7844,7850,
    7856,7863,7869,7870,7871,7872,7873,7874,7875,7876,7877,7878,7879,7880,7881,7882,7883,7884,7885,7886,7887,7888,
    7889,7890,7891,7892,7893,7894,7895,7896,7897,7898,7899,7900,7901,7902,7903,7904,7905,7906,7907,7908,7909,7910,
    7911,7912,7913,7914,7915],[41,53,62,67,68],[390,391,392,510,565],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 533 (.fork 501 (.fork 332 (.fork 331 (.fork 330 (.one 330 Edges.chunk00330) (.one 331
    Edges.chunk00331)) (.one 332 Edges.chunk00332)) (.fork 427 (.one 427 Edges.chunk00427) (.one 501
    Edges.chunk00501))) (.fork 530 (.fork 502 (.one 502 Edges.chunk00502) (.one 530 Edges.chunk00530)) (.fork 532
    (.one 532 Edges.chunk00532) (.one 533 Edges.chunk00533)))) (.fork 539 (.fork 536 (.fork 535 (.one 535
    Edges.chunk00535) (.one 536 Edges.chunk00536)) (.fork 538 (.one 538 Edges.chunk00538) (.one 539
    Edges.chunk00539))) (.fork 541 (.fork 540 (.one 540 Edges.chunk00540) (.one 541 Edges.chunk00541)) (.fork 542
    (.one 542 Edges.chunk00542) (.one 543 Edges.chunk00543)))))
  gauge := ChunkTree.get (.one 135 Gauges.chunk00135)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 67 (.fork 66 (.one 66
    OutputStarts.chunk00066) (.one 67 OutputStarts.chunk00067)) (.one 68 OutputStarts.chunk00068)))
  out := ChunkTree.get (.fork 7232 (.fork 5981 (.fork 4029 (.fork 4022 (.fork 4019 (.fork 4017 (.fork 4016 (.one 4016
    Outputs.chunk04016) (.one 4017 Outputs.chunk04017)) (.fork 4018 (.one 4018 Outputs.chunk04018) (.one 4019
    Outputs.chunk04019))) (.fork 4021 (.fork 4020 (.one 4020 Outputs.chunk04020) (.one 4021 Outputs.chunk04021))
    (.one 4022 Outputs.chunk04022))) (.fork 4026 (.fork 4024 (.fork 4023 (.one 4023 Outputs.chunk04023) (.one 4024
    Outputs.chunk04024)) (.fork 4025 (.one 4025 Outputs.chunk04025) (.one 4026 Outputs.chunk04026))) (.fork 4028
    (.fork 4027 (.one 4027 Outputs.chunk04027) (.one 4028 Outputs.chunk04028)) (.one 4029 Outputs.chunk04029))))
    (.fork 5974 (.fork 4044 (.fork 4042 (.fork 4030 (.one 4030 Outputs.chunk04030) (.one 4042 Outputs.chunk04042))
    (.fork 4043 (.one 4043 Outputs.chunk04043) (.one 4044 Outputs.chunk04044))) (.fork 4046 (.fork 4045 (.one 4045
    Outputs.chunk04045) (.one 4046 Outputs.chunk04046)) (.one 5974 Outputs.chunk05974))) (.fork 5978 (.fork 5976
    (.fork 5975 (.one 5975 Outputs.chunk05975) (.one 5976 Outputs.chunk05976)) (.fork 5977 (.one 5977
    Outputs.chunk05977) (.one 5978 Outputs.chunk05978))) (.fork 5980 (.fork 5979 (.one 5979 Outputs.chunk05979)
    (.one 5980 Outputs.chunk05980)) (.one 5981 Outputs.chunk05981))))) (.fork 7218 (.fork 5988 (.fork 5985
    (.fork 5983 (.fork 5982 (.one 5982 Outputs.chunk05982) (.one 5983 Outputs.chunk05983)) (.fork 5984 (.one 5984
    Outputs.chunk05984) (.one 5985 Outputs.chunk05985))) (.fork 5987 (.fork 5986 (.one 5986 Outputs.chunk05986)
    (.one 5987 Outputs.chunk05987)) (.one 5988 Outputs.chunk05988))) (.fork 5993 (.fork 5991 (.fork 5990 (.one 5990
    Outputs.chunk05990) (.one 5991 Outputs.chunk05991)) (.fork 5992 (.one 5992 Outputs.chunk05992) (.one 5993
    Outputs.chunk05993))) (.fork 7217 (.fork 5994 (.one 5994 Outputs.chunk05994) (.one 7217 Outputs.chunk07217))
    (.one 7218 Outputs.chunk07218)))) (.fork 7226 (.fork 7222 (.fork 7220 (.fork 7219 (.one 7219 Outputs.chunk07219)
    (.one 7220 Outputs.chunk07220)) (.fork 7221 (.one 7221 Outputs.chunk07221) (.one 7222 Outputs.chunk07222)))
    (.fork 7224 (.fork 7223 (.one 7223 Outputs.chunk07223) (.one 7224 Outputs.chunk07224)) (.one 7226
    Outputs.chunk07226))) (.fork 7229 (.fork 7228 (.fork 7227 (.one 7227 Outputs.chunk07227) (.one 7228
    Outputs.chunk07228)) (.one 7229 Outputs.chunk07229)) (.fork 7231 (.fork 7230 (.one 7230 Outputs.chunk07230)
    (.one 7231 Outputs.chunk07231)) (.one 7232 Outputs.chunk07232)))))) (.fork 7888 (.fork 7874 (.fork 7856
    (.fork 7793 (.fork 7779 (.fork 7235 (.one 7235 Outputs.chunk07235) (.one 7779 Outputs.chunk07779)) (.fork 7786
    (.one 7786 Outputs.chunk07786) (.one 7793 Outputs.chunk07793))) (.fork 7850 (.fork 7844 (.one 7844
    Outputs.chunk07844) (.one 7850 Outputs.chunk07850)) (.one 7856 Outputs.chunk07856))) (.fork 7871 (.fork 7869
    (.fork 7863 (.one 7863 Outputs.chunk07863) (.one 7869 Outputs.chunk07869)) (.fork 7870 (.one 7870
    Outputs.chunk07870) (.one 7871 Outputs.chunk07871))) (.fork 7873 (.fork 7872 (.one 7872 Outputs.chunk07872)
    (.one 7873 Outputs.chunk07873)) (.one 7874 Outputs.chunk07874)))) (.fork 7881 (.fork 7878 (.fork 7876 (.fork 7875
    (.one 7875 Outputs.chunk07875) (.one 7876 Outputs.chunk07876)) (.fork 7877 (.one 7877 Outputs.chunk07877)
    (.one 7878 Outputs.chunk07878))) (.fork 7880 (.fork 7879 (.one 7879 Outputs.chunk07879) (.one 7880
    Outputs.chunk07880)) (.one 7881 Outputs.chunk07881))) (.fork 7885 (.fork 7883 (.fork 7882 (.one 7882
    Outputs.chunk07882) (.one 7883 Outputs.chunk07883)) (.fork 7884 (.one 7884 Outputs.chunk07884) (.one 7885
    Outputs.chunk07885))) (.fork 7887 (.fork 7886 (.one 7886 Outputs.chunk07886) (.one 7887 Outputs.chunk07887))
    (.one 7888 Outputs.chunk07888))))) (.fork 7902 (.fork 7895 (.fork 7892 (.fork 7890 (.fork 7889 (.one 7889
    Outputs.chunk07889) (.one 7890 Outputs.chunk07890)) (.fork 7891 (.one 7891 Outputs.chunk07891) (.one 7892
    Outputs.chunk07892))) (.fork 7894 (.fork 7893 (.one 7893 Outputs.chunk07893) (.one 7894 Outputs.chunk07894))
    (.one 7895 Outputs.chunk07895))) (.fork 7899 (.fork 7897 (.fork 7896 (.one 7896 Outputs.chunk07896) (.one 7897
    Outputs.chunk07897)) (.fork 7898 (.one 7898 Outputs.chunk07898) (.one 7899 Outputs.chunk07899))) (.fork 7901
    (.fork 7900 (.one 7900 Outputs.chunk07900) (.one 7901 Outputs.chunk07901)) (.one 7902 Outputs.chunk07902))))
    (.fork 7909 (.fork 7906 (.fork 7904 (.fork 7903 (.one 7903 Outputs.chunk07903) (.one 7904 Outputs.chunk07904))
    (.fork 7905 (.one 7905 Outputs.chunk07905) (.one 7906 Outputs.chunk07906))) (.fork 7908 (.fork 7907 (.one 7907
    Outputs.chunk07907) (.one 7908 Outputs.chunk07908)) (.one 7909 Outputs.chunk07909))) (.fork 7912 (.fork 7911
    (.fork 7910 (.one 7910 Outputs.chunk07910) (.one 7911 Outputs.chunk07911)) (.one 7912 Outputs.chunk07912))
    (.fork 7914 (.fork 7913 (.one 7913 Outputs.chunk07913) (.one 7914 Outputs.chunk07914)) (.one 7915
    Outputs.chunk07915)))))))
  cstart := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 53
    CopyStarts.chunk00053)) (.one 62 CopyStarts.chunk00062)) (.fork 67 (.one 67 CopyStarts.chunk00067) (.one 68
    CopyStarts.chunk00068)))
  copy := ChunkTree.get (.fork 392 (.fork 391 (.fork 390 (.one 390 Copies.chunk00390) (.one 391 Copies.chunk00391))
    (.one 392 Copies.chunk00392)) (.fork 510 (.one 510 Copies.chunk00510) (.one 565 Copies.chunk00565)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 138240 to 138247. -/
theorem rows000 : run test 138240 8 = true := by decide +kernel
/-- Rows 138248 to 138255. -/
theorem rows001 : run test 138248 8 = true := by decide +kernel
/-- Rows 138256 to 138263. -/
theorem rows002 : run test 138256 8 = true := by decide +kernel
/-- Rows 138264 to 138271. -/
theorem rows003 : run test 138264 8 = true := by decide +kernel
/-- Rows 138272 to 138279. -/
theorem rows004 : run test 138272 8 = true := by decide +kernel
/-- Rows 138280 to 138287. -/
theorem rows005 : run test 138280 8 = true := by decide +kernel
/-- Rows 138288 to 138295. -/
theorem rows006 : run test 138288 8 = true := by decide +kernel
/-- Rows 138296 to 138303. -/
theorem rows007 : run test 138296 8 = true := by decide +kernel
/-- Rows 138304 to 138311. -/
theorem rows008 : run test 138304 8 = true := by decide +kernel
/-- Rows 138312 to 138319. -/
theorem rows009 : run test 138312 8 = true := by decide +kernel
/-- Rows 138320 to 138327. -/
theorem rows010 : run test 138320 8 = true := by decide +kernel
/-- Rows 138328 to 138335. -/
theorem rows011 : run test 138328 8 = true := by decide +kernel
/-- Rows 138336 to 138343. -/
theorem rows012 : run test 138336 8 = true := by decide +kernel
/-- Rows 138344 to 138351. -/
theorem rows013 : run test 138344 8 = true := by decide +kernel
/-- Rows 138352 to 138359. -/
theorem rows014 : run test 138352 8 = true := by decide +kernel
/-- Rows 138360 to 138367. -/
theorem rows015 : run test 138360 8 = true := by decide +kernel
/-- Rows 138368 to 138375. -/
theorem rows016 : run test 138368 8 = true := by decide +kernel
/-- Rows 138376 to 138383. -/
theorem rows017 : run test 138376 8 = true := by decide +kernel
/-- Rows 138384 to 138391. -/
theorem rows018 : run test 138384 8 = true := by decide +kernel
/-- Rows 138392 to 138399. -/
theorem rows019 : run test 138392 8 = true := by decide +kernel
/-- Rows 138400 to 138407. -/
theorem rows020 : run test 138400 8 = true := by decide +kernel
/-- Rows 138408 to 138415. -/
theorem rows021 : run test 138408 8 = true := by decide +kernel
/-- Rows 138416 to 138423. -/
theorem rows022 : run test 138416 8 = true := by decide +kernel
/-- Rows 138424 to 138431. -/
theorem rows023 : run test 138424 8 = true := by decide +kernel
/-- Rows 138432 to 138439. -/
theorem rows024 : run test 138432 8 = true := by decide +kernel
/-- Rows 138440 to 138447. -/
theorem rows025 : run test 138440 8 = true := by decide +kernel
/-- Rows 138448 to 138455. -/
theorem rows026 : run test 138448 8 = true := by decide +kernel
/-- Rows 138456 to 138463. -/
theorem rows027 : run test 138456 8 = true := by decide +kernel
/-- Rows 138464 to 138471. -/
theorem rows028 : run test 138464 8 = true := by decide +kernel
/-- Rows 138472 to 138479. -/
theorem rows029 : run test 138472 8 = true := by decide +kernel
/-- Rows 138480 to 138487. -/
theorem rows030 : run test 138480 8 = true := by decide +kernel
/-- Rows 138488 to 138495. -/
theorem rows031 : run test 138488 8 = true := by decide +kernel
/-- Rows 138496 to 138503. -/
theorem rows032 : run test 138496 8 = true := by decide +kernel
/-- Rows 138504 to 138511. -/
theorem rows033 : run test 138504 8 = true := by decide +kernel
/-- Rows 138512 to 138519. -/
theorem rows034 : run test 138512 8 = true := by decide +kernel
/-- Rows 138520 to 138527. -/
theorem rows035 : run test 138520 8 = true := by decide +kernel
/-- Rows 138528 to 138535. -/
theorem rows036 : run test 138528 8 = true := by decide +kernel
/-- Rows 138536 to 138543. -/
theorem rows037 : run test 138536 8 = true := by decide +kernel
/-- Rows 138544 to 138551. -/
theorem rows038 : run test 138544 8 = true := by decide +kernel
/-- Rows 138552 to 138559. -/
theorem rows039 : run test 138552 8 = true := by decide +kernel
/-- Rows 138560 to 138567. -/
theorem rows040 : run test 138560 8 = true := by decide +kernel
/-- Rows 138568 to 138575. -/
theorem rows041 : run test 138568 8 = true := by decide +kernel
/-- Rows 138576 to 138583. -/
theorem rows042 : run test 138576 8 = true := by decide +kernel
/-- Rows 138584 to 138591. -/
theorem rows043 : run test 138584 8 = true := by decide +kernel
/-- Rows 138592 to 138599. -/
theorem rows044 : run test 138592 8 = true := by decide +kernel
/-- Rows 138600 to 138607. -/
theorem rows045 : run test 138600 8 = true := by decide +kernel
/-- Rows 138608 to 138615. -/
theorem rows046 : run test 138608 8 = true := by decide +kernel
/-- Rows 138616 to 138623. -/
theorem rows047 : run test 138616 8 = true := by decide +kernel
/-- Rows 138624 to 138631. -/
theorem rows048 : run test 138624 8 = true := by decide +kernel
/-- Rows 138632 to 138639. -/
theorem rows049 : run test 138632 8 = true := by decide +kernel
/-- Rows 138640 to 138647. -/
theorem rows050 : run test 138640 8 = true := by decide +kernel
/-- Rows 138648 to 138655. -/
theorem rows051 : run test 138648 8 = true := by decide +kernel
/-- Rows 138656 to 138663. -/
theorem rows052 : run test 138656 8 = true := by decide +kernel
/-- Rows 138664 to 138671. -/
theorem rows053 : run test 138664 8 = true := by decide +kernel
/-- Rows 138672 to 138679. -/
theorem rows054 : run test 138672 8 = true := by decide +kernel
/-- Rows 138680 to 138687. -/
theorem rows055 : run test 138680 8 = true := by decide +kernel
/-- Rows 138688 to 138695. -/
theorem rows056 : run test 138688 8 = true := by decide +kernel
/-- Rows 138696 to 138703. -/
theorem rows057 : run test 138696 8 = true := by decide +kernel
/-- Rows 138704 to 138711. -/
theorem rows058 : run test 138704 8 = true := by decide +kernel
/-- Rows 138712 to 138719. -/
theorem rows059 : run test 138712 8 = true := by decide +kernel
/-- Rows 138720 to 138727. -/
theorem rows060 : run test 138720 8 = true := by decide +kernel
/-- Rows 138728 to 138735. -/
theorem rows061 : run test 138728 8 = true := by decide +kernel
/-- Rows 138736 to 138743. -/
theorem rows062 : run test 138736 8 = true := by decide +kernel
/-- Rows 138744 to 138751. -/
theorem rows063 : run test 138744 8 = true := by decide +kernel
/-- Rows 138752 to 138759. -/
theorem rows064 : run test 138752 8 = true := by decide +kernel
/-- Rows 138760 to 138767. -/
theorem rows065 : run test 138760 8 = true := by decide +kernel
/-- Rows 138768 to 138775. -/
theorem rows066 : run test 138768 8 = true := by decide +kernel
/-- Rows 138776 to 138783. -/
theorem rows067 : run test 138776 8 = true := by decide +kernel
/-- Rows 138784 to 138791. -/
theorem rows068 : run test 138784 8 = true := by decide +kernel
/-- Rows 138792 to 138799. -/
theorem rows069 : run test 138792 8 = true := by decide +kernel
/-- Rows 138800 to 138807. -/
theorem rows070 : run test 138800 8 = true := by decide +kernel
/-- Rows 138808 to 138815. -/
theorem rows071 : run test 138808 8 = true := by decide +kernel
/-- Rows 138816 to 138823. -/
theorem rows072 : run test 138816 8 = true := by decide +kernel
/-- Rows 138824 to 138831. -/
theorem rows073 : run test 138824 8 = true := by decide +kernel
/-- Rows 138832 to 138839. -/
theorem rows074 : run test 138832 8 = true := by decide +kernel
/-- Rows 138840 to 138847. -/
theorem rows075 : run test 138840 8 = true := by decide +kernel
/-- Rows 138848 to 138855. -/
theorem rows076 : run test 138848 8 = true := by decide +kernel
/-- Rows 138856 to 138863. -/
theorem rows077 : run test 138856 8 = true := by decide +kernel
/-- Rows 138864 to 138871. -/
theorem rows078 : run test 138864 8 = true := by decide +kernel
/-- Rows 138872 to 138879. -/
theorem rows079 : run test 138872 8 = true := by decide +kernel
/-- Rows 138880 to 138887. -/
theorem rows080 : run test 138880 8 = true := by decide +kernel
/-- Rows 138888 to 138895. -/
theorem rows081 : run test 138888 8 = true := by decide +kernel
/-- Rows 138896 to 138903. -/
theorem rows082 : run test 138896 8 = true := by decide +kernel
/-- Rows 138904 to 138911. -/
theorem rows083 : run test 138904 8 = true := by decide +kernel
/-- Rows 138912 to 138919. -/
theorem rows084 : run test 138912 8 = true := by decide +kernel
/-- Rows 138920 to 138927. -/
theorem rows085 : run test 138920 8 = true := by decide +kernel
/-- Rows 138928 to 138935. -/
theorem rows086 : run test 138928 8 = true := by decide +kernel
/-- Rows 138936 to 138943. -/
theorem rows087 : run test 138936 8 = true := by decide +kernel
/-- Rows 138944 to 138951. -/
theorem rows088 : run test 138944 8 = true := by decide +kernel
/-- Rows 138952 to 138959. -/
theorem rows089 : run test 138952 8 = true := by decide +kernel
/-- Rows 138960 to 138967. -/
theorem rows090 : run test 138960 8 = true := by decide +kernel
/-- Rows 138968 to 138975. -/
theorem rows091 : run test 138968 8 = true := by decide +kernel
/-- Rows 138976 to 138983. -/
theorem rows092 : run test 138976 8 = true := by decide +kernel
/-- Rows 138984 to 138991. -/
theorem rows093 : run test 138984 8 = true := by decide +kernel
/-- Rows 138992 to 138999. -/
theorem rows094 : run test 138992 8 = true := by decide +kernel
/-- Rows 139000 to 139007. -/
theorem rows095 : run test 139000 8 = true := by decide +kernel
/-- Rows 139008 to 139015. -/
theorem rows096 : run test 139008 8 = true := by decide +kernel
/-- Rows 139016 to 139023. -/
theorem rows097 : run test 139016 8 = true := by decide +kernel
/-- Rows 139024 to 139031. -/
theorem rows098 : run test 139024 8 = true := by decide +kernel
/-- Rows 139032 to 139039. -/
theorem rows099 : run test 139032 8 = true := by decide +kernel
/-- Rows 139040 to 139047. -/
theorem rows100 : run test 139040 8 = true := by decide +kernel
/-- Rows 139048 to 139055. -/
theorem rows101 : run test 139048 8 = true := by decide +kernel
/-- Rows 139056 to 139063. -/
theorem rows102 : run test 139056 8 = true := by decide +kernel
/-- Rows 139064 to 139071. -/
theorem rows103 : run test 139064 8 = true := by decide +kernel
/-- Rows 139072 to 139079. -/
theorem rows104 : run test 139072 8 = true := by decide +kernel
/-- Rows 139080 to 139087. -/
theorem rows105 : run test 139080 8 = true := by decide +kernel
/-- Rows 139088 to 139095. -/
theorem rows106 : run test 139088 8 = true := by decide +kernel
/-- Rows 139096 to 139103. -/
theorem rows107 : run test 139096 8 = true := by decide +kernel
/-- Rows 139104 to 139111. -/
theorem rows108 : run test 139104 8 = true := by decide +kernel
/-- Rows 139112 to 139119. -/
theorem rows109 : run test 139112 8 = true := by decide +kernel
/-- Rows 139120 to 139127. -/
theorem rows110 : run test 139120 8 = true := by decide +kernel
/-- Rows 139128 to 139135. -/
theorem rows111 : run test 139128 8 = true := by decide +kernel
/-- Rows 139136 to 139143. -/
theorem rows112 : run test 139136 8 = true := by decide +kernel
/-- Rows 139144 to 139151. -/
theorem rows113 : run test 139144 8 = true := by decide +kernel
/-- Rows 139152 to 139159. -/
theorem rows114 : run test 139152 8 = true := by decide +kernel
/-- Rows 139160 to 139167. -/
theorem rows115 : run test 139160 8 = true := by decide +kernel
/-- Rows 139168 to 139175. -/
theorem rows116 : run test 139168 8 = true := by decide +kernel
/-- Rows 139176 to 139183. -/
theorem rows117 : run test 139176 8 = true := by decide +kernel
/-- Rows 139184 to 139191. -/
theorem rows118 : run test 139184 8 = true := by decide +kernel
/-- Rows 139192 to 139199. -/
theorem rows119 : run test 139192 8 = true := by decide +kernel
/-- Rows 139200 to 139207. -/
theorem rows120 : run test 139200 8 = true := by decide +kernel
/-- Rows 139208 to 139215. -/
theorem rows121 : run test 139208 8 = true := by decide +kernel
/-- Rows 139216 to 139223. -/
theorem rows122 : run test 139216 8 = true := by decide +kernel
/-- Rows 139224 to 139231. -/
theorem rows123 : run test 139224 8 = true := by decide +kernel
/-- Rows 139232 to 139239. -/
theorem rows124 : run test 139232 8 = true := by decide +kernel
/-- Rows 139240 to 139247. -/
theorem rows125 : run test 139240 8 = true := by decide +kernel
/-- Rows 139248 to 139255. -/
theorem rows126 : run test 139248 8 = true := by decide +kernel
/-- Rows 139256 to 139263. -/
theorem rows127 : run test 139256 8 = true := by decide +kernel

/-- Rows 138240 to 138367 pass. -/
theorem upto0016 : Upto test 138240 128 :=
  Upto.nil (p := test) (a := 138240) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 138240 to 138495 pass. -/
theorem upto0032 : Upto test 138240 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 138240 to 138623 pass. -/
theorem upto0048 : Upto test 138240 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 138240 to 138751 pass. -/
theorem upto0064 : Upto test 138240 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 138240 to 138879 pass. -/
theorem upto0080 : Upto test 138240 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 138240 to 139007 pass. -/
theorem upto0096 : Upto test 138240 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 138240 to 139135 pass. -/
theorem upto0112 : Upto test 138240 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 138240 to 139263 pass. -/
theorem rows : Upto test 138240 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part135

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
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part155

/-! Rows 240640 to 241663 of the row test, window 235 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part235` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part235
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[425,427,428,743,745,923,925,939,940,941,942,943],[235],[53,92,93,115,
    117,118],[5925,5926,5927,5928,5929,5930,5931,5932,5933,5934,5935,5936,5991,5992,5993,5994,5995,5996,5997,5998,
    10114,10115,10116,10117,10118,10119,10120,10121,10122,10123,10124,10133,10134,10135,10136,10137,10138,10139,10140,
    11967,11968,11969,11970,11971,11974,11975,11976,11985,11987,11988,11989,11990,11991,11992,12128,12129,12130,12131,
    12132,12133,12134,12135,12136,12137,12138,12139,12140,12141,12142,12143,12144,12145,12146,12147,12148,12149,12150,
    12151,12152,12153],[53,93,115,117,118],[509,510,718,719,819,820],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 923 (.fork 428 (.fork 427 (.fork 425 (.one 425 Edges.chunk00425) (.one 427
    Edges.chunk00427)) (.one 428 Edges.chunk00428)) (.fork 745 (.fork 743 (.one 743 Edges.chunk00743) (.one 745
    Edges.chunk00745)) (.one 923 Edges.chunk00923))) (.fork 940 (.fork 939 (.fork 925 (.one 925 Edges.chunk00925)
    (.one 939 Edges.chunk00939)) (.one 940 Edges.chunk00940)) (.fork 942 (.fork 941 (.one 941 Edges.chunk00941)
    (.one 942 Edges.chunk00942)) (.one 943 Edges.chunk00943))))
  gauge := ChunkTree.get (.one 235 Gauges.chunk00235)
  start := ChunkTree.get (.fork 93 (.fork 92 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 92
    OutputStarts.chunk00092)) (.one 93 OutputStarts.chunk00093)) (.fork 117 (.fork 115 (.one 115
    OutputStarts.chunk00115) (.one 117 OutputStarts.chunk00117)) (.one 118 OutputStarts.chunk00118)))
  out := ChunkTree.get (.fork 11967 (.fork 5998 (.fork 5934 (.fork 5929 (.fork 5927 (.fork 5926 (.fork 5925
    (.one 5925 Outputs.chunk05925) (.one 5926 Outputs.chunk05926)) (.one 5927 Outputs.chunk05927)) (.fork 5928
    (.one 5928 Outputs.chunk05928) (.one 5929 Outputs.chunk05929))) (.fork 5932 (.fork 5931 (.fork 5930 (.one 5930
    Outputs.chunk05930) (.one 5931 Outputs.chunk05931)) (.one 5932 Outputs.chunk05932)) (.fork 5933 (.one 5933
    Outputs.chunk05933) (.one 5934 Outputs.chunk05934)))) (.fork 5993 (.fork 5991 (.fork 5936 (.fork 5935 (.one 5935
    Outputs.chunk05935) (.one 5936 Outputs.chunk05936)) (.one 5991 Outputs.chunk05991)) (.fork 5992 (.one 5992
    Outputs.chunk05992) (.one 5993 Outputs.chunk05993))) (.fork 5996 (.fork 5995 (.fork 5994 (.one 5994
    Outputs.chunk05994) (.one 5995 Outputs.chunk05995)) (.one 5996 Outputs.chunk05996)) (.fork 5997 (.one 5997
    Outputs.chunk05997) (.one 5998 Outputs.chunk05998))))) (.fork 10123 (.fork 10118 (.fork 10116 (.fork 10115
    (.fork 10114 (.one 10114 Outputs.chunk10114) (.one 10115 Outputs.chunk10115)) (.one 10116 Outputs.chunk10116))
    (.fork 10117 (.one 10117 Outputs.chunk10117) (.one 10118 Outputs.chunk10118))) (.fork 10121 (.fork 10120
    (.fork 10119 (.one 10119 Outputs.chunk10119) (.one 10120 Outputs.chunk10120)) (.one 10121 Outputs.chunk10121))
    (.fork 10122 (.one 10122 Outputs.chunk10122) (.one 10123 Outputs.chunk10123)))) (.fork 10136 (.fork 10134
    (.fork 10133 (.fork 10124 (.one 10124 Outputs.chunk10124) (.one 10133 Outputs.chunk10133)) (.one 10134
    Outputs.chunk10134)) (.fork 10135 (.one 10135 Outputs.chunk10135) (.one 10136 Outputs.chunk10136))) (.fork 10139
    (.fork 10138 (.fork 10137 (.one 10137 Outputs.chunk10137) (.one 10138 Outputs.chunk10138)) (.one 10139
    Outputs.chunk10139)) (.fork 10140 (.one 10140 Outputs.chunk10140) (.one 11967 Outputs.chunk11967))))))
    (.fork 12133 (.fork 11988 (.fork 11974 (.fork 11970 (.fork 11969 (.fork 11968 (.one 11968 Outputs.chunk11968)
    (.one 11969 Outputs.chunk11969)) (.one 11970 Outputs.chunk11970)) (.fork 11971 (.one 11971 Outputs.chunk11971)
    (.one 11974 Outputs.chunk11974))) (.fork 11985 (.fork 11976 (.fork 11975 (.one 11975 Outputs.chunk11975)
    (.one 11976 Outputs.chunk11976)) (.one 11985 Outputs.chunk11985)) (.fork 11987 (.one 11987 Outputs.chunk11987)
    (.one 11988 Outputs.chunk11988)))) (.fork 12128 (.fork 11991 (.fork 11990 (.fork 11989 (.one 11989
    Outputs.chunk11989) (.one 11990 Outputs.chunk11990)) (.one 11991 Outputs.chunk11991)) (.fork 11992 (.one 11992
    Outputs.chunk11992) (.one 12128 Outputs.chunk12128))) (.fork 12131 (.fork 12130 (.fork 12129 (.one 12129
    Outputs.chunk12129) (.one 12130 Outputs.chunk12130)) (.one 12131 Outputs.chunk12131)) (.fork 12132 (.one 12132
    Outputs.chunk12132) (.one 12133 Outputs.chunk12133))))) (.fork 12143 (.fork 12138 (.fork 12136 (.fork 12135
    (.fork 12134 (.one 12134 Outputs.chunk12134) (.one 12135 Outputs.chunk12135)) (.one 12136 Outputs.chunk12136))
    (.fork 12137 (.one 12137 Outputs.chunk12137) (.one 12138 Outputs.chunk12138))) (.fork 12141 (.fork 12140
    (.fork 12139 (.one 12139 Outputs.chunk12139) (.one 12140 Outputs.chunk12140)) (.one 12141 Outputs.chunk12141))
    (.fork 12142 (.one 12142 Outputs.chunk12142) (.one 12143 Outputs.chunk12143)))) (.fork 12148 (.fork 12146
    (.fork 12145 (.fork 12144 (.one 12144 Outputs.chunk12144) (.one 12145 Outputs.chunk12145)) (.one 12146
    Outputs.chunk12146)) (.fork 12147 (.one 12147 Outputs.chunk12147) (.one 12148 Outputs.chunk12148))) (.fork 12151
    (.fork 12150 (.fork 12149 (.one 12149 Outputs.chunk12149) (.one 12150 Outputs.chunk12150)) (.one 12151
    Outputs.chunk12151)) (.fork 12152 (.one 12152 Outputs.chunk12152) (.one 12153 Outputs.chunk12153)))))))
  cstart := ChunkTree.get (.fork 115 (.fork 93 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 93
    CopyStarts.chunk00093)) (.one 115 CopyStarts.chunk00115)) (.fork 117 (.one 117 CopyStarts.chunk00117) (.one 118
    CopyStarts.chunk00118)))
  copy := ChunkTree.get (.fork 718 (.fork 510 (.fork 509 (.one 509 Copies.chunk00509) (.one 510 Copies.chunk00510))
    (.one 718 Copies.chunk00718)) (.fork 819 (.fork 719 (.one 719 Copies.chunk00719) (.one 819 Copies.chunk00819))
    (.one 820 Copies.chunk00820)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 240640 to 240647. -/
theorem rows000 : run test 240640 8 = true := by decide +kernel
/-- Rows 240648 to 240655. -/
theorem rows001 : run test 240648 8 = true := by decide +kernel
/-- Rows 240656 to 240663. -/
theorem rows002 : run test 240656 8 = true := by decide +kernel
/-- Rows 240664 to 240671. -/
theorem rows003 : run test 240664 8 = true := by decide +kernel
/-- Rows 240672 to 240679. -/
theorem rows004 : run test 240672 8 = true := by decide +kernel
/-- Rows 240680 to 240687. -/
theorem rows005 : run test 240680 8 = true := by decide +kernel
/-- Rows 240688 to 240695. -/
theorem rows006 : run test 240688 8 = true := by decide +kernel
/-- Rows 240696 to 240703. -/
theorem rows007 : run test 240696 8 = true := by decide +kernel
/-- Rows 240704 to 240711. -/
theorem rows008 : run test 240704 8 = true := by decide +kernel
/-- Rows 240712 to 240719. -/
theorem rows009 : run test 240712 8 = true := by decide +kernel
/-- Rows 240720 to 240727. -/
theorem rows010 : run test 240720 8 = true := by decide +kernel
/-- Rows 240728 to 240735. -/
theorem rows011 : run test 240728 8 = true := by decide +kernel
/-- Rows 240736 to 240743. -/
theorem rows012 : run test 240736 8 = true := by decide +kernel
/-- Rows 240744 to 240751. -/
theorem rows013 : run test 240744 8 = true := by decide +kernel
/-- Rows 240752 to 240759. -/
theorem rows014 : run test 240752 8 = true := by decide +kernel
/-- Rows 240760 to 240767. -/
theorem rows015 : run test 240760 8 = true := by decide +kernel
/-- Rows 240768 to 240775. -/
theorem rows016 : run test 240768 8 = true := by decide +kernel
/-- Rows 240776 to 240783. -/
theorem rows017 : run test 240776 8 = true := by decide +kernel
/-- Rows 240784 to 240791. -/
theorem rows018 : run test 240784 8 = true := by decide +kernel
/-- Rows 240792 to 240799. -/
theorem rows019 : run test 240792 8 = true := by decide +kernel
/-- Rows 240800 to 240807. -/
theorem rows020 : run test 240800 8 = true := by decide +kernel
/-- Rows 240808 to 240815. -/
theorem rows021 : run test 240808 8 = true := by decide +kernel
/-- Rows 240816 to 240823. -/
theorem rows022 : run test 240816 8 = true := by decide +kernel
/-- Rows 240824 to 240831. -/
theorem rows023 : run test 240824 8 = true := by decide +kernel
/-- Rows 240832 to 240839. -/
theorem rows024 : run test 240832 8 = true := by decide +kernel
/-- Rows 240840 to 240847. -/
theorem rows025 : run test 240840 8 = true := by decide +kernel
/-- Rows 240848 to 240855. -/
theorem rows026 : run test 240848 8 = true := by decide +kernel
/-- Rows 240856 to 240863. -/
theorem rows027 : run test 240856 8 = true := by decide +kernel
/-- Rows 240864 to 240871. -/
theorem rows028 : run test 240864 8 = true := by decide +kernel
/-- Rows 240872 to 240879. -/
theorem rows029 : run test 240872 8 = true := by decide +kernel
/-- Rows 240880 to 240887. -/
theorem rows030 : run test 240880 8 = true := by decide +kernel
/-- Rows 240888 to 240895. -/
theorem rows031 : run test 240888 8 = true := by decide +kernel
/-- Rows 240896 to 240903. -/
theorem rows032 : run test 240896 8 = true := by decide +kernel
/-- Rows 240904 to 240911. -/
theorem rows033 : run test 240904 8 = true := by decide +kernel
/-- Rows 240912 to 240919. -/
theorem rows034 : run test 240912 8 = true := by decide +kernel
/-- Rows 240920 to 240927. -/
theorem rows035 : run test 240920 8 = true := by decide +kernel
/-- Rows 240928 to 240935. -/
theorem rows036 : run test 240928 8 = true := by decide +kernel
/-- Rows 240936 to 240943. -/
theorem rows037 : run test 240936 8 = true := by decide +kernel
/-- Rows 240944 to 240951. -/
theorem rows038 : run test 240944 8 = true := by decide +kernel
/-- Rows 240952 to 240959. -/
theorem rows039 : run test 240952 8 = true := by decide +kernel
/-- Rows 240960 to 240967. -/
theorem rows040 : run test 240960 8 = true := by decide +kernel
/-- Rows 240968 to 240975. -/
theorem rows041 : run test 240968 8 = true := by decide +kernel
/-- Rows 240976 to 240983. -/
theorem rows042 : run test 240976 8 = true := by decide +kernel
/-- Rows 240984 to 240991. -/
theorem rows043 : run test 240984 8 = true := by decide +kernel
/-- Rows 240992 to 240999. -/
theorem rows044 : run test 240992 8 = true := by decide +kernel
/-- Rows 241000 to 241007. -/
theorem rows045 : run test 241000 8 = true := by decide +kernel
/-- Rows 241008 to 241015. -/
theorem rows046 : run test 241008 8 = true := by decide +kernel
/-- Rows 241016 to 241023. -/
theorem rows047 : run test 241016 8 = true := by decide +kernel
/-- Rows 241024 to 241031. -/
theorem rows048 : run test 241024 8 = true := by decide +kernel
/-- Rows 241032 to 241039. -/
theorem rows049 : run test 241032 8 = true := by decide +kernel
/-- Rows 241040 to 241047. -/
theorem rows050 : run test 241040 8 = true := by decide +kernel
/-- Rows 241048 to 241055. -/
theorem rows051 : run test 241048 8 = true := by decide +kernel
/-- Rows 241056 to 241063. -/
theorem rows052 : run test 241056 8 = true := by decide +kernel
/-- Rows 241064 to 241071. -/
theorem rows053 : run test 241064 8 = true := by decide +kernel
/-- Rows 241072 to 241079. -/
theorem rows054 : run test 241072 8 = true := by decide +kernel
/-- Rows 241080 to 241087. -/
theorem rows055 : run test 241080 8 = true := by decide +kernel
/-- Rows 241088 to 241095. -/
theorem rows056 : run test 241088 8 = true := by decide +kernel
/-- Rows 241096 to 241103. -/
theorem rows057 : run test 241096 8 = true := by decide +kernel
/-- Rows 241104 to 241111. -/
theorem rows058 : run test 241104 8 = true := by decide +kernel
/-- Rows 241112 to 241119. -/
theorem rows059 : run test 241112 8 = true := by decide +kernel
/-- Rows 241120 to 241127. -/
theorem rows060 : run test 241120 8 = true := by decide +kernel
/-- Rows 241128 to 241135. -/
theorem rows061 : run test 241128 8 = true := by decide +kernel
/-- Rows 241136 to 241143. -/
theorem rows062 : run test 241136 8 = true := by decide +kernel
/-- Rows 241144 to 241151. -/
theorem rows063 : run test 241144 8 = true := by decide +kernel
/-- Rows 241152 to 241159. -/
theorem rows064 : run test 241152 8 = true := by decide +kernel
/-- Rows 241160 to 241167. -/
theorem rows065 : run test 241160 8 = true := by decide +kernel
/-- Rows 241168 to 241175. -/
theorem rows066 : run test 241168 8 = true := by decide +kernel
/-- Rows 241176 to 241183. -/
theorem rows067 : run test 241176 8 = true := by decide +kernel
/-- Rows 241184 to 241191. -/
theorem rows068 : run test 241184 8 = true := by decide +kernel
/-- Rows 241192 to 241199. -/
theorem rows069 : run test 241192 8 = true := by decide +kernel
/-- Rows 241200 to 241207. -/
theorem rows070 : run test 241200 8 = true := by decide +kernel
/-- Rows 241208 to 241215. -/
theorem rows071 : run test 241208 8 = true := by decide +kernel
/-- Rows 241216 to 241223. -/
theorem rows072 : run test 241216 8 = true := by decide +kernel
/-- Rows 241224 to 241231. -/
theorem rows073 : run test 241224 8 = true := by decide +kernel
/-- Rows 241232 to 241239. -/
theorem rows074 : run test 241232 8 = true := by decide +kernel
/-- Rows 241240 to 241247. -/
theorem rows075 : run test 241240 8 = true := by decide +kernel
/-- Rows 241248 to 241255. -/
theorem rows076 : run test 241248 8 = true := by decide +kernel
/-- Rows 241256 to 241263. -/
theorem rows077 : run test 241256 8 = true := by decide +kernel
/-- Rows 241264 to 241271. -/
theorem rows078 : run test 241264 8 = true := by decide +kernel
/-- Rows 241272 to 241279. -/
theorem rows079 : run test 241272 8 = true := by decide +kernel
/-- Rows 241280 to 241287. -/
theorem rows080 : run test 241280 8 = true := by decide +kernel
/-- Rows 241288 to 241295. -/
theorem rows081 : run test 241288 8 = true := by decide +kernel
/-- Rows 241296 to 241303. -/
theorem rows082 : run test 241296 8 = true := by decide +kernel
/-- Rows 241304 to 241311. -/
theorem rows083 : run test 241304 8 = true := by decide +kernel
/-- Rows 241312 to 241319. -/
theorem rows084 : run test 241312 8 = true := by decide +kernel
/-- Rows 241320 to 241327. -/
theorem rows085 : run test 241320 8 = true := by decide +kernel
/-- Rows 241328 to 241335. -/
theorem rows086 : run test 241328 8 = true := by decide +kernel
/-- Rows 241336 to 241343. -/
theorem rows087 : run test 241336 8 = true := by decide +kernel
/-- Rows 241344 to 241351. -/
theorem rows088 : run test 241344 8 = true := by decide +kernel
/-- Rows 241352 to 241359. -/
theorem rows089 : run test 241352 8 = true := by decide +kernel
/-- Rows 241360 to 241367. -/
theorem rows090 : run test 241360 8 = true := by decide +kernel
/-- Rows 241368 to 241375. -/
theorem rows091 : run test 241368 8 = true := by decide +kernel
/-- Rows 241376 to 241383. -/
theorem rows092 : run test 241376 8 = true := by decide +kernel
/-- Rows 241384 to 241391. -/
theorem rows093 : run test 241384 8 = true := by decide +kernel
/-- Rows 241392 to 241399. -/
theorem rows094 : run test 241392 8 = true := by decide +kernel
/-- Rows 241400 to 241407. -/
theorem rows095 : run test 241400 8 = true := by decide +kernel
/-- Rows 241408 to 241415. -/
theorem rows096 : run test 241408 8 = true := by decide +kernel
/-- Rows 241416 to 241423. -/
theorem rows097 : run test 241416 8 = true := by decide +kernel
/-- Rows 241424 to 241431. -/
theorem rows098 : run test 241424 8 = true := by decide +kernel
/-- Rows 241432 to 241439. -/
theorem rows099 : run test 241432 8 = true := by decide +kernel
/-- Rows 241440 to 241447. -/
theorem rows100 : run test 241440 8 = true := by decide +kernel
/-- Rows 241448 to 241455. -/
theorem rows101 : run test 241448 8 = true := by decide +kernel
/-- Rows 241456 to 241463. -/
theorem rows102 : run test 241456 8 = true := by decide +kernel
/-- Rows 241464 to 241471. -/
theorem rows103 : run test 241464 8 = true := by decide +kernel
/-- Rows 241472 to 241479. -/
theorem rows104 : run test 241472 8 = true := by decide +kernel
/-- Rows 241480 to 241487. -/
theorem rows105 : run test 241480 8 = true := by decide +kernel
/-- Rows 241488 to 241495. -/
theorem rows106 : run test 241488 8 = true := by decide +kernel
/-- Rows 241496 to 241503. -/
theorem rows107 : run test 241496 8 = true := by decide +kernel
/-- Rows 241504 to 241511. -/
theorem rows108 : run test 241504 8 = true := by decide +kernel
/-- Rows 241512 to 241519. -/
theorem rows109 : run test 241512 8 = true := by decide +kernel
/-- Rows 241520 to 241527. -/
theorem rows110 : run test 241520 8 = true := by decide +kernel
/-- Rows 241528 to 241535. -/
theorem rows111 : run test 241528 8 = true := by decide +kernel
/-- Rows 241536 to 241543. -/
theorem rows112 : run test 241536 8 = true := by decide +kernel
/-- Rows 241544 to 241551. -/
theorem rows113 : run test 241544 8 = true := by decide +kernel
/-- Rows 241552 to 241559. -/
theorem rows114 : run test 241552 8 = true := by decide +kernel
/-- Rows 241560 to 241567. -/
theorem rows115 : run test 241560 8 = true := by decide +kernel
/-- Rows 241568 to 241575. -/
theorem rows116 : run test 241568 8 = true := by decide +kernel
/-- Rows 241576 to 241583. -/
theorem rows117 : run test 241576 8 = true := by decide +kernel
/-- Rows 241584 to 241591. -/
theorem rows118 : run test 241584 8 = true := by decide +kernel
/-- Rows 241592 to 241599. -/
theorem rows119 : run test 241592 8 = true := by decide +kernel
/-- Rows 241600 to 241607. -/
theorem rows120 : run test 241600 8 = true := by decide +kernel
/-- Rows 241608 to 241615. -/
theorem rows121 : run test 241608 8 = true := by decide +kernel
/-- Rows 241616 to 241623. -/
theorem rows122 : run test 241616 8 = true := by decide +kernel
/-- Rows 241624 to 241631. -/
theorem rows123 : run test 241624 8 = true := by decide +kernel
/-- Rows 241632 to 241639. -/
theorem rows124 : run test 241632 8 = true := by decide +kernel
/-- Rows 241640 to 241647. -/
theorem rows125 : run test 241640 8 = true := by decide +kernel
/-- Rows 241648 to 241655. -/
theorem rows126 : run test 241648 8 = true := by decide +kernel
/-- Rows 241656 to 241663. -/
theorem rows127 : run test 241656 8 = true := by decide +kernel

/-- Rows 240640 to 240767 pass. -/
theorem upto0016 : Upto test 240640 128 :=
  Upto.nil (p := test) (a := 240640) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 240640 to 240895 pass. -/
theorem upto0032 : Upto test 240640 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 240640 to 241023 pass. -/
theorem upto0048 : Upto test 240640 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 240640 to 241151 pass. -/
theorem upto0064 : Upto test 240640 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 240640 to 241279 pass. -/
theorem upto0080 : Upto test 240640 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 240640 to 241407 pass. -/
theorem upto0096 : Upto test 240640 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 240640 to 241535 pass. -/
theorem upto0112 : Upto test 240640 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 240640 to 241663 pass. -/
theorem rows : Upto test 240640 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part235

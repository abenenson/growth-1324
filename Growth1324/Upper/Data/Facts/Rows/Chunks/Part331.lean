import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part178
import Growth1324.Upper.Data.Rows.Outputs.Part191

/-! Rows 338944 to 339967 of the row test, window 331 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part331` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part331
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[738,739,741,742,743,745,755,759,1166,1167,1168,1170,1171,1322,1323,
    1324,1325,1326,1327],[331],[92,93,94,145,146,165,166],[10033,10043,10045,10053,10054,10075,10090,10091,10092,
    10093,10095,10103,10104,10112,10133,10226,10227,10265,10266,10267,10268,10269,10270,10271,10272,10274,10275,13900,
    13901,13902,13903,13904,13905,13907,13909,13910,13911,13912,13913,13914,13915,13916,13917,13918,13919,13927,13928,
    13934,13935,13936,13937,13938,13939,13940,14900,14902,14904,14906,14909,14911,14913,14914,14915,14916,14917,14918,
    14919,14920,14921,14922,14923,14924,14925,14926,14927,14928,14929,14930,14931,14932,14933,14934,14935],[92,93,94,
    145,146,165,166],[709,710,711,712,713,714,715,716,717,718,719,722,723,726,727,728,729,966,967,968,969,971,972,
    973],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1167 (.fork 743 (.fork 741 (.fork 739 (.fork 738 (.one 738 Edges.chunk00738) (.one 739
    Edges.chunk00739)) (.one 741 Edges.chunk00741)) (.fork 742 (.one 742 Edges.chunk00742) (.one 743
    Edges.chunk00743))) (.fork 759 (.fork 755 (.fork 745 (.one 745 Edges.chunk00745) (.one 755 Edges.chunk00755))
    (.one 759 Edges.chunk00759)) (.fork 1166 (.one 1166 Edges.chunk01166) (.one 1167 Edges.chunk01167)))) (.fork 1323
    (.fork 1171 (.fork 1170 (.fork 1168 (.one 1168 Edges.chunk01168) (.one 1170 Edges.chunk01170)) (.one 1171
    Edges.chunk01171)) (.fork 1322 (.one 1322 Edges.chunk01322) (.one 1323 Edges.chunk01323))) (.fork 1325
    (.fork 1324 (.one 1324 Edges.chunk01324) (.one 1325 Edges.chunk01325)) (.fork 1326 (.one 1326 Edges.chunk01326)
    (.one 1327 Edges.chunk01327)))))
  gauge := ChunkTree.get (.one 331 Gauges.chunk00331)
  start := ChunkTree.get (.fork 145 (.fork 93 (.fork 92 (.one 92 OutputStarts.chunk00092) (.one 93
    OutputStarts.chunk00093)) (.fork 94 (.one 94 OutputStarts.chunk00094) (.one 145 OutputStarts.chunk00145)))
    (.fork 165 (.fork 146 (.one 146 OutputStarts.chunk00146) (.one 165 OutputStarts.chunk00165)) (.one 166
    OutputStarts.chunk00166)))
  out := ChunkTree.get (.fork 13916 (.fork 10268 (.fork 10095 (.fork 10075 (.fork 10045 (.fork 10043 (.fork 10033
    (.one 10033 Outputs.chunk10033) (.one 10043 Outputs.chunk10043)) (.one 10045 Outputs.chunk10045)) (.fork 10054
    (.fork 10053 (.one 10053 Outputs.chunk10053) (.one 10054 Outputs.chunk10054)) (.one 10075 Outputs.chunk10075)))
    (.fork 10092 (.fork 10091 (.fork 10090 (.one 10090 Outputs.chunk10090) (.one 10091 Outputs.chunk10091))
    (.one 10092 Outputs.chunk10092)) (.fork 10093 (.one 10093 Outputs.chunk10093) (.one 10095 Outputs.chunk10095))))
    (.fork 10226 (.fork 10112 (.fork 10104 (.fork 10103 (.one 10103 Outputs.chunk10103) (.one 10104
    Outputs.chunk10104)) (.one 10112 Outputs.chunk10112)) (.fork 10133 (.one 10133 Outputs.chunk10133) (.one 10226
    Outputs.chunk10226))) (.fork 10266 (.fork 10265 (.fork 10227 (.one 10227 Outputs.chunk10227) (.one 10265
    Outputs.chunk10265)) (.one 10266 Outputs.chunk10266)) (.fork 10267 (.one 10267 Outputs.chunk10267) (.one 10268
    Outputs.chunk10268))))) (.fork 13904 (.fork 10275 (.fork 10271 (.fork 10270 (.fork 10269 (.one 10269
    Outputs.chunk10269) (.one 10270 Outputs.chunk10270)) (.one 10271 Outputs.chunk10271)) (.fork 10274 (.fork 10272
    (.one 10272 Outputs.chunk10272) (.one 10274 Outputs.chunk10274)) (.one 10275 Outputs.chunk10275))) (.fork 13902
    (.fork 13901 (.fork 13900 (.one 13900 Outputs.chunk13900) (.one 13901 Outputs.chunk13901)) (.one 13902
    Outputs.chunk13902)) (.fork 13903 (.one 13903 Outputs.chunk13903) (.one 13904 Outputs.chunk13904)))) (.fork 13911
    (.fork 13909 (.fork 13907 (.fork 13905 (.one 13905 Outputs.chunk13905) (.one 13907 Outputs.chunk13907))
    (.one 13909 Outputs.chunk13909)) (.fork 13910 (.one 13910 Outputs.chunk13910) (.one 13911 Outputs.chunk13911)))
    (.fork 13914 (.fork 13913 (.fork 13912 (.one 13912 Outputs.chunk13912) (.one 13913 Outputs.chunk13913))
    (.one 13914 Outputs.chunk13914)) (.fork 13915 (.one 13915 Outputs.chunk13915) (.one 13916
    Outputs.chunk13916)))))) (.fork 14915 (.fork 13939 (.fork 13934 (.fork 13919 (.fork 13918 (.fork 13917
    (.one 13917 Outputs.chunk13917) (.one 13918 Outputs.chunk13918)) (.one 13919 Outputs.chunk13919)) (.fork 13928
    (.fork 13927 (.one 13927 Outputs.chunk13927) (.one 13928 Outputs.chunk13928)) (.one 13934 Outputs.chunk13934)))
    (.fork 13937 (.fork 13936 (.fork 13935 (.one 13935 Outputs.chunk13935) (.one 13936 Outputs.chunk13936))
    (.one 13937 Outputs.chunk13937)) (.fork 13938 (.one 13938 Outputs.chunk13938) (.one 13939 Outputs.chunk13939))))
    (.fork 14906 (.fork 14902 (.fork 14900 (.fork 13940 (.one 13940 Outputs.chunk13940) (.one 14900
    Outputs.chunk14900)) (.one 14902 Outputs.chunk14902)) (.fork 14904 (.one 14904 Outputs.chunk14904) (.one 14906
    Outputs.chunk14906))) (.fork 14913 (.fork 14911 (.fork 14909 (.one 14909 Outputs.chunk14909) (.one 14911
    Outputs.chunk14911)) (.one 14913 Outputs.chunk14913)) (.fork 14914 (.one 14914 Outputs.chunk14914) (.one 14915
    Outputs.chunk14915))))) (.fork 14925 (.fork 14920 (.fork 14918 (.fork 14917 (.fork 14916 (.one 14916
    Outputs.chunk14916) (.one 14917 Outputs.chunk14917)) (.one 14918 Outputs.chunk14918)) (.fork 14919 (.one 14919
    Outputs.chunk14919) (.one 14920 Outputs.chunk14920))) (.fork 14923 (.fork 14922 (.fork 14921 (.one 14921
    Outputs.chunk14921) (.one 14922 Outputs.chunk14922)) (.one 14923 Outputs.chunk14923)) (.fork 14924 (.one 14924
    Outputs.chunk14924) (.one 14925 Outputs.chunk14925)))) (.fork 14930 (.fork 14928 (.fork 14927 (.fork 14926
    (.one 14926 Outputs.chunk14926) (.one 14927 Outputs.chunk14927)) (.one 14928 Outputs.chunk14928)) (.fork 14929
    (.one 14929 Outputs.chunk14929) (.one 14930 Outputs.chunk14930))) (.fork 14933 (.fork 14932 (.fork 14931
    (.one 14931 Outputs.chunk14931) (.one 14932 Outputs.chunk14932)) (.one 14933 Outputs.chunk14933)) (.fork 14934
    (.one 14934 Outputs.chunk14934) (.one 14935 Outputs.chunk14935)))))))
  cstart := ChunkTree.get (.fork 145 (.fork 93 (.fork 92 (.one 92 CopyStarts.chunk00092) (.one 93
    CopyStarts.chunk00093)) (.fork 94 (.one 94 CopyStarts.chunk00094) (.one 145 CopyStarts.chunk00145))) (.fork 165
    (.fork 146 (.one 146 CopyStarts.chunk00146) (.one 165 CopyStarts.chunk00165)) (.one 166 CopyStarts.chunk00166)))
  copy := ChunkTree.get (.fork 722 (.fork 714 (.fork 711 (.fork 710 (.fork 709 (.one 709 Copies.chunk00709) (.one 710
    Copies.chunk00710)) (.one 711 Copies.chunk00711)) (.fork 713 (.fork 712 (.one 712 Copies.chunk00712) (.one 713
    Copies.chunk00713)) (.one 714 Copies.chunk00714))) (.fork 717 (.fork 716 (.fork 715 (.one 715 Copies.chunk00715)
    (.one 716 Copies.chunk00716)) (.one 717 Copies.chunk00717)) (.fork 719 (.fork 718 (.one 718 Copies.chunk00718)
    (.one 719 Copies.chunk00719)) (.one 722 Copies.chunk00722)))) (.fork 966 (.fork 727 (.fork 726 (.fork 723
    (.one 723 Copies.chunk00723) (.one 726 Copies.chunk00726)) (.one 727 Copies.chunk00727)) (.fork 729 (.fork 728
    (.one 728 Copies.chunk00728) (.one 729 Copies.chunk00729)) (.one 966 Copies.chunk00966))) (.fork 969 (.fork 968
    (.fork 967 (.one 967 Copies.chunk00967) (.one 968 Copies.chunk00968)) (.one 969 Copies.chunk00969)) (.fork 972
    (.fork 971 (.one 971 Copies.chunk00971) (.one 972 Copies.chunk00972)) (.one 973 Copies.chunk00973)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 338944 to 338951. -/
theorem rows000 : run test 338944 8 = true := by decide +kernel
/-- Rows 338952 to 338959. -/
theorem rows001 : run test 338952 8 = true := by decide +kernel
/-- Rows 338960 to 338967. -/
theorem rows002 : run test 338960 8 = true := by decide +kernel
/-- Rows 338968 to 338975. -/
theorem rows003 : run test 338968 8 = true := by decide +kernel
/-- Rows 338976 to 338983. -/
theorem rows004 : run test 338976 8 = true := by decide +kernel
/-- Rows 338984 to 338991. -/
theorem rows005 : run test 338984 8 = true := by decide +kernel
/-- Rows 338992 to 338999. -/
theorem rows006 : run test 338992 8 = true := by decide +kernel
/-- Rows 339000 to 339007. -/
theorem rows007 : run test 339000 8 = true := by decide +kernel
/-- Rows 339008 to 339015. -/
theorem rows008 : run test 339008 8 = true := by decide +kernel
/-- Rows 339016 to 339023. -/
theorem rows009 : run test 339016 8 = true := by decide +kernel
/-- Rows 339024 to 339031. -/
theorem rows010 : run test 339024 8 = true := by decide +kernel
/-- Rows 339032 to 339039. -/
theorem rows011 : run test 339032 8 = true := by decide +kernel
/-- Rows 339040 to 339047. -/
theorem rows012 : run test 339040 8 = true := by decide +kernel
/-- Rows 339048 to 339055. -/
theorem rows013 : run test 339048 8 = true := by decide +kernel
/-- Rows 339056 to 339063. -/
theorem rows014 : run test 339056 8 = true := by decide +kernel
/-- Rows 339064 to 339071. -/
theorem rows015 : run test 339064 8 = true := by decide +kernel
/-- Rows 339072 to 339079. -/
theorem rows016 : run test 339072 8 = true := by decide +kernel
/-- Rows 339080 to 339087. -/
theorem rows017 : run test 339080 8 = true := by decide +kernel
/-- Rows 339088 to 339095. -/
theorem rows018 : run test 339088 8 = true := by decide +kernel
/-- Rows 339096 to 339103. -/
theorem rows019 : run test 339096 8 = true := by decide +kernel
/-- Rows 339104 to 339111. -/
theorem rows020 : run test 339104 8 = true := by decide +kernel
/-- Rows 339112 to 339119. -/
theorem rows021 : run test 339112 8 = true := by decide +kernel
/-- Rows 339120 to 339127. -/
theorem rows022 : run test 339120 8 = true := by decide +kernel
/-- Rows 339128 to 339135. -/
theorem rows023 : run test 339128 8 = true := by decide +kernel
/-- Rows 339136 to 339143. -/
theorem rows024 : run test 339136 8 = true := by decide +kernel
/-- Rows 339144 to 339151. -/
theorem rows025 : run test 339144 8 = true := by decide +kernel
/-- Rows 339152 to 339159. -/
theorem rows026 : run test 339152 8 = true := by decide +kernel
/-- Rows 339160 to 339167. -/
theorem rows027 : run test 339160 8 = true := by decide +kernel
/-- Rows 339168 to 339175. -/
theorem rows028 : run test 339168 8 = true := by decide +kernel
/-- Rows 339176 to 339183. -/
theorem rows029 : run test 339176 8 = true := by decide +kernel
/-- Rows 339184 to 339191. -/
theorem rows030 : run test 339184 8 = true := by decide +kernel
/-- Rows 339192 to 339199. -/
theorem rows031 : run test 339192 8 = true := by decide +kernel
/-- Rows 339200 to 339207. -/
theorem rows032 : run test 339200 8 = true := by decide +kernel
/-- Rows 339208 to 339215. -/
theorem rows033 : run test 339208 8 = true := by decide +kernel
/-- Rows 339216 to 339223. -/
theorem rows034 : run test 339216 8 = true := by decide +kernel
/-- Rows 339224 to 339231. -/
theorem rows035 : run test 339224 8 = true := by decide +kernel
/-- Rows 339232 to 339239. -/
theorem rows036 : run test 339232 8 = true := by decide +kernel
/-- Rows 339240 to 339247. -/
theorem rows037 : run test 339240 8 = true := by decide +kernel
/-- Rows 339248 to 339255. -/
theorem rows038 : run test 339248 8 = true := by decide +kernel
/-- Rows 339256 to 339263. -/
theorem rows039 : run test 339256 8 = true := by decide +kernel
/-- Rows 339264 to 339271. -/
theorem rows040 : run test 339264 8 = true := by decide +kernel
/-- Rows 339272 to 339279. -/
theorem rows041 : run test 339272 8 = true := by decide +kernel
/-- Rows 339280 to 339287. -/
theorem rows042 : run test 339280 8 = true := by decide +kernel
/-- Rows 339288 to 339295. -/
theorem rows043 : run test 339288 8 = true := by decide +kernel
/-- Rows 339296 to 339303. -/
theorem rows044 : run test 339296 8 = true := by decide +kernel
/-- Rows 339304 to 339311. -/
theorem rows045 : run test 339304 8 = true := by decide +kernel
/-- Rows 339312 to 339319. -/
theorem rows046 : run test 339312 8 = true := by decide +kernel
/-- Rows 339320 to 339327. -/
theorem rows047 : run test 339320 8 = true := by decide +kernel
/-- Rows 339328 to 339335. -/
theorem rows048 : run test 339328 8 = true := by decide +kernel
/-- Rows 339336 to 339343. -/
theorem rows049 : run test 339336 8 = true := by decide +kernel
/-- Rows 339344 to 339351. -/
theorem rows050 : run test 339344 8 = true := by decide +kernel
/-- Rows 339352 to 339359. -/
theorem rows051 : run test 339352 8 = true := by decide +kernel
/-- Rows 339360 to 339367. -/
theorem rows052 : run test 339360 8 = true := by decide +kernel
/-- Rows 339368 to 339375. -/
theorem rows053 : run test 339368 8 = true := by decide +kernel
/-- Rows 339376 to 339383. -/
theorem rows054 : run test 339376 8 = true := by decide +kernel
/-- Rows 339384 to 339391. -/
theorem rows055 : run test 339384 8 = true := by decide +kernel
/-- Rows 339392 to 339399. -/
theorem rows056 : run test 339392 8 = true := by decide +kernel
/-- Rows 339400 to 339407. -/
theorem rows057 : run test 339400 8 = true := by decide +kernel
/-- Rows 339408 to 339415. -/
theorem rows058 : run test 339408 8 = true := by decide +kernel
/-- Rows 339416 to 339423. -/
theorem rows059 : run test 339416 8 = true := by decide +kernel
/-- Rows 339424 to 339431. -/
theorem rows060 : run test 339424 8 = true := by decide +kernel
/-- Rows 339432 to 339439. -/
theorem rows061 : run test 339432 8 = true := by decide +kernel
/-- Rows 339440 to 339447. -/
theorem rows062 : run test 339440 8 = true := by decide +kernel
/-- Rows 339448 to 339455. -/
theorem rows063 : run test 339448 8 = true := by decide +kernel
/-- Rows 339456 to 339463. -/
theorem rows064 : run test 339456 8 = true := by decide +kernel
/-- Rows 339464 to 339471. -/
theorem rows065 : run test 339464 8 = true := by decide +kernel
/-- Rows 339472 to 339479. -/
theorem rows066 : run test 339472 8 = true := by decide +kernel
/-- Rows 339480 to 339487. -/
theorem rows067 : run test 339480 8 = true := by decide +kernel
/-- Rows 339488 to 339495. -/
theorem rows068 : run test 339488 8 = true := by decide +kernel
/-- Rows 339496 to 339503. -/
theorem rows069 : run test 339496 8 = true := by decide +kernel
/-- Rows 339504 to 339511. -/
theorem rows070 : run test 339504 8 = true := by decide +kernel
/-- Rows 339512 to 339519. -/
theorem rows071 : run test 339512 8 = true := by decide +kernel
/-- Rows 339520 to 339527. -/
theorem rows072 : run test 339520 8 = true := by decide +kernel
/-- Rows 339528 to 339535. -/
theorem rows073 : run test 339528 8 = true := by decide +kernel
/-- Rows 339536 to 339543. -/
theorem rows074 : run test 339536 8 = true := by decide +kernel
/-- Rows 339544 to 339551. -/
theorem rows075 : run test 339544 8 = true := by decide +kernel
/-- Rows 339552 to 339559. -/
theorem rows076 : run test 339552 8 = true := by decide +kernel
/-- Rows 339560 to 339567. -/
theorem rows077 : run test 339560 8 = true := by decide +kernel
/-- Rows 339568 to 339575. -/
theorem rows078 : run test 339568 8 = true := by decide +kernel
/-- Rows 339576 to 339583. -/
theorem rows079 : run test 339576 8 = true := by decide +kernel
/-- Rows 339584 to 339591. -/
theorem rows080 : run test 339584 8 = true := by decide +kernel
/-- Rows 339592 to 339599. -/
theorem rows081 : run test 339592 8 = true := by decide +kernel
/-- Rows 339600 to 339607. -/
theorem rows082 : run test 339600 8 = true := by decide +kernel
/-- Rows 339608 to 339615. -/
theorem rows083 : run test 339608 8 = true := by decide +kernel
/-- Rows 339616 to 339623. -/
theorem rows084 : run test 339616 8 = true := by decide +kernel
/-- Rows 339624 to 339631. -/
theorem rows085 : run test 339624 8 = true := by decide +kernel
/-- Rows 339632 to 339639. -/
theorem rows086 : run test 339632 8 = true := by decide +kernel
/-- Rows 339640 to 339647. -/
theorem rows087 : run test 339640 8 = true := by decide +kernel
/-- Rows 339648 to 339655. -/
theorem rows088 : run test 339648 8 = true := by decide +kernel
/-- Rows 339656 to 339663. -/
theorem rows089 : run test 339656 8 = true := by decide +kernel
/-- Rows 339664 to 339671. -/
theorem rows090 : run test 339664 8 = true := by decide +kernel
/-- Rows 339672 to 339679. -/
theorem rows091 : run test 339672 8 = true := by decide +kernel
/-- Rows 339680 to 339687. -/
theorem rows092 : run test 339680 8 = true := by decide +kernel
/-- Rows 339688 to 339695. -/
theorem rows093 : run test 339688 8 = true := by decide +kernel
/-- Rows 339696 to 339703. -/
theorem rows094 : run test 339696 8 = true := by decide +kernel
/-- Rows 339704 to 339711. -/
theorem rows095 : run test 339704 8 = true := by decide +kernel
/-- Rows 339712 to 339719. -/
theorem rows096 : run test 339712 8 = true := by decide +kernel
/-- Rows 339720 to 339727. -/
theorem rows097 : run test 339720 8 = true := by decide +kernel
/-- Rows 339728 to 339735. -/
theorem rows098 : run test 339728 8 = true := by decide +kernel
/-- Rows 339736 to 339743. -/
theorem rows099 : run test 339736 8 = true := by decide +kernel
/-- Rows 339744 to 339751. -/
theorem rows100 : run test 339744 8 = true := by decide +kernel
/-- Rows 339752 to 339759. -/
theorem rows101 : run test 339752 8 = true := by decide +kernel
/-- Rows 339760 to 339767. -/
theorem rows102 : run test 339760 8 = true := by decide +kernel
/-- Rows 339768 to 339775. -/
theorem rows103 : run test 339768 8 = true := by decide +kernel
/-- Rows 339776 to 339783. -/
theorem rows104 : run test 339776 8 = true := by decide +kernel
/-- Rows 339784 to 339791. -/
theorem rows105 : run test 339784 8 = true := by decide +kernel
/-- Rows 339792 to 339799. -/
theorem rows106 : run test 339792 8 = true := by decide +kernel
/-- Rows 339800 to 339807. -/
theorem rows107 : run test 339800 8 = true := by decide +kernel
/-- Rows 339808 to 339815. -/
theorem rows108 : run test 339808 8 = true := by decide +kernel
/-- Rows 339816 to 339823. -/
theorem rows109 : run test 339816 8 = true := by decide +kernel
/-- Rows 339824 to 339831. -/
theorem rows110 : run test 339824 8 = true := by decide +kernel
/-- Rows 339832 to 339839. -/
theorem rows111 : run test 339832 8 = true := by decide +kernel
/-- Rows 339840 to 339847. -/
theorem rows112 : run test 339840 8 = true := by decide +kernel
/-- Rows 339848 to 339855. -/
theorem rows113 : run test 339848 8 = true := by decide +kernel
/-- Rows 339856 to 339863. -/
theorem rows114 : run test 339856 8 = true := by decide +kernel
/-- Rows 339864 to 339871. -/
theorem rows115 : run test 339864 8 = true := by decide +kernel
/-- Rows 339872 to 339879. -/
theorem rows116 : run test 339872 8 = true := by decide +kernel
/-- Rows 339880 to 339887. -/
theorem rows117 : run test 339880 8 = true := by decide +kernel
/-- Rows 339888 to 339895. -/
theorem rows118 : run test 339888 8 = true := by decide +kernel
/-- Rows 339896 to 339903. -/
theorem rows119 : run test 339896 8 = true := by decide +kernel
/-- Rows 339904 to 339911. -/
theorem rows120 : run test 339904 8 = true := by decide +kernel
/-- Rows 339912 to 339919. -/
theorem rows121 : run test 339912 8 = true := by decide +kernel
/-- Rows 339920 to 339927. -/
theorem rows122 : run test 339920 8 = true := by decide +kernel
/-- Rows 339928 to 339935. -/
theorem rows123 : run test 339928 8 = true := by decide +kernel
/-- Rows 339936 to 339943. -/
theorem rows124 : run test 339936 8 = true := by decide +kernel
/-- Rows 339944 to 339951. -/
theorem rows125 : run test 339944 8 = true := by decide +kernel
/-- Rows 339952 to 339959. -/
theorem rows126 : run test 339952 8 = true := by decide +kernel
/-- Rows 339960 to 339967. -/
theorem rows127 : run test 339960 8 = true := by decide +kernel

/-- Rows 338944 to 339071 pass. -/
theorem upto0016 : Upto test 338944 128 :=
  Upto.nil (p := test) (a := 338944) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 338944 to 339199 pass. -/
theorem upto0032 : Upto test 338944 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 338944 to 339327 pass. -/
theorem upto0048 : Upto test 338944 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 338944 to 339455 pass. -/
theorem upto0064 : Upto test 338944 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 338944 to 339583 pass. -/
theorem upto0080 : Upto test 338944 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 338944 to 339711 pass. -/
theorem upto0096 : Upto test 338944 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 338944 to 339839 pass. -/
theorem upto0112 : Upto test 338944 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 338944 to 339967 pass. -/
theorem rows : Upto test 338944 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part331

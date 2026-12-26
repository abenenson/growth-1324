import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part080
import Growth1324.Upper.Data.Rows.Outputs.Part081
import Growth1324.Upper.Data.Rows.Outputs.Part082
import Growth1324.Upper.Data.Rows.Outputs.Part083
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part173
import Growth1324.Upper.Data.Rows.Outputs.Part187

/-! Rows 325632 to 326655 of the row test, window 318 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part318` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part318
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[428,429,430,431,433,447,450,451,453,463,467,468,1120,1121,1122,1125,
    1270,1271,1272,1273,1274,1275],[318],[53,54,55,56,58,140,158,159],[6014,6015,6016,6017,6023,6024,6025,6078,6079,
    6082,6083,6084,6085,6086,6091,6092,6093,6094,6150,6300,6301,6360,6364,6365,6366,6367,6370,6374,6375,6376,6377,
    6379,6387,6395,6396,6417,6549,6550,6553,6554,6556,6557,6559,6560,6563,13516,13517,13518,13519,13520,13521,13522,
    13523,13524,13525,13527,13528,13529,13530,13532,13534,13535,13536,13551,13552,13553,13554,13555,13556,13557,14590,
    14592,14594,14595,14598,14600,14601,14602,14603,14604,14605,14606,14607,14608,14609,14610,14611,14612,14613,14614,
    14615,14616,14617,14618,14619,14620,14621,14622,14623,14624],[53,54,55,56,57,58,140,159],[513,514,515,516,517,518,
    520,521,522,523,524,527,531,532,533,534,535,536,537,923,924,925,927,928],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 467 (.fork 447 (.fork 430 (.fork 429 (.fork 428 (.one 428 Edges.chunk00428) (.one 429
    Edges.chunk00429)) (.one 430 Edges.chunk00430)) (.fork 433 (.fork 431 (.one 431 Edges.chunk00431) (.one 433
    Edges.chunk00433)) (.one 447 Edges.chunk00447))) (.fork 453 (.fork 451 (.fork 450 (.one 450 Edges.chunk00450)
    (.one 451 Edges.chunk00451)) (.one 453 Edges.chunk00453)) (.fork 463 (.one 463 Edges.chunk00463) (.one 467
    Edges.chunk00467)))) (.fork 1270 (.fork 1121 (.fork 1120 (.fork 468 (.one 468 Edges.chunk00468) (.one 1120
    Edges.chunk01120)) (.one 1121 Edges.chunk01121)) (.fork 1125 (.fork 1122 (.one 1122 Edges.chunk01122) (.one 1125
    Edges.chunk01125)) (.one 1270 Edges.chunk01270))) (.fork 1273 (.fork 1272 (.fork 1271 (.one 1271
    Edges.chunk01271) (.one 1272 Edges.chunk01272)) (.one 1273 Edges.chunk01273)) (.fork 1274 (.one 1274
    Edges.chunk01274) (.one 1275 Edges.chunk01275)))))
  gauge := ChunkTree.get (.one 318 Gauges.chunk00318)
  start := ChunkTree.get (.fork 56 (.fork 54 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 54
    OutputStarts.chunk00054)) (.fork 55 (.one 55 OutputStarts.chunk00055) (.one 56 OutputStarts.chunk00056)))
    (.fork 140 (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 140 OutputStarts.chunk00140)) (.fork 158 (.one 158
    OutputStarts.chunk00158) (.one 159 OutputStarts.chunk00159))))
  out := ChunkTree.get (.fork 13520 (.fork 6366 (.fork 6085 (.fork 6025 (.fork 6017 (.fork 6015 (.fork 6014
    (.one 6014 Outputs.chunk06014) (.one 6015 Outputs.chunk06015)) (.fork 6016 (.one 6016 Outputs.chunk06016)
    (.one 6017 Outputs.chunk06017))) (.fork 6024 (.fork 6023 (.one 6023 Outputs.chunk06023) (.one 6024
    Outputs.chunk06024)) (.one 6025 Outputs.chunk06025))) (.fork 6082 (.fork 6079 (.fork 6078 (.one 6078
    Outputs.chunk06078) (.one 6079 Outputs.chunk06079)) (.one 6082 Outputs.chunk06082)) (.fork 6084 (.fork 6083
    (.one 6083 Outputs.chunk06083) (.one 6084 Outputs.chunk06084)) (.one 6085 Outputs.chunk06085)))) (.fork 6150
    (.fork 6092 (.fork 6091 (.fork 6086 (.one 6086 Outputs.chunk06086) (.one 6091 Outputs.chunk06091)) (.one 6092
    Outputs.chunk06092)) (.fork 6094 (.fork 6093 (.one 6093 Outputs.chunk06093) (.one 6094 Outputs.chunk06094))
    (.one 6150 Outputs.chunk06150))) (.fork 6360 (.fork 6301 (.fork 6300 (.one 6300 Outputs.chunk06300) (.one 6301
    Outputs.chunk06301)) (.one 6360 Outputs.chunk06360)) (.fork 6365 (.fork 6364 (.one 6364 Outputs.chunk06364)
    (.one 6365 Outputs.chunk06365)) (.one 6366 Outputs.chunk06366))))) (.fork 6550 (.fork 6379 (.fork 6375
    (.fork 6370 (.fork 6367 (.one 6367 Outputs.chunk06367) (.one 6370 Outputs.chunk06370)) (.fork 6374 (.one 6374
    Outputs.chunk06374) (.one 6375 Outputs.chunk06375))) (.fork 6377 (.fork 6376 (.one 6376 Outputs.chunk06376)
    (.one 6377 Outputs.chunk06377)) (.one 6379 Outputs.chunk06379))) (.fork 6396 (.fork 6395 (.fork 6387 (.one 6387
    Outputs.chunk06387) (.one 6395 Outputs.chunk06395)) (.one 6396 Outputs.chunk06396)) (.fork 6549 (.fork 6417
    (.one 6417 Outputs.chunk06417) (.one 6549 Outputs.chunk06549)) (.one 6550 Outputs.chunk06550)))) (.fork 6560
    (.fork 6556 (.fork 6554 (.fork 6553 (.one 6553 Outputs.chunk06553) (.one 6554 Outputs.chunk06554)) (.one 6556
    Outputs.chunk06556)) (.fork 6559 (.fork 6557 (.one 6557 Outputs.chunk06557) (.one 6559 Outputs.chunk06559))
    (.one 6560 Outputs.chunk06560))) (.fork 13517 (.fork 13516 (.fork 6563 (.one 6563 Outputs.chunk06563) (.one 13516
    Outputs.chunk13516)) (.one 13517 Outputs.chunk13517)) (.fork 13519 (.fork 13518 (.one 13518 Outputs.chunk13518)
    (.one 13519 Outputs.chunk13519)) (.one 13520 Outputs.chunk13520)))))) (.fork 14598 (.fork 13536 (.fork 13528
    (.fork 13524 (.fork 13522 (.fork 13521 (.one 13521 Outputs.chunk13521) (.one 13522 Outputs.chunk13522))
    (.fork 13523 (.one 13523 Outputs.chunk13523) (.one 13524 Outputs.chunk13524))) (.fork 13527 (.fork 13525
    (.one 13525 Outputs.chunk13525) (.one 13527 Outputs.chunk13527)) (.one 13528 Outputs.chunk13528))) (.fork 13532
    (.fork 13530 (.fork 13529 (.one 13529 Outputs.chunk13529) (.one 13530 Outputs.chunk13530)) (.one 13532
    Outputs.chunk13532)) (.fork 13535 (.fork 13534 (.one 13534 Outputs.chunk13534) (.one 13535 Outputs.chunk13535))
    (.one 13536 Outputs.chunk13536)))) (.fork 13556 (.fork 13553 (.fork 13552 (.fork 13551 (.one 13551
    Outputs.chunk13551) (.one 13552 Outputs.chunk13552)) (.one 13553 Outputs.chunk13553)) (.fork 13555 (.fork 13554
    (.one 13554 Outputs.chunk13554) (.one 13555 Outputs.chunk13555)) (.one 13556 Outputs.chunk13556))) (.fork 14592
    (.fork 14590 (.fork 13557 (.one 13557 Outputs.chunk13557) (.one 14590 Outputs.chunk14590)) (.one 14592
    Outputs.chunk14592)) (.fork 14595 (.fork 14594 (.one 14594 Outputs.chunk14594) (.one 14595 Outputs.chunk14595))
    (.one 14598 Outputs.chunk14598))))) (.fork 14612 (.fork 14606 (.fork 14603 (.fork 14601 (.fork 14600 (.one 14600
    Outputs.chunk14600) (.one 14601 Outputs.chunk14601)) (.fork 14602 (.one 14602 Outputs.chunk14602) (.one 14603
    Outputs.chunk14603))) (.fork 14605 (.fork 14604 (.one 14604 Outputs.chunk14604) (.one 14605 Outputs.chunk14605))
    (.one 14606 Outputs.chunk14606))) (.fork 14609 (.fork 14608 (.fork 14607 (.one 14607 Outputs.chunk14607)
    (.one 14608 Outputs.chunk14608)) (.one 14609 Outputs.chunk14609)) (.fork 14611 (.fork 14610 (.one 14610
    Outputs.chunk14610) (.one 14611 Outputs.chunk14611)) (.one 14612 Outputs.chunk14612)))) (.fork 14618 (.fork 14615
    (.fork 14614 (.fork 14613 (.one 14613 Outputs.chunk14613) (.one 14614 Outputs.chunk14614)) (.one 14615
    Outputs.chunk14615)) (.fork 14617 (.fork 14616 (.one 14616 Outputs.chunk14616) (.one 14617 Outputs.chunk14617))
    (.one 14618 Outputs.chunk14618))) (.fork 14621 (.fork 14620 (.fork 14619 (.one 14619 Outputs.chunk14619)
    (.one 14620 Outputs.chunk14620)) (.one 14621 Outputs.chunk14621)) (.fork 14623 (.fork 14622 (.one 14622
    Outputs.chunk14622) (.one 14623 Outputs.chunk14623)) (.one 14624 Outputs.chunk14624)))))))
  cstart := ChunkTree.get (.fork 56 (.fork 54 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 54
    CopyStarts.chunk00054)) (.fork 55 (.one 55 CopyStarts.chunk00055) (.one 56 CopyStarts.chunk00056))) (.fork 58
    (.fork 57 (.one 57 CopyStarts.chunk00057) (.one 58 CopyStarts.chunk00058)) (.fork 140 (.one 140
    CopyStarts.chunk00140) (.one 159 CopyStarts.chunk00159))))
  copy := ChunkTree.get (.fork 527 (.fork 518 (.fork 515 (.fork 514 (.fork 513 (.one 513 Copies.chunk00513) (.one 514
    Copies.chunk00514)) (.one 515 Copies.chunk00515)) (.fork 517 (.fork 516 (.one 516 Copies.chunk00516) (.one 517
    Copies.chunk00517)) (.one 518 Copies.chunk00518))) (.fork 522 (.fork 521 (.fork 520 (.one 520 Copies.chunk00520)
    (.one 521 Copies.chunk00521)) (.one 522 Copies.chunk00522)) (.fork 524 (.fork 523 (.one 523 Copies.chunk00523)
    (.one 524 Copies.chunk00524)) (.one 527 Copies.chunk00527)))) (.fork 536 (.fork 533 (.fork 532 (.fork 531
    (.one 531 Copies.chunk00531) (.one 532 Copies.chunk00532)) (.one 533 Copies.chunk00533)) (.fork 535 (.fork 534
    (.one 534 Copies.chunk00534) (.one 535 Copies.chunk00535)) (.one 536 Copies.chunk00536))) (.fork 924 (.fork 923
    (.fork 537 (.one 537 Copies.chunk00537) (.one 923 Copies.chunk00923)) (.one 924 Copies.chunk00924)) (.fork 927
    (.fork 925 (.one 925 Copies.chunk00925) (.one 927 Copies.chunk00927)) (.one 928 Copies.chunk00928)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 325632 to 325639. -/
theorem rows000 : run test 325632 8 = true := by decide +kernel
/-- Rows 325640 to 325647. -/
theorem rows001 : run test 325640 8 = true := by decide +kernel
/-- Rows 325648 to 325655. -/
theorem rows002 : run test 325648 8 = true := by decide +kernel
/-- Rows 325656 to 325663. -/
theorem rows003 : run test 325656 8 = true := by decide +kernel
/-- Rows 325664 to 325671. -/
theorem rows004 : run test 325664 8 = true := by decide +kernel
/-- Rows 325672 to 325679. -/
theorem rows005 : run test 325672 8 = true := by decide +kernel
/-- Rows 325680 to 325687. -/
theorem rows006 : run test 325680 8 = true := by decide +kernel
/-- Rows 325688 to 325695. -/
theorem rows007 : run test 325688 8 = true := by decide +kernel
/-- Rows 325696 to 325703. -/
theorem rows008 : run test 325696 8 = true := by decide +kernel
/-- Rows 325704 to 325711. -/
theorem rows009 : run test 325704 8 = true := by decide +kernel
/-- Rows 325712 to 325719. -/
theorem rows010 : run test 325712 8 = true := by decide +kernel
/-- Rows 325720 to 325727. -/
theorem rows011 : run test 325720 8 = true := by decide +kernel
/-- Rows 325728 to 325735. -/
theorem rows012 : run test 325728 8 = true := by decide +kernel
/-- Rows 325736 to 325743. -/
theorem rows013 : run test 325736 8 = true := by decide +kernel
/-- Rows 325744 to 325751. -/
theorem rows014 : run test 325744 8 = true := by decide +kernel
/-- Rows 325752 to 325759. -/
theorem rows015 : run test 325752 8 = true := by decide +kernel
/-- Rows 325760 to 325767. -/
theorem rows016 : run test 325760 8 = true := by decide +kernel
/-- Rows 325768 to 325775. -/
theorem rows017 : run test 325768 8 = true := by decide +kernel
/-- Rows 325776 to 325783. -/
theorem rows018 : run test 325776 8 = true := by decide +kernel
/-- Rows 325784 to 325791. -/
theorem rows019 : run test 325784 8 = true := by decide +kernel
/-- Rows 325792 to 325799. -/
theorem rows020 : run test 325792 8 = true := by decide +kernel
/-- Rows 325800 to 325807. -/
theorem rows021 : run test 325800 8 = true := by decide +kernel
/-- Rows 325808 to 325815. -/
theorem rows022 : run test 325808 8 = true := by decide +kernel
/-- Rows 325816 to 325823. -/
theorem rows023 : run test 325816 8 = true := by decide +kernel
/-- Rows 325824 to 325831. -/
theorem rows024 : run test 325824 8 = true := by decide +kernel
/-- Rows 325832 to 325839. -/
theorem rows025 : run test 325832 8 = true := by decide +kernel
/-- Rows 325840 to 325847. -/
theorem rows026 : run test 325840 8 = true := by decide +kernel
/-- Rows 325848 to 325855. -/
theorem rows027 : run test 325848 8 = true := by decide +kernel
/-- Rows 325856 to 325863. -/
theorem rows028 : run test 325856 8 = true := by decide +kernel
/-- Rows 325864 to 325871. -/
theorem rows029 : run test 325864 8 = true := by decide +kernel
/-- Rows 325872 to 325879. -/
theorem rows030 : run test 325872 8 = true := by decide +kernel
/-- Rows 325880 to 325887. -/
theorem rows031 : run test 325880 8 = true := by decide +kernel
/-- Rows 325888 to 325895. -/
theorem rows032 : run test 325888 8 = true := by decide +kernel
/-- Rows 325896 to 325903. -/
theorem rows033 : run test 325896 8 = true := by decide +kernel
/-- Rows 325904 to 325911. -/
theorem rows034 : run test 325904 8 = true := by decide +kernel
/-- Rows 325912 to 325919. -/
theorem rows035 : run test 325912 8 = true := by decide +kernel
/-- Rows 325920 to 325927. -/
theorem rows036 : run test 325920 8 = true := by decide +kernel
/-- Rows 325928 to 325935. -/
theorem rows037 : run test 325928 8 = true := by decide +kernel
/-- Rows 325936 to 325943. -/
theorem rows038 : run test 325936 8 = true := by decide +kernel
/-- Rows 325944 to 325951. -/
theorem rows039 : run test 325944 8 = true := by decide +kernel
/-- Rows 325952 to 325959. -/
theorem rows040 : run test 325952 8 = true := by decide +kernel
/-- Rows 325960 to 325967. -/
theorem rows041 : run test 325960 8 = true := by decide +kernel
/-- Rows 325968 to 325975. -/
theorem rows042 : run test 325968 8 = true := by decide +kernel
/-- Rows 325976 to 325983. -/
theorem rows043 : run test 325976 8 = true := by decide +kernel
/-- Rows 325984 to 325991. -/
theorem rows044 : run test 325984 8 = true := by decide +kernel
/-- Rows 325992 to 325999. -/
theorem rows045 : run test 325992 8 = true := by decide +kernel
/-- Rows 326000 to 326007. -/
theorem rows046 : run test 326000 8 = true := by decide +kernel
/-- Rows 326008 to 326015. -/
theorem rows047 : run test 326008 8 = true := by decide +kernel
/-- Rows 326016 to 326023. -/
theorem rows048 : run test 326016 8 = true := by decide +kernel
/-- Rows 326024 to 326031. -/
theorem rows049 : run test 326024 8 = true := by decide +kernel
/-- Rows 326032 to 326039. -/
theorem rows050 : run test 326032 8 = true := by decide +kernel
/-- Rows 326040 to 326047. -/
theorem rows051 : run test 326040 8 = true := by decide +kernel
/-- Rows 326048 to 326055. -/
theorem rows052 : run test 326048 8 = true := by decide +kernel
/-- Rows 326056 to 326063. -/
theorem rows053 : run test 326056 8 = true := by decide +kernel
/-- Rows 326064 to 326071. -/
theorem rows054 : run test 326064 8 = true := by decide +kernel
/-- Rows 326072 to 326079. -/
theorem rows055 : run test 326072 8 = true := by decide +kernel
/-- Rows 326080 to 326087. -/
theorem rows056 : run test 326080 8 = true := by decide +kernel
/-- Rows 326088 to 326095. -/
theorem rows057 : run test 326088 8 = true := by decide +kernel
/-- Rows 326096 to 326103. -/
theorem rows058 : run test 326096 8 = true := by decide +kernel
/-- Rows 326104 to 326111. -/
theorem rows059 : run test 326104 8 = true := by decide +kernel
/-- Rows 326112 to 326119. -/
theorem rows060 : run test 326112 8 = true := by decide +kernel
/-- Rows 326120 to 326127. -/
theorem rows061 : run test 326120 8 = true := by decide +kernel
/-- Rows 326128 to 326135. -/
theorem rows062 : run test 326128 8 = true := by decide +kernel
/-- Rows 326136 to 326143. -/
theorem rows063 : run test 326136 8 = true := by decide +kernel
/-- Rows 326144 to 326151. -/
theorem rows064 : run test 326144 8 = true := by decide +kernel
/-- Rows 326152 to 326159. -/
theorem rows065 : run test 326152 8 = true := by decide +kernel
/-- Rows 326160 to 326167. -/
theorem rows066 : run test 326160 8 = true := by decide +kernel
/-- Rows 326168 to 326175. -/
theorem rows067 : run test 326168 8 = true := by decide +kernel
/-- Rows 326176 to 326183. -/
theorem rows068 : run test 326176 8 = true := by decide +kernel
/-- Rows 326184 to 326191. -/
theorem rows069 : run test 326184 8 = true := by decide +kernel
/-- Rows 326192 to 326199. -/
theorem rows070 : run test 326192 8 = true := by decide +kernel
/-- Rows 326200 to 326207. -/
theorem rows071 : run test 326200 8 = true := by decide +kernel
/-- Rows 326208 to 326215. -/
theorem rows072 : run test 326208 8 = true := by decide +kernel
/-- Rows 326216 to 326223. -/
theorem rows073 : run test 326216 8 = true := by decide +kernel
/-- Rows 326224 to 326231. -/
theorem rows074 : run test 326224 8 = true := by decide +kernel
/-- Rows 326232 to 326239. -/
theorem rows075 : run test 326232 8 = true := by decide +kernel
/-- Rows 326240 to 326247. -/
theorem rows076 : run test 326240 8 = true := by decide +kernel
/-- Rows 326248 to 326255. -/
theorem rows077 : run test 326248 8 = true := by decide +kernel
/-- Rows 326256 to 326263. -/
theorem rows078 : run test 326256 8 = true := by decide +kernel
/-- Rows 326264 to 326271. -/
theorem rows079 : run test 326264 8 = true := by decide +kernel
/-- Rows 326272 to 326279. -/
theorem rows080 : run test 326272 8 = true := by decide +kernel
/-- Rows 326280 to 326287. -/
theorem rows081 : run test 326280 8 = true := by decide +kernel
/-- Rows 326288 to 326295. -/
theorem rows082 : run test 326288 8 = true := by decide +kernel
/-- Rows 326296 to 326303. -/
theorem rows083 : run test 326296 8 = true := by decide +kernel
/-- Rows 326304 to 326311. -/
theorem rows084 : run test 326304 8 = true := by decide +kernel
/-- Rows 326312 to 326319. -/
theorem rows085 : run test 326312 8 = true := by decide +kernel
/-- Rows 326320 to 326327. -/
theorem rows086 : run test 326320 8 = true := by decide +kernel
/-- Rows 326328 to 326335. -/
theorem rows087 : run test 326328 8 = true := by decide +kernel
/-- Rows 326336 to 326343. -/
theorem rows088 : run test 326336 8 = true := by decide +kernel
/-- Rows 326344 to 326351. -/
theorem rows089 : run test 326344 8 = true := by decide +kernel
/-- Rows 326352 to 326359. -/
theorem rows090 : run test 326352 8 = true := by decide +kernel
/-- Rows 326360 to 326367. -/
theorem rows091 : run test 326360 8 = true := by decide +kernel
/-- Rows 326368 to 326375. -/
theorem rows092 : run test 326368 8 = true := by decide +kernel
/-- Rows 326376 to 326383. -/
theorem rows093 : run test 326376 8 = true := by decide +kernel
/-- Rows 326384 to 326391. -/
theorem rows094 : run test 326384 8 = true := by decide +kernel
/-- Rows 326392 to 326399. -/
theorem rows095 : run test 326392 8 = true := by decide +kernel
/-- Rows 326400 to 326407. -/
theorem rows096 : run test 326400 8 = true := by decide +kernel
/-- Rows 326408 to 326415. -/
theorem rows097 : run test 326408 8 = true := by decide +kernel
/-- Rows 326416 to 326423. -/
theorem rows098 : run test 326416 8 = true := by decide +kernel
/-- Rows 326424 to 326431. -/
theorem rows099 : run test 326424 8 = true := by decide +kernel
/-- Rows 326432 to 326439. -/
theorem rows100 : run test 326432 8 = true := by decide +kernel
/-- Rows 326440 to 326447. -/
theorem rows101 : run test 326440 8 = true := by decide +kernel
/-- Rows 326448 to 326455. -/
theorem rows102 : run test 326448 8 = true := by decide +kernel
/-- Rows 326456 to 326463. -/
theorem rows103 : run test 326456 8 = true := by decide +kernel
/-- Rows 326464 to 326471. -/
theorem rows104 : run test 326464 8 = true := by decide +kernel
/-- Rows 326472 to 326479. -/
theorem rows105 : run test 326472 8 = true := by decide +kernel
/-- Rows 326480 to 326487. -/
theorem rows106 : run test 326480 8 = true := by decide +kernel
/-- Rows 326488 to 326495. -/
theorem rows107 : run test 326488 8 = true := by decide +kernel
/-- Rows 326496 to 326503. -/
theorem rows108 : run test 326496 8 = true := by decide +kernel
/-- Rows 326504 to 326511. -/
theorem rows109 : run test 326504 8 = true := by decide +kernel
/-- Rows 326512 to 326519. -/
theorem rows110 : run test 326512 8 = true := by decide +kernel
/-- Rows 326520 to 326527. -/
theorem rows111 : run test 326520 8 = true := by decide +kernel
/-- Rows 326528 to 326535. -/
theorem rows112 : run test 326528 8 = true := by decide +kernel
/-- Rows 326536 to 326543. -/
theorem rows113 : run test 326536 8 = true := by decide +kernel
/-- Rows 326544 to 326551. -/
theorem rows114 : run test 326544 8 = true := by decide +kernel
/-- Rows 326552 to 326559. -/
theorem rows115 : run test 326552 8 = true := by decide +kernel
/-- Rows 326560 to 326567. -/
theorem rows116 : run test 326560 8 = true := by decide +kernel
/-- Rows 326568 to 326575. -/
theorem rows117 : run test 326568 8 = true := by decide +kernel
/-- Rows 326576 to 326583. -/
theorem rows118 : run test 326576 8 = true := by decide +kernel
/-- Rows 326584 to 326591. -/
theorem rows119 : run test 326584 8 = true := by decide +kernel
/-- Rows 326592 to 326599. -/
theorem rows120 : run test 326592 8 = true := by decide +kernel
/-- Rows 326600 to 326607. -/
theorem rows121 : run test 326600 8 = true := by decide +kernel
/-- Rows 326608 to 326615. -/
theorem rows122 : run test 326608 8 = true := by decide +kernel
/-- Rows 326616 to 326623. -/
theorem rows123 : run test 326616 8 = true := by decide +kernel
/-- Rows 326624 to 326631. -/
theorem rows124 : run test 326624 8 = true := by decide +kernel
/-- Rows 326632 to 326639. -/
theorem rows125 : run test 326632 8 = true := by decide +kernel
/-- Rows 326640 to 326647. -/
theorem rows126 : run test 326640 8 = true := by decide +kernel
/-- Rows 326648 to 326655. -/
theorem rows127 : run test 326648 8 = true := by decide +kernel

/-- Rows 325632 to 325759 pass. -/
theorem upto0016 : Upto test 325632 128 :=
  Upto.nil (p := test) (a := 325632) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 325632 to 325887 pass. -/
theorem upto0032 : Upto test 325632 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 325632 to 326015 pass. -/
theorem upto0048 : Upto test 325632 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 325632 to 326143 pass. -/
theorem upto0064 : Upto test 325632 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 325632 to 326271 pass. -/
theorem upto0080 : Upto test 325632 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 325632 to 326399 pass. -/
theorem upto0096 : Upto test 325632 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 325632 to 326527 pass. -/
theorem upto0112 : Upto test 325632 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 325632 to 326655 pass. -/
theorem rows : Upto test 325632 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part318

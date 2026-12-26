import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part053
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part078
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part105
import Growth1324.Upper.Data.Rows.Outputs.Part106

/-! Rows 146432 to 147455 of the row test, window 143 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part143` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part143
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[337,432,433,506,507,546,564,566,567,569,570,571,572,573,574,575],
    [143],[42,54,63,68,70,71,72],[4193,4194,4195,4196,4197,4198,4199,4200,4201,4202,4203,4204,4205,4206,4207,4208,
    4209,4211,4212,6128,6129,6130,6131,6132,6133,6134,6135,6136,6137,6138,6139,6140,6141,6142,6143,6144,6145,6146,
    7372,7373,7374,7375,7376,7377,7378,7379,7380,7381,7382,7383,7384,7385,7386,7387,7389,7390,7988,7995,8002,8261,
    8267,8273,8280,8286,8287,8288,8289,8290,8291,8292,8293,8294,8295,8296,8297,8298,8299,8300,8301,8302,8303,8304,
    8305,8306,8307,8308,8309,8310,8311,8312,8313,8314,8315,8316,8317,8318,8319],[42,54,71,72],[405,406,407,516],[18],
    []]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 566 (.fork 506 (.fork 432 (.fork 337 (.one 337 Edges.chunk00337) (.one 432
    Edges.chunk00432)) (.fork 433 (.one 433 Edges.chunk00433) (.one 506 Edges.chunk00506))) (.fork 546 (.fork 507
    (.one 507 Edges.chunk00507) (.one 546 Edges.chunk00546)) (.fork 564 (.one 564 Edges.chunk00564) (.one 566
    Edges.chunk00566)))) (.fork 571 (.fork 569 (.fork 567 (.one 567 Edges.chunk00567) (.one 569 Edges.chunk00569))
    (.fork 570 (.one 570 Edges.chunk00570) (.one 571 Edges.chunk00571))) (.fork 573 (.fork 572 (.one 572
    Edges.chunk00572) (.one 573 Edges.chunk00573)) (.fork 574 (.one 574 Edges.chunk00574) (.one 575
    Edges.chunk00575)))))
  gauge := ChunkTree.get (.one 143 Gauges.chunk00143)
  start := ChunkTree.get (.fork 68 (.fork 54 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 54
    OutputStarts.chunk00054)) (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 68 OutputStarts.chunk00068)))
    (.fork 71 (.fork 70 (.one 70 OutputStarts.chunk00070) (.one 71 OutputStarts.chunk00071)) (.one 72
    OutputStarts.chunk00072)))
  out := ChunkTree.get (.fork 7382 (.fork 6133 (.fork 4205 (.fork 4199 (.fork 4196 (.fork 4194 (.fork 4193 (.one 4193
    Outputs.chunk04193) (.one 4194 Outputs.chunk04194)) (.fork 4195 (.one 4195 Outputs.chunk04195) (.one 4196
    Outputs.chunk04196))) (.fork 4198 (.fork 4197 (.one 4197 Outputs.chunk04197) (.one 4198 Outputs.chunk04198))
    (.one 4199 Outputs.chunk04199))) (.fork 4202 (.fork 4201 (.fork 4200 (.one 4200 Outputs.chunk04200) (.one 4201
    Outputs.chunk04201)) (.one 4202 Outputs.chunk04202)) (.fork 4204 (.fork 4203 (.one 4203 Outputs.chunk04203)
    (.one 4204 Outputs.chunk04204)) (.one 4205 Outputs.chunk04205)))) (.fork 4212 (.fork 4208 (.fork 4207 (.fork 4206
    (.one 4206 Outputs.chunk04206) (.one 4207 Outputs.chunk04207)) (.one 4208 Outputs.chunk04208)) (.fork 4211
    (.fork 4209 (.one 4209 Outputs.chunk04209) (.one 4211 Outputs.chunk04211)) (.one 4212 Outputs.chunk04212)))
    (.fork 6130 (.fork 6129 (.fork 6128 (.one 6128 Outputs.chunk06128) (.one 6129 Outputs.chunk06129)) (.one 6130
    Outputs.chunk06130)) (.fork 6132 (.fork 6131 (.one 6131 Outputs.chunk06131) (.one 6132 Outputs.chunk06132))
    (.one 6133 Outputs.chunk06133))))) (.fork 6145 (.fork 6139 (.fork 6136 (.fork 6135 (.fork 6134 (.one 6134
    Outputs.chunk06134) (.one 6135 Outputs.chunk06135)) (.one 6136 Outputs.chunk06136)) (.fork 6138 (.fork 6137
    (.one 6137 Outputs.chunk06137) (.one 6138 Outputs.chunk06138)) (.one 6139 Outputs.chunk06139))) (.fork 6142
    (.fork 6141 (.fork 6140 (.one 6140 Outputs.chunk06140) (.one 6141 Outputs.chunk06141)) (.one 6142
    Outputs.chunk06142)) (.fork 6144 (.fork 6143 (.one 6143 Outputs.chunk06143) (.one 6144 Outputs.chunk06144))
    (.one 6145 Outputs.chunk06145)))) (.fork 7376 (.fork 7373 (.fork 7372 (.fork 6146 (.one 6146 Outputs.chunk06146)
    (.one 7372 Outputs.chunk07372)) (.one 7373 Outputs.chunk07373)) (.fork 7375 (.fork 7374 (.one 7374
    Outputs.chunk07374) (.one 7375 Outputs.chunk07375)) (.one 7376 Outputs.chunk07376))) (.fork 7379 (.fork 7378
    (.fork 7377 (.one 7377 Outputs.chunk07377) (.one 7378 Outputs.chunk07378)) (.one 7379 Outputs.chunk07379))
    (.fork 7381 (.fork 7380 (.one 7380 Outputs.chunk07380) (.one 7381 Outputs.chunk07381)) (.one 7382
    Outputs.chunk07382)))))) (.fork 8295 (.fork 8267 (.fork 7389 (.fork 7385 (.fork 7384 (.fork 7383 (.one 7383
    Outputs.chunk07383) (.one 7384 Outputs.chunk07384)) (.one 7385 Outputs.chunk07385)) (.fork 7387 (.fork 7386
    (.one 7386 Outputs.chunk07386) (.one 7387 Outputs.chunk07387)) (.one 7389 Outputs.chunk07389))) (.fork 7995
    (.fork 7988 (.fork 7390 (.one 7390 Outputs.chunk07390) (.one 7988 Outputs.chunk07988)) (.one 7995
    Outputs.chunk07995)) (.fork 8261 (.fork 8002 (.one 8002 Outputs.chunk08002) (.one 8261 Outputs.chunk08261))
    (.one 8267 Outputs.chunk08267)))) (.fork 8289 (.fork 8286 (.fork 8280 (.fork 8273 (.one 8273 Outputs.chunk08273)
    (.one 8280 Outputs.chunk08280)) (.one 8286 Outputs.chunk08286)) (.fork 8288 (.fork 8287 (.one 8287
    Outputs.chunk08287) (.one 8288 Outputs.chunk08288)) (.one 8289 Outputs.chunk08289))) (.fork 8292 (.fork 8291
    (.fork 8290 (.one 8290 Outputs.chunk08290) (.one 8291 Outputs.chunk08291)) (.one 8292 Outputs.chunk08292))
    (.fork 8294 (.fork 8293 (.one 8293 Outputs.chunk08293) (.one 8294 Outputs.chunk08294)) (.one 8295
    Outputs.chunk08295))))) (.fork 8307 (.fork 8301 (.fork 8298 (.fork 8297 (.fork 8296 (.one 8296
    Outputs.chunk08296) (.one 8297 Outputs.chunk08297)) (.one 8298 Outputs.chunk08298)) (.fork 8300 (.fork 8299
    (.one 8299 Outputs.chunk08299) (.one 8300 Outputs.chunk08300)) (.one 8301 Outputs.chunk08301))) (.fork 8304
    (.fork 8303 (.fork 8302 (.one 8302 Outputs.chunk08302) (.one 8303 Outputs.chunk08303)) (.one 8304
    Outputs.chunk08304)) (.fork 8306 (.fork 8305 (.one 8305 Outputs.chunk08305) (.one 8306 Outputs.chunk08306))
    (.one 8307 Outputs.chunk08307)))) (.fork 8313 (.fork 8310 (.fork 8309 (.fork 8308 (.one 8308 Outputs.chunk08308)
    (.one 8309 Outputs.chunk08309)) (.one 8310 Outputs.chunk08310)) (.fork 8312 (.fork 8311 (.one 8311
    Outputs.chunk08311) (.one 8312 Outputs.chunk08312)) (.one 8313 Outputs.chunk08313))) (.fork 8316 (.fork 8315
    (.fork 8314 (.one 8314 Outputs.chunk08314) (.one 8315 Outputs.chunk08315)) (.one 8316 Outputs.chunk08316))
    (.fork 8318 (.fork 8317 (.one 8317 Outputs.chunk08317) (.one 8318 Outputs.chunk08318)) (.one 8319
    Outputs.chunk08319)))))))
  cstart := ChunkTree.get (.fork 54 (.fork 42 (.one 42 CopyStarts.chunk00042) (.one 54 CopyStarts.chunk00054))
    (.fork 71 (.one 71 CopyStarts.chunk00071) (.one 72 CopyStarts.chunk00072)))
  copy := ChunkTree.get (.fork 406 (.fork 405 (.one 405 Copies.chunk00405) (.one 406 Copies.chunk00406)) (.fork 407
    (.one 407 Copies.chunk00407) (.one 516 Copies.chunk00516)))
  label := ChunkTree.get (.one 18 Labels.chunk00018)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 146432 to 146439. -/
theorem rows000 : run test 146432 8 = true := by decide +kernel
/-- Rows 146440 to 146447. -/
theorem rows001 : run test 146440 8 = true := by decide +kernel
/-- Rows 146448 to 146455. -/
theorem rows002 : run test 146448 8 = true := by decide +kernel
/-- Rows 146456 to 146463. -/
theorem rows003 : run test 146456 8 = true := by decide +kernel
/-- Rows 146464 to 146471. -/
theorem rows004 : run test 146464 8 = true := by decide +kernel
/-- Rows 146472 to 146479. -/
theorem rows005 : run test 146472 8 = true := by decide +kernel
/-- Rows 146480 to 146487. -/
theorem rows006 : run test 146480 8 = true := by decide +kernel
/-- Rows 146488 to 146495. -/
theorem rows007 : run test 146488 8 = true := by decide +kernel
/-- Rows 146496 to 146503. -/
theorem rows008 : run test 146496 8 = true := by decide +kernel
/-- Rows 146504 to 146511. -/
theorem rows009 : run test 146504 8 = true := by decide +kernel
/-- Rows 146512 to 146519. -/
theorem rows010 : run test 146512 8 = true := by decide +kernel
/-- Rows 146520 to 146527. -/
theorem rows011 : run test 146520 8 = true := by decide +kernel
/-- Rows 146528 to 146535. -/
theorem rows012 : run test 146528 8 = true := by decide +kernel
/-- Rows 146536 to 146543. -/
theorem rows013 : run test 146536 8 = true := by decide +kernel
/-- Rows 146544 to 146551. -/
theorem rows014 : run test 146544 8 = true := by decide +kernel
/-- Rows 146552 to 146559. -/
theorem rows015 : run test 146552 8 = true := by decide +kernel
/-- Rows 146560 to 146567. -/
theorem rows016 : run test 146560 8 = true := by decide +kernel
/-- Rows 146568 to 146575. -/
theorem rows017 : run test 146568 8 = true := by decide +kernel
/-- Rows 146576 to 146583. -/
theorem rows018 : run test 146576 8 = true := by decide +kernel
/-- Rows 146584 to 146591. -/
theorem rows019 : run test 146584 8 = true := by decide +kernel
/-- Rows 146592 to 146599. -/
theorem rows020 : run test 146592 8 = true := by decide +kernel
/-- Rows 146600 to 146607. -/
theorem rows021 : run test 146600 8 = true := by decide +kernel
/-- Rows 146608 to 146615. -/
theorem rows022 : run test 146608 8 = true := by decide +kernel
/-- Rows 146616 to 146623. -/
theorem rows023 : run test 146616 8 = true := by decide +kernel
/-- Rows 146624 to 146631. -/
theorem rows024 : run test 146624 8 = true := by decide +kernel
/-- Rows 146632 to 146639. -/
theorem rows025 : run test 146632 8 = true := by decide +kernel
/-- Rows 146640 to 146647. -/
theorem rows026 : run test 146640 8 = true := by decide +kernel
/-- Rows 146648 to 146655. -/
theorem rows027 : run test 146648 8 = true := by decide +kernel
/-- Rows 146656 to 146663. -/
theorem rows028 : run test 146656 8 = true := by decide +kernel
/-- Rows 146664 to 146671. -/
theorem rows029 : run test 146664 8 = true := by decide +kernel
/-- Rows 146672 to 146679. -/
theorem rows030 : run test 146672 8 = true := by decide +kernel
/-- Rows 146680 to 146687. -/
theorem rows031 : run test 146680 8 = true := by decide +kernel
/-- Rows 146688 to 146695. -/
theorem rows032 : run test 146688 8 = true := by decide +kernel
/-- Rows 146696 to 146703. -/
theorem rows033 : run test 146696 8 = true := by decide +kernel
/-- Rows 146704 to 146711. -/
theorem rows034 : run test 146704 8 = true := by decide +kernel
/-- Rows 146712 to 146719. -/
theorem rows035 : run test 146712 8 = true := by decide +kernel
/-- Rows 146720 to 146727. -/
theorem rows036 : run test 146720 8 = true := by decide +kernel
/-- Rows 146728 to 146735. -/
theorem rows037 : run test 146728 8 = true := by decide +kernel
/-- Rows 146736 to 146743. -/
theorem rows038 : run test 146736 8 = true := by decide +kernel
/-- Rows 146744 to 146751. -/
theorem rows039 : run test 146744 8 = true := by decide +kernel
/-- Rows 146752 to 146759. -/
theorem rows040 : run test 146752 8 = true := by decide +kernel
/-- Rows 146760 to 146767. -/
theorem rows041 : run test 146760 8 = true := by decide +kernel
/-- Rows 146768 to 146775. -/
theorem rows042 : run test 146768 8 = true := by decide +kernel
/-- Rows 146776 to 146783. -/
theorem rows043 : run test 146776 8 = true := by decide +kernel
/-- Rows 146784 to 146791. -/
theorem rows044 : run test 146784 8 = true := by decide +kernel
/-- Rows 146792 to 146799. -/
theorem rows045 : run test 146792 8 = true := by decide +kernel
/-- Rows 146800 to 146807. -/
theorem rows046 : run test 146800 8 = true := by decide +kernel
/-- Rows 146808 to 146815. -/
theorem rows047 : run test 146808 8 = true := by decide +kernel
/-- Rows 146816 to 146823. -/
theorem rows048 : run test 146816 8 = true := by decide +kernel
/-- Rows 146824 to 146831. -/
theorem rows049 : run test 146824 8 = true := by decide +kernel
/-- Rows 146832 to 146839. -/
theorem rows050 : run test 146832 8 = true := by decide +kernel
/-- Rows 146840 to 146847. -/
theorem rows051 : run test 146840 8 = true := by decide +kernel
/-- Rows 146848 to 146855. -/
theorem rows052 : run test 146848 8 = true := by decide +kernel
/-- Rows 146856 to 146863. -/
theorem rows053 : run test 146856 8 = true := by decide +kernel
/-- Rows 146864 to 146871. -/
theorem rows054 : run test 146864 8 = true := by decide +kernel
/-- Rows 146872 to 146879. -/
theorem rows055 : run test 146872 8 = true := by decide +kernel
/-- Rows 146880 to 146887. -/
theorem rows056 : run test 146880 8 = true := by decide +kernel
/-- Rows 146888 to 146895. -/
theorem rows057 : run test 146888 8 = true := by decide +kernel
/-- Rows 146896 to 146903. -/
theorem rows058 : run test 146896 8 = true := by decide +kernel
/-- Rows 146904 to 146911. -/
theorem rows059 : run test 146904 8 = true := by decide +kernel
/-- Rows 146912 to 146919. -/
theorem rows060 : run test 146912 8 = true := by decide +kernel
/-- Rows 146920 to 146927. -/
theorem rows061 : run test 146920 8 = true := by decide +kernel
/-- Rows 146928 to 146935. -/
theorem rows062 : run test 146928 8 = true := by decide +kernel
/-- Rows 146936 to 146943. -/
theorem rows063 : run test 146936 8 = true := by decide +kernel
/-- Rows 146944 to 146951. -/
theorem rows064 : run test 146944 8 = true := by decide +kernel
/-- Rows 146952 to 146959. -/
theorem rows065 : run test 146952 8 = true := by decide +kernel
/-- Rows 146960 to 146967. -/
theorem rows066 : run test 146960 8 = true := by decide +kernel
/-- Rows 146968 to 146975. -/
theorem rows067 : run test 146968 8 = true := by decide +kernel
/-- Rows 146976 to 146983. -/
theorem rows068 : run test 146976 8 = true := by decide +kernel
/-- Rows 146984 to 146991. -/
theorem rows069 : run test 146984 8 = true := by decide +kernel
/-- Rows 146992 to 146999. -/
theorem rows070 : run test 146992 8 = true := by decide +kernel
/-- Rows 147000 to 147007. -/
theorem rows071 : run test 147000 8 = true := by decide +kernel
/-- Rows 147008 to 147015. -/
theorem rows072 : run test 147008 8 = true := by decide +kernel
/-- Rows 147016 to 147023. -/
theorem rows073 : run test 147016 8 = true := by decide +kernel
/-- Rows 147024 to 147031. -/
theorem rows074 : run test 147024 8 = true := by decide +kernel
/-- Rows 147032 to 147039. -/
theorem rows075 : run test 147032 8 = true := by decide +kernel
/-- Rows 147040 to 147047. -/
theorem rows076 : run test 147040 8 = true := by decide +kernel
/-- Rows 147048 to 147055. -/
theorem rows077 : run test 147048 8 = true := by decide +kernel
/-- Rows 147056 to 147063. -/
theorem rows078 : run test 147056 8 = true := by decide +kernel
/-- Rows 147064 to 147071. -/
theorem rows079 : run test 147064 8 = true := by decide +kernel
/-- Rows 147072 to 147079. -/
theorem rows080 : run test 147072 8 = true := by decide +kernel
/-- Rows 147080 to 147087. -/
theorem rows081 : run test 147080 8 = true := by decide +kernel
/-- Rows 147088 to 147095. -/
theorem rows082 : run test 147088 8 = true := by decide +kernel
/-- Rows 147096 to 147103. -/
theorem rows083 : run test 147096 8 = true := by decide +kernel
/-- Rows 147104 to 147111. -/
theorem rows084 : run test 147104 8 = true := by decide +kernel
/-- Rows 147112 to 147119. -/
theorem rows085 : run test 147112 8 = true := by decide +kernel
/-- Rows 147120 to 147127. -/
theorem rows086 : run test 147120 8 = true := by decide +kernel
/-- Rows 147128 to 147135. -/
theorem rows087 : run test 147128 8 = true := by decide +kernel
/-- Rows 147136 to 147143. -/
theorem rows088 : run test 147136 8 = true := by decide +kernel
/-- Rows 147144 to 147151. -/
theorem rows089 : run test 147144 8 = true := by decide +kernel
/-- Rows 147152 to 147159. -/
theorem rows090 : run test 147152 8 = true := by decide +kernel
/-- Rows 147160 to 147167. -/
theorem rows091 : run test 147160 8 = true := by decide +kernel
/-- Rows 147168 to 147175. -/
theorem rows092 : run test 147168 8 = true := by decide +kernel
/-- Rows 147176 to 147183. -/
theorem rows093 : run test 147176 8 = true := by decide +kernel
/-- Rows 147184 to 147191. -/
theorem rows094 : run test 147184 8 = true := by decide +kernel
/-- Rows 147192 to 147199. -/
theorem rows095 : run test 147192 8 = true := by decide +kernel
/-- Rows 147200 to 147207. -/
theorem rows096 : run test 147200 8 = true := by decide +kernel
/-- Rows 147208 to 147215. -/
theorem rows097 : run test 147208 8 = true := by decide +kernel
/-- Rows 147216 to 147223. -/
theorem rows098 : run test 147216 8 = true := by decide +kernel
/-- Rows 147224 to 147231. -/
theorem rows099 : run test 147224 8 = true := by decide +kernel
/-- Rows 147232 to 147239. -/
theorem rows100 : run test 147232 8 = true := by decide +kernel
/-- Rows 147240 to 147247. -/
theorem rows101 : run test 147240 8 = true := by decide +kernel
/-- Rows 147248 to 147255. -/
theorem rows102 : run test 147248 8 = true := by decide +kernel
/-- Rows 147256 to 147263. -/
theorem rows103 : run test 147256 8 = true := by decide +kernel
/-- Rows 147264 to 147271. -/
theorem rows104 : run test 147264 8 = true := by decide +kernel
/-- Rows 147272 to 147279. -/
theorem rows105 : run test 147272 8 = true := by decide +kernel
/-- Rows 147280 to 147287. -/
theorem rows106 : run test 147280 8 = true := by decide +kernel
/-- Rows 147288 to 147295. -/
theorem rows107 : run test 147288 8 = true := by decide +kernel
/-- Rows 147296 to 147303. -/
theorem rows108 : run test 147296 8 = true := by decide +kernel
/-- Rows 147304 to 147311. -/
theorem rows109 : run test 147304 8 = true := by decide +kernel
/-- Rows 147312 to 147319. -/
theorem rows110 : run test 147312 8 = true := by decide +kernel
/-- Rows 147320 to 147327. -/
theorem rows111 : run test 147320 8 = true := by decide +kernel
/-- Rows 147328 to 147335. -/
theorem rows112 : run test 147328 8 = true := by decide +kernel
/-- Rows 147336 to 147343. -/
theorem rows113 : run test 147336 8 = true := by decide +kernel
/-- Rows 147344 to 147351. -/
theorem rows114 : run test 147344 8 = true := by decide +kernel
/-- Rows 147352 to 147359. -/
theorem rows115 : run test 147352 8 = true := by decide +kernel
/-- Rows 147360 to 147367. -/
theorem rows116 : run test 147360 8 = true := by decide +kernel
/-- Rows 147368 to 147375. -/
theorem rows117 : run test 147368 8 = true := by decide +kernel
/-- Rows 147376 to 147383. -/
theorem rows118 : run test 147376 8 = true := by decide +kernel
/-- Rows 147384 to 147391. -/
theorem rows119 : run test 147384 8 = true := by decide +kernel
/-- Rows 147392 to 147399. -/
theorem rows120 : run test 147392 8 = true := by decide +kernel
/-- Rows 147400 to 147407. -/
theorem rows121 : run test 147400 8 = true := by decide +kernel
/-- Rows 147408 to 147415. -/
theorem rows122 : run test 147408 8 = true := by decide +kernel
/-- Rows 147416 to 147423. -/
theorem rows123 : run test 147416 8 = true := by decide +kernel
/-- Rows 147424 to 147431. -/
theorem rows124 : run test 147424 8 = true := by decide +kernel
/-- Rows 147432 to 147439. -/
theorem rows125 : run test 147432 8 = true := by decide +kernel
/-- Rows 147440 to 147447. -/
theorem rows126 : run test 147440 8 = true := by decide +kernel
/-- Rows 147448 to 147455. -/
theorem rows127 : run test 147448 8 = true := by decide +kernel

/-- Rows 146432 to 146559 pass. -/
theorem upto0016 : Upto test 146432 128 :=
  Upto.nil (p := test) (a := 146432) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 146432 to 146687 pass. -/
theorem upto0032 : Upto test 146432 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 146432 to 146815 pass. -/
theorem upto0048 : Upto test 146432 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 146432 to 146943 pass. -/
theorem upto0064 : Upto test 146432 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 146432 to 147071 pass. -/
theorem upto0080 : Upto test 146432 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 146432 to 147199 pass. -/
theorem upto0096 : Upto test 146432 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 146432 to 147327 pass. -/
theorem upto0112 : Upto test 146432 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 146432 to 147455 pass. -/
theorem rows : Upto test 146432 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part143

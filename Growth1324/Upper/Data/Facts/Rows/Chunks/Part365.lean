import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part014
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part045
import Growth1324.Upper.Data.Rows.Outputs.Part197
import Growth1324.Upper.Data.Rows.Outputs.Part202

/-! Rows 373760 to 374783 of the row test, window 365 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part365` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part365
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[294,295,296,297,298,299,301,302,303,305,306,307,309,310,312,313,1387,
    1388,1389,1459,1460,1461,1462,1463],[365],[36,38,173,182,183],[3183,3565,15368,15369,15370,15371,15372,15373,
    15374,15375,15376,15377,15378,15379,15766,15767,15768,15769,15770,15771,15772,15773,15774,15775,15776,15777,15778,
    15779,15780,15781,15782,15783,15784,15785,15786,15787,15788,15789,15790,15791,15792,15793,15794,15795,15796,15797,
    15798],[36,37,38,39,173,182,183],[253,257,264,268,271,272,273,276,279,282,287,289,290,291,294,298,303,308,309,314,
    316,318,319,320,321,323,324,326,327,328,329,330,334,337,1120,1121,1122,1123,1124,1125,1126,1127,1128],[0,1,2,3,4,
    5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 307 (.fork 299 (.fork 296 (.fork 295 (.fork 294 (.one 294 Edges.chunk00294) (.one 295
    Edges.chunk00295)) (.one 296 Edges.chunk00296)) (.fork 298 (.fork 297 (.one 297 Edges.chunk00297) (.one 298
    Edges.chunk00298)) (.one 299 Edges.chunk00299))) (.fork 303 (.fork 302 (.fork 301 (.one 301 Edges.chunk00301)
    (.one 302 Edges.chunk00302)) (.one 303 Edges.chunk00303)) (.fork 306 (.fork 305 (.one 305 Edges.chunk00305)
    (.one 306 Edges.chunk00306)) (.one 307 Edges.chunk00307)))) (.fork 1388 (.fork 312 (.fork 310 (.fork 309
    (.one 309 Edges.chunk00309) (.one 310 Edges.chunk00310)) (.one 312 Edges.chunk00312)) (.fork 1387 (.fork 313
    (.one 313 Edges.chunk00313) (.one 1387 Edges.chunk01387)) (.one 1388 Edges.chunk01388))) (.fork 1460 (.fork 1459
    (.fork 1389 (.one 1389 Edges.chunk01389) (.one 1459 Edges.chunk01459)) (.one 1460 Edges.chunk01460)) (.fork 1462
    (.fork 1461 (.one 1461 Edges.chunk01461) (.one 1462 Edges.chunk01462)) (.one 1463 Edges.chunk01463)))))
  gauge := ChunkTree.get (.one 365 Gauges.chunk00365)
  start := ChunkTree.get (.fork 173 (.fork 38 (.fork 36 (.one 36 OutputStarts.chunk00036) (.one 38
    OutputStarts.chunk00038)) (.one 173 OutputStarts.chunk00173)) (.fork 182 (.one 182 OutputStarts.chunk00182)
    (.one 183 OutputStarts.chunk00183)))
  out := ChunkTree.get (.fork 15775 (.fork 15377 (.fork 15371 (.fork 15368 (.fork 3565 (.fork 3183 (.one 3183
    Outputs.chunk03183) (.one 3565 Outputs.chunk03565)) (.one 15368 Outputs.chunk15368)) (.fork 15370 (.fork 15369
    (.one 15369 Outputs.chunk15369) (.one 15370 Outputs.chunk15370)) (.one 15371 Outputs.chunk15371))) (.fork 15374
    (.fork 15373 (.fork 15372 (.one 15372 Outputs.chunk15372) (.one 15373 Outputs.chunk15373)) (.one 15374
    Outputs.chunk15374)) (.fork 15376 (.fork 15375 (.one 15375 Outputs.chunk15375) (.one 15376 Outputs.chunk15376))
    (.one 15377 Outputs.chunk15377)))) (.fork 15769 (.fork 15766 (.fork 15379 (.fork 15378 (.one 15378
    Outputs.chunk15378) (.one 15379 Outputs.chunk15379)) (.one 15766 Outputs.chunk15766)) (.fork 15768 (.fork 15767
    (.one 15767 Outputs.chunk15767) (.one 15768 Outputs.chunk15768)) (.one 15769 Outputs.chunk15769))) (.fork 15772
    (.fork 15771 (.fork 15770 (.one 15770 Outputs.chunk15770) (.one 15771 Outputs.chunk15771)) (.one 15772
    Outputs.chunk15772)) (.fork 15774 (.fork 15773 (.one 15773 Outputs.chunk15773) (.one 15774 Outputs.chunk15774))
    (.one 15775 Outputs.chunk15775))))) (.fork 15787 (.fork 15781 (.fork 15778 (.fork 15777 (.fork 15776 (.one 15776
    Outputs.chunk15776) (.one 15777 Outputs.chunk15777)) (.one 15778 Outputs.chunk15778)) (.fork 15780 (.fork 15779
    (.one 15779 Outputs.chunk15779) (.one 15780 Outputs.chunk15780)) (.one 15781 Outputs.chunk15781))) (.fork 15784
    (.fork 15783 (.fork 15782 (.one 15782 Outputs.chunk15782) (.one 15783 Outputs.chunk15783)) (.one 15784
    Outputs.chunk15784)) (.fork 15786 (.fork 15785 (.one 15785 Outputs.chunk15785) (.one 15786 Outputs.chunk15786))
    (.one 15787 Outputs.chunk15787)))) (.fork 15793 (.fork 15790 (.fork 15789 (.fork 15788 (.one 15788
    Outputs.chunk15788) (.one 15789 Outputs.chunk15789)) (.one 15790 Outputs.chunk15790)) (.fork 15792 (.fork 15791
    (.one 15791 Outputs.chunk15791) (.one 15792 Outputs.chunk15792)) (.one 15793 Outputs.chunk15793))) (.fork 15796
    (.fork 15795 (.fork 15794 (.one 15794 Outputs.chunk15794) (.one 15795 Outputs.chunk15795)) (.one 15796
    Outputs.chunk15796)) (.fork 15797 (.one 15797 Outputs.chunk15797) (.one 15798 Outputs.chunk15798))))))
  cstart := ChunkTree.get (.fork 39 (.fork 37 (.fork 36 (.one 36 CopyStarts.chunk00036) (.one 37
    CopyStarts.chunk00037)) (.fork 38 (.one 38 CopyStarts.chunk00038) (.one 39 CopyStarts.chunk00039))) (.fork 182
    (.fork 173 (.one 173 CopyStarts.chunk00173) (.one 182 CopyStarts.chunk00182)) (.one 183 CopyStarts.chunk00183)))
  copy := ChunkTree.get (.fork 318 (.fork 287 (.fork 272 (.fork 264 (.fork 257 (.fork 253 (.one 253
    Copies.chunk00253) (.one 257 Copies.chunk00257)) (.one 264 Copies.chunk00264)) (.fork 271 (.fork 268 (.one 268
    Copies.chunk00268) (.one 271 Copies.chunk00271)) (.one 272 Copies.chunk00272))) (.fork 279 (.fork 276 (.fork 273
    (.one 273 Copies.chunk00273) (.one 276 Copies.chunk00276)) (.one 279 Copies.chunk00279)) (.fork 282 (.one 282
    Copies.chunk00282) (.one 287 Copies.chunk00287)))) (.fork 303 (.fork 291 (.fork 290 (.fork 289 (.one 289
    Copies.chunk00289) (.one 290 Copies.chunk00290)) (.one 291 Copies.chunk00291)) (.fork 298 (.fork 294 (.one 294
    Copies.chunk00294) (.one 298 Copies.chunk00298)) (.one 303 Copies.chunk00303))) (.fork 314 (.fork 309 (.fork 308
    (.one 308 Copies.chunk00308) (.one 309 Copies.chunk00309)) (.one 314 Copies.chunk00314)) (.fork 316 (.one 316
    Copies.chunk00316) (.one 318 Copies.chunk00318))))) (.fork 334 (.fork 326 (.fork 321 (.fork 320 (.fork 319
    (.one 319 Copies.chunk00319) (.one 320 Copies.chunk00320)) (.one 321 Copies.chunk00321)) (.fork 324 (.fork 323
    (.one 323 Copies.chunk00323) (.one 324 Copies.chunk00324)) (.one 326 Copies.chunk00326))) (.fork 329 (.fork 328
    (.fork 327 (.one 327 Copies.chunk00327) (.one 328 Copies.chunk00328)) (.one 329 Copies.chunk00329)) (.fork 330
    (.one 330 Copies.chunk00330) (.one 334 Copies.chunk00334)))) (.fork 1123 (.fork 1121 (.fork 1120 (.fork 337
    (.one 337 Copies.chunk00337) (.one 1120 Copies.chunk01120)) (.one 1121 Copies.chunk01121)) (.fork 1122 (.one 1122
    Copies.chunk01122) (.one 1123 Copies.chunk01123))) (.fork 1126 (.fork 1125 (.fork 1124 (.one 1124
    Copies.chunk01124) (.one 1125 Copies.chunk01125)) (.one 1126 Copies.chunk01126)) (.fork 1127 (.one 1127
    Copies.chunk01127) (.one 1128 Copies.chunk01128))))))
  label := ChunkTree.get (.fork 10 (.fork 5 (.fork 2 (.fork 1 (.fork 0 (.one 0 Labels.chunk00000) (.one 1
    Labels.chunk00001)) (.one 2 Labels.chunk00002)) (.fork 4 (.fork 3 (.one 3 Labels.chunk00003) (.one 4
    Labels.chunk00004)) (.one 5 Labels.chunk00005))) (.fork 8 (.fork 7 (.fork 6 (.one 6 Labels.chunk00006) (.one 7
    Labels.chunk00007)) (.one 8 Labels.chunk00008)) (.fork 9 (.one 9 Labels.chunk00009) (.one 10
    Labels.chunk00010)))) (.fork 16 (.fork 13 (.fork 12 (.fork 11 (.one 11 Labels.chunk00011) (.one 12
    Labels.chunk00012)) (.one 13 Labels.chunk00013)) (.fork 15 (.fork 14 (.one 14 Labels.chunk00014) (.one 15
    Labels.chunk00015)) (.one 16 Labels.chunk00016))) (.fork 19 (.fork 18 (.fork 17 (.one 17 Labels.chunk00017)
    (.one 18 Labels.chunk00018)) (.one 19 Labels.chunk00019)) (.fork 20 (.one 20 Labels.chunk00020) (.one 21
    Labels.chunk00021)))))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 373760 to 373767. -/
theorem rows000 : run test 373760 8 = true := by decide +kernel
/-- Rows 373768 to 373775. -/
theorem rows001 : run test 373768 8 = true := by decide +kernel
/-- Rows 373776 to 373783. -/
theorem rows002 : run test 373776 8 = true := by decide +kernel
/-- Rows 373784 to 373791. -/
theorem rows003 : run test 373784 8 = true := by decide +kernel
/-- Rows 373792 to 373799. -/
theorem rows004 : run test 373792 8 = true := by decide +kernel
/-- Rows 373800 to 373807. -/
theorem rows005 : run test 373800 8 = true := by decide +kernel
/-- Rows 373808 to 373815. -/
theorem rows006 : run test 373808 8 = true := by decide +kernel
/-- Rows 373816 to 373823. -/
theorem rows007 : run test 373816 8 = true := by decide +kernel
/-- Rows 373824 to 373831. -/
theorem rows008 : run test 373824 8 = true := by decide +kernel
/-- Rows 373832 to 373839. -/
theorem rows009 : run test 373832 8 = true := by decide +kernel
/-- Rows 373840 to 373847. -/
theorem rows010 : run test 373840 8 = true := by decide +kernel
/-- Rows 373848 to 373855. -/
theorem rows011 : run test 373848 8 = true := by decide +kernel
/-- Rows 373856 to 373863. -/
theorem rows012 : run test 373856 8 = true := by decide +kernel
/-- Rows 373864 to 373871. -/
theorem rows013 : run test 373864 8 = true := by decide +kernel
/-- Rows 373872 to 373879. -/
theorem rows014 : run test 373872 8 = true := by decide +kernel
/-- Rows 373880 to 373887. -/
theorem rows015 : run test 373880 8 = true := by decide +kernel
/-- Rows 373888 to 373895. -/
theorem rows016 : run test 373888 8 = true := by decide +kernel
/-- Rows 373896 to 373903. -/
theorem rows017 : run test 373896 8 = true := by decide +kernel
/-- Rows 373904 to 373911. -/
theorem rows018 : run test 373904 8 = true := by decide +kernel
/-- Rows 373912 to 373919. -/
theorem rows019 : run test 373912 8 = true := by decide +kernel
/-- Rows 373920 to 373927. -/
theorem rows020 : run test 373920 8 = true := by decide +kernel
/-- Rows 373928 to 373935. -/
theorem rows021 : run test 373928 8 = true := by decide +kernel
/-- Rows 373936 to 373943. -/
theorem rows022 : run test 373936 8 = true := by decide +kernel
/-- Rows 373944 to 373951. -/
theorem rows023 : run test 373944 8 = true := by decide +kernel
/-- Rows 373952 to 373959. -/
theorem rows024 : run test 373952 8 = true := by decide +kernel
/-- Rows 373960 to 373967. -/
theorem rows025 : run test 373960 8 = true := by decide +kernel
/-- Rows 373968 to 373975. -/
theorem rows026 : run test 373968 8 = true := by decide +kernel
/-- Rows 373976 to 373983. -/
theorem rows027 : run test 373976 8 = true := by decide +kernel
/-- Rows 373984 to 373991. -/
theorem rows028 : run test 373984 8 = true := by decide +kernel
/-- Rows 373992 to 373999. -/
theorem rows029 : run test 373992 8 = true := by decide +kernel
/-- Rows 374000 to 374007. -/
theorem rows030 : run test 374000 8 = true := by decide +kernel
/-- Rows 374008 to 374015. -/
theorem rows031 : run test 374008 8 = true := by decide +kernel
/-- Rows 374016 to 374023. -/
theorem rows032 : run test 374016 8 = true := by decide +kernel
/-- Rows 374024 to 374031. -/
theorem rows033 : run test 374024 8 = true := by decide +kernel
/-- Rows 374032 to 374039. -/
theorem rows034 : run test 374032 8 = true := by decide +kernel
/-- Rows 374040 to 374047. -/
theorem rows035 : run test 374040 8 = true := by decide +kernel
/-- Rows 374048 to 374055. -/
theorem rows036 : run test 374048 8 = true := by decide +kernel
/-- Rows 374056 to 374063. -/
theorem rows037 : run test 374056 8 = true := by decide +kernel
/-- Rows 374064 to 374071. -/
theorem rows038 : run test 374064 8 = true := by decide +kernel
/-- Rows 374072 to 374079. -/
theorem rows039 : run test 374072 8 = true := by decide +kernel
/-- Rows 374080 to 374087. -/
theorem rows040 : run test 374080 8 = true := by decide +kernel
/-- Rows 374088 to 374095. -/
theorem rows041 : run test 374088 8 = true := by decide +kernel
/-- Rows 374096 to 374103. -/
theorem rows042 : run test 374096 8 = true := by decide +kernel
/-- Rows 374104 to 374111. -/
theorem rows043 : run test 374104 8 = true := by decide +kernel
/-- Rows 374112 to 374119. -/
theorem rows044 : run test 374112 8 = true := by decide +kernel
/-- Rows 374120 to 374127. -/
theorem rows045 : run test 374120 8 = true := by decide +kernel
/-- Rows 374128 to 374135. -/
theorem rows046 : run test 374128 8 = true := by decide +kernel
/-- Rows 374136 to 374143. -/
theorem rows047 : run test 374136 8 = true := by decide +kernel
/-- Rows 374144 to 374151. -/
theorem rows048 : run test 374144 8 = true := by decide +kernel
/-- Rows 374152 to 374159. -/
theorem rows049 : run test 374152 8 = true := by decide +kernel
/-- Rows 374160 to 374167. -/
theorem rows050 : run test 374160 8 = true := by decide +kernel
/-- Rows 374168 to 374175. -/
theorem rows051 : run test 374168 8 = true := by decide +kernel
/-- Rows 374176 to 374183. -/
theorem rows052 : run test 374176 8 = true := by decide +kernel
/-- Rows 374184 to 374191. -/
theorem rows053 : run test 374184 8 = true := by decide +kernel
/-- Rows 374192 to 374199. -/
theorem rows054 : run test 374192 8 = true := by decide +kernel
/-- Rows 374200 to 374207. -/
theorem rows055 : run test 374200 8 = true := by decide +kernel
/-- Rows 374208 to 374215. -/
theorem rows056 : run test 374208 8 = true := by decide +kernel
/-- Rows 374216 to 374223. -/
theorem rows057 : run test 374216 8 = true := by decide +kernel
/-- Rows 374224 to 374231. -/
theorem rows058 : run test 374224 8 = true := by decide +kernel
/-- Rows 374232 to 374239. -/
theorem rows059 : run test 374232 8 = true := by decide +kernel
/-- Rows 374240 to 374247. -/
theorem rows060 : run test 374240 8 = true := by decide +kernel
/-- Rows 374248 to 374255. -/
theorem rows061 : run test 374248 8 = true := by decide +kernel
/-- Rows 374256 to 374263. -/
theorem rows062 : run test 374256 8 = true := by decide +kernel
/-- Rows 374264 to 374271. -/
theorem rows063 : run test 374264 8 = true := by decide +kernel
/-- Rows 374272 to 374279. -/
theorem rows064 : run test 374272 8 = true := by decide +kernel
/-- Rows 374280 to 374287. -/
theorem rows065 : run test 374280 8 = true := by decide +kernel
/-- Rows 374288 to 374295. -/
theorem rows066 : run test 374288 8 = true := by decide +kernel
/-- Rows 374296 to 374303. -/
theorem rows067 : run test 374296 8 = true := by decide +kernel
/-- Rows 374304 to 374311. -/
theorem rows068 : run test 374304 8 = true := by decide +kernel
/-- Rows 374312 to 374319. -/
theorem rows069 : run test 374312 8 = true := by decide +kernel
/-- Rows 374320 to 374327. -/
theorem rows070 : run test 374320 8 = true := by decide +kernel
/-- Rows 374328 to 374335. -/
theorem rows071 : run test 374328 8 = true := by decide +kernel
/-- Rows 374336 to 374343. -/
theorem rows072 : run test 374336 8 = true := by decide +kernel
/-- Rows 374344 to 374351. -/
theorem rows073 : run test 374344 8 = true := by decide +kernel
/-- Rows 374352 to 374359. -/
theorem rows074 : run test 374352 8 = true := by decide +kernel
/-- Rows 374360 to 374367. -/
theorem rows075 : run test 374360 8 = true := by decide +kernel
/-- Rows 374368 to 374375. -/
theorem rows076 : run test 374368 8 = true := by decide +kernel
/-- Rows 374376 to 374383. -/
theorem rows077 : run test 374376 8 = true := by decide +kernel
/-- Rows 374384 to 374391. -/
theorem rows078 : run test 374384 8 = true := by decide +kernel
/-- Rows 374392 to 374399. -/
theorem rows079 : run test 374392 8 = true := by decide +kernel
/-- Rows 374400 to 374407. -/
theorem rows080 : run test 374400 8 = true := by decide +kernel
/-- Rows 374408 to 374415. -/
theorem rows081 : run test 374408 8 = true := by decide +kernel
/-- Rows 374416 to 374423. -/
theorem rows082 : run test 374416 8 = true := by decide +kernel
/-- Rows 374424 to 374431. -/
theorem rows083 : run test 374424 8 = true := by decide +kernel
/-- Rows 374432 to 374439. -/
theorem rows084 : run test 374432 8 = true := by decide +kernel
/-- Rows 374440 to 374447. -/
theorem rows085 : run test 374440 8 = true := by decide +kernel
/-- Rows 374448 to 374455. -/
theorem rows086 : run test 374448 8 = true := by decide +kernel
/-- Rows 374456 to 374463. -/
theorem rows087 : run test 374456 8 = true := by decide +kernel
/-- Rows 374464 to 374471. -/
theorem rows088 : run test 374464 8 = true := by decide +kernel
/-- Rows 374472 to 374479. -/
theorem rows089 : run test 374472 8 = true := by decide +kernel
/-- Rows 374480 to 374487. -/
theorem rows090 : run test 374480 8 = true := by decide +kernel
/-- Rows 374488 to 374495. -/
theorem rows091 : run test 374488 8 = true := by decide +kernel
/-- Rows 374496 to 374503. -/
theorem rows092 : run test 374496 8 = true := by decide +kernel
/-- Rows 374504 to 374511. -/
theorem rows093 : run test 374504 8 = true := by decide +kernel
/-- Rows 374512 to 374519. -/
theorem rows094 : run test 374512 8 = true := by decide +kernel
/-- Rows 374520 to 374527. -/
theorem rows095 : run test 374520 8 = true := by decide +kernel
/-- Rows 374528 to 374535. -/
theorem rows096 : run test 374528 8 = true := by decide +kernel
/-- Rows 374536 to 374543. -/
theorem rows097 : run test 374536 8 = true := by decide +kernel
/-- Rows 374544 to 374551. -/
theorem rows098 : run test 374544 8 = true := by decide +kernel
/-- Rows 374552 to 374559. -/
theorem rows099 : run test 374552 8 = true := by decide +kernel
/-- Rows 374560 to 374567. -/
theorem rows100 : run test 374560 8 = true := by decide +kernel
/-- Rows 374568 to 374575. -/
theorem rows101 : run test 374568 8 = true := by decide +kernel
/-- Rows 374576 to 374583. -/
theorem rows102 : run test 374576 8 = true := by decide +kernel
/-- Rows 374584 to 374591. -/
theorem rows103 : run test 374584 8 = true := by decide +kernel
/-- Rows 374592 to 374599. -/
theorem rows104 : run test 374592 8 = true := by decide +kernel
/-- Rows 374600 to 374607. -/
theorem rows105 : run test 374600 8 = true := by decide +kernel
/-- Rows 374608 to 374615. -/
theorem rows106 : run test 374608 8 = true := by decide +kernel
/-- Rows 374616 to 374623. -/
theorem rows107 : run test 374616 8 = true := by decide +kernel
/-- Rows 374624 to 374631. -/
theorem rows108 : run test 374624 8 = true := by decide +kernel
/-- Rows 374632 to 374639. -/
theorem rows109 : run test 374632 8 = true := by decide +kernel
/-- Rows 374640 to 374647. -/
theorem rows110 : run test 374640 8 = true := by decide +kernel
/-- Rows 374648 to 374655. -/
theorem rows111 : run test 374648 8 = true := by decide +kernel
/-- Rows 374656 to 374663. -/
theorem rows112 : run test 374656 8 = true := by decide +kernel
/-- Rows 374664 to 374671. -/
theorem rows113 : run test 374664 8 = true := by decide +kernel
/-- Rows 374672 to 374679. -/
theorem rows114 : run test 374672 8 = true := by decide +kernel
/-- Rows 374680 to 374687. -/
theorem rows115 : run test 374680 8 = true := by decide +kernel
/-- Rows 374688 to 374695. -/
theorem rows116 : run test 374688 8 = true := by decide +kernel
/-- Rows 374696 to 374703. -/
theorem rows117 : run test 374696 8 = true := by decide +kernel
/-- Rows 374704 to 374711. -/
theorem rows118 : run test 374704 8 = true := by decide +kernel
/-- Rows 374712 to 374719. -/
theorem rows119 : run test 374712 8 = true := by decide +kernel
/-- Rows 374720 to 374727. -/
theorem rows120 : run test 374720 8 = true := by decide +kernel
/-- Rows 374728 to 374735. -/
theorem rows121 : run test 374728 8 = true := by decide +kernel
/-- Rows 374736 to 374743. -/
theorem rows122 : run test 374736 8 = true := by decide +kernel
/-- Rows 374744 to 374751. -/
theorem rows123 : run test 374744 8 = true := by decide +kernel
/-- Rows 374752 to 374759. -/
theorem rows124 : run test 374752 8 = true := by decide +kernel
/-- Rows 374760 to 374767. -/
theorem rows125 : run test 374760 8 = true := by decide +kernel
/-- Rows 374768 to 374775. -/
theorem rows126 : run test 374768 8 = true := by decide +kernel
/-- Rows 374776 to 374783. -/
theorem rows127 : run test 374776 8 = true := by decide +kernel

/-- Rows 373760 to 373887 pass. -/
theorem upto0016 : Upto test 373760 128 :=
  Upto.nil (p := test) (a := 373760) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 373760 to 374015 pass. -/
theorem upto0032 : Upto test 373760 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 373760 to 374143 pass. -/
theorem upto0048 : Upto test 373760 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 373760 to 374271 pass. -/
theorem upto0064 : Upto test 373760 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 373760 to 374399 pass. -/
theorem upto0080 : Upto test 373760 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 373760 to 374527 pass. -/
theorem upto0096 : Upto test 373760 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 373760 to 374655 pass. -/
theorem upto0112 : Upto test 373760 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 373760 to 374783 pass. -/
theorem rows : Upto test 373760 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part365

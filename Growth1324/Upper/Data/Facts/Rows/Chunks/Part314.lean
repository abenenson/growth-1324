import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part068
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part171
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part185
import Growth1324.Upper.Data.Rows.Outputs.Part186

/-! Rows 321536 to 322559 of the row test, window 314 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part314` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part314
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[385,387,388,390,397,398,402,403,404,1108,1109,1110,1111,1112,1113,
    1251,1252,1253,1254,1255,1256,1257,1258,1259],[314],[48,49,50,138,139,156,157],[5271,5279,5280,5288,5309,5310,
    5318,5348,5402,5403,5411,5452,5456,5457,5460,5461,5465,5466,5468,5469,5472,5475,5476,5478,5481,5482,5483,5484,
    5485,5497,5498,13406,13408,13410,13411,13412,13414,13415,13416,13417,13418,13419,13421,13423,13430,13431,13432,
    13433,13435,13436,13437,13438,13439,13440,13441,13443,14474,14475,14477,14479,14482,14484,14486,14489,14491,14499,
    14500,14501,14502,14503,14504,14505,14506,14507,14508,14509,14510,14511,14512,14513,14514,14515,14516,14517,14518,
    14519,14520,14521,14522,14523],[48,49,50,138,139,157],[435,436,437,438,439,440,441,442,452,454,455,456,457,458,
    459,460,462,912,913,914,915,1025],[69,70],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1110 (.fork 398 (.fork 388 (.fork 387 (.fork 385 (.one 385 Edges.chunk00385) (.one 387
    Edges.chunk00387)) (.one 388 Edges.chunk00388)) (.fork 397 (.fork 390 (.one 390 Edges.chunk00390) (.one 397
    Edges.chunk00397)) (.one 398 Edges.chunk00398))) (.fork 404 (.fork 403 (.fork 402 (.one 402 Edges.chunk00402)
    (.one 403 Edges.chunk00403)) (.one 404 Edges.chunk00404)) (.fork 1109 (.fork 1108 (.one 1108 Edges.chunk01108)
    (.one 1109 Edges.chunk01109)) (.one 1110 Edges.chunk01110)))) (.fork 1253 (.fork 1113 (.fork 1112 (.fork 1111
    (.one 1111 Edges.chunk01111) (.one 1112 Edges.chunk01112)) (.one 1113 Edges.chunk01113)) (.fork 1252 (.fork 1251
    (.one 1251 Edges.chunk01251) (.one 1252 Edges.chunk01252)) (.one 1253 Edges.chunk01253))) (.fork 1256 (.fork 1255
    (.fork 1254 (.one 1254 Edges.chunk01254) (.one 1255 Edges.chunk01255)) (.one 1256 Edges.chunk01256)) (.fork 1258
    (.fork 1257 (.one 1257 Edges.chunk01257) (.one 1258 Edges.chunk01258)) (.one 1259 Edges.chunk01259)))))
  gauge := ChunkTree.get (.one 314 Gauges.chunk00314)
  start := ChunkTree.get (.fork 138 (.fork 49 (.fork 48 (.one 48 OutputStarts.chunk00048) (.one 49
    OutputStarts.chunk00049)) (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 138 OutputStarts.chunk00138)))
    (.fork 156 (.fork 139 (.one 139 OutputStarts.chunk00139) (.one 156 OutputStarts.chunk00156)) (.one 157
    OutputStarts.chunk00157)))
  out := ChunkTree.get (.fork 13430 (.fork 5476 (.fork 5452 (.fork 5310 (.fork 5280 (.fork 5279 (.fork 5271
    (.one 5271 Outputs.chunk05271) (.one 5279 Outputs.chunk05279)) (.one 5280 Outputs.chunk05280)) (.fork 5309
    (.fork 5288 (.one 5288 Outputs.chunk05288) (.one 5309 Outputs.chunk05309)) (.one 5310 Outputs.chunk05310)))
    (.fork 5402 (.fork 5348 (.fork 5318 (.one 5318 Outputs.chunk05318) (.one 5348 Outputs.chunk05348)) (.one 5402
    Outputs.chunk05402)) (.fork 5411 (.fork 5403 (.one 5403 Outputs.chunk05403) (.one 5411 Outputs.chunk05411))
    (.one 5452 Outputs.chunk05452)))) (.fork 5466 (.fork 5460 (.fork 5457 (.fork 5456 (.one 5456 Outputs.chunk05456)
    (.one 5457 Outputs.chunk05457)) (.one 5460 Outputs.chunk05460)) (.fork 5465 (.fork 5461 (.one 5461
    Outputs.chunk05461) (.one 5465 Outputs.chunk05465)) (.one 5466 Outputs.chunk05466))) (.fork 5472 (.fork 5469
    (.fork 5468 (.one 5468 Outputs.chunk05468) (.one 5469 Outputs.chunk05469)) (.one 5472 Outputs.chunk05472))
    (.fork 5475 (.one 5475 Outputs.chunk05475) (.one 5476 Outputs.chunk05476))))) (.fork 13410 (.fork 5485
    (.fork 5482 (.fork 5481 (.fork 5478 (.one 5478 Outputs.chunk05478) (.one 5481 Outputs.chunk05481)) (.one 5482
    Outputs.chunk05482)) (.fork 5484 (.fork 5483 (.one 5483 Outputs.chunk05483) (.one 5484 Outputs.chunk05484))
    (.one 5485 Outputs.chunk05485))) (.fork 13406 (.fork 5498 (.fork 5497 (.one 5497 Outputs.chunk05497) (.one 5498
    Outputs.chunk05498)) (.one 13406 Outputs.chunk13406)) (.fork 13408 (.one 13408 Outputs.chunk13408) (.one 13410
    Outputs.chunk13410)))) (.fork 13417 (.fork 13414 (.fork 13412 (.fork 13411 (.one 13411 Outputs.chunk13411)
    (.one 13412 Outputs.chunk13412)) (.one 13414 Outputs.chunk13414)) (.fork 13416 (.fork 13415 (.one 13415
    Outputs.chunk13415) (.one 13416 Outputs.chunk13416)) (.one 13417 Outputs.chunk13417))) (.fork 13421 (.fork 13419
    (.fork 13418 (.one 13418 Outputs.chunk13418) (.one 13419 Outputs.chunk13419)) (.one 13421 Outputs.chunk13421))
    (.fork 13423 (.one 13423 Outputs.chunk13423) (.one 13430 Outputs.chunk13430)))))) (.fork 14501 (.fork 14474
    (.fork 13437 (.fork 13433 (.fork 13432 (.fork 13431 (.one 13431 Outputs.chunk13431) (.one 13432
    Outputs.chunk13432)) (.one 13433 Outputs.chunk13433)) (.fork 13436 (.fork 13435 (.one 13435 Outputs.chunk13435)
    (.one 13436 Outputs.chunk13436)) (.one 13437 Outputs.chunk13437))) (.fork 13440 (.fork 13439 (.fork 13438
    (.one 13438 Outputs.chunk13438) (.one 13439 Outputs.chunk13439)) (.one 13440 Outputs.chunk13440)) (.fork 13443
    (.fork 13441 (.one 13441 Outputs.chunk13441) (.one 13443 Outputs.chunk13443)) (.one 14474 Outputs.chunk14474))))
    (.fork 14486 (.fork 14479 (.fork 14477 (.fork 14475 (.one 14475 Outputs.chunk14475) (.one 14477
    Outputs.chunk14477)) (.one 14479 Outputs.chunk14479)) (.fork 14484 (.fork 14482 (.one 14482 Outputs.chunk14482)
    (.one 14484 Outputs.chunk14484)) (.one 14486 Outputs.chunk14486))) (.fork 14499 (.fork 14491 (.fork 14489
    (.one 14489 Outputs.chunk14489) (.one 14491 Outputs.chunk14491)) (.one 14499 Outputs.chunk14499)) (.fork 14500
    (.one 14500 Outputs.chunk14500) (.one 14501 Outputs.chunk14501))))) (.fork 14512 (.fork 14507 (.fork 14504
    (.fork 14503 (.fork 14502 (.one 14502 Outputs.chunk14502) (.one 14503 Outputs.chunk14503)) (.one 14504
    Outputs.chunk14504)) (.fork 14506 (.fork 14505 (.one 14505 Outputs.chunk14505) (.one 14506 Outputs.chunk14506))
    (.one 14507 Outputs.chunk14507))) (.fork 14510 (.fork 14509 (.fork 14508 (.one 14508 Outputs.chunk14508)
    (.one 14509 Outputs.chunk14509)) (.one 14510 Outputs.chunk14510)) (.fork 14511 (.one 14511 Outputs.chunk14511)
    (.one 14512 Outputs.chunk14512)))) (.fork 14518 (.fork 14515 (.fork 14514 (.fork 14513 (.one 14513
    Outputs.chunk14513) (.one 14514 Outputs.chunk14514)) (.one 14515 Outputs.chunk14515)) (.fork 14517 (.fork 14516
    (.one 14516 Outputs.chunk14516) (.one 14517 Outputs.chunk14517)) (.one 14518 Outputs.chunk14518))) (.fork 14521
    (.fork 14520 (.fork 14519 (.one 14519 Outputs.chunk14519) (.one 14520 Outputs.chunk14520)) (.one 14521
    Outputs.chunk14521)) (.fork 14522 (.one 14522 Outputs.chunk14522) (.one 14523 Outputs.chunk14523)))))))
  cstart := ChunkTree.get (.fork 50 (.fork 49 (.fork 48 (.one 48 CopyStarts.chunk00048) (.one 49
    CopyStarts.chunk00049)) (.one 50 CopyStarts.chunk00050)) (.fork 139 (.fork 138 (.one 138 CopyStarts.chunk00138)
    (.one 139 CopyStarts.chunk00139)) (.one 157 CopyStarts.chunk00157)))
  copy := ChunkTree.get (.fork 455 (.fork 440 (.fork 437 (.fork 436 (.fork 435 (.one 435 Copies.chunk00435) (.one 436
    Copies.chunk00436)) (.one 437 Copies.chunk00437)) (.fork 439 (.fork 438 (.one 438 Copies.chunk00438) (.one 439
    Copies.chunk00439)) (.one 440 Copies.chunk00440))) (.fork 452 (.fork 442 (.fork 441 (.one 441 Copies.chunk00441)
    (.one 442 Copies.chunk00442)) (.one 452 Copies.chunk00452)) (.fork 454 (.one 454 Copies.chunk00454) (.one 455
    Copies.chunk00455)))) (.fork 462 (.fork 458 (.fork 457 (.fork 456 (.one 456 Copies.chunk00456) (.one 457
    Copies.chunk00457)) (.one 458 Copies.chunk00458)) (.fork 460 (.fork 459 (.one 459 Copies.chunk00459) (.one 460
    Copies.chunk00460)) (.one 462 Copies.chunk00462))) (.fork 914 (.fork 913 (.fork 912 (.one 912 Copies.chunk00912)
    (.one 913 Copies.chunk00913)) (.one 914 Copies.chunk00914)) (.fork 915 (.one 915 Copies.chunk00915) (.one 1025
    Copies.chunk01025)))))
  label := ChunkTree.get (.fork 69 (.one 69 Labels.chunk00069) (.one 70 Labels.chunk00070))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 321536 to 321543. -/
theorem rows000 : run test 321536 8 = true := by decide +kernel
/-- Rows 321544 to 321551. -/
theorem rows001 : run test 321544 8 = true := by decide +kernel
/-- Rows 321552 to 321559. -/
theorem rows002 : run test 321552 8 = true := by decide +kernel
/-- Rows 321560 to 321567. -/
theorem rows003 : run test 321560 8 = true := by decide +kernel
/-- Rows 321568 to 321575. -/
theorem rows004 : run test 321568 8 = true := by decide +kernel
/-- Rows 321576 to 321583. -/
theorem rows005 : run test 321576 8 = true := by decide +kernel
/-- Rows 321584 to 321591. -/
theorem rows006 : run test 321584 8 = true := by decide +kernel
/-- Rows 321592 to 321599. -/
theorem rows007 : run test 321592 8 = true := by decide +kernel
/-- Rows 321600 to 321607. -/
theorem rows008 : run test 321600 8 = true := by decide +kernel
/-- Rows 321608 to 321615. -/
theorem rows009 : run test 321608 8 = true := by decide +kernel
/-- Rows 321616 to 321623. -/
theorem rows010 : run test 321616 8 = true := by decide +kernel
/-- Rows 321624 to 321631. -/
theorem rows011 : run test 321624 8 = true := by decide +kernel
/-- Rows 321632 to 321639. -/
theorem rows012 : run test 321632 8 = true := by decide +kernel
/-- Rows 321640 to 321647. -/
theorem rows013 : run test 321640 8 = true := by decide +kernel
/-- Rows 321648 to 321655. -/
theorem rows014 : run test 321648 8 = true := by decide +kernel
/-- Rows 321656 to 321663. -/
theorem rows015 : run test 321656 8 = true := by decide +kernel
/-- Rows 321664 to 321671. -/
theorem rows016 : run test 321664 8 = true := by decide +kernel
/-- Rows 321672 to 321679. -/
theorem rows017 : run test 321672 8 = true := by decide +kernel
/-- Rows 321680 to 321687. -/
theorem rows018 : run test 321680 8 = true := by decide +kernel
/-- Rows 321688 to 321695. -/
theorem rows019 : run test 321688 8 = true := by decide +kernel
/-- Rows 321696 to 321703. -/
theorem rows020 : run test 321696 8 = true := by decide +kernel
/-- Rows 321704 to 321711. -/
theorem rows021 : run test 321704 8 = true := by decide +kernel
/-- Rows 321712 to 321719. -/
theorem rows022 : run test 321712 8 = true := by decide +kernel
/-- Rows 321720 to 321727. -/
theorem rows023 : run test 321720 8 = true := by decide +kernel
/-- Rows 321728 to 321735. -/
theorem rows024 : run test 321728 8 = true := by decide +kernel
/-- Rows 321736 to 321743. -/
theorem rows025 : run test 321736 8 = true := by decide +kernel
/-- Rows 321744 to 321751. -/
theorem rows026 : run test 321744 8 = true := by decide +kernel
/-- Rows 321752 to 321759. -/
theorem rows027 : run test 321752 8 = true := by decide +kernel
/-- Rows 321760 to 321767. -/
theorem rows028 : run test 321760 8 = true := by decide +kernel
/-- Rows 321768 to 321775. -/
theorem rows029 : run test 321768 8 = true := by decide +kernel
/-- Rows 321776 to 321783. -/
theorem rows030 : run test 321776 8 = true := by decide +kernel
/-- Rows 321784 to 321791. -/
theorem rows031 : run test 321784 8 = true := by decide +kernel
/-- Rows 321792 to 321799. -/
theorem rows032 : run test 321792 8 = true := by decide +kernel
/-- Rows 321800 to 321807. -/
theorem rows033 : run test 321800 8 = true := by decide +kernel
/-- Rows 321808 to 321815. -/
theorem rows034 : run test 321808 8 = true := by decide +kernel
/-- Rows 321816 to 321823. -/
theorem rows035 : run test 321816 8 = true := by decide +kernel
/-- Rows 321824 to 321831. -/
theorem rows036 : run test 321824 8 = true := by decide +kernel
/-- Rows 321832 to 321839. -/
theorem rows037 : run test 321832 8 = true := by decide +kernel
/-- Rows 321840 to 321847. -/
theorem rows038 : run test 321840 8 = true := by decide +kernel
/-- Rows 321848 to 321855. -/
theorem rows039 : run test 321848 8 = true := by decide +kernel
/-- Rows 321856 to 321863. -/
theorem rows040 : run test 321856 8 = true := by decide +kernel
/-- Rows 321864 to 321871. -/
theorem rows041 : run test 321864 8 = true := by decide +kernel
/-- Rows 321872 to 321879. -/
theorem rows042 : run test 321872 8 = true := by decide +kernel
/-- Rows 321880 to 321887. -/
theorem rows043 : run test 321880 8 = true := by decide +kernel
/-- Rows 321888 to 321895. -/
theorem rows044 : run test 321888 8 = true := by decide +kernel
/-- Rows 321896 to 321903. -/
theorem rows045 : run test 321896 8 = true := by decide +kernel
/-- Rows 321904 to 321911. -/
theorem rows046 : run test 321904 8 = true := by decide +kernel
/-- Rows 321912 to 321919. -/
theorem rows047 : run test 321912 8 = true := by decide +kernel
/-- Rows 321920 to 321927. -/
theorem rows048 : run test 321920 8 = true := by decide +kernel
/-- Rows 321928 to 321935. -/
theorem rows049 : run test 321928 8 = true := by decide +kernel
/-- Rows 321936 to 321943. -/
theorem rows050 : run test 321936 8 = true := by decide +kernel
/-- Rows 321944 to 321951. -/
theorem rows051 : run test 321944 8 = true := by decide +kernel
/-- Rows 321952 to 321959. -/
theorem rows052 : run test 321952 8 = true := by decide +kernel
/-- Rows 321960 to 321967. -/
theorem rows053 : run test 321960 8 = true := by decide +kernel
/-- Rows 321968 to 321975. -/
theorem rows054 : run test 321968 8 = true := by decide +kernel
/-- Rows 321976 to 321983. -/
theorem rows055 : run test 321976 8 = true := by decide +kernel
/-- Rows 321984 to 321991. -/
theorem rows056 : run test 321984 8 = true := by decide +kernel
/-- Rows 321992 to 321999. -/
theorem rows057 : run test 321992 8 = true := by decide +kernel
/-- Rows 322000 to 322007. -/
theorem rows058 : run test 322000 8 = true := by decide +kernel
/-- Rows 322008 to 322015. -/
theorem rows059 : run test 322008 8 = true := by decide +kernel
/-- Rows 322016 to 322023. -/
theorem rows060 : run test 322016 8 = true := by decide +kernel
/-- Rows 322024 to 322031. -/
theorem rows061 : run test 322024 8 = true := by decide +kernel
/-- Rows 322032 to 322039. -/
theorem rows062 : run test 322032 8 = true := by decide +kernel
/-- Rows 322040 to 322047. -/
theorem rows063 : run test 322040 8 = true := by decide +kernel
/-- Rows 322048 to 322055. -/
theorem rows064 : run test 322048 8 = true := by decide +kernel
/-- Rows 322056 to 322063. -/
theorem rows065 : run test 322056 8 = true := by decide +kernel
/-- Rows 322064 to 322071. -/
theorem rows066 : run test 322064 8 = true := by decide +kernel
/-- Rows 322072 to 322079. -/
theorem rows067 : run test 322072 8 = true := by decide +kernel
/-- Rows 322080 to 322087. -/
theorem rows068 : run test 322080 8 = true := by decide +kernel
/-- Rows 322088 to 322095. -/
theorem rows069 : run test 322088 8 = true := by decide +kernel
/-- Rows 322096 to 322103. -/
theorem rows070 : run test 322096 8 = true := by decide +kernel
/-- Rows 322104 to 322111. -/
theorem rows071 : run test 322104 8 = true := by decide +kernel
/-- Rows 322112 to 322119. -/
theorem rows072 : run test 322112 8 = true := by decide +kernel
/-- Rows 322120 to 322127. -/
theorem rows073 : run test 322120 8 = true := by decide +kernel
/-- Rows 322128 to 322135. -/
theorem rows074 : run test 322128 8 = true := by decide +kernel
/-- Rows 322136 to 322143. -/
theorem rows075 : run test 322136 8 = true := by decide +kernel
/-- Rows 322144 to 322151. -/
theorem rows076 : run test 322144 8 = true := by decide +kernel
/-- Rows 322152 to 322159. -/
theorem rows077 : run test 322152 8 = true := by decide +kernel
/-- Rows 322160 to 322167. -/
theorem rows078 : run test 322160 8 = true := by decide +kernel
/-- Rows 322168 to 322175. -/
theorem rows079 : run test 322168 8 = true := by decide +kernel
/-- Rows 322176 to 322183. -/
theorem rows080 : run test 322176 8 = true := by decide +kernel
/-- Rows 322184 to 322191. -/
theorem rows081 : run test 322184 8 = true := by decide +kernel
/-- Rows 322192 to 322199. -/
theorem rows082 : run test 322192 8 = true := by decide +kernel
/-- Rows 322200 to 322207. -/
theorem rows083 : run test 322200 8 = true := by decide +kernel
/-- Rows 322208 to 322215. -/
theorem rows084 : run test 322208 8 = true := by decide +kernel
/-- Rows 322216 to 322223. -/
theorem rows085 : run test 322216 8 = true := by decide +kernel
/-- Rows 322224 to 322231. -/
theorem rows086 : run test 322224 8 = true := by decide +kernel
/-- Rows 322232 to 322239. -/
theorem rows087 : run test 322232 8 = true := by decide +kernel
/-- Rows 322240 to 322247. -/
theorem rows088 : run test 322240 8 = true := by decide +kernel
/-- Rows 322248 to 322255. -/
theorem rows089 : run test 322248 8 = true := by decide +kernel
/-- Rows 322256 to 322263. -/
theorem rows090 : run test 322256 8 = true := by decide +kernel
/-- Rows 322264 to 322271. -/
theorem rows091 : run test 322264 8 = true := by decide +kernel
/-- Rows 322272 to 322279. -/
theorem rows092 : run test 322272 8 = true := by decide +kernel
/-- Rows 322280 to 322287. -/
theorem rows093 : run test 322280 8 = true := by decide +kernel
/-- Rows 322288 to 322295. -/
theorem rows094 : run test 322288 8 = true := by decide +kernel
/-- Rows 322296 to 322303. -/
theorem rows095 : run test 322296 8 = true := by decide +kernel
/-- Rows 322304 to 322311. -/
theorem rows096 : run test 322304 8 = true := by decide +kernel
/-- Rows 322312 to 322319. -/
theorem rows097 : run test 322312 8 = true := by decide +kernel
/-- Rows 322320 to 322327. -/
theorem rows098 : run test 322320 8 = true := by decide +kernel
/-- Rows 322328 to 322335. -/
theorem rows099 : run test 322328 8 = true := by decide +kernel
/-- Rows 322336 to 322343. -/
theorem rows100 : run test 322336 8 = true := by decide +kernel
/-- Rows 322344 to 322351. -/
theorem rows101 : run test 322344 8 = true := by decide +kernel
/-- Rows 322352 to 322359. -/
theorem rows102 : run test 322352 8 = true := by decide +kernel
/-- Rows 322360 to 322367. -/
theorem rows103 : run test 322360 8 = true := by decide +kernel
/-- Rows 322368 to 322375. -/
theorem rows104 : run test 322368 8 = true := by decide +kernel
/-- Rows 322376 to 322383. -/
theorem rows105 : run test 322376 8 = true := by decide +kernel
/-- Rows 322384 to 322391. -/
theorem rows106 : run test 322384 8 = true := by decide +kernel
/-- Rows 322392 to 322399. -/
theorem rows107 : run test 322392 8 = true := by decide +kernel
/-- Rows 322400 to 322407. -/
theorem rows108 : run test 322400 8 = true := by decide +kernel
/-- Rows 322408 to 322415. -/
theorem rows109 : run test 322408 8 = true := by decide +kernel
/-- Rows 322416 to 322423. -/
theorem rows110 : run test 322416 8 = true := by decide +kernel
/-- Rows 322424 to 322431. -/
theorem rows111 : run test 322424 8 = true := by decide +kernel
/-- Rows 322432 to 322439. -/
theorem rows112 : run test 322432 8 = true := by decide +kernel
/-- Rows 322440 to 322447. -/
theorem rows113 : run test 322440 8 = true := by decide +kernel
/-- Rows 322448 to 322455. -/
theorem rows114 : run test 322448 8 = true := by decide +kernel
/-- Rows 322456 to 322463. -/
theorem rows115 : run test 322456 8 = true := by decide +kernel
/-- Rows 322464 to 322471. -/
theorem rows116 : run test 322464 8 = true := by decide +kernel
/-- Rows 322472 to 322479. -/
theorem rows117 : run test 322472 8 = true := by decide +kernel
/-- Rows 322480 to 322487. -/
theorem rows118 : run test 322480 8 = true := by decide +kernel
/-- Rows 322488 to 322495. -/
theorem rows119 : run test 322488 8 = true := by decide +kernel
/-- Rows 322496 to 322503. -/
theorem rows120 : run test 322496 8 = true := by decide +kernel
/-- Rows 322504 to 322511. -/
theorem rows121 : run test 322504 8 = true := by decide +kernel
/-- Rows 322512 to 322519. -/
theorem rows122 : run test 322512 8 = true := by decide +kernel
/-- Rows 322520 to 322527. -/
theorem rows123 : run test 322520 8 = true := by decide +kernel
/-- Rows 322528 to 322535. -/
theorem rows124 : run test 322528 8 = true := by decide +kernel
/-- Rows 322536 to 322543. -/
theorem rows125 : run test 322536 8 = true := by decide +kernel
/-- Rows 322544 to 322551. -/
theorem rows126 : run test 322544 8 = true := by decide +kernel
/-- Rows 322552 to 322559. -/
theorem rows127 : run test 322552 8 = true := by decide +kernel

/-- Rows 321536 to 321663 pass. -/
theorem upto0016 : Upto test 321536 128 :=
  Upto.nil (p := test) (a := 321536) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 321536 to 321791 pass. -/
theorem upto0032 : Upto test 321536 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 321536 to 321919 pass. -/
theorem upto0048 : Upto test 321536 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 321536 to 322047 pass. -/
theorem upto0064 : Upto test 321536 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 321536 to 322175 pass. -/
theorem upto0080 : Upto test 321536 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 321536 to 322303 pass. -/
theorem upto0096 : Upto test 321536 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 321536 to 322431 pass. -/
theorem upto0112 : Upto test 321536 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 321536 to 322559 pass. -/
theorem rows : Upto test 321536 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part314

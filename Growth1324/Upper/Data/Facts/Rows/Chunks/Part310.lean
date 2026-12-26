import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Records.Part013
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part170
import Growth1324.Upper.Data.Rows.Outputs.Part184

/-! Rows 317440 to 318463 of the row test, window 310 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part310` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part310
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[313,314,315,316,317,318,319,1099,1100,1101,1240,1241,1242,1243],
    [310],[39,137,155],[3614,3615,3619,3623,3633,3634,3636,3639,3640,3641,3642,3643,3645,3657,3658,3662,3666,3676,
    3677,3679,3682,3683,3684,3685,3686,3688,3700,3701,3710,3711,3721,3730,3751,13310,13311,13312,13313,13314,13315,
    13316,13317,13318,13319,13320,13321,13322,13323,13324,13325,13326,13327,13328,13329,13330,13331,13332,14396,14397,
    14398,14399,14400,14401,14402,14403,14404,14405,14406,14407,14408,14409,14410,14411,14412,14413,14414,14415,14416,
    14417,14418,14419,14420,14421,14422,14423,14424],[39,137,155],[338,339,341,343,344,346,347,348,349,350,351,352,
    353,354,356,357,359,361,362,364,366,903,904,1018],[67,68],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 319 (.fork 316 (.fork 314 (.fork 313 (.one 313 Edges.chunk00313) (.one 314
    Edges.chunk00314)) (.fork 315 (.one 315 Edges.chunk00315) (.one 316 Edges.chunk00316))) (.fork 318 (.fork 317
    (.one 317 Edges.chunk00317) (.one 318 Edges.chunk00318)) (.one 319 Edges.chunk00319))) (.fork 1240 (.fork 1100
    (.fork 1099 (.one 1099 Edges.chunk01099) (.one 1100 Edges.chunk01100)) (.fork 1101 (.one 1101 Edges.chunk01101)
    (.one 1240 Edges.chunk01240))) (.fork 1242 (.fork 1241 (.one 1241 Edges.chunk01241) (.one 1242 Edges.chunk01242))
    (.one 1243 Edges.chunk01243))))
  gauge := ChunkTree.get (.one 310 Gauges.chunk00310)
  start := ChunkTree.get (.fork 137 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 137 OutputStarts.chunk00137))
    (.one 155 OutputStarts.chunk00155))
  out := ChunkTree.get (.fork 13319 (.fork 3683 (.fork 3642 (.fork 3634 (.fork 3619 (.fork 3615 (.fork 3614
    (.one 3614 Outputs.chunk03614) (.one 3615 Outputs.chunk03615)) (.one 3619 Outputs.chunk03619)) (.fork 3633
    (.fork 3623 (.one 3623 Outputs.chunk03623) (.one 3633 Outputs.chunk03633)) (.one 3634 Outputs.chunk03634)))
    (.fork 3640 (.fork 3639 (.fork 3636 (.one 3636 Outputs.chunk03636) (.one 3639 Outputs.chunk03639)) (.one 3640
    Outputs.chunk03640)) (.fork 3641 (.one 3641 Outputs.chunk03641) (.one 3642 Outputs.chunk03642)))) (.fork 3666
    (.fork 3657 (.fork 3645 (.fork 3643 (.one 3643 Outputs.chunk03643) (.one 3645 Outputs.chunk03645)) (.one 3657
    Outputs.chunk03657)) (.fork 3662 (.fork 3658 (.one 3658 Outputs.chunk03658) (.one 3662 Outputs.chunk03662))
    (.one 3666 Outputs.chunk03666))) (.fork 3679 (.fork 3677 (.fork 3676 (.one 3676 Outputs.chunk03676) (.one 3677
    Outputs.chunk03677)) (.one 3679 Outputs.chunk03679)) (.fork 3682 (.one 3682 Outputs.chunk03682) (.one 3683
    Outputs.chunk03683))))) (.fork 3751 (.fork 3701 (.fork 3686 (.fork 3685 (.fork 3684 (.one 3684
    Outputs.chunk03684) (.one 3685 Outputs.chunk03685)) (.one 3686 Outputs.chunk03686)) (.fork 3700 (.fork 3688
    (.one 3688 Outputs.chunk03688) (.one 3700 Outputs.chunk03700)) (.one 3701 Outputs.chunk03701))) (.fork 3721
    (.fork 3711 (.fork 3710 (.one 3710 Outputs.chunk03710) (.one 3711 Outputs.chunk03711)) (.one 3721
    Outputs.chunk03721)) (.fork 3730 (.one 3730 Outputs.chunk03730) (.one 3751 Outputs.chunk03751)))) (.fork 13314
    (.fork 13312 (.fork 13311 (.fork 13310 (.one 13310 Outputs.chunk13310) (.one 13311 Outputs.chunk13311))
    (.one 13312 Outputs.chunk13312)) (.fork 13313 (.one 13313 Outputs.chunk13313) (.one 13314 Outputs.chunk13314)))
    (.fork 13317 (.fork 13316 (.fork 13315 (.one 13315 Outputs.chunk13315) (.one 13316 Outputs.chunk13316))
    (.one 13317 Outputs.chunk13317)) (.fork 13318 (.one 13318 Outputs.chunk13318) (.one 13319
    Outputs.chunk13319)))))) (.fork 14403 (.fork 13330 (.fork 13325 (.fork 13322 (.fork 13321 (.fork 13320
    (.one 13320 Outputs.chunk13320) (.one 13321 Outputs.chunk13321)) (.one 13322 Outputs.chunk13322)) (.fork 13324
    (.fork 13323 (.one 13323 Outputs.chunk13323) (.one 13324 Outputs.chunk13324)) (.one 13325 Outputs.chunk13325)))
    (.fork 13328 (.fork 13327 (.fork 13326 (.one 13326 Outputs.chunk13326) (.one 13327 Outputs.chunk13327))
    (.one 13328 Outputs.chunk13328)) (.fork 13329 (.one 13329 Outputs.chunk13329) (.one 13330 Outputs.chunk13330))))
    (.fork 14398 (.fork 14396 (.fork 13332 (.fork 13331 (.one 13331 Outputs.chunk13331) (.one 13332
    Outputs.chunk13332)) (.one 14396 Outputs.chunk14396)) (.fork 14397 (.one 14397 Outputs.chunk14397) (.one 14398
    Outputs.chunk14398))) (.fork 14401 (.fork 14400 (.fork 14399 (.one 14399 Outputs.chunk14399) (.one 14400
    Outputs.chunk14400)) (.one 14401 Outputs.chunk14401)) (.fork 14402 (.one 14402 Outputs.chunk14402) (.one 14403
    Outputs.chunk14403))))) (.fork 14414 (.fork 14409 (.fork 14406 (.fork 14405 (.fork 14404 (.one 14404
    Outputs.chunk14404) (.one 14405 Outputs.chunk14405)) (.one 14406 Outputs.chunk14406)) (.fork 14408 (.fork 14407
    (.one 14407 Outputs.chunk14407) (.one 14408 Outputs.chunk14408)) (.one 14409 Outputs.chunk14409))) (.fork 14412
    (.fork 14411 (.fork 14410 (.one 14410 Outputs.chunk14410) (.one 14411 Outputs.chunk14411)) (.one 14412
    Outputs.chunk14412)) (.fork 14413 (.one 14413 Outputs.chunk14413) (.one 14414 Outputs.chunk14414)))) (.fork 14419
    (.fork 14417 (.fork 14416 (.fork 14415 (.one 14415 Outputs.chunk14415) (.one 14416 Outputs.chunk14416))
    (.one 14417 Outputs.chunk14417)) (.fork 14418 (.one 14418 Outputs.chunk14418) (.one 14419 Outputs.chunk14419)))
    (.fork 14422 (.fork 14421 (.fork 14420 (.one 14420 Outputs.chunk14420) (.one 14421 Outputs.chunk14421))
    (.one 14422 Outputs.chunk14422)) (.fork 14423 (.one 14423 Outputs.chunk14423) (.one 14424
    Outputs.chunk14424)))))))
  cstart := ChunkTree.get (.fork 137 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 137 CopyStarts.chunk00137))
    (.one 155 CopyStarts.chunk00155))
  copy := ChunkTree.get (.fork 352 (.fork 346 (.fork 341 (.fork 339 (.fork 338 (.one 338 Copies.chunk00338) (.one 339
    Copies.chunk00339)) (.one 341 Copies.chunk00341)) (.fork 344 (.fork 343 (.one 343 Copies.chunk00343) (.one 344
    Copies.chunk00344)) (.one 346 Copies.chunk00346))) (.fork 349 (.fork 348 (.fork 347 (.one 347 Copies.chunk00347)
    (.one 348 Copies.chunk00348)) (.one 349 Copies.chunk00349)) (.fork 351 (.fork 350 (.one 350 Copies.chunk00350)
    (.one 351 Copies.chunk00351)) (.one 352 Copies.chunk00352)))) (.fork 361 (.fork 356 (.fork 354 (.fork 353
    (.one 353 Copies.chunk00353) (.one 354 Copies.chunk00354)) (.one 356 Copies.chunk00356)) (.fork 359 (.fork 357
    (.one 357 Copies.chunk00357) (.one 359 Copies.chunk00359)) (.one 361 Copies.chunk00361))) (.fork 366 (.fork 364
    (.fork 362 (.one 362 Copies.chunk00362) (.one 364 Copies.chunk00364)) (.one 366 Copies.chunk00366)) (.fork 904
    (.fork 903 (.one 903 Copies.chunk00903) (.one 904 Copies.chunk00904)) (.one 1018 Copies.chunk01018)))))
  label := ChunkTree.get (.fork 67 (.one 67 Labels.chunk00067) (.one 68 Labels.chunk00068))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 317440 to 317447. -/
theorem rows000 : run test 317440 8 = true := by decide +kernel
/-- Rows 317448 to 317455. -/
theorem rows001 : run test 317448 8 = true := by decide +kernel
/-- Rows 317456 to 317463. -/
theorem rows002 : run test 317456 8 = true := by decide +kernel
/-- Rows 317464 to 317471. -/
theorem rows003 : run test 317464 8 = true := by decide +kernel
/-- Rows 317472 to 317479. -/
theorem rows004 : run test 317472 8 = true := by decide +kernel
/-- Rows 317480 to 317487. -/
theorem rows005 : run test 317480 8 = true := by decide +kernel
/-- Rows 317488 to 317495. -/
theorem rows006 : run test 317488 8 = true := by decide +kernel
/-- Rows 317496 to 317503. -/
theorem rows007 : run test 317496 8 = true := by decide +kernel
/-- Rows 317504 to 317511. -/
theorem rows008 : run test 317504 8 = true := by decide +kernel
/-- Rows 317512 to 317519. -/
theorem rows009 : run test 317512 8 = true := by decide +kernel
/-- Rows 317520 to 317527. -/
theorem rows010 : run test 317520 8 = true := by decide +kernel
/-- Rows 317528 to 317535. -/
theorem rows011 : run test 317528 8 = true := by decide +kernel
/-- Rows 317536 to 317543. -/
theorem rows012 : run test 317536 8 = true := by decide +kernel
/-- Rows 317544 to 317551. -/
theorem rows013 : run test 317544 8 = true := by decide +kernel
/-- Rows 317552 to 317559. -/
theorem rows014 : run test 317552 8 = true := by decide +kernel
/-- Rows 317560 to 317567. -/
theorem rows015 : run test 317560 8 = true := by decide +kernel
/-- Rows 317568 to 317575. -/
theorem rows016 : run test 317568 8 = true := by decide +kernel
/-- Rows 317576 to 317583. -/
theorem rows017 : run test 317576 8 = true := by decide +kernel
/-- Rows 317584 to 317591. -/
theorem rows018 : run test 317584 8 = true := by decide +kernel
/-- Rows 317592 to 317599. -/
theorem rows019 : run test 317592 8 = true := by decide +kernel
/-- Rows 317600 to 317607. -/
theorem rows020 : run test 317600 8 = true := by decide +kernel
/-- Rows 317608 to 317615. -/
theorem rows021 : run test 317608 8 = true := by decide +kernel
/-- Rows 317616 to 317623. -/
theorem rows022 : run test 317616 8 = true := by decide +kernel
/-- Rows 317624 to 317631. -/
theorem rows023 : run test 317624 8 = true := by decide +kernel
/-- Rows 317632 to 317639. -/
theorem rows024 : run test 317632 8 = true := by decide +kernel
/-- Rows 317640 to 317647. -/
theorem rows025 : run test 317640 8 = true := by decide +kernel
/-- Rows 317648 to 317655. -/
theorem rows026 : run test 317648 8 = true := by decide +kernel
/-- Rows 317656 to 317663. -/
theorem rows027 : run test 317656 8 = true := by decide +kernel
/-- Rows 317664 to 317671. -/
theorem rows028 : run test 317664 8 = true := by decide +kernel
/-- Rows 317672 to 317679. -/
theorem rows029 : run test 317672 8 = true := by decide +kernel
/-- Rows 317680 to 317687. -/
theorem rows030 : run test 317680 8 = true := by decide +kernel
/-- Rows 317688 to 317695. -/
theorem rows031 : run test 317688 8 = true := by decide +kernel
/-- Rows 317696 to 317703. -/
theorem rows032 : run test 317696 8 = true := by decide +kernel
/-- Rows 317704 to 317711. -/
theorem rows033 : run test 317704 8 = true := by decide +kernel
/-- Rows 317712 to 317719. -/
theorem rows034 : run test 317712 8 = true := by decide +kernel
/-- Rows 317720 to 317727. -/
theorem rows035 : run test 317720 8 = true := by decide +kernel
/-- Rows 317728 to 317735. -/
theorem rows036 : run test 317728 8 = true := by decide +kernel
/-- Rows 317736 to 317743. -/
theorem rows037 : run test 317736 8 = true := by decide +kernel
/-- Rows 317744 to 317751. -/
theorem rows038 : run test 317744 8 = true := by decide +kernel
/-- Rows 317752 to 317759. -/
theorem rows039 : run test 317752 8 = true := by decide +kernel
/-- Rows 317760 to 317767. -/
theorem rows040 : run test 317760 8 = true := by decide +kernel
/-- Rows 317768 to 317775. -/
theorem rows041 : run test 317768 8 = true := by decide +kernel
/-- Rows 317776 to 317783. -/
theorem rows042 : run test 317776 8 = true := by decide +kernel
/-- Rows 317784 to 317791. -/
theorem rows043 : run test 317784 8 = true := by decide +kernel
/-- Rows 317792 to 317799. -/
theorem rows044 : run test 317792 8 = true := by decide +kernel
/-- Rows 317800 to 317807. -/
theorem rows045 : run test 317800 8 = true := by decide +kernel
/-- Rows 317808 to 317815. -/
theorem rows046 : run test 317808 8 = true := by decide +kernel
/-- Rows 317816 to 317823. -/
theorem rows047 : run test 317816 8 = true := by decide +kernel
/-- Rows 317824 to 317831. -/
theorem rows048 : run test 317824 8 = true := by decide +kernel
/-- Rows 317832 to 317839. -/
theorem rows049 : run test 317832 8 = true := by decide +kernel
/-- Rows 317840 to 317847. -/
theorem rows050 : run test 317840 8 = true := by decide +kernel
/-- Rows 317848 to 317855. -/
theorem rows051 : run test 317848 8 = true := by decide +kernel
/-- Rows 317856 to 317863. -/
theorem rows052 : run test 317856 8 = true := by decide +kernel
/-- Rows 317864 to 317871. -/
theorem rows053 : run test 317864 8 = true := by decide +kernel
/-- Rows 317872 to 317879. -/
theorem rows054 : run test 317872 8 = true := by decide +kernel
/-- Rows 317880 to 317887. -/
theorem rows055 : run test 317880 8 = true := by decide +kernel
/-- Rows 317888 to 317895. -/
theorem rows056 : run test 317888 8 = true := by decide +kernel
/-- Rows 317896 to 317903. -/
theorem rows057 : run test 317896 8 = true := by decide +kernel
/-- Rows 317904 to 317911. -/
theorem rows058 : run test 317904 8 = true := by decide +kernel
/-- Rows 317912 to 317919. -/
theorem rows059 : run test 317912 8 = true := by decide +kernel
/-- Rows 317920 to 317927. -/
theorem rows060 : run test 317920 8 = true := by decide +kernel
/-- Rows 317928 to 317935. -/
theorem rows061 : run test 317928 8 = true := by decide +kernel
/-- Rows 317936 to 317943. -/
theorem rows062 : run test 317936 8 = true := by decide +kernel
/-- Rows 317944 to 317951. -/
theorem rows063 : run test 317944 8 = true := by decide +kernel
/-- Rows 317952 to 317959. -/
theorem rows064 : run test 317952 8 = true := by decide +kernel
/-- Rows 317960 to 317967. -/
theorem rows065 : run test 317960 8 = true := by decide +kernel
/-- Rows 317968 to 317975. -/
theorem rows066 : run test 317968 8 = true := by decide +kernel
/-- Rows 317976 to 317983. -/
theorem rows067 : run test 317976 8 = true := by decide +kernel
/-- Rows 317984 to 317991. -/
theorem rows068 : run test 317984 8 = true := by decide +kernel
/-- Rows 317992 to 317999. -/
theorem rows069 : run test 317992 8 = true := by decide +kernel
/-- Rows 318000 to 318007. -/
theorem rows070 : run test 318000 8 = true := by decide +kernel
/-- Rows 318008 to 318015. -/
theorem rows071 : run test 318008 8 = true := by decide +kernel
/-- Rows 318016 to 318023. -/
theorem rows072 : run test 318016 8 = true := by decide +kernel
/-- Rows 318024 to 318031. -/
theorem rows073 : run test 318024 8 = true := by decide +kernel
/-- Rows 318032 to 318039. -/
theorem rows074 : run test 318032 8 = true := by decide +kernel
/-- Rows 318040 to 318047. -/
theorem rows075 : run test 318040 8 = true := by decide +kernel
/-- Rows 318048 to 318055. -/
theorem rows076 : run test 318048 8 = true := by decide +kernel
/-- Rows 318056 to 318063. -/
theorem rows077 : run test 318056 8 = true := by decide +kernel
/-- Rows 318064 to 318071. -/
theorem rows078 : run test 318064 8 = true := by decide +kernel
/-- Rows 318072 to 318079. -/
theorem rows079 : run test 318072 8 = true := by decide +kernel
/-- Rows 318080 to 318087. -/
theorem rows080 : run test 318080 8 = true := by decide +kernel
/-- Rows 318088 to 318095. -/
theorem rows081 : run test 318088 8 = true := by decide +kernel
/-- Rows 318096 to 318103. -/
theorem rows082 : run test 318096 8 = true := by decide +kernel
/-- Rows 318104 to 318111. -/
theorem rows083 : run test 318104 8 = true := by decide +kernel
/-- Rows 318112 to 318119. -/
theorem rows084 : run test 318112 8 = true := by decide +kernel
/-- Rows 318120 to 318127. -/
theorem rows085 : run test 318120 8 = true := by decide +kernel
/-- Rows 318128 to 318135. -/
theorem rows086 : run test 318128 8 = true := by decide +kernel
/-- Rows 318136 to 318143. -/
theorem rows087 : run test 318136 8 = true := by decide +kernel
/-- Rows 318144 to 318151. -/
theorem rows088 : run test 318144 8 = true := by decide +kernel
/-- Rows 318152 to 318159. -/
theorem rows089 : run test 318152 8 = true := by decide +kernel
/-- Rows 318160 to 318167. -/
theorem rows090 : run test 318160 8 = true := by decide +kernel
/-- Rows 318168 to 318175. -/
theorem rows091 : run test 318168 8 = true := by decide +kernel
/-- Rows 318176 to 318183. -/
theorem rows092 : run test 318176 8 = true := by decide +kernel
/-- Rows 318184 to 318191. -/
theorem rows093 : run test 318184 8 = true := by decide +kernel
/-- Rows 318192 to 318199. -/
theorem rows094 : run test 318192 8 = true := by decide +kernel
/-- Rows 318200 to 318207. -/
theorem rows095 : run test 318200 8 = true := by decide +kernel
/-- Rows 318208 to 318215. -/
theorem rows096 : run test 318208 8 = true := by decide +kernel
/-- Rows 318216 to 318223. -/
theorem rows097 : run test 318216 8 = true := by decide +kernel
/-- Rows 318224 to 318231. -/
theorem rows098 : run test 318224 8 = true := by decide +kernel
/-- Rows 318232 to 318239. -/
theorem rows099 : run test 318232 8 = true := by decide +kernel
/-- Rows 318240 to 318247. -/
theorem rows100 : run test 318240 8 = true := by decide +kernel
/-- Rows 318248 to 318255. -/
theorem rows101 : run test 318248 8 = true := by decide +kernel
/-- Rows 318256 to 318263. -/
theorem rows102 : run test 318256 8 = true := by decide +kernel
/-- Rows 318264 to 318271. -/
theorem rows103 : run test 318264 8 = true := by decide +kernel
/-- Rows 318272 to 318279. -/
theorem rows104 : run test 318272 8 = true := by decide +kernel
/-- Rows 318280 to 318287. -/
theorem rows105 : run test 318280 8 = true := by decide +kernel
/-- Rows 318288 to 318295. -/
theorem rows106 : run test 318288 8 = true := by decide +kernel
/-- Rows 318296 to 318303. -/
theorem rows107 : run test 318296 8 = true := by decide +kernel
/-- Rows 318304 to 318311. -/
theorem rows108 : run test 318304 8 = true := by decide +kernel
/-- Rows 318312 to 318319. -/
theorem rows109 : run test 318312 8 = true := by decide +kernel
/-- Rows 318320 to 318327. -/
theorem rows110 : run test 318320 8 = true := by decide +kernel
/-- Rows 318328 to 318335. -/
theorem rows111 : run test 318328 8 = true := by decide +kernel
/-- Rows 318336 to 318343. -/
theorem rows112 : run test 318336 8 = true := by decide +kernel
/-- Rows 318344 to 318351. -/
theorem rows113 : run test 318344 8 = true := by decide +kernel
/-- Rows 318352 to 318359. -/
theorem rows114 : run test 318352 8 = true := by decide +kernel
/-- Rows 318360 to 318367. -/
theorem rows115 : run test 318360 8 = true := by decide +kernel
/-- Rows 318368 to 318375. -/
theorem rows116 : run test 318368 8 = true := by decide +kernel
/-- Rows 318376 to 318383. -/
theorem rows117 : run test 318376 8 = true := by decide +kernel
/-- Rows 318384 to 318391. -/
theorem rows118 : run test 318384 8 = true := by decide +kernel
/-- Rows 318392 to 318399. -/
theorem rows119 : run test 318392 8 = true := by decide +kernel
/-- Rows 318400 to 318407. -/
theorem rows120 : run test 318400 8 = true := by decide +kernel
/-- Rows 318408 to 318415. -/
theorem rows121 : run test 318408 8 = true := by decide +kernel
/-- Rows 318416 to 318423. -/
theorem rows122 : run test 318416 8 = true := by decide +kernel
/-- Rows 318424 to 318431. -/
theorem rows123 : run test 318424 8 = true := by decide +kernel
/-- Rows 318432 to 318439. -/
theorem rows124 : run test 318432 8 = true := by decide +kernel
/-- Rows 318440 to 318447. -/
theorem rows125 : run test 318440 8 = true := by decide +kernel
/-- Rows 318448 to 318455. -/
theorem rows126 : run test 318448 8 = true := by decide +kernel
/-- Rows 318456 to 318463. -/
theorem rows127 : run test 318456 8 = true := by decide +kernel

/-- Rows 317440 to 317567 pass. -/
theorem upto0016 : Upto test 317440 128 :=
  Upto.nil (p := test) (a := 317440) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 317440 to 317695 pass. -/
theorem upto0032 : Upto test 317440 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 317440 to 317823 pass. -/
theorem upto0048 : Upto test 317440 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 317440 to 317951 pass. -/
theorem upto0064 : Upto test 317440 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 317440 to 318079 pass. -/
theorem upto0080 : Upto test 317440 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 317440 to 318207 pass. -/
theorem upto0096 : Upto test 317440 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 317440 to 318335 pass. -/
theorem upto0112 : Upto test 317440 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 317440 to 318463 pass. -/
theorem rows : Upto test 317440 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part310

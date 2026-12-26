import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part186

/-! Rows 322560 to 323583 of the row test, window 315 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part315` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part315
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[403,404,405,406,407,408,410,1113,1114,1115,1259,1260,1261,1262,1263],
    [315],[50,51,139,157,158],[5487,5498,5501,5502,5505,5508,5509,5511,5514,5515,5516,5517,5518,5520,5530,5531,5534,
    5535,5538,5540,5543,5544,5545,5546,5547,5549,5550,5560,5561,5563,5566,5567,5568,5569,5570,5573,5576,5577,5578,
    5579,5580,5641,5644,5645,5646,5647,5648,13441,13442,13443,13444,13445,13446,13447,13448,13449,13450,13452,13453,
    13454,13455,13456,13457,13458,13459,13460,13461,13462,13465,13466,14521,14522,14523,14524,14525,14526,14527,14528,
    14529,14530,14531,14532,14533,14534,14535,14536,14537,14538,14539,14540,14541,14542,14543,14544,14545,14546,14547,
    14548,14549],[50,51,139,157,158],[460,461,463,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,916,917,
    918],[70],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1113 (.fork 406 (.fork 404 (.fork 403 (.one 403 Edges.chunk00403) (.one 404
    Edges.chunk00404)) (.fork 405 (.one 405 Edges.chunk00405) (.one 406 Edges.chunk00406))) (.fork 408 (.fork 407
    (.one 407 Edges.chunk00407) (.one 408 Edges.chunk00408)) (.fork 410 (.one 410 Edges.chunk00410) (.one 1113
    Edges.chunk01113)))) (.fork 1260 (.fork 1115 (.fork 1114 (.one 1114 Edges.chunk01114) (.one 1115
    Edges.chunk01115)) (.fork 1259 (.one 1259 Edges.chunk01259) (.one 1260 Edges.chunk01260))) (.fork 1262
    (.fork 1261 (.one 1261 Edges.chunk01261) (.one 1262 Edges.chunk01262)) (.one 1263 Edges.chunk01263))))
  gauge := ChunkTree.get (.one 315 Gauges.chunk00315)
  start := ChunkTree.get (.fork 139 (.fork 51 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 51
    OutputStarts.chunk00051)) (.one 139 OutputStarts.chunk00139)) (.fork 157 (.one 157 OutputStarts.chunk00157)
    (.one 158 OutputStarts.chunk00158)))
  out := ChunkTree.get (.fork 13443 (.fork 5547 (.fork 5518 (.fork 5509 (.fork 5502 (.fork 5498 (.fork 5487
    (.one 5487 Outputs.chunk05487) (.one 5498 Outputs.chunk05498)) (.fork 5501 (.one 5501 Outputs.chunk05501)
    (.one 5502 Outputs.chunk05502))) (.fork 5508 (.fork 5505 (.one 5505 Outputs.chunk05505) (.one 5508
    Outputs.chunk05508)) (.one 5509 Outputs.chunk05509))) (.fork 5515 (.fork 5514 (.fork 5511 (.one 5511
    Outputs.chunk05511) (.one 5514 Outputs.chunk05514)) (.one 5515 Outputs.chunk05515)) (.fork 5517 (.fork 5516
    (.one 5516 Outputs.chunk05516) (.one 5517 Outputs.chunk05517)) (.one 5518 Outputs.chunk05518)))) (.fork 5538
    (.fork 5531 (.fork 5530 (.fork 5520 (.one 5520 Outputs.chunk05520) (.one 5530 Outputs.chunk05530)) (.one 5531
    Outputs.chunk05531)) (.fork 5535 (.fork 5534 (.one 5534 Outputs.chunk05534) (.one 5535 Outputs.chunk05535))
    (.one 5538 Outputs.chunk05538))) (.fork 5544 (.fork 5543 (.fork 5540 (.one 5540 Outputs.chunk05540) (.one 5543
    Outputs.chunk05543)) (.one 5544 Outputs.chunk05544)) (.fork 5546 (.fork 5545 (.one 5545 Outputs.chunk05545)
    (.one 5546 Outputs.chunk05546)) (.one 5547 Outputs.chunk05547))))) (.fork 5577 (.fork 5567 (.fork 5561
    (.fork 5550 (.fork 5549 (.one 5549 Outputs.chunk05549) (.one 5550 Outputs.chunk05550)) (.fork 5560 (.one 5560
    Outputs.chunk05560) (.one 5561 Outputs.chunk05561))) (.fork 5566 (.fork 5563 (.one 5563 Outputs.chunk05563)
    (.one 5566 Outputs.chunk05566)) (.one 5567 Outputs.chunk05567))) (.fork 5570 (.fork 5569 (.fork 5568 (.one 5568
    Outputs.chunk05568) (.one 5569 Outputs.chunk05569)) (.one 5570 Outputs.chunk05570)) (.fork 5576 (.fork 5573
    (.one 5573 Outputs.chunk05573) (.one 5576 Outputs.chunk05576)) (.one 5577 Outputs.chunk05577)))) (.fork 5645
    (.fork 5580 (.fork 5579 (.fork 5578 (.one 5578 Outputs.chunk05578) (.one 5579 Outputs.chunk05579)) (.one 5580
    Outputs.chunk05580)) (.fork 5644 (.fork 5641 (.one 5641 Outputs.chunk05641) (.one 5644 Outputs.chunk05644))
    (.one 5645 Outputs.chunk05645))) (.fork 5648 (.fork 5647 (.fork 5646 (.one 5646 Outputs.chunk05646) (.one 5647
    Outputs.chunk05647)) (.one 5648 Outputs.chunk05648)) (.fork 13442 (.fork 13441 (.one 13441 Outputs.chunk13441)
    (.one 13442 Outputs.chunk13442)) (.one 13443 Outputs.chunk13443)))))) (.fork 14525 (.fork 13457 (.fork 13450
    (.fork 13447 (.fork 13445 (.fork 13444 (.one 13444 Outputs.chunk13444) (.one 13445 Outputs.chunk13445))
    (.fork 13446 (.one 13446 Outputs.chunk13446) (.one 13447 Outputs.chunk13447))) (.fork 13449 (.fork 13448
    (.one 13448 Outputs.chunk13448) (.one 13449 Outputs.chunk13449)) (.one 13450 Outputs.chunk13450))) (.fork 13454
    (.fork 13453 (.fork 13452 (.one 13452 Outputs.chunk13452) (.one 13453 Outputs.chunk13453)) (.one 13454
    Outputs.chunk13454)) (.fork 13456 (.fork 13455 (.one 13455 Outputs.chunk13455) (.one 13456 Outputs.chunk13456))
    (.one 13457 Outputs.chunk13457)))) (.fork 13465 (.fork 13460 (.fork 13459 (.fork 13458 (.one 13458
    Outputs.chunk13458) (.one 13459 Outputs.chunk13459)) (.one 13460 Outputs.chunk13460)) (.fork 13462 (.fork 13461
    (.one 13461 Outputs.chunk13461) (.one 13462 Outputs.chunk13462)) (.one 13465 Outputs.chunk13465))) (.fork 14522
    (.fork 14521 (.fork 13466 (.one 13466 Outputs.chunk13466) (.one 14521 Outputs.chunk14521)) (.one 14522
    Outputs.chunk14522)) (.fork 14524 (.fork 14523 (.one 14523 Outputs.chunk14523) (.one 14524 Outputs.chunk14524))
    (.one 14525 Outputs.chunk14525))))) (.fork 14537 (.fork 14531 (.fork 14528 (.fork 14527 (.fork 14526 (.one 14526
    Outputs.chunk14526) (.one 14527 Outputs.chunk14527)) (.one 14528 Outputs.chunk14528)) (.fork 14530 (.fork 14529
    (.one 14529 Outputs.chunk14529) (.one 14530 Outputs.chunk14530)) (.one 14531 Outputs.chunk14531))) (.fork 14534
    (.fork 14533 (.fork 14532 (.one 14532 Outputs.chunk14532) (.one 14533 Outputs.chunk14533)) (.one 14534
    Outputs.chunk14534)) (.fork 14536 (.fork 14535 (.one 14535 Outputs.chunk14535) (.one 14536 Outputs.chunk14536))
    (.one 14537 Outputs.chunk14537)))) (.fork 14543 (.fork 14540 (.fork 14539 (.fork 14538 (.one 14538
    Outputs.chunk14538) (.one 14539 Outputs.chunk14539)) (.one 14540 Outputs.chunk14540)) (.fork 14542 (.fork 14541
    (.one 14541 Outputs.chunk14541) (.one 14542 Outputs.chunk14542)) (.one 14543 Outputs.chunk14543))) (.fork 14546
    (.fork 14545 (.fork 14544 (.one 14544 Outputs.chunk14544) (.one 14545 Outputs.chunk14545)) (.one 14546
    Outputs.chunk14546)) (.fork 14548 (.fork 14547 (.one 14547 Outputs.chunk14547) (.one 14548 Outputs.chunk14548))
    (.one 14549 Outputs.chunk14549)))))))
  cstart := ChunkTree.get (.fork 139 (.fork 51 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 51
    CopyStarts.chunk00051)) (.one 139 CopyStarts.chunk00139)) (.fork 157 (.one 157 CopyStarts.chunk00157) (.one 158
    CopyStarts.chunk00158)))
  copy := ChunkTree.get (.fork 471 (.fork 466 (.fork 463 (.fork 461 (.fork 460 (.one 460 Copies.chunk00460) (.one 461
    Copies.chunk00461)) (.one 463 Copies.chunk00463)) (.fork 465 (.fork 464 (.one 464 Copies.chunk00464) (.one 465
    Copies.chunk00465)) (.one 466 Copies.chunk00466))) (.fork 469 (.fork 468 (.fork 467 (.one 467 Copies.chunk00467)
    (.one 468 Copies.chunk00468)) (.one 469 Copies.chunk00469)) (.fork 470 (.one 470 Copies.chunk00470) (.one 471
    Copies.chunk00471)))) (.fork 476 (.fork 474 (.fork 473 (.fork 472 (.one 472 Copies.chunk00472) (.one 473
    Copies.chunk00473)) (.one 474 Copies.chunk00474)) (.fork 475 (.one 475 Copies.chunk00475) (.one 476
    Copies.chunk00476))) (.fork 916 (.fork 478 (.fork 477 (.one 477 Copies.chunk00477) (.one 478 Copies.chunk00478))
    (.one 916 Copies.chunk00916)) (.fork 917 (.one 917 Copies.chunk00917) (.one 918 Copies.chunk00918)))))
  label := ChunkTree.get (.one 70 Labels.chunk00070)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 322560 to 322567. -/
theorem rows000 : run test 322560 8 = true := by decide +kernel
/-- Rows 322568 to 322575. -/
theorem rows001 : run test 322568 8 = true := by decide +kernel
/-- Rows 322576 to 322583. -/
theorem rows002 : run test 322576 8 = true := by decide +kernel
/-- Rows 322584 to 322591. -/
theorem rows003 : run test 322584 8 = true := by decide +kernel
/-- Rows 322592 to 322599. -/
theorem rows004 : run test 322592 8 = true := by decide +kernel
/-- Rows 322600 to 322607. -/
theorem rows005 : run test 322600 8 = true := by decide +kernel
/-- Rows 322608 to 322615. -/
theorem rows006 : run test 322608 8 = true := by decide +kernel
/-- Rows 322616 to 322623. -/
theorem rows007 : run test 322616 8 = true := by decide +kernel
/-- Rows 322624 to 322631. -/
theorem rows008 : run test 322624 8 = true := by decide +kernel
/-- Rows 322632 to 322639. -/
theorem rows009 : run test 322632 8 = true := by decide +kernel
/-- Rows 322640 to 322647. -/
theorem rows010 : run test 322640 8 = true := by decide +kernel
/-- Rows 322648 to 322655. -/
theorem rows011 : run test 322648 8 = true := by decide +kernel
/-- Rows 322656 to 322663. -/
theorem rows012 : run test 322656 8 = true := by decide +kernel
/-- Rows 322664 to 322671. -/
theorem rows013 : run test 322664 8 = true := by decide +kernel
/-- Rows 322672 to 322679. -/
theorem rows014 : run test 322672 8 = true := by decide +kernel
/-- Rows 322680 to 322687. -/
theorem rows015 : run test 322680 8 = true := by decide +kernel
/-- Rows 322688 to 322695. -/
theorem rows016 : run test 322688 8 = true := by decide +kernel
/-- Rows 322696 to 322703. -/
theorem rows017 : run test 322696 8 = true := by decide +kernel
/-- Rows 322704 to 322711. -/
theorem rows018 : run test 322704 8 = true := by decide +kernel
/-- Rows 322712 to 322719. -/
theorem rows019 : run test 322712 8 = true := by decide +kernel
/-- Rows 322720 to 322727. -/
theorem rows020 : run test 322720 8 = true := by decide +kernel
/-- Rows 322728 to 322735. -/
theorem rows021 : run test 322728 8 = true := by decide +kernel
/-- Rows 322736 to 322743. -/
theorem rows022 : run test 322736 8 = true := by decide +kernel
/-- Rows 322744 to 322751. -/
theorem rows023 : run test 322744 8 = true := by decide +kernel
/-- Rows 322752 to 322759. -/
theorem rows024 : run test 322752 8 = true := by decide +kernel
/-- Rows 322760 to 322767. -/
theorem rows025 : run test 322760 8 = true := by decide +kernel
/-- Rows 322768 to 322775. -/
theorem rows026 : run test 322768 8 = true := by decide +kernel
/-- Rows 322776 to 322783. -/
theorem rows027 : run test 322776 8 = true := by decide +kernel
/-- Rows 322784 to 322791. -/
theorem rows028 : run test 322784 8 = true := by decide +kernel
/-- Rows 322792 to 322799. -/
theorem rows029 : run test 322792 8 = true := by decide +kernel
/-- Rows 322800 to 322807. -/
theorem rows030 : run test 322800 8 = true := by decide +kernel
/-- Rows 322808 to 322815. -/
theorem rows031 : run test 322808 8 = true := by decide +kernel
/-- Rows 322816 to 322823. -/
theorem rows032 : run test 322816 8 = true := by decide +kernel
/-- Rows 322824 to 322831. -/
theorem rows033 : run test 322824 8 = true := by decide +kernel
/-- Rows 322832 to 322839. -/
theorem rows034 : run test 322832 8 = true := by decide +kernel
/-- Rows 322840 to 322847. -/
theorem rows035 : run test 322840 8 = true := by decide +kernel
/-- Rows 322848 to 322855. -/
theorem rows036 : run test 322848 8 = true := by decide +kernel
/-- Rows 322856 to 322863. -/
theorem rows037 : run test 322856 8 = true := by decide +kernel
/-- Rows 322864 to 322871. -/
theorem rows038 : run test 322864 8 = true := by decide +kernel
/-- Rows 322872 to 322879. -/
theorem rows039 : run test 322872 8 = true := by decide +kernel
/-- Rows 322880 to 322887. -/
theorem rows040 : run test 322880 8 = true := by decide +kernel
/-- Rows 322888 to 322895. -/
theorem rows041 : run test 322888 8 = true := by decide +kernel
/-- Rows 322896 to 322903. -/
theorem rows042 : run test 322896 8 = true := by decide +kernel
/-- Rows 322904 to 322911. -/
theorem rows043 : run test 322904 8 = true := by decide +kernel
/-- Rows 322912 to 322919. -/
theorem rows044 : run test 322912 8 = true := by decide +kernel
/-- Rows 322920 to 322927. -/
theorem rows045 : run test 322920 8 = true := by decide +kernel
/-- Rows 322928 to 322935. -/
theorem rows046 : run test 322928 8 = true := by decide +kernel
/-- Rows 322936 to 322943. -/
theorem rows047 : run test 322936 8 = true := by decide +kernel
/-- Rows 322944 to 322951. -/
theorem rows048 : run test 322944 8 = true := by decide +kernel
/-- Rows 322952 to 322959. -/
theorem rows049 : run test 322952 8 = true := by decide +kernel
/-- Rows 322960 to 322967. -/
theorem rows050 : run test 322960 8 = true := by decide +kernel
/-- Rows 322968 to 322975. -/
theorem rows051 : run test 322968 8 = true := by decide +kernel
/-- Rows 322976 to 322983. -/
theorem rows052 : run test 322976 8 = true := by decide +kernel
/-- Rows 322984 to 322991. -/
theorem rows053 : run test 322984 8 = true := by decide +kernel
/-- Rows 322992 to 322999. -/
theorem rows054 : run test 322992 8 = true := by decide +kernel
/-- Rows 323000 to 323007. -/
theorem rows055 : run test 323000 8 = true := by decide +kernel
/-- Rows 323008 to 323015. -/
theorem rows056 : run test 323008 8 = true := by decide +kernel
/-- Rows 323016 to 323023. -/
theorem rows057 : run test 323016 8 = true := by decide +kernel
/-- Rows 323024 to 323031. -/
theorem rows058 : run test 323024 8 = true := by decide +kernel
/-- Rows 323032 to 323039. -/
theorem rows059 : run test 323032 8 = true := by decide +kernel
/-- Rows 323040 to 323047. -/
theorem rows060 : run test 323040 8 = true := by decide +kernel
/-- Rows 323048 to 323055. -/
theorem rows061 : run test 323048 8 = true := by decide +kernel
/-- Rows 323056 to 323063. -/
theorem rows062 : run test 323056 8 = true := by decide +kernel
/-- Rows 323064 to 323071. -/
theorem rows063 : run test 323064 8 = true := by decide +kernel
/-- Rows 323072 to 323079. -/
theorem rows064 : run test 323072 8 = true := by decide +kernel
/-- Rows 323080 to 323087. -/
theorem rows065 : run test 323080 8 = true := by decide +kernel
/-- Rows 323088 to 323095. -/
theorem rows066 : run test 323088 8 = true := by decide +kernel
/-- Rows 323096 to 323103. -/
theorem rows067 : run test 323096 8 = true := by decide +kernel
/-- Rows 323104 to 323111. -/
theorem rows068 : run test 323104 8 = true := by decide +kernel
/-- Rows 323112 to 323119. -/
theorem rows069 : run test 323112 8 = true := by decide +kernel
/-- Rows 323120 to 323127. -/
theorem rows070 : run test 323120 8 = true := by decide +kernel
/-- Rows 323128 to 323135. -/
theorem rows071 : run test 323128 8 = true := by decide +kernel
/-- Rows 323136 to 323143. -/
theorem rows072 : run test 323136 8 = true := by decide +kernel
/-- Rows 323144 to 323151. -/
theorem rows073 : run test 323144 8 = true := by decide +kernel
/-- Rows 323152 to 323159. -/
theorem rows074 : run test 323152 8 = true := by decide +kernel
/-- Rows 323160 to 323167. -/
theorem rows075 : run test 323160 8 = true := by decide +kernel
/-- Rows 323168 to 323175. -/
theorem rows076 : run test 323168 8 = true := by decide +kernel
/-- Rows 323176 to 323183. -/
theorem rows077 : run test 323176 8 = true := by decide +kernel
/-- Rows 323184 to 323191. -/
theorem rows078 : run test 323184 8 = true := by decide +kernel
/-- Rows 323192 to 323199. -/
theorem rows079 : run test 323192 8 = true := by decide +kernel
/-- Rows 323200 to 323207. -/
theorem rows080 : run test 323200 8 = true := by decide +kernel
/-- Rows 323208 to 323215. -/
theorem rows081 : run test 323208 8 = true := by decide +kernel
/-- Rows 323216 to 323223. -/
theorem rows082 : run test 323216 8 = true := by decide +kernel
/-- Rows 323224 to 323231. -/
theorem rows083 : run test 323224 8 = true := by decide +kernel
/-- Rows 323232 to 323239. -/
theorem rows084 : run test 323232 8 = true := by decide +kernel
/-- Rows 323240 to 323247. -/
theorem rows085 : run test 323240 8 = true := by decide +kernel
/-- Rows 323248 to 323255. -/
theorem rows086 : run test 323248 8 = true := by decide +kernel
/-- Rows 323256 to 323263. -/
theorem rows087 : run test 323256 8 = true := by decide +kernel
/-- Rows 323264 to 323271. -/
theorem rows088 : run test 323264 8 = true := by decide +kernel
/-- Rows 323272 to 323279. -/
theorem rows089 : run test 323272 8 = true := by decide +kernel
/-- Rows 323280 to 323287. -/
theorem rows090 : run test 323280 8 = true := by decide +kernel
/-- Rows 323288 to 323295. -/
theorem rows091 : run test 323288 8 = true := by decide +kernel
/-- Rows 323296 to 323303. -/
theorem rows092 : run test 323296 8 = true := by decide +kernel
/-- Rows 323304 to 323311. -/
theorem rows093 : run test 323304 8 = true := by decide +kernel
/-- Rows 323312 to 323319. -/
theorem rows094 : run test 323312 8 = true := by decide +kernel
/-- Rows 323320 to 323327. -/
theorem rows095 : run test 323320 8 = true := by decide +kernel
/-- Rows 323328 to 323335. -/
theorem rows096 : run test 323328 8 = true := by decide +kernel
/-- Rows 323336 to 323343. -/
theorem rows097 : run test 323336 8 = true := by decide +kernel
/-- Rows 323344 to 323351. -/
theorem rows098 : run test 323344 8 = true := by decide +kernel
/-- Rows 323352 to 323359. -/
theorem rows099 : run test 323352 8 = true := by decide +kernel
/-- Rows 323360 to 323367. -/
theorem rows100 : run test 323360 8 = true := by decide +kernel
/-- Rows 323368 to 323375. -/
theorem rows101 : run test 323368 8 = true := by decide +kernel
/-- Rows 323376 to 323383. -/
theorem rows102 : run test 323376 8 = true := by decide +kernel
/-- Rows 323384 to 323391. -/
theorem rows103 : run test 323384 8 = true := by decide +kernel
/-- Rows 323392 to 323399. -/
theorem rows104 : run test 323392 8 = true := by decide +kernel
/-- Rows 323400 to 323407. -/
theorem rows105 : run test 323400 8 = true := by decide +kernel
/-- Rows 323408 to 323415. -/
theorem rows106 : run test 323408 8 = true := by decide +kernel
/-- Rows 323416 to 323423. -/
theorem rows107 : run test 323416 8 = true := by decide +kernel
/-- Rows 323424 to 323431. -/
theorem rows108 : run test 323424 8 = true := by decide +kernel
/-- Rows 323432 to 323439. -/
theorem rows109 : run test 323432 8 = true := by decide +kernel
/-- Rows 323440 to 323447. -/
theorem rows110 : run test 323440 8 = true := by decide +kernel
/-- Rows 323448 to 323455. -/
theorem rows111 : run test 323448 8 = true := by decide +kernel
/-- Rows 323456 to 323463. -/
theorem rows112 : run test 323456 8 = true := by decide +kernel
/-- Rows 323464 to 323471. -/
theorem rows113 : run test 323464 8 = true := by decide +kernel
/-- Rows 323472 to 323479. -/
theorem rows114 : run test 323472 8 = true := by decide +kernel
/-- Rows 323480 to 323487. -/
theorem rows115 : run test 323480 8 = true := by decide +kernel
/-- Rows 323488 to 323495. -/
theorem rows116 : run test 323488 8 = true := by decide +kernel
/-- Rows 323496 to 323503. -/
theorem rows117 : run test 323496 8 = true := by decide +kernel
/-- Rows 323504 to 323511. -/
theorem rows118 : run test 323504 8 = true := by decide +kernel
/-- Rows 323512 to 323519. -/
theorem rows119 : run test 323512 8 = true := by decide +kernel
/-- Rows 323520 to 323527. -/
theorem rows120 : run test 323520 8 = true := by decide +kernel
/-- Rows 323528 to 323535. -/
theorem rows121 : run test 323528 8 = true := by decide +kernel
/-- Rows 323536 to 323543. -/
theorem rows122 : run test 323536 8 = true := by decide +kernel
/-- Rows 323544 to 323551. -/
theorem rows123 : run test 323544 8 = true := by decide +kernel
/-- Rows 323552 to 323559. -/
theorem rows124 : run test 323552 8 = true := by decide +kernel
/-- Rows 323560 to 323567. -/
theorem rows125 : run test 323560 8 = true := by decide +kernel
/-- Rows 323568 to 323575. -/
theorem rows126 : run test 323568 8 = true := by decide +kernel
/-- Rows 323576 to 323583. -/
theorem rows127 : run test 323576 8 = true := by decide +kernel

/-- Rows 322560 to 322687 pass. -/
theorem upto0016 : Upto test 322560 128 :=
  Upto.nil (p := test) (a := 322560) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 322560 to 322815 pass. -/
theorem upto0032 : Upto test 322560 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 322560 to 322943 pass. -/
theorem upto0048 : Upto test 322560 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 322560 to 323071 pass. -/
theorem upto0064 : Upto test 322560 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 322560 to 323199 pass. -/
theorem upto0080 : Upto test 322560 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 322560 to 323327 pass. -/
theorem upto0096 : Upto test 322560 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 322560 to 323455 pass. -/
theorem upto0112 : Upto test 322560 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 322560 to 323583 pass. -/
theorem rows : Upto test 322560 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part315

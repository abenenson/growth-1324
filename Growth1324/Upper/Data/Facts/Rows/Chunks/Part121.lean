import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part043
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part089
import Growth1324.Upper.Data.Rows.Outputs.Part090

/-! Rows 123904 to 124927 of the row test, window 121 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part121` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part121
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[303,304,408,476,477,481,482,483,484,485,486,487],[121],[37,38,51,59,
    60,61],[3395,3396,3397,3398,3399,3400,3401,3402,3403,3404,3405,3406,3407,3408,3409,3410,3411,3412,3413,5586,5587,
    5588,5589,5590,5591,5592,5593,5594,5595,5596,5597,5598,5599,5600,5601,5602,5603,5604,5605,6793,6794,6795,6796,
    6797,6798,6799,6800,6801,6802,6803,6804,6805,6806,6807,6808,6809,6810,6920,6927,6934,6977,6984,6991,6999,7006,
    7007,7008,7009,7010,7011,7012,7013,7014,7015,7016,7017,7018,7019,7020,7021,7022,7023,7024,7025,7026,7027,7028,
    7029,7030,7031,7032,7033,7034,7035],[60,61],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 481 (.fork 408 (.fork 304 (.fork 303 (.one 303 Edges.chunk00303) (.one 304
    Edges.chunk00304)) (.one 408 Edges.chunk00408)) (.fork 477 (.fork 476 (.one 476 Edges.chunk00476) (.one 477
    Edges.chunk00477)) (.one 481 Edges.chunk00481))) (.fork 484 (.fork 483 (.fork 482 (.one 482 Edges.chunk00482)
    (.one 483 Edges.chunk00483)) (.one 484 Edges.chunk00484)) (.fork 486 (.fork 485 (.one 485 Edges.chunk00485)
    (.one 486 Edges.chunk00486)) (.one 487 Edges.chunk00487))))
  gauge := ChunkTree.get (.one 121 Gauges.chunk00121)
  start := ChunkTree.get (.fork 51 (.fork 38 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 38
    OutputStarts.chunk00038)) (.one 51 OutputStarts.chunk00051)) (.fork 60 (.fork 59 (.one 59
    OutputStarts.chunk00059) (.one 60 OutputStarts.chunk00060)) (.one 61 OutputStarts.chunk00061)))
  out := ChunkTree.get (.fork 6800 (.fork 5590 (.fork 3406 (.fork 3400 (.fork 3397 (.fork 3396 (.fork 3395 (.one 3395
    Outputs.chunk03395) (.one 3396 Outputs.chunk03396)) (.one 3397 Outputs.chunk03397)) (.fork 3399 (.fork 3398
    (.one 3398 Outputs.chunk03398) (.one 3399 Outputs.chunk03399)) (.one 3400 Outputs.chunk03400))) (.fork 3403
    (.fork 3402 (.fork 3401 (.one 3401 Outputs.chunk03401) (.one 3402 Outputs.chunk03402)) (.one 3403
    Outputs.chunk03403)) (.fork 3405 (.fork 3404 (.one 3404 Outputs.chunk03404) (.one 3405 Outputs.chunk03405))
    (.one 3406 Outputs.chunk03406)))) (.fork 3412 (.fork 3409 (.fork 3408 (.fork 3407 (.one 3407 Outputs.chunk03407)
    (.one 3408 Outputs.chunk03408)) (.one 3409 Outputs.chunk03409)) (.fork 3411 (.fork 3410 (.one 3410
    Outputs.chunk03410) (.one 3411 Outputs.chunk03411)) (.one 3412 Outputs.chunk03412))) (.fork 5587 (.fork 5586
    (.fork 3413 (.one 3413 Outputs.chunk03413) (.one 5586 Outputs.chunk05586)) (.one 5587 Outputs.chunk05587))
    (.fork 5589 (.fork 5588 (.one 5588 Outputs.chunk05588) (.one 5589 Outputs.chunk05589)) (.one 5590
    Outputs.chunk05590))))) (.fork 5602 (.fork 5596 (.fork 5593 (.fork 5592 (.fork 5591 (.one 5591
    Outputs.chunk05591) (.one 5592 Outputs.chunk05592)) (.one 5593 Outputs.chunk05593)) (.fork 5595 (.fork 5594
    (.one 5594 Outputs.chunk05594) (.one 5595 Outputs.chunk05595)) (.one 5596 Outputs.chunk05596))) (.fork 5599
    (.fork 5598 (.fork 5597 (.one 5597 Outputs.chunk05597) (.one 5598 Outputs.chunk05598)) (.one 5599
    Outputs.chunk05599)) (.fork 5601 (.fork 5600 (.one 5600 Outputs.chunk05600) (.one 5601 Outputs.chunk05601))
    (.one 5602 Outputs.chunk05602)))) (.fork 6795 (.fork 5605 (.fork 5604 (.fork 5603 (.one 5603 Outputs.chunk05603)
    (.one 5604 Outputs.chunk05604)) (.one 5605 Outputs.chunk05605)) (.fork 6794 (.fork 6793 (.one 6793
    Outputs.chunk06793) (.one 6794 Outputs.chunk06794)) (.one 6795 Outputs.chunk06795))) (.fork 6798 (.fork 6797
    (.fork 6796 (.one 6796 Outputs.chunk06796) (.one 6797 Outputs.chunk06797)) (.one 6798 Outputs.chunk06798))
    (.fork 6799 (.one 6799 Outputs.chunk06799) (.one 6800 Outputs.chunk06800)))))) (.fork 7012 (.fork 6927
    (.fork 6806 (.fork 6803 (.fork 6802 (.fork 6801 (.one 6801 Outputs.chunk06801) (.one 6802 Outputs.chunk06802))
    (.one 6803 Outputs.chunk06803)) (.fork 6805 (.fork 6804 (.one 6804 Outputs.chunk06804) (.one 6805
    Outputs.chunk06805)) (.one 6806 Outputs.chunk06806))) (.fork 6809 (.fork 6808 (.fork 6807 (.one 6807
    Outputs.chunk06807) (.one 6808 Outputs.chunk06808)) (.one 6809 Outputs.chunk06809)) (.fork 6920 (.fork 6810
    (.one 6810 Outputs.chunk06810) (.one 6920 Outputs.chunk06920)) (.one 6927 Outputs.chunk06927)))) (.fork 7006
    (.fork 6984 (.fork 6977 (.fork 6934 (.one 6934 Outputs.chunk06934) (.one 6977 Outputs.chunk06977)) (.one 6984
    Outputs.chunk06984)) (.fork 6999 (.fork 6991 (.one 6991 Outputs.chunk06991) (.one 6999 Outputs.chunk06999))
    (.one 7006 Outputs.chunk07006))) (.fork 7009 (.fork 7008 (.fork 7007 (.one 7007 Outputs.chunk07007) (.one 7008
    Outputs.chunk07008)) (.one 7009 Outputs.chunk07009)) (.fork 7011 (.fork 7010 (.one 7010 Outputs.chunk07010)
    (.one 7011 Outputs.chunk07011)) (.one 7012 Outputs.chunk07012))))) (.fork 7024 (.fork 7018 (.fork 7015
    (.fork 7014 (.fork 7013 (.one 7013 Outputs.chunk07013) (.one 7014 Outputs.chunk07014)) (.one 7015
    Outputs.chunk07015)) (.fork 7017 (.fork 7016 (.one 7016 Outputs.chunk07016) (.one 7017 Outputs.chunk07017))
    (.one 7018 Outputs.chunk07018))) (.fork 7021 (.fork 7020 (.fork 7019 (.one 7019 Outputs.chunk07019) (.one 7020
    Outputs.chunk07020)) (.one 7021 Outputs.chunk07021)) (.fork 7023 (.fork 7022 (.one 7022 Outputs.chunk07022)
    (.one 7023 Outputs.chunk07023)) (.one 7024 Outputs.chunk07024)))) (.fork 7030 (.fork 7027 (.fork 7026 (.fork 7025
    (.one 7025 Outputs.chunk07025) (.one 7026 Outputs.chunk07026)) (.one 7027 Outputs.chunk07027)) (.fork 7029
    (.fork 7028 (.one 7028 Outputs.chunk07028) (.one 7029 Outputs.chunk07029)) (.one 7030 Outputs.chunk07030)))
    (.fork 7033 (.fork 7032 (.fork 7031 (.one 7031 Outputs.chunk07031) (.one 7032 Outputs.chunk07032)) (.one 7033
    Outputs.chunk07033)) (.fork 7034 (.one 7034 Outputs.chunk07034) (.one 7035 Outputs.chunk07035)))))))
  cstart := ChunkTree.get (.fork 60 (.one 60 CopyStarts.chunk00060) (.one 61 CopyStarts.chunk00061))
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 123904 to 123911. -/
theorem rows000 : run test 123904 8 = true := by decide +kernel
/-- Rows 123912 to 123919. -/
theorem rows001 : run test 123912 8 = true := by decide +kernel
/-- Rows 123920 to 123927. -/
theorem rows002 : run test 123920 8 = true := by decide +kernel
/-- Rows 123928 to 123935. -/
theorem rows003 : run test 123928 8 = true := by decide +kernel
/-- Rows 123936 to 123943. -/
theorem rows004 : run test 123936 8 = true := by decide +kernel
/-- Rows 123944 to 123951. -/
theorem rows005 : run test 123944 8 = true := by decide +kernel
/-- Rows 123952 to 123959. -/
theorem rows006 : run test 123952 8 = true := by decide +kernel
/-- Rows 123960 to 123967. -/
theorem rows007 : run test 123960 8 = true := by decide +kernel
/-- Rows 123968 to 123975. -/
theorem rows008 : run test 123968 8 = true := by decide +kernel
/-- Rows 123976 to 123983. -/
theorem rows009 : run test 123976 8 = true := by decide +kernel
/-- Rows 123984 to 123991. -/
theorem rows010 : run test 123984 8 = true := by decide +kernel
/-- Rows 123992 to 123999. -/
theorem rows011 : run test 123992 8 = true := by decide +kernel
/-- Rows 124000 to 124007. -/
theorem rows012 : run test 124000 8 = true := by decide +kernel
/-- Rows 124008 to 124015. -/
theorem rows013 : run test 124008 8 = true := by decide +kernel
/-- Rows 124016 to 124023. -/
theorem rows014 : run test 124016 8 = true := by decide +kernel
/-- Rows 124024 to 124031. -/
theorem rows015 : run test 124024 8 = true := by decide +kernel
/-- Rows 124032 to 124039. -/
theorem rows016 : run test 124032 8 = true := by decide +kernel
/-- Rows 124040 to 124047. -/
theorem rows017 : run test 124040 8 = true := by decide +kernel
/-- Rows 124048 to 124055. -/
theorem rows018 : run test 124048 8 = true := by decide +kernel
/-- Rows 124056 to 124063. -/
theorem rows019 : run test 124056 8 = true := by decide +kernel
/-- Rows 124064 to 124071. -/
theorem rows020 : run test 124064 8 = true := by decide +kernel
/-- Rows 124072 to 124079. -/
theorem rows021 : run test 124072 8 = true := by decide +kernel
/-- Rows 124080 to 124087. -/
theorem rows022 : run test 124080 8 = true := by decide +kernel
/-- Rows 124088 to 124095. -/
theorem rows023 : run test 124088 8 = true := by decide +kernel
/-- Rows 124096 to 124103. -/
theorem rows024 : run test 124096 8 = true := by decide +kernel
/-- Rows 124104 to 124111. -/
theorem rows025 : run test 124104 8 = true := by decide +kernel
/-- Rows 124112 to 124119. -/
theorem rows026 : run test 124112 8 = true := by decide +kernel
/-- Rows 124120 to 124127. -/
theorem rows027 : run test 124120 8 = true := by decide +kernel
/-- Rows 124128 to 124135. -/
theorem rows028 : run test 124128 8 = true := by decide +kernel
/-- Rows 124136 to 124143. -/
theorem rows029 : run test 124136 8 = true := by decide +kernel
/-- Rows 124144 to 124151. -/
theorem rows030 : run test 124144 8 = true := by decide +kernel
/-- Rows 124152 to 124159. -/
theorem rows031 : run test 124152 8 = true := by decide +kernel
/-- Rows 124160 to 124167. -/
theorem rows032 : run test 124160 8 = true := by decide +kernel
/-- Rows 124168 to 124175. -/
theorem rows033 : run test 124168 8 = true := by decide +kernel
/-- Rows 124176 to 124183. -/
theorem rows034 : run test 124176 8 = true := by decide +kernel
/-- Rows 124184 to 124191. -/
theorem rows035 : run test 124184 8 = true := by decide +kernel
/-- Rows 124192 to 124199. -/
theorem rows036 : run test 124192 8 = true := by decide +kernel
/-- Rows 124200 to 124207. -/
theorem rows037 : run test 124200 8 = true := by decide +kernel
/-- Rows 124208 to 124215. -/
theorem rows038 : run test 124208 8 = true := by decide +kernel
/-- Rows 124216 to 124223. -/
theorem rows039 : run test 124216 8 = true := by decide +kernel
/-- Rows 124224 to 124231. -/
theorem rows040 : run test 124224 8 = true := by decide +kernel
/-- Rows 124232 to 124239. -/
theorem rows041 : run test 124232 8 = true := by decide +kernel
/-- Rows 124240 to 124247. -/
theorem rows042 : run test 124240 8 = true := by decide +kernel
/-- Rows 124248 to 124255. -/
theorem rows043 : run test 124248 8 = true := by decide +kernel
/-- Rows 124256 to 124263. -/
theorem rows044 : run test 124256 8 = true := by decide +kernel
/-- Rows 124264 to 124271. -/
theorem rows045 : run test 124264 8 = true := by decide +kernel
/-- Rows 124272 to 124279. -/
theorem rows046 : run test 124272 8 = true := by decide +kernel
/-- Rows 124280 to 124287. -/
theorem rows047 : run test 124280 8 = true := by decide +kernel
/-- Rows 124288 to 124295. -/
theorem rows048 : run test 124288 8 = true := by decide +kernel
/-- Rows 124296 to 124303. -/
theorem rows049 : run test 124296 8 = true := by decide +kernel
/-- Rows 124304 to 124311. -/
theorem rows050 : run test 124304 8 = true := by decide +kernel
/-- Rows 124312 to 124319. -/
theorem rows051 : run test 124312 8 = true := by decide +kernel
/-- Rows 124320 to 124327. -/
theorem rows052 : run test 124320 8 = true := by decide +kernel
/-- Rows 124328 to 124335. -/
theorem rows053 : run test 124328 8 = true := by decide +kernel
/-- Rows 124336 to 124343. -/
theorem rows054 : run test 124336 8 = true := by decide +kernel
/-- Rows 124344 to 124351. -/
theorem rows055 : run test 124344 8 = true := by decide +kernel
/-- Rows 124352 to 124359. -/
theorem rows056 : run test 124352 8 = true := by decide +kernel
/-- Rows 124360 to 124367. -/
theorem rows057 : run test 124360 8 = true := by decide +kernel
/-- Rows 124368 to 124375. -/
theorem rows058 : run test 124368 8 = true := by decide +kernel
/-- Rows 124376 to 124383. -/
theorem rows059 : run test 124376 8 = true := by decide +kernel
/-- Rows 124384 to 124391. -/
theorem rows060 : run test 124384 8 = true := by decide +kernel
/-- Rows 124392 to 124399. -/
theorem rows061 : run test 124392 8 = true := by decide +kernel
/-- Rows 124400 to 124407. -/
theorem rows062 : run test 124400 8 = true := by decide +kernel
/-- Rows 124408 to 124415. -/
theorem rows063 : run test 124408 8 = true := by decide +kernel
/-- Rows 124416 to 124423. -/
theorem rows064 : run test 124416 8 = true := by decide +kernel
/-- Rows 124424 to 124431. -/
theorem rows065 : run test 124424 8 = true := by decide +kernel
/-- Rows 124432 to 124439. -/
theorem rows066 : run test 124432 8 = true := by decide +kernel
/-- Rows 124440 to 124447. -/
theorem rows067 : run test 124440 8 = true := by decide +kernel
/-- Rows 124448 to 124455. -/
theorem rows068 : run test 124448 8 = true := by decide +kernel
/-- Rows 124456 to 124463. -/
theorem rows069 : run test 124456 8 = true := by decide +kernel
/-- Rows 124464 to 124471. -/
theorem rows070 : run test 124464 8 = true := by decide +kernel
/-- Rows 124472 to 124479. -/
theorem rows071 : run test 124472 8 = true := by decide +kernel
/-- Rows 124480 to 124487. -/
theorem rows072 : run test 124480 8 = true := by decide +kernel
/-- Rows 124488 to 124495. -/
theorem rows073 : run test 124488 8 = true := by decide +kernel
/-- Rows 124496 to 124503. -/
theorem rows074 : run test 124496 8 = true := by decide +kernel
/-- Rows 124504 to 124511. -/
theorem rows075 : run test 124504 8 = true := by decide +kernel
/-- Rows 124512 to 124519. -/
theorem rows076 : run test 124512 8 = true := by decide +kernel
/-- Rows 124520 to 124527. -/
theorem rows077 : run test 124520 8 = true := by decide +kernel
/-- Rows 124528 to 124535. -/
theorem rows078 : run test 124528 8 = true := by decide +kernel
/-- Rows 124536 to 124543. -/
theorem rows079 : run test 124536 8 = true := by decide +kernel
/-- Rows 124544 to 124551. -/
theorem rows080 : run test 124544 8 = true := by decide +kernel
/-- Rows 124552 to 124559. -/
theorem rows081 : run test 124552 8 = true := by decide +kernel
/-- Rows 124560 to 124567. -/
theorem rows082 : run test 124560 8 = true := by decide +kernel
/-- Rows 124568 to 124575. -/
theorem rows083 : run test 124568 8 = true := by decide +kernel
/-- Rows 124576 to 124583. -/
theorem rows084 : run test 124576 8 = true := by decide +kernel
/-- Rows 124584 to 124591. -/
theorem rows085 : run test 124584 8 = true := by decide +kernel
/-- Rows 124592 to 124599. -/
theorem rows086 : run test 124592 8 = true := by decide +kernel
/-- Rows 124600 to 124607. -/
theorem rows087 : run test 124600 8 = true := by decide +kernel
/-- Rows 124608 to 124615. -/
theorem rows088 : run test 124608 8 = true := by decide +kernel
/-- Rows 124616 to 124623. -/
theorem rows089 : run test 124616 8 = true := by decide +kernel
/-- Rows 124624 to 124631. -/
theorem rows090 : run test 124624 8 = true := by decide +kernel
/-- Rows 124632 to 124639. -/
theorem rows091 : run test 124632 8 = true := by decide +kernel
/-- Rows 124640 to 124647. -/
theorem rows092 : run test 124640 8 = true := by decide +kernel
/-- Rows 124648 to 124655. -/
theorem rows093 : run test 124648 8 = true := by decide +kernel
/-- Rows 124656 to 124663. -/
theorem rows094 : run test 124656 8 = true := by decide +kernel
/-- Rows 124664 to 124671. -/
theorem rows095 : run test 124664 8 = true := by decide +kernel
/-- Rows 124672 to 124679. -/
theorem rows096 : run test 124672 8 = true := by decide +kernel
/-- Rows 124680 to 124687. -/
theorem rows097 : run test 124680 8 = true := by decide +kernel
/-- Rows 124688 to 124695. -/
theorem rows098 : run test 124688 8 = true := by decide +kernel
/-- Rows 124696 to 124703. -/
theorem rows099 : run test 124696 8 = true := by decide +kernel
/-- Rows 124704 to 124711. -/
theorem rows100 : run test 124704 8 = true := by decide +kernel
/-- Rows 124712 to 124719. -/
theorem rows101 : run test 124712 8 = true := by decide +kernel
/-- Rows 124720 to 124727. -/
theorem rows102 : run test 124720 8 = true := by decide +kernel
/-- Rows 124728 to 124735. -/
theorem rows103 : run test 124728 8 = true := by decide +kernel
/-- Rows 124736 to 124743. -/
theorem rows104 : run test 124736 8 = true := by decide +kernel
/-- Rows 124744 to 124751. -/
theorem rows105 : run test 124744 8 = true := by decide +kernel
/-- Rows 124752 to 124759. -/
theorem rows106 : run test 124752 8 = true := by decide +kernel
/-- Rows 124760 to 124767. -/
theorem rows107 : run test 124760 8 = true := by decide +kernel
/-- Rows 124768 to 124775. -/
theorem rows108 : run test 124768 8 = true := by decide +kernel
/-- Rows 124776 to 124783. -/
theorem rows109 : run test 124776 8 = true := by decide +kernel
/-- Rows 124784 to 124791. -/
theorem rows110 : run test 124784 8 = true := by decide +kernel
/-- Rows 124792 to 124799. -/
theorem rows111 : run test 124792 8 = true := by decide +kernel
/-- Rows 124800 to 124807. -/
theorem rows112 : run test 124800 8 = true := by decide +kernel
/-- Rows 124808 to 124815. -/
theorem rows113 : run test 124808 8 = true := by decide +kernel
/-- Rows 124816 to 124823. -/
theorem rows114 : run test 124816 8 = true := by decide +kernel
/-- Rows 124824 to 124831. -/
theorem rows115 : run test 124824 8 = true := by decide +kernel
/-- Rows 124832 to 124839. -/
theorem rows116 : run test 124832 8 = true := by decide +kernel
/-- Rows 124840 to 124847. -/
theorem rows117 : run test 124840 8 = true := by decide +kernel
/-- Rows 124848 to 124855. -/
theorem rows118 : run test 124848 8 = true := by decide +kernel
/-- Rows 124856 to 124863. -/
theorem rows119 : run test 124856 8 = true := by decide +kernel
/-- Rows 124864 to 124871. -/
theorem rows120 : run test 124864 8 = true := by decide +kernel
/-- Rows 124872 to 124879. -/
theorem rows121 : run test 124872 8 = true := by decide +kernel
/-- Rows 124880 to 124887. -/
theorem rows122 : run test 124880 8 = true := by decide +kernel
/-- Rows 124888 to 124895. -/
theorem rows123 : run test 124888 8 = true := by decide +kernel
/-- Rows 124896 to 124903. -/
theorem rows124 : run test 124896 8 = true := by decide +kernel
/-- Rows 124904 to 124911. -/
theorem rows125 : run test 124904 8 = true := by decide +kernel
/-- Rows 124912 to 124919. -/
theorem rows126 : run test 124912 8 = true := by decide +kernel
/-- Rows 124920 to 124927. -/
theorem rows127 : run test 124920 8 = true := by decide +kernel

/-- Rows 123904 to 124031 pass. -/
theorem upto0016 : Upto test 123904 128 :=
  Upto.nil (p := test) (a := 123904) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 123904 to 124159 pass. -/
theorem upto0032 : Upto test 123904 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 123904 to 124287 pass. -/
theorem upto0048 : Upto test 123904 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 123904 to 124415 pass. -/
theorem upto0064 : Upto test 123904 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 123904 to 124543 pass. -/
theorem upto0080 : Upto test 123904 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 123904 to 124671 pass. -/
theorem upto0096 : Upto test 123904 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 123904 to 124799 pass. -/
theorem upto0112 : Upto test 123904 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 123904 to 124927 pass. -/
theorem rows : Upto test 123904 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part121

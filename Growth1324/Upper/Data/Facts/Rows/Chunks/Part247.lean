import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part159
import Growth1324.Upper.Data.Rows.Outputs.Part160

/-! Rows 252928 to 253951 of the row test, window 247 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part247` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part247
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[479,498,769,776,914,921,922,987,988,989,990,991],[247],[59,62,96,97,
    114,115,123,124],[6856,6857,6858,6859,6860,7130,7131,7132,7133,7134,7135,7136,7138,7139,7140,7141,7142,7143,7144,
    7145,10417,10418,10419,10420,10421,10466,10467,10468,10469,10470,10471,10472,10473,10474,10475,10476,10477,10478,
    10479,10480,11885,11886,11887,11932,11933,11934,11935,11936,11937,11938,11940,11941,11942,11943,11944,11945,12475,
    12476,12477,12478,12479,12480,12481,12482,12483,12484,12485,12486,12487,12488,12489,12490,12491,12492,12493,12494,
    12495,12496,12497,12498,12499],[59,62,97,114,115,123,124],[554,558,559,739,814,816],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 921 (.fork 769 (.fork 498 (.fork 479 (.one 479 Edges.chunk00479) (.one 498
    Edges.chunk00498)) (.one 769 Edges.chunk00769)) (.fork 914 (.fork 776 (.one 776 Edges.chunk00776) (.one 914
    Edges.chunk00914)) (.one 921 Edges.chunk00921))) (.fork 988 (.fork 987 (.fork 922 (.one 922 Edges.chunk00922)
    (.one 987 Edges.chunk00987)) (.one 988 Edges.chunk00988)) (.fork 990 (.fork 989 (.one 989 Edges.chunk00989)
    (.one 990 Edges.chunk00990)) (.one 991 Edges.chunk00991))))
  gauge := ChunkTree.get (.one 247 Gauges.chunk00247)
  start := ChunkTree.get (.fork 97 (.fork 62 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 62
    OutputStarts.chunk00062)) (.fork 96 (.one 96 OutputStarts.chunk00096) (.one 97 OutputStarts.chunk00097)))
    (.fork 115 (.fork 114 (.one 114 OutputStarts.chunk00114) (.one 115 OutputStarts.chunk00115)) (.fork 123 (.one 123
    OutputStarts.chunk00123) (.one 124 OutputStarts.chunk00124))))
  out := ChunkTree.get (.fork 11885 (.fork 10417 (.fork 7135 (.fork 7130 (.fork 6858 (.fork 6857 (.fork 6856
    (.one 6856 Outputs.chunk06856) (.one 6857 Outputs.chunk06857)) (.one 6858 Outputs.chunk06858)) (.fork 6860
    (.fork 6859 (.one 6859 Outputs.chunk06859) (.one 6860 Outputs.chunk06860)) (.one 7130 Outputs.chunk07130)))
    (.fork 7133 (.fork 7132 (.fork 7131 (.one 7131 Outputs.chunk07131) (.one 7132 Outputs.chunk07132)) (.one 7133
    Outputs.chunk07133)) (.fork 7134 (.one 7134 Outputs.chunk07134) (.one 7135 Outputs.chunk07135)))) (.fork 7141
    (.fork 7139 (.fork 7138 (.fork 7136 (.one 7136 Outputs.chunk07136) (.one 7138 Outputs.chunk07138)) (.one 7139
    Outputs.chunk07139)) (.fork 7140 (.one 7140 Outputs.chunk07140) (.one 7141 Outputs.chunk07141))) (.fork 7144
    (.fork 7143 (.fork 7142 (.one 7142 Outputs.chunk07142) (.one 7143 Outputs.chunk07143)) (.one 7144
    Outputs.chunk07144)) (.fork 7145 (.one 7145 Outputs.chunk07145) (.one 10417 Outputs.chunk10417))))) (.fork 10471
    (.fork 10466 (.fork 10420 (.fork 10419 (.fork 10418 (.one 10418 Outputs.chunk10418) (.one 10419
    Outputs.chunk10419)) (.one 10420 Outputs.chunk10420)) (.fork 10421 (.one 10421 Outputs.chunk10421) (.one 10466
    Outputs.chunk10466))) (.fork 10469 (.fork 10468 (.fork 10467 (.one 10467 Outputs.chunk10467) (.one 10468
    Outputs.chunk10468)) (.one 10469 Outputs.chunk10469)) (.fork 10470 (.one 10470 Outputs.chunk10470) (.one 10471
    Outputs.chunk10471)))) (.fork 10476 (.fork 10474 (.fork 10473 (.fork 10472 (.one 10472 Outputs.chunk10472)
    (.one 10473 Outputs.chunk10473)) (.one 10474 Outputs.chunk10474)) (.fork 10475 (.one 10475 Outputs.chunk10475)
    (.one 10476 Outputs.chunk10476))) (.fork 10479 (.fork 10478 (.fork 10477 (.one 10477 Outputs.chunk10477)
    (.one 10478 Outputs.chunk10478)) (.one 10479 Outputs.chunk10479)) (.fork 10480 (.one 10480 Outputs.chunk10480)
    (.one 11885 Outputs.chunk11885)))))) (.fork 12479 (.fork 11940 (.fork 11934 (.fork 11932 (.fork 11887
    (.fork 11886 (.one 11886 Outputs.chunk11886) (.one 11887 Outputs.chunk11887)) (.one 11932 Outputs.chunk11932))
    (.fork 11933 (.one 11933 Outputs.chunk11933) (.one 11934 Outputs.chunk11934))) (.fork 11937 (.fork 11936
    (.fork 11935 (.one 11935 Outputs.chunk11935) (.one 11936 Outputs.chunk11936)) (.one 11937 Outputs.chunk11937))
    (.fork 11938 (.one 11938 Outputs.chunk11938) (.one 11940 Outputs.chunk11940)))) (.fork 11945 (.fork 11943
    (.fork 11942 (.fork 11941 (.one 11941 Outputs.chunk11941) (.one 11942 Outputs.chunk11942)) (.one 11943
    Outputs.chunk11943)) (.fork 11944 (.one 11944 Outputs.chunk11944) (.one 11945 Outputs.chunk11945))) (.fork 12477
    (.fork 12476 (.fork 12475 (.one 12475 Outputs.chunk12475) (.one 12476 Outputs.chunk12476)) (.one 12477
    Outputs.chunk12477)) (.fork 12478 (.one 12478 Outputs.chunk12478) (.one 12479 Outputs.chunk12479)))))
    (.fork 12489 (.fork 12484 (.fork 12482 (.fork 12481 (.fork 12480 (.one 12480 Outputs.chunk12480) (.one 12481
    Outputs.chunk12481)) (.one 12482 Outputs.chunk12482)) (.fork 12483 (.one 12483 Outputs.chunk12483) (.one 12484
    Outputs.chunk12484))) (.fork 12487 (.fork 12486 (.fork 12485 (.one 12485 Outputs.chunk12485) (.one 12486
    Outputs.chunk12486)) (.one 12487 Outputs.chunk12487)) (.fork 12488 (.one 12488 Outputs.chunk12488) (.one 12489
    Outputs.chunk12489)))) (.fork 12494 (.fork 12492 (.fork 12491 (.fork 12490 (.one 12490 Outputs.chunk12490)
    (.one 12491 Outputs.chunk12491)) (.one 12492 Outputs.chunk12492)) (.fork 12493 (.one 12493 Outputs.chunk12493)
    (.one 12494 Outputs.chunk12494))) (.fork 12497 (.fork 12496 (.fork 12495 (.one 12495 Outputs.chunk12495)
    (.one 12496 Outputs.chunk12496)) (.one 12497 Outputs.chunk12497)) (.fork 12498 (.one 12498 Outputs.chunk12498)
    (.one 12499 Outputs.chunk12499)))))))
  cstart := ChunkTree.get (.fork 114 (.fork 62 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 62
    CopyStarts.chunk00062)) (.fork 97 (.one 97 CopyStarts.chunk00097) (.one 114 CopyStarts.chunk00114))) (.fork 123
    (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 123 CopyStarts.chunk00123)) (.one 124 CopyStarts.chunk00124)))
  copy := ChunkTree.get (.fork 559 (.fork 558 (.fork 554 (.one 554 Copies.chunk00554) (.one 558 Copies.chunk00558))
    (.one 559 Copies.chunk00559)) (.fork 814 (.fork 739 (.one 739 Copies.chunk00739) (.one 814 Copies.chunk00814))
    (.one 816 Copies.chunk00816)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 252928 to 252935. -/
theorem rows000 : run test 252928 8 = true := by decide +kernel
/-- Rows 252936 to 252943. -/
theorem rows001 : run test 252936 8 = true := by decide +kernel
/-- Rows 252944 to 252951. -/
theorem rows002 : run test 252944 8 = true := by decide +kernel
/-- Rows 252952 to 252959. -/
theorem rows003 : run test 252952 8 = true := by decide +kernel
/-- Rows 252960 to 252967. -/
theorem rows004 : run test 252960 8 = true := by decide +kernel
/-- Rows 252968 to 252975. -/
theorem rows005 : run test 252968 8 = true := by decide +kernel
/-- Rows 252976 to 252983. -/
theorem rows006 : run test 252976 8 = true := by decide +kernel
/-- Rows 252984 to 252991. -/
theorem rows007 : run test 252984 8 = true := by decide +kernel
/-- Rows 252992 to 252999. -/
theorem rows008 : run test 252992 8 = true := by decide +kernel
/-- Rows 253000 to 253007. -/
theorem rows009 : run test 253000 8 = true := by decide +kernel
/-- Rows 253008 to 253015. -/
theorem rows010 : run test 253008 8 = true := by decide +kernel
/-- Rows 253016 to 253023. -/
theorem rows011 : run test 253016 8 = true := by decide +kernel
/-- Rows 253024 to 253031. -/
theorem rows012 : run test 253024 8 = true := by decide +kernel
/-- Rows 253032 to 253039. -/
theorem rows013 : run test 253032 8 = true := by decide +kernel
/-- Rows 253040 to 253047. -/
theorem rows014 : run test 253040 8 = true := by decide +kernel
/-- Rows 253048 to 253055. -/
theorem rows015 : run test 253048 8 = true := by decide +kernel
/-- Rows 253056 to 253063. -/
theorem rows016 : run test 253056 8 = true := by decide +kernel
/-- Rows 253064 to 253071. -/
theorem rows017 : run test 253064 8 = true := by decide +kernel
/-- Rows 253072 to 253079. -/
theorem rows018 : run test 253072 8 = true := by decide +kernel
/-- Rows 253080 to 253087. -/
theorem rows019 : run test 253080 8 = true := by decide +kernel
/-- Rows 253088 to 253095. -/
theorem rows020 : run test 253088 8 = true := by decide +kernel
/-- Rows 253096 to 253103. -/
theorem rows021 : run test 253096 8 = true := by decide +kernel
/-- Rows 253104 to 253111. -/
theorem rows022 : run test 253104 8 = true := by decide +kernel
/-- Rows 253112 to 253119. -/
theorem rows023 : run test 253112 8 = true := by decide +kernel
/-- Rows 253120 to 253127. -/
theorem rows024 : run test 253120 8 = true := by decide +kernel
/-- Rows 253128 to 253135. -/
theorem rows025 : run test 253128 8 = true := by decide +kernel
/-- Rows 253136 to 253143. -/
theorem rows026 : run test 253136 8 = true := by decide +kernel
/-- Rows 253144 to 253151. -/
theorem rows027 : run test 253144 8 = true := by decide +kernel
/-- Rows 253152 to 253159. -/
theorem rows028 : run test 253152 8 = true := by decide +kernel
/-- Rows 253160 to 253167. -/
theorem rows029 : run test 253160 8 = true := by decide +kernel
/-- Rows 253168 to 253175. -/
theorem rows030 : run test 253168 8 = true := by decide +kernel
/-- Rows 253176 to 253183. -/
theorem rows031 : run test 253176 8 = true := by decide +kernel
/-- Rows 253184 to 253191. -/
theorem rows032 : run test 253184 8 = true := by decide +kernel
/-- Rows 253192 to 253199. -/
theorem rows033 : run test 253192 8 = true := by decide +kernel
/-- Rows 253200 to 253207. -/
theorem rows034 : run test 253200 8 = true := by decide +kernel
/-- Rows 253208 to 253215. -/
theorem rows035 : run test 253208 8 = true := by decide +kernel
/-- Rows 253216 to 253223. -/
theorem rows036 : run test 253216 8 = true := by decide +kernel
/-- Rows 253224 to 253231. -/
theorem rows037 : run test 253224 8 = true := by decide +kernel
/-- Rows 253232 to 253239. -/
theorem rows038 : run test 253232 8 = true := by decide +kernel
/-- Rows 253240 to 253247. -/
theorem rows039 : run test 253240 8 = true := by decide +kernel
/-- Rows 253248 to 253255. -/
theorem rows040 : run test 253248 8 = true := by decide +kernel
/-- Rows 253256 to 253263. -/
theorem rows041 : run test 253256 8 = true := by decide +kernel
/-- Rows 253264 to 253271. -/
theorem rows042 : run test 253264 8 = true := by decide +kernel
/-- Rows 253272 to 253279. -/
theorem rows043 : run test 253272 8 = true := by decide +kernel
/-- Rows 253280 to 253287. -/
theorem rows044 : run test 253280 8 = true := by decide +kernel
/-- Rows 253288 to 253295. -/
theorem rows045 : run test 253288 8 = true := by decide +kernel
/-- Rows 253296 to 253303. -/
theorem rows046 : run test 253296 8 = true := by decide +kernel
/-- Rows 253304 to 253311. -/
theorem rows047 : run test 253304 8 = true := by decide +kernel
/-- Rows 253312 to 253319. -/
theorem rows048 : run test 253312 8 = true := by decide +kernel
/-- Rows 253320 to 253327. -/
theorem rows049 : run test 253320 8 = true := by decide +kernel
/-- Rows 253328 to 253335. -/
theorem rows050 : run test 253328 8 = true := by decide +kernel
/-- Rows 253336 to 253343. -/
theorem rows051 : run test 253336 8 = true := by decide +kernel
/-- Rows 253344 to 253351. -/
theorem rows052 : run test 253344 8 = true := by decide +kernel
/-- Rows 253352 to 253359. -/
theorem rows053 : run test 253352 8 = true := by decide +kernel
/-- Rows 253360 to 253367. -/
theorem rows054 : run test 253360 8 = true := by decide +kernel
/-- Rows 253368 to 253375. -/
theorem rows055 : run test 253368 8 = true := by decide +kernel
/-- Rows 253376 to 253383. -/
theorem rows056 : run test 253376 8 = true := by decide +kernel
/-- Rows 253384 to 253391. -/
theorem rows057 : run test 253384 8 = true := by decide +kernel
/-- Rows 253392 to 253399. -/
theorem rows058 : run test 253392 8 = true := by decide +kernel
/-- Rows 253400 to 253407. -/
theorem rows059 : run test 253400 8 = true := by decide +kernel
/-- Rows 253408 to 253415. -/
theorem rows060 : run test 253408 8 = true := by decide +kernel
/-- Rows 253416 to 253423. -/
theorem rows061 : run test 253416 8 = true := by decide +kernel
/-- Rows 253424 to 253431. -/
theorem rows062 : run test 253424 8 = true := by decide +kernel
/-- Rows 253432 to 253439. -/
theorem rows063 : run test 253432 8 = true := by decide +kernel
/-- Rows 253440 to 253447. -/
theorem rows064 : run test 253440 8 = true := by decide +kernel
/-- Rows 253448 to 253455. -/
theorem rows065 : run test 253448 8 = true := by decide +kernel
/-- Rows 253456 to 253463. -/
theorem rows066 : run test 253456 8 = true := by decide +kernel
/-- Rows 253464 to 253471. -/
theorem rows067 : run test 253464 8 = true := by decide +kernel
/-- Rows 253472 to 253479. -/
theorem rows068 : run test 253472 8 = true := by decide +kernel
/-- Rows 253480 to 253487. -/
theorem rows069 : run test 253480 8 = true := by decide +kernel
/-- Rows 253488 to 253495. -/
theorem rows070 : run test 253488 8 = true := by decide +kernel
/-- Rows 253496 to 253503. -/
theorem rows071 : run test 253496 8 = true := by decide +kernel
/-- Rows 253504 to 253511. -/
theorem rows072 : run test 253504 8 = true := by decide +kernel
/-- Rows 253512 to 253519. -/
theorem rows073 : run test 253512 8 = true := by decide +kernel
/-- Rows 253520 to 253527. -/
theorem rows074 : run test 253520 8 = true := by decide +kernel
/-- Rows 253528 to 253535. -/
theorem rows075 : run test 253528 8 = true := by decide +kernel
/-- Rows 253536 to 253543. -/
theorem rows076 : run test 253536 8 = true := by decide +kernel
/-- Rows 253544 to 253551. -/
theorem rows077 : run test 253544 8 = true := by decide +kernel
/-- Rows 253552 to 253559. -/
theorem rows078 : run test 253552 8 = true := by decide +kernel
/-- Rows 253560 to 253567. -/
theorem rows079 : run test 253560 8 = true := by decide +kernel
/-- Rows 253568 to 253575. -/
theorem rows080 : run test 253568 8 = true := by decide +kernel
/-- Rows 253576 to 253583. -/
theorem rows081 : run test 253576 8 = true := by decide +kernel
/-- Rows 253584 to 253591. -/
theorem rows082 : run test 253584 8 = true := by decide +kernel
/-- Rows 253592 to 253599. -/
theorem rows083 : run test 253592 8 = true := by decide +kernel
/-- Rows 253600 to 253607. -/
theorem rows084 : run test 253600 8 = true := by decide +kernel
/-- Rows 253608 to 253615. -/
theorem rows085 : run test 253608 8 = true := by decide +kernel
/-- Rows 253616 to 253623. -/
theorem rows086 : run test 253616 8 = true := by decide +kernel
/-- Rows 253624 to 253631. -/
theorem rows087 : run test 253624 8 = true := by decide +kernel
/-- Rows 253632 to 253639. -/
theorem rows088 : run test 253632 8 = true := by decide +kernel
/-- Rows 253640 to 253647. -/
theorem rows089 : run test 253640 8 = true := by decide +kernel
/-- Rows 253648 to 253655. -/
theorem rows090 : run test 253648 8 = true := by decide +kernel
/-- Rows 253656 to 253663. -/
theorem rows091 : run test 253656 8 = true := by decide +kernel
/-- Rows 253664 to 253671. -/
theorem rows092 : run test 253664 8 = true := by decide +kernel
/-- Rows 253672 to 253679. -/
theorem rows093 : run test 253672 8 = true := by decide +kernel
/-- Rows 253680 to 253687. -/
theorem rows094 : run test 253680 8 = true := by decide +kernel
/-- Rows 253688 to 253695. -/
theorem rows095 : run test 253688 8 = true := by decide +kernel
/-- Rows 253696 to 253703. -/
theorem rows096 : run test 253696 8 = true := by decide +kernel
/-- Rows 253704 to 253711. -/
theorem rows097 : run test 253704 8 = true := by decide +kernel
/-- Rows 253712 to 253719. -/
theorem rows098 : run test 253712 8 = true := by decide +kernel
/-- Rows 253720 to 253727. -/
theorem rows099 : run test 253720 8 = true := by decide +kernel
/-- Rows 253728 to 253735. -/
theorem rows100 : run test 253728 8 = true := by decide +kernel
/-- Rows 253736 to 253743. -/
theorem rows101 : run test 253736 8 = true := by decide +kernel
/-- Rows 253744 to 253751. -/
theorem rows102 : run test 253744 8 = true := by decide +kernel
/-- Rows 253752 to 253759. -/
theorem rows103 : run test 253752 8 = true := by decide +kernel
/-- Rows 253760 to 253767. -/
theorem rows104 : run test 253760 8 = true := by decide +kernel
/-- Rows 253768 to 253775. -/
theorem rows105 : run test 253768 8 = true := by decide +kernel
/-- Rows 253776 to 253783. -/
theorem rows106 : run test 253776 8 = true := by decide +kernel
/-- Rows 253784 to 253791. -/
theorem rows107 : run test 253784 8 = true := by decide +kernel
/-- Rows 253792 to 253799. -/
theorem rows108 : run test 253792 8 = true := by decide +kernel
/-- Rows 253800 to 253807. -/
theorem rows109 : run test 253800 8 = true := by decide +kernel
/-- Rows 253808 to 253815. -/
theorem rows110 : run test 253808 8 = true := by decide +kernel
/-- Rows 253816 to 253823. -/
theorem rows111 : run test 253816 8 = true := by decide +kernel
/-- Rows 253824 to 253831. -/
theorem rows112 : run test 253824 8 = true := by decide +kernel
/-- Rows 253832 to 253839. -/
theorem rows113 : run test 253832 8 = true := by decide +kernel
/-- Rows 253840 to 253847. -/
theorem rows114 : run test 253840 8 = true := by decide +kernel
/-- Rows 253848 to 253855. -/
theorem rows115 : run test 253848 8 = true := by decide +kernel
/-- Rows 253856 to 253863. -/
theorem rows116 : run test 253856 8 = true := by decide +kernel
/-- Rows 253864 to 253871. -/
theorem rows117 : run test 253864 8 = true := by decide +kernel
/-- Rows 253872 to 253879. -/
theorem rows118 : run test 253872 8 = true := by decide +kernel
/-- Rows 253880 to 253887. -/
theorem rows119 : run test 253880 8 = true := by decide +kernel
/-- Rows 253888 to 253895. -/
theorem rows120 : run test 253888 8 = true := by decide +kernel
/-- Rows 253896 to 253903. -/
theorem rows121 : run test 253896 8 = true := by decide +kernel
/-- Rows 253904 to 253911. -/
theorem rows122 : run test 253904 8 = true := by decide +kernel
/-- Rows 253912 to 253919. -/
theorem rows123 : run test 253912 8 = true := by decide +kernel
/-- Rows 253920 to 253927. -/
theorem rows124 : run test 253920 8 = true := by decide +kernel
/-- Rows 253928 to 253935. -/
theorem rows125 : run test 253928 8 = true := by decide +kernel
/-- Rows 253936 to 253943. -/
theorem rows126 : run test 253936 8 = true := by decide +kernel
/-- Rows 253944 to 253951. -/
theorem rows127 : run test 253944 8 = true := by decide +kernel

/-- Rows 252928 to 253055 pass. -/
theorem upto0016 : Upto test 252928 128 :=
  Upto.nil (p := test) (a := 252928) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 252928 to 253183 pass. -/
theorem upto0032 : Upto test 252928 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 252928 to 253311 pass. -/
theorem upto0048 : Upto test 252928 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 252928 to 253439 pass. -/
theorem upto0064 : Upto test 252928 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 252928 to 253567 pass. -/
theorem upto0080 : Upto test 252928 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 252928 to 253695 pass. -/
theorem upto0096 : Upto test 252928 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 252928 to 253823 pass. -/
theorem upto0112 : Upto test 252928 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 252928 to 253951 pass. -/
theorem rows : Upto test 252928 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part247

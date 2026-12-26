import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part120
import Growth1324.Upper.Data.Rows.Outputs.Part121
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part189

/-! Rows 332800 to 333823 of the row test, window 325 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part325` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part325
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[691,692,693,694,1149,1150,1151,1299,1300,1301,1302,1303],[325],[86,
    143,162,163],[9400,9401,9411,9413,9414,9415,9416,9417,9418,9420,9421,9422,9423,9432,9433,9435,9436,9437,9438,9439,
    9440,9442,9452,9453,9454,9455,9456,9457,9469,9470,13741,13743,13744,13745,13746,13747,13748,13749,13750,13751,
    13752,13753,13754,13755,13756,13757,13758,13759,13760,13761,13762,13764,13765,14760,14761,14762,14763,14764,14765,
    14766,14767,14768,14769,14770,14771,14772,14773,14774,14775,14776,14777,14778,14779,14780,14781,14782,14783,14784,
    14785,14786,14787,14788],[86,143,162,163],[648,649,650,651,652,653,654,655,656,947,948,949],[73],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1150 (.fork 693 (.fork 692 (.fork 691 (.one 691 Edges.chunk00691) (.one 692
    Edges.chunk00692)) (.one 693 Edges.chunk00693)) (.fork 1149 (.fork 694 (.one 694 Edges.chunk00694) (.one 1149
    Edges.chunk01149)) (.one 1150 Edges.chunk01150))) (.fork 1300 (.fork 1299 (.fork 1151 (.one 1151
    Edges.chunk01151) (.one 1299 Edges.chunk01299)) (.one 1300 Edges.chunk01300)) (.fork 1302 (.fork 1301 (.one 1301
    Edges.chunk01301) (.one 1302 Edges.chunk01302)) (.one 1303 Edges.chunk01303))))
  gauge := ChunkTree.get (.one 325 Gauges.chunk00325)
  start := ChunkTree.get (.fork 143 (.fork 86 (.one 86 OutputStarts.chunk00086) (.one 143 OutputStarts.chunk00143))
    (.fork 162 (.one 162 OutputStarts.chunk00162) (.one 163 OutputStarts.chunk00163)))
  out := ChunkTree.get (.fork 13752 (.fork 9440 (.fork 9421 (.fork 9415 (.fork 9411 (.fork 9401 (.fork 9400
    (.one 9400 Outputs.chunk09400) (.one 9401 Outputs.chunk09401)) (.one 9411 Outputs.chunk09411)) (.fork 9414
    (.fork 9413 (.one 9413 Outputs.chunk09413) (.one 9414 Outputs.chunk09414)) (.one 9415 Outputs.chunk09415)))
    (.fork 9418 (.fork 9417 (.fork 9416 (.one 9416 Outputs.chunk09416) (.one 9417 Outputs.chunk09417)) (.one 9418
    Outputs.chunk09418)) (.fork 9420 (.one 9420 Outputs.chunk09420) (.one 9421 Outputs.chunk09421)))) (.fork 9435
    (.fork 9432 (.fork 9423 (.fork 9422 (.one 9422 Outputs.chunk09422) (.one 9423 Outputs.chunk09423)) (.one 9432
    Outputs.chunk09432)) (.fork 9433 (.one 9433 Outputs.chunk09433) (.one 9435 Outputs.chunk09435))) (.fork 9438
    (.fork 9437 (.fork 9436 (.one 9436 Outputs.chunk09436) (.one 9437 Outputs.chunk09437)) (.one 9438
    Outputs.chunk09438)) (.fork 9439 (.one 9439 Outputs.chunk09439) (.one 9440 Outputs.chunk09440))))) (.fork 13741
    (.fork 9455 (.fork 9453 (.fork 9452 (.fork 9442 (.one 9442 Outputs.chunk09442) (.one 9452 Outputs.chunk09452))
    (.one 9453 Outputs.chunk09453)) (.fork 9454 (.one 9454 Outputs.chunk09454) (.one 9455 Outputs.chunk09455)))
    (.fork 9469 (.fork 9457 (.fork 9456 (.one 9456 Outputs.chunk09456) (.one 9457 Outputs.chunk09457)) (.one 9469
    Outputs.chunk09469)) (.fork 9470 (.one 9470 Outputs.chunk09470) (.one 13741 Outputs.chunk13741)))) (.fork 13747
    (.fork 13745 (.fork 13744 (.fork 13743 (.one 13743 Outputs.chunk13743) (.one 13744 Outputs.chunk13744))
    (.one 13745 Outputs.chunk13745)) (.fork 13746 (.one 13746 Outputs.chunk13746) (.one 13747 Outputs.chunk13747)))
    (.fork 13750 (.fork 13749 (.fork 13748 (.one 13748 Outputs.chunk13748) (.one 13749 Outputs.chunk13749))
    (.one 13750 Outputs.chunk13750)) (.fork 13751 (.one 13751 Outputs.chunk13751) (.one 13752
    Outputs.chunk13752)))))) (.fork 14768 (.fork 13764 (.fork 13758 (.fork 13755 (.fork 13754 (.fork 13753
    (.one 13753 Outputs.chunk13753) (.one 13754 Outputs.chunk13754)) (.one 13755 Outputs.chunk13755)) (.fork 13757
    (.fork 13756 (.one 13756 Outputs.chunk13756) (.one 13757 Outputs.chunk13757)) (.one 13758 Outputs.chunk13758)))
    (.fork 13761 (.fork 13760 (.fork 13759 (.one 13759 Outputs.chunk13759) (.one 13760 Outputs.chunk13760))
    (.one 13761 Outputs.chunk13761)) (.fork 13762 (.one 13762 Outputs.chunk13762) (.one 13764 Outputs.chunk13764))))
    (.fork 14763 (.fork 14761 (.fork 14760 (.fork 13765 (.one 13765 Outputs.chunk13765) (.one 14760
    Outputs.chunk14760)) (.one 14761 Outputs.chunk14761)) (.fork 14762 (.one 14762 Outputs.chunk14762) (.one 14763
    Outputs.chunk14763))) (.fork 14766 (.fork 14765 (.fork 14764 (.one 14764 Outputs.chunk14764) (.one 14765
    Outputs.chunk14765)) (.one 14766 Outputs.chunk14766)) (.fork 14767 (.one 14767 Outputs.chunk14767) (.one 14768
    Outputs.chunk14768))))) (.fork 14778 (.fork 14773 (.fork 14771 (.fork 14770 (.fork 14769 (.one 14769
    Outputs.chunk14769) (.one 14770 Outputs.chunk14770)) (.one 14771 Outputs.chunk14771)) (.fork 14772 (.one 14772
    Outputs.chunk14772) (.one 14773 Outputs.chunk14773))) (.fork 14776 (.fork 14775 (.fork 14774 (.one 14774
    Outputs.chunk14774) (.one 14775 Outputs.chunk14775)) (.one 14776 Outputs.chunk14776)) (.fork 14777 (.one 14777
    Outputs.chunk14777) (.one 14778 Outputs.chunk14778)))) (.fork 14783 (.fork 14781 (.fork 14780 (.fork 14779
    (.one 14779 Outputs.chunk14779) (.one 14780 Outputs.chunk14780)) (.one 14781 Outputs.chunk14781)) (.fork 14782
    (.one 14782 Outputs.chunk14782) (.one 14783 Outputs.chunk14783))) (.fork 14786 (.fork 14785 (.fork 14784
    (.one 14784 Outputs.chunk14784) (.one 14785 Outputs.chunk14785)) (.one 14786 Outputs.chunk14786)) (.fork 14787
    (.one 14787 Outputs.chunk14787) (.one 14788 Outputs.chunk14788)))))))
  cstart := ChunkTree.get (.fork 143 (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 143 CopyStarts.chunk00143))
    (.fork 162 (.one 162 CopyStarts.chunk00162) (.one 163 CopyStarts.chunk00163)))
  copy := ChunkTree.get (.fork 653 (.fork 650 (.fork 649 (.fork 648 (.one 648 Copies.chunk00648) (.one 649
    Copies.chunk00649)) (.one 650 Copies.chunk00650)) (.fork 652 (.fork 651 (.one 651 Copies.chunk00651) (.one 652
    Copies.chunk00652)) (.one 653 Copies.chunk00653))) (.fork 656 (.fork 655 (.fork 654 (.one 654 Copies.chunk00654)
    (.one 655 Copies.chunk00655)) (.one 656 Copies.chunk00656)) (.fork 948 (.fork 947 (.one 947 Copies.chunk00947)
    (.one 948 Copies.chunk00948)) (.one 949 Copies.chunk00949))))
  label := ChunkTree.get (.one 73 Labels.chunk00073)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 332800 to 332807. -/
theorem rows000 : run test 332800 8 = true := by decide +kernel
/-- Rows 332808 to 332815. -/
theorem rows001 : run test 332808 8 = true := by decide +kernel
/-- Rows 332816 to 332823. -/
theorem rows002 : run test 332816 8 = true := by decide +kernel
/-- Rows 332824 to 332831. -/
theorem rows003 : run test 332824 8 = true := by decide +kernel
/-- Rows 332832 to 332839. -/
theorem rows004 : run test 332832 8 = true := by decide +kernel
/-- Rows 332840 to 332847. -/
theorem rows005 : run test 332840 8 = true := by decide +kernel
/-- Rows 332848 to 332855. -/
theorem rows006 : run test 332848 8 = true := by decide +kernel
/-- Rows 332856 to 332863. -/
theorem rows007 : run test 332856 8 = true := by decide +kernel
/-- Rows 332864 to 332871. -/
theorem rows008 : run test 332864 8 = true := by decide +kernel
/-- Rows 332872 to 332879. -/
theorem rows009 : run test 332872 8 = true := by decide +kernel
/-- Rows 332880 to 332887. -/
theorem rows010 : run test 332880 8 = true := by decide +kernel
/-- Rows 332888 to 332895. -/
theorem rows011 : run test 332888 8 = true := by decide +kernel
/-- Rows 332896 to 332903. -/
theorem rows012 : run test 332896 8 = true := by decide +kernel
/-- Rows 332904 to 332911. -/
theorem rows013 : run test 332904 8 = true := by decide +kernel
/-- Rows 332912 to 332919. -/
theorem rows014 : run test 332912 8 = true := by decide +kernel
/-- Rows 332920 to 332927. -/
theorem rows015 : run test 332920 8 = true := by decide +kernel
/-- Rows 332928 to 332935. -/
theorem rows016 : run test 332928 8 = true := by decide +kernel
/-- Rows 332936 to 332943. -/
theorem rows017 : run test 332936 8 = true := by decide +kernel
/-- Rows 332944 to 332951. -/
theorem rows018 : run test 332944 8 = true := by decide +kernel
/-- Rows 332952 to 332959. -/
theorem rows019 : run test 332952 8 = true := by decide +kernel
/-- Rows 332960 to 332967. -/
theorem rows020 : run test 332960 8 = true := by decide +kernel
/-- Rows 332968 to 332975. -/
theorem rows021 : run test 332968 8 = true := by decide +kernel
/-- Rows 332976 to 332983. -/
theorem rows022 : run test 332976 8 = true := by decide +kernel
/-- Rows 332984 to 332991. -/
theorem rows023 : run test 332984 8 = true := by decide +kernel
/-- Rows 332992 to 332999. -/
theorem rows024 : run test 332992 8 = true := by decide +kernel
/-- Rows 333000 to 333007. -/
theorem rows025 : run test 333000 8 = true := by decide +kernel
/-- Rows 333008 to 333015. -/
theorem rows026 : run test 333008 8 = true := by decide +kernel
/-- Rows 333016 to 333023. -/
theorem rows027 : run test 333016 8 = true := by decide +kernel
/-- Rows 333024 to 333031. -/
theorem rows028 : run test 333024 8 = true := by decide +kernel
/-- Rows 333032 to 333039. -/
theorem rows029 : run test 333032 8 = true := by decide +kernel
/-- Rows 333040 to 333047. -/
theorem rows030 : run test 333040 8 = true := by decide +kernel
/-- Rows 333048 to 333055. -/
theorem rows031 : run test 333048 8 = true := by decide +kernel
/-- Rows 333056 to 333063. -/
theorem rows032 : run test 333056 8 = true := by decide +kernel
/-- Rows 333064 to 333071. -/
theorem rows033 : run test 333064 8 = true := by decide +kernel
/-- Rows 333072 to 333079. -/
theorem rows034 : run test 333072 8 = true := by decide +kernel
/-- Rows 333080 to 333087. -/
theorem rows035 : run test 333080 8 = true := by decide +kernel
/-- Rows 333088 to 333095. -/
theorem rows036 : run test 333088 8 = true := by decide +kernel
/-- Rows 333096 to 333103. -/
theorem rows037 : run test 333096 8 = true := by decide +kernel
/-- Rows 333104 to 333111. -/
theorem rows038 : run test 333104 8 = true := by decide +kernel
/-- Rows 333112 to 333119. -/
theorem rows039 : run test 333112 8 = true := by decide +kernel
/-- Rows 333120 to 333127. -/
theorem rows040 : run test 333120 8 = true := by decide +kernel
/-- Rows 333128 to 333135. -/
theorem rows041 : run test 333128 8 = true := by decide +kernel
/-- Rows 333136 to 333143. -/
theorem rows042 : run test 333136 8 = true := by decide +kernel
/-- Rows 333144 to 333151. -/
theorem rows043 : run test 333144 8 = true := by decide +kernel
/-- Rows 333152 to 333159. -/
theorem rows044 : run test 333152 8 = true := by decide +kernel
/-- Rows 333160 to 333167. -/
theorem rows045 : run test 333160 8 = true := by decide +kernel
/-- Rows 333168 to 333175. -/
theorem rows046 : run test 333168 8 = true := by decide +kernel
/-- Rows 333176 to 333183. -/
theorem rows047 : run test 333176 8 = true := by decide +kernel
/-- Rows 333184 to 333191. -/
theorem rows048 : run test 333184 8 = true := by decide +kernel
/-- Rows 333192 to 333199. -/
theorem rows049 : run test 333192 8 = true := by decide +kernel
/-- Rows 333200 to 333207. -/
theorem rows050 : run test 333200 8 = true := by decide +kernel
/-- Rows 333208 to 333215. -/
theorem rows051 : run test 333208 8 = true := by decide +kernel
/-- Rows 333216 to 333223. -/
theorem rows052 : run test 333216 8 = true := by decide +kernel
/-- Rows 333224 to 333231. -/
theorem rows053 : run test 333224 8 = true := by decide +kernel
/-- Rows 333232 to 333239. -/
theorem rows054 : run test 333232 8 = true := by decide +kernel
/-- Rows 333240 to 333247. -/
theorem rows055 : run test 333240 8 = true := by decide +kernel
/-- Rows 333248 to 333255. -/
theorem rows056 : run test 333248 8 = true := by decide +kernel
/-- Rows 333256 to 333263. -/
theorem rows057 : run test 333256 8 = true := by decide +kernel
/-- Rows 333264 to 333271. -/
theorem rows058 : run test 333264 8 = true := by decide +kernel
/-- Rows 333272 to 333279. -/
theorem rows059 : run test 333272 8 = true := by decide +kernel
/-- Rows 333280 to 333287. -/
theorem rows060 : run test 333280 8 = true := by decide +kernel
/-- Rows 333288 to 333295. -/
theorem rows061 : run test 333288 8 = true := by decide +kernel
/-- Rows 333296 to 333303. -/
theorem rows062 : run test 333296 8 = true := by decide +kernel
/-- Rows 333304 to 333311. -/
theorem rows063 : run test 333304 8 = true := by decide +kernel
/-- Rows 333312 to 333319. -/
theorem rows064 : run test 333312 8 = true := by decide +kernel
/-- Rows 333320 to 333327. -/
theorem rows065 : run test 333320 8 = true := by decide +kernel
/-- Rows 333328 to 333335. -/
theorem rows066 : run test 333328 8 = true := by decide +kernel
/-- Rows 333336 to 333343. -/
theorem rows067 : run test 333336 8 = true := by decide +kernel
/-- Rows 333344 to 333351. -/
theorem rows068 : run test 333344 8 = true := by decide +kernel
/-- Rows 333352 to 333359. -/
theorem rows069 : run test 333352 8 = true := by decide +kernel
/-- Rows 333360 to 333367. -/
theorem rows070 : run test 333360 8 = true := by decide +kernel
/-- Rows 333368 to 333375. -/
theorem rows071 : run test 333368 8 = true := by decide +kernel
/-- Rows 333376 to 333383. -/
theorem rows072 : run test 333376 8 = true := by decide +kernel
/-- Rows 333384 to 333391. -/
theorem rows073 : run test 333384 8 = true := by decide +kernel
/-- Rows 333392 to 333399. -/
theorem rows074 : run test 333392 8 = true := by decide +kernel
/-- Rows 333400 to 333407. -/
theorem rows075 : run test 333400 8 = true := by decide +kernel
/-- Rows 333408 to 333415. -/
theorem rows076 : run test 333408 8 = true := by decide +kernel
/-- Rows 333416 to 333423. -/
theorem rows077 : run test 333416 8 = true := by decide +kernel
/-- Rows 333424 to 333431. -/
theorem rows078 : run test 333424 8 = true := by decide +kernel
/-- Rows 333432 to 333439. -/
theorem rows079 : run test 333432 8 = true := by decide +kernel
/-- Rows 333440 to 333447. -/
theorem rows080 : run test 333440 8 = true := by decide +kernel
/-- Rows 333448 to 333455. -/
theorem rows081 : run test 333448 8 = true := by decide +kernel
/-- Rows 333456 to 333463. -/
theorem rows082 : run test 333456 8 = true := by decide +kernel
/-- Rows 333464 to 333471. -/
theorem rows083 : run test 333464 8 = true := by decide +kernel
/-- Rows 333472 to 333479. -/
theorem rows084 : run test 333472 8 = true := by decide +kernel
/-- Rows 333480 to 333487. -/
theorem rows085 : run test 333480 8 = true := by decide +kernel
/-- Rows 333488 to 333495. -/
theorem rows086 : run test 333488 8 = true := by decide +kernel
/-- Rows 333496 to 333503. -/
theorem rows087 : run test 333496 8 = true := by decide +kernel
/-- Rows 333504 to 333511. -/
theorem rows088 : run test 333504 8 = true := by decide +kernel
/-- Rows 333512 to 333519. -/
theorem rows089 : run test 333512 8 = true := by decide +kernel
/-- Rows 333520 to 333527. -/
theorem rows090 : run test 333520 8 = true := by decide +kernel
/-- Rows 333528 to 333535. -/
theorem rows091 : run test 333528 8 = true := by decide +kernel
/-- Rows 333536 to 333543. -/
theorem rows092 : run test 333536 8 = true := by decide +kernel
/-- Rows 333544 to 333551. -/
theorem rows093 : run test 333544 8 = true := by decide +kernel
/-- Rows 333552 to 333559. -/
theorem rows094 : run test 333552 8 = true := by decide +kernel
/-- Rows 333560 to 333567. -/
theorem rows095 : run test 333560 8 = true := by decide +kernel
/-- Rows 333568 to 333575. -/
theorem rows096 : run test 333568 8 = true := by decide +kernel
/-- Rows 333576 to 333583. -/
theorem rows097 : run test 333576 8 = true := by decide +kernel
/-- Rows 333584 to 333591. -/
theorem rows098 : run test 333584 8 = true := by decide +kernel
/-- Rows 333592 to 333599. -/
theorem rows099 : run test 333592 8 = true := by decide +kernel
/-- Rows 333600 to 333607. -/
theorem rows100 : run test 333600 8 = true := by decide +kernel
/-- Rows 333608 to 333615. -/
theorem rows101 : run test 333608 8 = true := by decide +kernel
/-- Rows 333616 to 333623. -/
theorem rows102 : run test 333616 8 = true := by decide +kernel
/-- Rows 333624 to 333631. -/
theorem rows103 : run test 333624 8 = true := by decide +kernel
/-- Rows 333632 to 333639. -/
theorem rows104 : run test 333632 8 = true := by decide +kernel
/-- Rows 333640 to 333647. -/
theorem rows105 : run test 333640 8 = true := by decide +kernel
/-- Rows 333648 to 333655. -/
theorem rows106 : run test 333648 8 = true := by decide +kernel
/-- Rows 333656 to 333663. -/
theorem rows107 : run test 333656 8 = true := by decide +kernel
/-- Rows 333664 to 333671. -/
theorem rows108 : run test 333664 8 = true := by decide +kernel
/-- Rows 333672 to 333679. -/
theorem rows109 : run test 333672 8 = true := by decide +kernel
/-- Rows 333680 to 333687. -/
theorem rows110 : run test 333680 8 = true := by decide +kernel
/-- Rows 333688 to 333695. -/
theorem rows111 : run test 333688 8 = true := by decide +kernel
/-- Rows 333696 to 333703. -/
theorem rows112 : run test 333696 8 = true := by decide +kernel
/-- Rows 333704 to 333711. -/
theorem rows113 : run test 333704 8 = true := by decide +kernel
/-- Rows 333712 to 333719. -/
theorem rows114 : run test 333712 8 = true := by decide +kernel
/-- Rows 333720 to 333727. -/
theorem rows115 : run test 333720 8 = true := by decide +kernel
/-- Rows 333728 to 333735. -/
theorem rows116 : run test 333728 8 = true := by decide +kernel
/-- Rows 333736 to 333743. -/
theorem rows117 : run test 333736 8 = true := by decide +kernel
/-- Rows 333744 to 333751. -/
theorem rows118 : run test 333744 8 = true := by decide +kernel
/-- Rows 333752 to 333759. -/
theorem rows119 : run test 333752 8 = true := by decide +kernel
/-- Rows 333760 to 333767. -/
theorem rows120 : run test 333760 8 = true := by decide +kernel
/-- Rows 333768 to 333775. -/
theorem rows121 : run test 333768 8 = true := by decide +kernel
/-- Rows 333776 to 333783. -/
theorem rows122 : run test 333776 8 = true := by decide +kernel
/-- Rows 333784 to 333791. -/
theorem rows123 : run test 333784 8 = true := by decide +kernel
/-- Rows 333792 to 333799. -/
theorem rows124 : run test 333792 8 = true := by decide +kernel
/-- Rows 333800 to 333807. -/
theorem rows125 : run test 333800 8 = true := by decide +kernel
/-- Rows 333808 to 333815. -/
theorem rows126 : run test 333808 8 = true := by decide +kernel
/-- Rows 333816 to 333823. -/
theorem rows127 : run test 333816 8 = true := by decide +kernel

/-- Rows 332800 to 332927 pass. -/
theorem upto0016 : Upto test 332800 128 :=
  Upto.nil (p := test) (a := 332800) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 332800 to 333055 pass. -/
theorem upto0032 : Upto test 332800 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 332800 to 333183 pass. -/
theorem upto0048 : Upto test 332800 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 332800 to 333311 pass. -/
theorem upto0064 : Upto test 332800 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 332800 to 333439 pass. -/
theorem upto0080 : Upto test 332800 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 332800 to 333567 pass. -/
theorem upto0096 : Upto test 332800 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 332800 to 333695 pass. -/
theorem upto0112 : Upto test 332800 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 332800 to 333823 pass. -/
theorem rows : Upto test 332800 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part325

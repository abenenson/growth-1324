import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part046
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part073

/-! Rows 105472 to 106495 of the row test, window 103 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part103` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part103
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[313,314,408,409,410,411,412,413,414,415],[103],[39,51,52],[3602,3603,
    3607,3608,3612,3613,3616,3617,3620,3621,3625,3626,3627,3628,3629,3630,3631,3632,3633,5604,5605,5606,5607,5608,
    5609,5610,5611,5612,5613,5614,5615,5616,5617,5618,5619,5620,5621,5622,5623,5624,5625,5626,5627,5628,5629,5630,
    5631,5632,5633,5634,5635,5636,5637,5638,5640,5641,5642,5643,5644,5645,5646,5647,5648,5650,5651,5652,5653,5654,
    5655,5656,5657,5658,5659,5660,5661,5662,5663,5664,5665,5666,5667,5668,5669,5670,5671,5672,5673,5674,5675,5676,
    5677,5678,5679,5680,5681,5682,5683,5684,5685,5686,5687,5688,5689,5690,5691,5692,5693,5694,5695,5696,5697,5698,
    5699,5700,5701,5702,5703,5704,5705,5706,5707,5708,5709,5710,5711,5712,5713,5714,5715,5716,5717,5718,5719,5720,
    5721,5722,5723,5724,5725,5726,5727,5728,5729,5730,5731],[39,51,52],[335,337,340,342,344,345,477,478,479,480,481,
    482,483,484,485,486,487,488],[11],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 410 (.fork 408 (.fork 314 (.fork 313 (.one 313 Edges.chunk00313) (.one 314
    Edges.chunk00314)) (.one 408 Edges.chunk00408)) (.fork 409 (.one 409 Edges.chunk00409) (.one 410
    Edges.chunk00410))) (.fork 413 (.fork 412 (.fork 411 (.one 411 Edges.chunk00411) (.one 412 Edges.chunk00412))
    (.one 413 Edges.chunk00413)) (.fork 414 (.one 414 Edges.chunk00414) (.one 415 Edges.chunk00415))))
  gauge := ChunkTree.get (.one 103 Gauges.chunk00103)
  start := ChunkTree.get (.fork 51 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 51 OutputStarts.chunk00051))
    (.one 52 OutputStarts.chunk00052))
  out := ChunkTree.get (.fork 5659 (.fork 5621 (.fork 3633 (.fork 3621 (.fork 3612 (.fork 3607 (.fork 3603
    (.fork 3602 (.one 3602 Outputs.chunk03602) (.one 3603 Outputs.chunk03603)) (.one 3607 Outputs.chunk03607))
    (.fork 3608 (.one 3608 Outputs.chunk03608) (.one 3612 Outputs.chunk03612))) (.fork 3617 (.fork 3616 (.fork 3613
    (.one 3613 Outputs.chunk03613) (.one 3616 Outputs.chunk03616)) (.one 3617 Outputs.chunk03617)) (.fork 3620
    (.one 3620 Outputs.chunk03620) (.one 3621 Outputs.chunk03621)))) (.fork 3629 (.fork 3627 (.fork 3626 (.fork 3625
    (.one 3625 Outputs.chunk03625) (.one 3626 Outputs.chunk03626)) (.one 3627 Outputs.chunk03627)) (.fork 3628
    (.one 3628 Outputs.chunk03628) (.one 3629 Outputs.chunk03629))) (.fork 3631 (.fork 3630 (.one 3630
    Outputs.chunk03630) (.one 3631 Outputs.chunk03631)) (.fork 3632 (.one 3632 Outputs.chunk03632) (.one 3633
    Outputs.chunk03633))))) (.fork 5612 (.fork 5608 (.fork 5606 (.fork 5605 (.fork 5604 (.one 5604
    Outputs.chunk05604) (.one 5605 Outputs.chunk05605)) (.one 5606 Outputs.chunk05606)) (.fork 5607 (.one 5607
    Outputs.chunk05607) (.one 5608 Outputs.chunk05608))) (.fork 5610 (.fork 5609 (.one 5609 Outputs.chunk05609)
    (.one 5610 Outputs.chunk05610)) (.fork 5611 (.one 5611 Outputs.chunk05611) (.one 5612 Outputs.chunk05612))))
    (.fork 5617 (.fork 5615 (.fork 5614 (.fork 5613 (.one 5613 Outputs.chunk05613) (.one 5614 Outputs.chunk05614))
    (.one 5615 Outputs.chunk05615)) (.fork 5616 (.one 5616 Outputs.chunk05616) (.one 5617 Outputs.chunk05617)))
    (.fork 5619 (.fork 5618 (.one 5618 Outputs.chunk05618) (.one 5619 Outputs.chunk05619)) (.fork 5620 (.one 5620
    Outputs.chunk05620) (.one 5621 Outputs.chunk05621)))))) (.fork 5640 (.fork 5630 (.fork 5626 (.fork 5624
    (.fork 5623 (.fork 5622 (.one 5622 Outputs.chunk05622) (.one 5623 Outputs.chunk05623)) (.one 5624
    Outputs.chunk05624)) (.fork 5625 (.one 5625 Outputs.chunk05625) (.one 5626 Outputs.chunk05626))) (.fork 5628
    (.fork 5627 (.one 5627 Outputs.chunk05627) (.one 5628 Outputs.chunk05628)) (.fork 5629 (.one 5629
    Outputs.chunk05629) (.one 5630 Outputs.chunk05630)))) (.fork 5635 (.fork 5633 (.fork 5632 (.fork 5631 (.one 5631
    Outputs.chunk05631) (.one 5632 Outputs.chunk05632)) (.one 5633 Outputs.chunk05633)) (.fork 5634 (.one 5634
    Outputs.chunk05634) (.one 5635 Outputs.chunk05635))) (.fork 5637 (.fork 5636 (.one 5636 Outputs.chunk05636)
    (.one 5637 Outputs.chunk05637)) (.fork 5638 (.one 5638 Outputs.chunk05638) (.one 5640 Outputs.chunk05640)))))
    (.fork 5650 (.fork 5645 (.fork 5643 (.fork 5642 (.fork 5641 (.one 5641 Outputs.chunk05641) (.one 5642
    Outputs.chunk05642)) (.one 5643 Outputs.chunk05643)) (.fork 5644 (.one 5644 Outputs.chunk05644) (.one 5645
    Outputs.chunk05645))) (.fork 5647 (.fork 5646 (.one 5646 Outputs.chunk05646) (.one 5647 Outputs.chunk05647))
    (.fork 5648 (.one 5648 Outputs.chunk05648) (.one 5650 Outputs.chunk05650)))) (.fork 5655 (.fork 5653 (.fork 5652
    (.fork 5651 (.one 5651 Outputs.chunk05651) (.one 5652 Outputs.chunk05652)) (.one 5653 Outputs.chunk05653))
    (.fork 5654 (.one 5654 Outputs.chunk05654) (.one 5655 Outputs.chunk05655))) (.fork 5657 (.fork 5656 (.one 5656
    Outputs.chunk05656) (.one 5657 Outputs.chunk05657)) (.fork 5658 (.one 5658 Outputs.chunk05658) (.one 5659
    Outputs.chunk05659))))))) (.fork 5695 (.fork 5677 (.fork 5668 (.fork 5664 (.fork 5662 (.fork 5661 (.fork 5660
    (.one 5660 Outputs.chunk05660) (.one 5661 Outputs.chunk05661)) (.one 5662 Outputs.chunk05662)) (.fork 5663
    (.one 5663 Outputs.chunk05663) (.one 5664 Outputs.chunk05664))) (.fork 5666 (.fork 5665 (.one 5665
    Outputs.chunk05665) (.one 5666 Outputs.chunk05666)) (.fork 5667 (.one 5667 Outputs.chunk05667) (.one 5668
    Outputs.chunk05668)))) (.fork 5673 (.fork 5671 (.fork 5670 (.fork 5669 (.one 5669 Outputs.chunk05669) (.one 5670
    Outputs.chunk05670)) (.one 5671 Outputs.chunk05671)) (.fork 5672 (.one 5672 Outputs.chunk05672) (.one 5673
    Outputs.chunk05673))) (.fork 5675 (.fork 5674 (.one 5674 Outputs.chunk05674) (.one 5675 Outputs.chunk05675))
    (.fork 5676 (.one 5676 Outputs.chunk05676) (.one 5677 Outputs.chunk05677))))) (.fork 5686 (.fork 5682 (.fork 5680
    (.fork 5679 (.fork 5678 (.one 5678 Outputs.chunk05678) (.one 5679 Outputs.chunk05679)) (.one 5680
    Outputs.chunk05680)) (.fork 5681 (.one 5681 Outputs.chunk05681) (.one 5682 Outputs.chunk05682))) (.fork 5684
    (.fork 5683 (.one 5683 Outputs.chunk05683) (.one 5684 Outputs.chunk05684)) (.fork 5685 (.one 5685
    Outputs.chunk05685) (.one 5686 Outputs.chunk05686)))) (.fork 5691 (.fork 5689 (.fork 5688 (.fork 5687 (.one 5687
    Outputs.chunk05687) (.one 5688 Outputs.chunk05688)) (.one 5689 Outputs.chunk05689)) (.fork 5690 (.one 5690
    Outputs.chunk05690) (.one 5691 Outputs.chunk05691))) (.fork 5693 (.fork 5692 (.one 5692 Outputs.chunk05692)
    (.one 5693 Outputs.chunk05693)) (.fork 5694 (.one 5694 Outputs.chunk05694) (.one 5695 Outputs.chunk05695))))))
    (.fork 5713 (.fork 5704 (.fork 5700 (.fork 5698 (.fork 5697 (.fork 5696 (.one 5696 Outputs.chunk05696) (.one 5697
    Outputs.chunk05697)) (.one 5698 Outputs.chunk05698)) (.fork 5699 (.one 5699 Outputs.chunk05699) (.one 5700
    Outputs.chunk05700))) (.fork 5702 (.fork 5701 (.one 5701 Outputs.chunk05701) (.one 5702 Outputs.chunk05702))
    (.fork 5703 (.one 5703 Outputs.chunk05703) (.one 5704 Outputs.chunk05704)))) (.fork 5709 (.fork 5707 (.fork 5706
    (.fork 5705 (.one 5705 Outputs.chunk05705) (.one 5706 Outputs.chunk05706)) (.one 5707 Outputs.chunk05707))
    (.fork 5708 (.one 5708 Outputs.chunk05708) (.one 5709 Outputs.chunk05709))) (.fork 5711 (.fork 5710 (.one 5710
    Outputs.chunk05710) (.one 5711 Outputs.chunk05711)) (.fork 5712 (.one 5712 Outputs.chunk05712) (.one 5713
    Outputs.chunk05713))))) (.fork 5722 (.fork 5718 (.fork 5716 (.fork 5715 (.fork 5714 (.one 5714
    Outputs.chunk05714) (.one 5715 Outputs.chunk05715)) (.one 5716 Outputs.chunk05716)) (.fork 5717 (.one 5717
    Outputs.chunk05717) (.one 5718 Outputs.chunk05718))) (.fork 5720 (.fork 5719 (.one 5719 Outputs.chunk05719)
    (.one 5720 Outputs.chunk05720)) (.fork 5721 (.one 5721 Outputs.chunk05721) (.one 5722 Outputs.chunk05722))))
    (.fork 5727 (.fork 5725 (.fork 5724 (.fork 5723 (.one 5723 Outputs.chunk05723) (.one 5724 Outputs.chunk05724))
    (.one 5725 Outputs.chunk05725)) (.fork 5726 (.one 5726 Outputs.chunk05726) (.one 5727 Outputs.chunk05727)))
    (.fork 5729 (.fork 5728 (.one 5728 Outputs.chunk05728) (.one 5729 Outputs.chunk05729)) (.fork 5730 (.one 5730
    Outputs.chunk05730) (.one 5731 Outputs.chunk05731))))))))
  cstart := ChunkTree.get (.fork 51 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 51 CopyStarts.chunk00051))
    (.one 52 CopyStarts.chunk00052))
  copy := ChunkTree.get (.fork 479 (.fork 344 (.fork 340 (.fork 337 (.fork 335 (.one 335 Copies.chunk00335) (.one 337
    Copies.chunk00337)) (.one 340 Copies.chunk00340)) (.fork 342 (.one 342 Copies.chunk00342) (.one 344
    Copies.chunk00344))) (.fork 477 (.fork 345 (.one 345 Copies.chunk00345) (.one 477 Copies.chunk00477)) (.fork 478
    (.one 478 Copies.chunk00478) (.one 479 Copies.chunk00479)))) (.fork 484 (.fork 482 (.fork 481 (.fork 480
    (.one 480 Copies.chunk00480) (.one 481 Copies.chunk00481)) (.one 482 Copies.chunk00482)) (.fork 483 (.one 483
    Copies.chunk00483) (.one 484 Copies.chunk00484))) (.fork 486 (.fork 485 (.one 485 Copies.chunk00485) (.one 486
    Copies.chunk00486)) (.fork 487 (.one 487 Copies.chunk00487) (.one 488 Copies.chunk00488)))))
  label := ChunkTree.get (.one 11 Labels.chunk00011)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 105472 to 105479. -/
theorem rows000 : run test 105472 8 = true := by decide +kernel
/-- Rows 105480 to 105487. -/
theorem rows001 : run test 105480 8 = true := by decide +kernel
/-- Rows 105488 to 105495. -/
theorem rows002 : run test 105488 8 = true := by decide +kernel
/-- Rows 105496 to 105503. -/
theorem rows003 : run test 105496 8 = true := by decide +kernel
/-- Rows 105504 to 105511. -/
theorem rows004 : run test 105504 8 = true := by decide +kernel
/-- Rows 105512 to 105519. -/
theorem rows005 : run test 105512 8 = true := by decide +kernel
/-- Rows 105520 to 105527. -/
theorem rows006 : run test 105520 8 = true := by decide +kernel
/-- Rows 105528 to 105535. -/
theorem rows007 : run test 105528 8 = true := by decide +kernel
/-- Rows 105536 to 105543. -/
theorem rows008 : run test 105536 8 = true := by decide +kernel
/-- Rows 105544 to 105551. -/
theorem rows009 : run test 105544 8 = true := by decide +kernel
/-- Rows 105552 to 105559. -/
theorem rows010 : run test 105552 8 = true := by decide +kernel
/-- Rows 105560 to 105567. -/
theorem rows011 : run test 105560 8 = true := by decide +kernel
/-- Rows 105568 to 105575. -/
theorem rows012 : run test 105568 8 = true := by decide +kernel
/-- Rows 105576 to 105583. -/
theorem rows013 : run test 105576 8 = true := by decide +kernel
/-- Rows 105584 to 105591. -/
theorem rows014 : run test 105584 8 = true := by decide +kernel
/-- Rows 105592 to 105599. -/
theorem rows015 : run test 105592 8 = true := by decide +kernel
/-- Rows 105600 to 105607. -/
theorem rows016 : run test 105600 8 = true := by decide +kernel
/-- Rows 105608 to 105615. -/
theorem rows017 : run test 105608 8 = true := by decide +kernel
/-- Rows 105616 to 105623. -/
theorem rows018 : run test 105616 8 = true := by decide +kernel
/-- Rows 105624 to 105631. -/
theorem rows019 : run test 105624 8 = true := by decide +kernel
/-- Rows 105632 to 105639. -/
theorem rows020 : run test 105632 8 = true := by decide +kernel
/-- Rows 105640 to 105647. -/
theorem rows021 : run test 105640 8 = true := by decide +kernel
/-- Rows 105648 to 105655. -/
theorem rows022 : run test 105648 8 = true := by decide +kernel
/-- Rows 105656 to 105663. -/
theorem rows023 : run test 105656 8 = true := by decide +kernel
/-- Rows 105664 to 105671. -/
theorem rows024 : run test 105664 8 = true := by decide +kernel
/-- Rows 105672 to 105679. -/
theorem rows025 : run test 105672 8 = true := by decide +kernel
/-- Rows 105680 to 105687. -/
theorem rows026 : run test 105680 8 = true := by decide +kernel
/-- Rows 105688 to 105695. -/
theorem rows027 : run test 105688 8 = true := by decide +kernel
/-- Rows 105696 to 105703. -/
theorem rows028 : run test 105696 8 = true := by decide +kernel
/-- Rows 105704 to 105711. -/
theorem rows029 : run test 105704 8 = true := by decide +kernel
/-- Rows 105712 to 105719. -/
theorem rows030 : run test 105712 8 = true := by decide +kernel
/-- Rows 105720 to 105727. -/
theorem rows031 : run test 105720 8 = true := by decide +kernel
/-- Rows 105728 to 105735. -/
theorem rows032 : run test 105728 8 = true := by decide +kernel
/-- Rows 105736 to 105743. -/
theorem rows033 : run test 105736 8 = true := by decide +kernel
/-- Rows 105744 to 105751. -/
theorem rows034 : run test 105744 8 = true := by decide +kernel
/-- Rows 105752 to 105759. -/
theorem rows035 : run test 105752 8 = true := by decide +kernel
/-- Rows 105760 to 105767. -/
theorem rows036 : run test 105760 8 = true := by decide +kernel
/-- Rows 105768 to 105775. -/
theorem rows037 : run test 105768 8 = true := by decide +kernel
/-- Rows 105776 to 105783. -/
theorem rows038 : run test 105776 8 = true := by decide +kernel
/-- Rows 105784 to 105791. -/
theorem rows039 : run test 105784 8 = true := by decide +kernel
/-- Rows 105792 to 105799. -/
theorem rows040 : run test 105792 8 = true := by decide +kernel
/-- Rows 105800 to 105807. -/
theorem rows041 : run test 105800 8 = true := by decide +kernel
/-- Rows 105808 to 105815. -/
theorem rows042 : run test 105808 8 = true := by decide +kernel
/-- Rows 105816 to 105823. -/
theorem rows043 : run test 105816 8 = true := by decide +kernel
/-- Rows 105824 to 105831. -/
theorem rows044 : run test 105824 8 = true := by decide +kernel
/-- Rows 105832 to 105839. -/
theorem rows045 : run test 105832 8 = true := by decide +kernel
/-- Rows 105840 to 105847. -/
theorem rows046 : run test 105840 8 = true := by decide +kernel
/-- Rows 105848 to 105855. -/
theorem rows047 : run test 105848 8 = true := by decide +kernel
/-- Rows 105856 to 105863. -/
theorem rows048 : run test 105856 8 = true := by decide +kernel
/-- Rows 105864 to 105871. -/
theorem rows049 : run test 105864 8 = true := by decide +kernel
/-- Rows 105872 to 105879. -/
theorem rows050 : run test 105872 8 = true := by decide +kernel
/-- Rows 105880 to 105887. -/
theorem rows051 : run test 105880 8 = true := by decide +kernel
/-- Rows 105888 to 105895. -/
theorem rows052 : run test 105888 8 = true := by decide +kernel
/-- Rows 105896 to 105903. -/
theorem rows053 : run test 105896 8 = true := by decide +kernel
/-- Rows 105904 to 105911. -/
theorem rows054 : run test 105904 8 = true := by decide +kernel
/-- Rows 105912 to 105919. -/
theorem rows055 : run test 105912 8 = true := by decide +kernel
/-- Rows 105920 to 105927. -/
theorem rows056 : run test 105920 8 = true := by decide +kernel
/-- Rows 105928 to 105935. -/
theorem rows057 : run test 105928 8 = true := by decide +kernel
/-- Rows 105936 to 105943. -/
theorem rows058 : run test 105936 8 = true := by decide +kernel
/-- Rows 105944 to 105951. -/
theorem rows059 : run test 105944 8 = true := by decide +kernel
/-- Rows 105952 to 105959. -/
theorem rows060 : run test 105952 8 = true := by decide +kernel
/-- Rows 105960 to 105967. -/
theorem rows061 : run test 105960 8 = true := by decide +kernel
/-- Rows 105968 to 105975. -/
theorem rows062 : run test 105968 8 = true := by decide +kernel
/-- Rows 105976 to 105983. -/
theorem rows063 : run test 105976 8 = true := by decide +kernel
/-- Rows 105984 to 105991. -/
theorem rows064 : run test 105984 8 = true := by decide +kernel
/-- Rows 105992 to 105999. -/
theorem rows065 : run test 105992 8 = true := by decide +kernel
/-- Rows 106000 to 106007. -/
theorem rows066 : run test 106000 8 = true := by decide +kernel
/-- Rows 106008 to 106015. -/
theorem rows067 : run test 106008 8 = true := by decide +kernel
/-- Rows 106016 to 106023. -/
theorem rows068 : run test 106016 8 = true := by decide +kernel
/-- Rows 106024 to 106031. -/
theorem rows069 : run test 106024 8 = true := by decide +kernel
/-- Rows 106032 to 106039. -/
theorem rows070 : run test 106032 8 = true := by decide +kernel
/-- Rows 106040 to 106047. -/
theorem rows071 : run test 106040 8 = true := by decide +kernel
/-- Rows 106048 to 106055. -/
theorem rows072 : run test 106048 8 = true := by decide +kernel
/-- Rows 106056 to 106063. -/
theorem rows073 : run test 106056 8 = true := by decide +kernel
/-- Rows 106064 to 106071. -/
theorem rows074 : run test 106064 8 = true := by decide +kernel
/-- Rows 106072 to 106079. -/
theorem rows075 : run test 106072 8 = true := by decide +kernel
/-- Rows 106080 to 106087. -/
theorem rows076 : run test 106080 8 = true := by decide +kernel
/-- Rows 106088 to 106095. -/
theorem rows077 : run test 106088 8 = true := by decide +kernel
/-- Rows 106096 to 106103. -/
theorem rows078 : run test 106096 8 = true := by decide +kernel
/-- Rows 106104 to 106111. -/
theorem rows079 : run test 106104 8 = true := by decide +kernel
/-- Rows 106112 to 106119. -/
theorem rows080 : run test 106112 8 = true := by decide +kernel
/-- Rows 106120 to 106127. -/
theorem rows081 : run test 106120 8 = true := by decide +kernel
/-- Rows 106128 to 106135. -/
theorem rows082 : run test 106128 8 = true := by decide +kernel
/-- Rows 106136 to 106143. -/
theorem rows083 : run test 106136 8 = true := by decide +kernel
/-- Rows 106144 to 106151. -/
theorem rows084 : run test 106144 8 = true := by decide +kernel
/-- Rows 106152 to 106159. -/
theorem rows085 : run test 106152 8 = true := by decide +kernel
/-- Rows 106160 to 106167. -/
theorem rows086 : run test 106160 8 = true := by decide +kernel
/-- Rows 106168 to 106175. -/
theorem rows087 : run test 106168 8 = true := by decide +kernel
/-- Rows 106176 to 106183. -/
theorem rows088 : run test 106176 8 = true := by decide +kernel
/-- Rows 106184 to 106191. -/
theorem rows089 : run test 106184 8 = true := by decide +kernel
/-- Rows 106192 to 106199. -/
theorem rows090 : run test 106192 8 = true := by decide +kernel
/-- Rows 106200 to 106207. -/
theorem rows091 : run test 106200 8 = true := by decide +kernel
/-- Rows 106208 to 106215. -/
theorem rows092 : run test 106208 8 = true := by decide +kernel
/-- Rows 106216 to 106223. -/
theorem rows093 : run test 106216 8 = true := by decide +kernel
/-- Rows 106224 to 106231. -/
theorem rows094 : run test 106224 8 = true := by decide +kernel
/-- Rows 106232 to 106239. -/
theorem rows095 : run test 106232 8 = true := by decide +kernel
/-- Rows 106240 to 106247. -/
theorem rows096 : run test 106240 8 = true := by decide +kernel
/-- Rows 106248 to 106255. -/
theorem rows097 : run test 106248 8 = true := by decide +kernel
/-- Rows 106256 to 106263. -/
theorem rows098 : run test 106256 8 = true := by decide +kernel
/-- Rows 106264 to 106271. -/
theorem rows099 : run test 106264 8 = true := by decide +kernel
/-- Rows 106272 to 106279. -/
theorem rows100 : run test 106272 8 = true := by decide +kernel
/-- Rows 106280 to 106287. -/
theorem rows101 : run test 106280 8 = true := by decide +kernel
/-- Rows 106288 to 106295. -/
theorem rows102 : run test 106288 8 = true := by decide +kernel
/-- Rows 106296 to 106303. -/
theorem rows103 : run test 106296 8 = true := by decide +kernel
/-- Rows 106304 to 106311. -/
theorem rows104 : run test 106304 8 = true := by decide +kernel
/-- Rows 106312 to 106319. -/
theorem rows105 : run test 106312 8 = true := by decide +kernel
/-- Rows 106320 to 106327. -/
theorem rows106 : run test 106320 8 = true := by decide +kernel
/-- Rows 106328 to 106335. -/
theorem rows107 : run test 106328 8 = true := by decide +kernel
/-- Rows 106336 to 106343. -/
theorem rows108 : run test 106336 8 = true := by decide +kernel
/-- Rows 106344 to 106351. -/
theorem rows109 : run test 106344 8 = true := by decide +kernel
/-- Rows 106352 to 106359. -/
theorem rows110 : run test 106352 8 = true := by decide +kernel
/-- Rows 106360 to 106367. -/
theorem rows111 : run test 106360 8 = true := by decide +kernel
/-- Rows 106368 to 106375. -/
theorem rows112 : run test 106368 8 = true := by decide +kernel
/-- Rows 106376 to 106383. -/
theorem rows113 : run test 106376 8 = true := by decide +kernel
/-- Rows 106384 to 106391. -/
theorem rows114 : run test 106384 8 = true := by decide +kernel
/-- Rows 106392 to 106399. -/
theorem rows115 : run test 106392 8 = true := by decide +kernel
/-- Rows 106400 to 106407. -/
theorem rows116 : run test 106400 8 = true := by decide +kernel
/-- Rows 106408 to 106415. -/
theorem rows117 : run test 106408 8 = true := by decide +kernel
/-- Rows 106416 to 106423. -/
theorem rows118 : run test 106416 8 = true := by decide +kernel
/-- Rows 106424 to 106431. -/
theorem rows119 : run test 106424 8 = true := by decide +kernel
/-- Rows 106432 to 106439. -/
theorem rows120 : run test 106432 8 = true := by decide +kernel
/-- Rows 106440 to 106447. -/
theorem rows121 : run test 106440 8 = true := by decide +kernel
/-- Rows 106448 to 106455. -/
theorem rows122 : run test 106448 8 = true := by decide +kernel
/-- Rows 106456 to 106463. -/
theorem rows123 : run test 106456 8 = true := by decide +kernel
/-- Rows 106464 to 106471. -/
theorem rows124 : run test 106464 8 = true := by decide +kernel
/-- Rows 106472 to 106479. -/
theorem rows125 : run test 106472 8 = true := by decide +kernel
/-- Rows 106480 to 106487. -/
theorem rows126 : run test 106480 8 = true := by decide +kernel
/-- Rows 106488 to 106495. -/
theorem rows127 : run test 106488 8 = true := by decide +kernel

/-- Rows 105472 to 105599 pass. -/
theorem upto0016 : Upto test 105472 128 :=
  Upto.nil (p := test) (a := 105472) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 105472 to 105727 pass. -/
theorem upto0032 : Upto test 105472 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 105472 to 105855 pass. -/
theorem upto0048 : Upto test 105472 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 105472 to 105983 pass. -/
theorem upto0064 : Upto test 105472 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 105472 to 106111 pass. -/
theorem upto0080 : Upto test 105472 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 105472 to 106239 pass. -/
theorem upto0096 : Upto test 105472 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 105472 to 106367 pass. -/
theorem upto0112 : Upto test 105472 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 105472 to 106495 pass. -/
theorem rows : Upto test 105472 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part103

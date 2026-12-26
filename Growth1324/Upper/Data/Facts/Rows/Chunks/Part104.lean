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
import Growth1324.Upper.Data.Rows.Outputs.Part047
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074

/-! Rows 106496 to 107519 of the row test, window 104 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part104` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part104
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[315,316,317,318,319,320,415,416,417,418,419],[104],[39,40,51,52],
    [3655,3656,3659,3660,3663,3664,3668,3669,3670,3671,3672,3673,3674,3675,3676,3698,3699,3702,3703,3704,3705,3706,
    3707,3708,3709,3710,3712,3713,3714,3715,3716,3717,3718,3719,3720,3723,3724,3725,3726,3727,3728,3729,3730,3731,
    3732,3733,3734,3735,3736,3737,3738,3739,3740,3741,3742,3743,3744,3745,3746,3747,3748,3749,3750,3751,3752,3753,
    3754,3755,3756,3757,3758,3759,3760,3761,3762,3763,3764,3765,3766,3767,3768,3769,3770,3771,3772,3773,3774,3775,
    3776,3777,3778,5726,5727,5728,5729,5730,5731,5732,5733,5734,5735,5736,5737,5738,5739,5740,5741,5742,5743,5744,
    5745,5746,5747,5748,5749,5750,5751,5752,5753,5754,5755,5756,5757,5758,5759,5760,5761,5762,5763,5764,5765,5766,
    5767,5768,5769,5770,5771,5772,5773,5774,5775,5776,5777,5778,5779,5780,5781,5782,5783,5784,5785,5786,5787,5788,
    5789,5790,5791,5792,5793,5794,5795,5796,5797,5798,5799,5800,5801,5802,5803,5804,5805,5806,5807,5808,5809,5810,
    5811,5812,5813,5814,5815,5816,5817,5818,5819,5820,5821,5822,5823,5824,5825,5826,5827,5828,5829,5830,5831,5832,
    5833,5834,5835,5836,5837,5838],[39,51,52],[354,355,358,360,361,362,363,364,365,488,489,490,491,492,493,494,495,
    496,497],[11,12],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 320 (.fork 317 (.fork 316 (.fork 315 (.one 315 Edges.chunk00315) (.one 316
    Edges.chunk00316)) (.one 317 Edges.chunk00317)) (.fork 319 (.fork 318 (.one 318 Edges.chunk00318) (.one 319
    Edges.chunk00319)) (.one 320 Edges.chunk00320))) (.fork 417 (.fork 416 (.fork 415 (.one 415 Edges.chunk00415)
    (.one 416 Edges.chunk00416)) (.one 417 Edges.chunk00417)) (.fork 418 (.one 418 Edges.chunk00418) (.one 419
    Edges.chunk00419))))
  gauge := ChunkTree.get (.one 104 Gauges.chunk00104)
  start := ChunkTree.get (.fork 40 (.fork 39 (.one 39 OutputStarts.chunk00039) (.one 40 OutputStarts.chunk00040))
    (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 52 OutputStarts.chunk00052)))
  out := ChunkTree.get (.fork 5736 (.fork 3738 (.fork 3710 (.fork 3674 (.fork 3668 (.fork 3660 (.fork 3656
    (.fork 3655 (.one 3655 Outputs.chunk03655) (.one 3656 Outputs.chunk03656)) (.fork 3659 (.one 3659
    Outputs.chunk03659) (.one 3660 Outputs.chunk03660))) (.fork 3664 (.fork 3663 (.one 3663 Outputs.chunk03663)
    (.one 3664 Outputs.chunk03664)) (.one 3668 Outputs.chunk03668))) (.fork 3671 (.fork 3670 (.fork 3669 (.one 3669
    Outputs.chunk03669) (.one 3670 Outputs.chunk03670)) (.one 3671 Outputs.chunk03671)) (.fork 3673 (.fork 3672
    (.one 3672 Outputs.chunk03672) (.one 3673 Outputs.chunk03673)) (.one 3674 Outputs.chunk03674)))) (.fork 3704
    (.fork 3699 (.fork 3676 (.fork 3675 (.one 3675 Outputs.chunk03675) (.one 3676 Outputs.chunk03676)) (.fork 3698
    (.one 3698 Outputs.chunk03698) (.one 3699 Outputs.chunk03699))) (.fork 3703 (.fork 3702 (.one 3702
    Outputs.chunk03702) (.one 3703 Outputs.chunk03703)) (.one 3704 Outputs.chunk03704))) (.fork 3707 (.fork 3706
    (.fork 3705 (.one 3705 Outputs.chunk03705) (.one 3706 Outputs.chunk03706)) (.one 3707 Outputs.chunk03707))
    (.fork 3709 (.fork 3708 (.one 3708 Outputs.chunk03708) (.one 3709 Outputs.chunk03709)) (.one 3710
    Outputs.chunk03710))))) (.fork 3726 (.fork 3718 (.fork 3715 (.fork 3713 (.fork 3712 (.one 3712
    Outputs.chunk03712) (.one 3713 Outputs.chunk03713)) (.fork 3714 (.one 3714 Outputs.chunk03714) (.one 3715
    Outputs.chunk03715))) (.fork 3717 (.fork 3716 (.one 3716 Outputs.chunk03716) (.one 3717 Outputs.chunk03717))
    (.one 3718 Outputs.chunk03718))) (.fork 3723 (.fork 3720 (.fork 3719 (.one 3719 Outputs.chunk03719) (.one 3720
    Outputs.chunk03720)) (.one 3723 Outputs.chunk03723)) (.fork 3725 (.fork 3724 (.one 3724 Outputs.chunk03724)
    (.one 3725 Outputs.chunk03725)) (.one 3726 Outputs.chunk03726)))) (.fork 3732 (.fork 3729 (.fork 3728 (.fork 3727
    (.one 3727 Outputs.chunk03727) (.one 3728 Outputs.chunk03728)) (.one 3729 Outputs.chunk03729)) (.fork 3731
    (.fork 3730 (.one 3730 Outputs.chunk03730) (.one 3731 Outputs.chunk03731)) (.one 3732 Outputs.chunk03732)))
    (.fork 3735 (.fork 3734 (.fork 3733 (.one 3733 Outputs.chunk03733) (.one 3734 Outputs.chunk03734)) (.one 3735
    Outputs.chunk03735)) (.fork 3737 (.fork 3736 (.one 3736 Outputs.chunk03736) (.one 3737 Outputs.chunk03737))
    (.one 3738 Outputs.chunk03738)))))) (.fork 3764 (.fork 3751 (.fork 3745 (.fork 3742 (.fork 3740 (.fork 3739
    (.one 3739 Outputs.chunk03739) (.one 3740 Outputs.chunk03740)) (.fork 3741 (.one 3741 Outputs.chunk03741)
    (.one 3742 Outputs.chunk03742))) (.fork 3744 (.fork 3743 (.one 3743 Outputs.chunk03743) (.one 3744
    Outputs.chunk03744)) (.one 3745 Outputs.chunk03745))) (.fork 3748 (.fork 3747 (.fork 3746 (.one 3746
    Outputs.chunk03746) (.one 3747 Outputs.chunk03747)) (.one 3748 Outputs.chunk03748)) (.fork 3750 (.fork 3749
    (.one 3749 Outputs.chunk03749) (.one 3750 Outputs.chunk03750)) (.one 3751 Outputs.chunk03751)))) (.fork 3758
    (.fork 3755 (.fork 3753 (.fork 3752 (.one 3752 Outputs.chunk03752) (.one 3753 Outputs.chunk03753)) (.fork 3754
    (.one 3754 Outputs.chunk03754) (.one 3755 Outputs.chunk03755))) (.fork 3757 (.fork 3756 (.one 3756
    Outputs.chunk03756) (.one 3757 Outputs.chunk03757)) (.one 3758 Outputs.chunk03758))) (.fork 3761 (.fork 3760
    (.fork 3759 (.one 3759 Outputs.chunk03759) (.one 3760 Outputs.chunk03760)) (.one 3761 Outputs.chunk03761))
    (.fork 3763 (.fork 3762 (.one 3762 Outputs.chunk03762) (.one 3763 Outputs.chunk03763)) (.one 3764
    Outputs.chunk03764))))) (.fork 3777 (.fork 3771 (.fork 3768 (.fork 3766 (.fork 3765 (.one 3765
    Outputs.chunk03765) (.one 3766 Outputs.chunk03766)) (.fork 3767 (.one 3767 Outputs.chunk03767) (.one 3768
    Outputs.chunk03768))) (.fork 3770 (.fork 3769 (.one 3769 Outputs.chunk03769) (.one 3770 Outputs.chunk03770))
    (.one 3771 Outputs.chunk03771))) (.fork 3774 (.fork 3773 (.fork 3772 (.one 3772 Outputs.chunk03772) (.one 3773
    Outputs.chunk03773)) (.one 3774 Outputs.chunk03774)) (.fork 3776 (.fork 3775 (.one 3775 Outputs.chunk03775)
    (.one 3776 Outputs.chunk03776)) (.one 3777 Outputs.chunk03777)))) (.fork 5730 (.fork 5727 (.fork 5726 (.fork 3778
    (.one 3778 Outputs.chunk03778) (.one 5726 Outputs.chunk05726)) (.one 5727 Outputs.chunk05727)) (.fork 5729
    (.fork 5728 (.one 5728 Outputs.chunk05728) (.one 5729 Outputs.chunk05729)) (.one 5730 Outputs.chunk05730)))
    (.fork 5733 (.fork 5732 (.fork 5731 (.one 5731 Outputs.chunk05731) (.one 5732 Outputs.chunk05732)) (.one 5733
    Outputs.chunk05733)) (.fork 5735 (.fork 5734 (.one 5734 Outputs.chunk05734) (.one 5735 Outputs.chunk05735))
    (.one 5736 Outputs.chunk05736))))))) (.fork 5787 (.fork 5762 (.fork 5749 (.fork 5743 (.fork 5740 (.fork 5738
    (.fork 5737 (.one 5737 Outputs.chunk05737) (.one 5738 Outputs.chunk05738)) (.fork 5739 (.one 5739
    Outputs.chunk05739) (.one 5740 Outputs.chunk05740))) (.fork 5742 (.fork 5741 (.one 5741 Outputs.chunk05741)
    (.one 5742 Outputs.chunk05742)) (.one 5743 Outputs.chunk05743))) (.fork 5746 (.fork 5745 (.fork 5744 (.one 5744
    Outputs.chunk05744) (.one 5745 Outputs.chunk05745)) (.one 5746 Outputs.chunk05746)) (.fork 5748 (.fork 5747
    (.one 5747 Outputs.chunk05747) (.one 5748 Outputs.chunk05748)) (.one 5749 Outputs.chunk05749)))) (.fork 5756
    (.fork 5753 (.fork 5751 (.fork 5750 (.one 5750 Outputs.chunk05750) (.one 5751 Outputs.chunk05751)) (.fork 5752
    (.one 5752 Outputs.chunk05752) (.one 5753 Outputs.chunk05753))) (.fork 5755 (.fork 5754 (.one 5754
    Outputs.chunk05754) (.one 5755 Outputs.chunk05755)) (.one 5756 Outputs.chunk05756))) (.fork 5759 (.fork 5758
    (.fork 5757 (.one 5757 Outputs.chunk05757) (.one 5758 Outputs.chunk05758)) (.one 5759 Outputs.chunk05759))
    (.fork 5761 (.fork 5760 (.one 5760 Outputs.chunk05760) (.one 5761 Outputs.chunk05761)) (.one 5762
    Outputs.chunk05762))))) (.fork 5775 (.fork 5769 (.fork 5766 (.fork 5764 (.fork 5763 (.one 5763
    Outputs.chunk05763) (.one 5764 Outputs.chunk05764)) (.fork 5765 (.one 5765 Outputs.chunk05765) (.one 5766
    Outputs.chunk05766))) (.fork 5768 (.fork 5767 (.one 5767 Outputs.chunk05767) (.one 5768 Outputs.chunk05768))
    (.one 5769 Outputs.chunk05769))) (.fork 5772 (.fork 5771 (.fork 5770 (.one 5770 Outputs.chunk05770) (.one 5771
    Outputs.chunk05771)) (.one 5772 Outputs.chunk05772)) (.fork 5774 (.fork 5773 (.one 5773 Outputs.chunk05773)
    (.one 5774 Outputs.chunk05774)) (.one 5775 Outputs.chunk05775)))) (.fork 5781 (.fork 5778 (.fork 5777 (.fork 5776
    (.one 5776 Outputs.chunk05776) (.one 5777 Outputs.chunk05777)) (.one 5778 Outputs.chunk05778)) (.fork 5780
    (.fork 5779 (.one 5779 Outputs.chunk05779) (.one 5780 Outputs.chunk05780)) (.one 5781 Outputs.chunk05781)))
    (.fork 5784 (.fork 5783 (.fork 5782 (.one 5782 Outputs.chunk05782) (.one 5783 Outputs.chunk05783)) (.one 5784
    Outputs.chunk05784)) (.fork 5786 (.fork 5785 (.one 5785 Outputs.chunk05785) (.one 5786 Outputs.chunk05786))
    (.one 5787 Outputs.chunk05787)))))) (.fork 5813 (.fork 5800 (.fork 5794 (.fork 5791 (.fork 5789 (.fork 5788
    (.one 5788 Outputs.chunk05788) (.one 5789 Outputs.chunk05789)) (.fork 5790 (.one 5790 Outputs.chunk05790)
    (.one 5791 Outputs.chunk05791))) (.fork 5793 (.fork 5792 (.one 5792 Outputs.chunk05792) (.one 5793
    Outputs.chunk05793)) (.one 5794 Outputs.chunk05794))) (.fork 5797 (.fork 5796 (.fork 5795 (.one 5795
    Outputs.chunk05795) (.one 5796 Outputs.chunk05796)) (.one 5797 Outputs.chunk05797)) (.fork 5799 (.fork 5798
    (.one 5798 Outputs.chunk05798) (.one 5799 Outputs.chunk05799)) (.one 5800 Outputs.chunk05800)))) (.fork 5807
    (.fork 5804 (.fork 5802 (.fork 5801 (.one 5801 Outputs.chunk05801) (.one 5802 Outputs.chunk05802)) (.fork 5803
    (.one 5803 Outputs.chunk05803) (.one 5804 Outputs.chunk05804))) (.fork 5806 (.fork 5805 (.one 5805
    Outputs.chunk05805) (.one 5806 Outputs.chunk05806)) (.one 5807 Outputs.chunk05807))) (.fork 5810 (.fork 5809
    (.fork 5808 (.one 5808 Outputs.chunk05808) (.one 5809 Outputs.chunk05809)) (.one 5810 Outputs.chunk05810))
    (.fork 5812 (.fork 5811 (.one 5811 Outputs.chunk05811) (.one 5812 Outputs.chunk05812)) (.one 5813
    Outputs.chunk05813))))) (.fork 5826 (.fork 5820 (.fork 5817 (.fork 5815 (.fork 5814 (.one 5814
    Outputs.chunk05814) (.one 5815 Outputs.chunk05815)) (.fork 5816 (.one 5816 Outputs.chunk05816) (.one 5817
    Outputs.chunk05817))) (.fork 5819 (.fork 5818 (.one 5818 Outputs.chunk05818) (.one 5819 Outputs.chunk05819))
    (.one 5820 Outputs.chunk05820))) (.fork 5823 (.fork 5822 (.fork 5821 (.one 5821 Outputs.chunk05821) (.one 5822
    Outputs.chunk05822)) (.one 5823 Outputs.chunk05823)) (.fork 5825 (.fork 5824 (.one 5824 Outputs.chunk05824)
    (.one 5825 Outputs.chunk05825)) (.one 5826 Outputs.chunk05826)))) (.fork 5832 (.fork 5829 (.fork 5828 (.fork 5827
    (.one 5827 Outputs.chunk05827) (.one 5828 Outputs.chunk05828)) (.one 5829 Outputs.chunk05829)) (.fork 5831
    (.fork 5830 (.one 5830 Outputs.chunk05830) (.one 5831 Outputs.chunk05831)) (.one 5832 Outputs.chunk05832)))
    (.fork 5835 (.fork 5834 (.fork 5833 (.one 5833 Outputs.chunk05833) (.one 5834 Outputs.chunk05834)) (.one 5835
    Outputs.chunk05835)) (.fork 5837 (.fork 5836 (.one 5836 Outputs.chunk05836) (.one 5837 Outputs.chunk05837))
    (.one 5838 Outputs.chunk05838))))))))
  cstart := ChunkTree.get (.fork 51 (.fork 39 (.one 39 CopyStarts.chunk00039) (.one 51 CopyStarts.chunk00051))
    (.one 52 CopyStarts.chunk00052))
  copy := ChunkTree.get (.fork 488 (.fork 361 (.fork 358 (.fork 355 (.fork 354 (.one 354 Copies.chunk00354) (.one 355
    Copies.chunk00355)) (.one 358 Copies.chunk00358)) (.fork 360 (.one 360 Copies.chunk00360) (.one 361
    Copies.chunk00361))) (.fork 364 (.fork 363 (.fork 362 (.one 362 Copies.chunk00362) (.one 363 Copies.chunk00363))
    (.one 364 Copies.chunk00364)) (.fork 365 (.one 365 Copies.chunk00365) (.one 488 Copies.chunk00488)))) (.fork 493
    (.fork 491 (.fork 490 (.fork 489 (.one 489 Copies.chunk00489) (.one 490 Copies.chunk00490)) (.one 491
    Copies.chunk00491)) (.fork 492 (.one 492 Copies.chunk00492) (.one 493 Copies.chunk00493))) (.fork 495 (.fork 494
    (.one 494 Copies.chunk00494) (.one 495 Copies.chunk00495)) (.fork 496 (.one 496 Copies.chunk00496) (.one 497
    Copies.chunk00497)))))
  label := ChunkTree.get (.fork 11 (.one 11 Labels.chunk00011) (.one 12 Labels.chunk00012))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 106496 to 106503. -/
theorem rows000 : run test 106496 8 = true := by decide +kernel
/-- Rows 106504 to 106511. -/
theorem rows001 : run test 106504 8 = true := by decide +kernel
/-- Rows 106512 to 106519. -/
theorem rows002 : run test 106512 8 = true := by decide +kernel
/-- Rows 106520 to 106527. -/
theorem rows003 : run test 106520 8 = true := by decide +kernel
/-- Rows 106528 to 106535. -/
theorem rows004 : run test 106528 8 = true := by decide +kernel
/-- Rows 106536 to 106543. -/
theorem rows005 : run test 106536 8 = true := by decide +kernel
/-- Rows 106544 to 106551. -/
theorem rows006 : run test 106544 8 = true := by decide +kernel
/-- Rows 106552 to 106559. -/
theorem rows007 : run test 106552 8 = true := by decide +kernel
/-- Rows 106560 to 106567. -/
theorem rows008 : run test 106560 8 = true := by decide +kernel
/-- Rows 106568 to 106575. -/
theorem rows009 : run test 106568 8 = true := by decide +kernel
/-- Rows 106576 to 106583. -/
theorem rows010 : run test 106576 8 = true := by decide +kernel
/-- Rows 106584 to 106591. -/
theorem rows011 : run test 106584 8 = true := by decide +kernel
/-- Rows 106592 to 106599. -/
theorem rows012 : run test 106592 8 = true := by decide +kernel
/-- Rows 106600 to 106607. -/
theorem rows013 : run test 106600 8 = true := by decide +kernel
/-- Rows 106608 to 106615. -/
theorem rows014 : run test 106608 8 = true := by decide +kernel
/-- Rows 106616 to 106623. -/
theorem rows015 : run test 106616 8 = true := by decide +kernel
/-- Rows 106624 to 106631. -/
theorem rows016 : run test 106624 8 = true := by decide +kernel
/-- Rows 106632 to 106639. -/
theorem rows017 : run test 106632 8 = true := by decide +kernel
/-- Rows 106640 to 106647. -/
theorem rows018 : run test 106640 8 = true := by decide +kernel
/-- Rows 106648 to 106655. -/
theorem rows019 : run test 106648 8 = true := by decide +kernel
/-- Rows 106656 to 106663. -/
theorem rows020 : run test 106656 8 = true := by decide +kernel
/-- Rows 106664 to 106671. -/
theorem rows021 : run test 106664 8 = true := by decide +kernel
/-- Rows 106672 to 106679. -/
theorem rows022 : run test 106672 8 = true := by decide +kernel
/-- Rows 106680 to 106687. -/
theorem rows023 : run test 106680 8 = true := by decide +kernel
/-- Rows 106688 to 106695. -/
theorem rows024 : run test 106688 8 = true := by decide +kernel
/-- Rows 106696 to 106703. -/
theorem rows025 : run test 106696 8 = true := by decide +kernel
/-- Rows 106704 to 106711. -/
theorem rows026 : run test 106704 8 = true := by decide +kernel
/-- Rows 106712 to 106719. -/
theorem rows027 : run test 106712 8 = true := by decide +kernel
/-- Rows 106720 to 106727. -/
theorem rows028 : run test 106720 8 = true := by decide +kernel
/-- Rows 106728 to 106735. -/
theorem rows029 : run test 106728 8 = true := by decide +kernel
/-- Rows 106736 to 106743. -/
theorem rows030 : run test 106736 8 = true := by decide +kernel
/-- Rows 106744 to 106751. -/
theorem rows031 : run test 106744 8 = true := by decide +kernel
/-- Rows 106752 to 106759. -/
theorem rows032 : run test 106752 8 = true := by decide +kernel
/-- Rows 106760 to 106767. -/
theorem rows033 : run test 106760 8 = true := by decide +kernel
/-- Rows 106768 to 106775. -/
theorem rows034 : run test 106768 8 = true := by decide +kernel
/-- Rows 106776 to 106783. -/
theorem rows035 : run test 106776 8 = true := by decide +kernel
/-- Rows 106784 to 106791. -/
theorem rows036 : run test 106784 8 = true := by decide +kernel
/-- Rows 106792 to 106799. -/
theorem rows037 : run test 106792 8 = true := by decide +kernel
/-- Rows 106800 to 106807. -/
theorem rows038 : run test 106800 8 = true := by decide +kernel
/-- Rows 106808 to 106815. -/
theorem rows039 : run test 106808 8 = true := by decide +kernel
/-- Rows 106816 to 106823. -/
theorem rows040 : run test 106816 8 = true := by decide +kernel
/-- Rows 106824 to 106831. -/
theorem rows041 : run test 106824 8 = true := by decide +kernel
/-- Rows 106832 to 106839. -/
theorem rows042 : run test 106832 8 = true := by decide +kernel
/-- Rows 106840 to 106847. -/
theorem rows043 : run test 106840 8 = true := by decide +kernel
/-- Rows 106848 to 106855. -/
theorem rows044 : run test 106848 8 = true := by decide +kernel
/-- Rows 106856 to 106863. -/
theorem rows045 : run test 106856 8 = true := by decide +kernel
/-- Rows 106864 to 106871. -/
theorem rows046 : run test 106864 8 = true := by decide +kernel
/-- Rows 106872 to 106879. -/
theorem rows047 : run test 106872 8 = true := by decide +kernel
/-- Rows 106880 to 106887. -/
theorem rows048 : run test 106880 8 = true := by decide +kernel
/-- Rows 106888 to 106895. -/
theorem rows049 : run test 106888 8 = true := by decide +kernel
/-- Rows 106896 to 106903. -/
theorem rows050 : run test 106896 8 = true := by decide +kernel
/-- Rows 106904 to 106911. -/
theorem rows051 : run test 106904 8 = true := by decide +kernel
/-- Rows 106912 to 106919. -/
theorem rows052 : run test 106912 8 = true := by decide +kernel
/-- Rows 106920 to 106927. -/
theorem rows053 : run test 106920 8 = true := by decide +kernel
/-- Rows 106928 to 106935. -/
theorem rows054 : run test 106928 8 = true := by decide +kernel
/-- Rows 106936 to 106943. -/
theorem rows055 : run test 106936 8 = true := by decide +kernel
/-- Rows 106944 to 106951. -/
theorem rows056 : run test 106944 8 = true := by decide +kernel
/-- Rows 106952 to 106959. -/
theorem rows057 : run test 106952 8 = true := by decide +kernel
/-- Rows 106960 to 106967. -/
theorem rows058 : run test 106960 8 = true := by decide +kernel
/-- Rows 106968 to 106975. -/
theorem rows059 : run test 106968 8 = true := by decide +kernel
/-- Rows 106976 to 106983. -/
theorem rows060 : run test 106976 8 = true := by decide +kernel
/-- Rows 106984 to 106991. -/
theorem rows061 : run test 106984 8 = true := by decide +kernel
/-- Rows 106992 to 106999. -/
theorem rows062 : run test 106992 8 = true := by decide +kernel
/-- Rows 107000 to 107007. -/
theorem rows063 : run test 107000 8 = true := by decide +kernel
/-- Rows 107008 to 107015. -/
theorem rows064 : run test 107008 8 = true := by decide +kernel
/-- Rows 107016 to 107023. -/
theorem rows065 : run test 107016 8 = true := by decide +kernel
/-- Rows 107024 to 107031. -/
theorem rows066 : run test 107024 8 = true := by decide +kernel
/-- Rows 107032 to 107039. -/
theorem rows067 : run test 107032 8 = true := by decide +kernel
/-- Rows 107040 to 107047. -/
theorem rows068 : run test 107040 8 = true := by decide +kernel
/-- Rows 107048 to 107055. -/
theorem rows069 : run test 107048 8 = true := by decide +kernel
/-- Rows 107056 to 107063. -/
theorem rows070 : run test 107056 8 = true := by decide +kernel
/-- Rows 107064 to 107071. -/
theorem rows071 : run test 107064 8 = true := by decide +kernel
/-- Rows 107072 to 107079. -/
theorem rows072 : run test 107072 8 = true := by decide +kernel
/-- Rows 107080 to 107087. -/
theorem rows073 : run test 107080 8 = true := by decide +kernel
/-- Rows 107088 to 107095. -/
theorem rows074 : run test 107088 8 = true := by decide +kernel
/-- Rows 107096 to 107103. -/
theorem rows075 : run test 107096 8 = true := by decide +kernel
/-- Rows 107104 to 107111. -/
theorem rows076 : run test 107104 8 = true := by decide +kernel
/-- Rows 107112 to 107119. -/
theorem rows077 : run test 107112 8 = true := by decide +kernel
/-- Rows 107120 to 107127. -/
theorem rows078 : run test 107120 8 = true := by decide +kernel
/-- Rows 107128 to 107135. -/
theorem rows079 : run test 107128 8 = true := by decide +kernel
/-- Rows 107136 to 107143. -/
theorem rows080 : run test 107136 8 = true := by decide +kernel
/-- Rows 107144 to 107151. -/
theorem rows081 : run test 107144 8 = true := by decide +kernel
/-- Rows 107152 to 107159. -/
theorem rows082 : run test 107152 8 = true := by decide +kernel
/-- Rows 107160 to 107167. -/
theorem rows083 : run test 107160 8 = true := by decide +kernel
/-- Rows 107168 to 107175. -/
theorem rows084 : run test 107168 8 = true := by decide +kernel
/-- Rows 107176 to 107183. -/
theorem rows085 : run test 107176 8 = true := by decide +kernel
/-- Rows 107184 to 107191. -/
theorem rows086 : run test 107184 8 = true := by decide +kernel
/-- Rows 107192 to 107199. -/
theorem rows087 : run test 107192 8 = true := by decide +kernel
/-- Rows 107200 to 107207. -/
theorem rows088 : run test 107200 8 = true := by decide +kernel
/-- Rows 107208 to 107215. -/
theorem rows089 : run test 107208 8 = true := by decide +kernel
/-- Rows 107216 to 107223. -/
theorem rows090 : run test 107216 8 = true := by decide +kernel
/-- Rows 107224 to 107231. -/
theorem rows091 : run test 107224 8 = true := by decide +kernel
/-- Rows 107232 to 107239. -/
theorem rows092 : run test 107232 8 = true := by decide +kernel
/-- Rows 107240 to 107247. -/
theorem rows093 : run test 107240 8 = true := by decide +kernel
/-- Rows 107248 to 107255. -/
theorem rows094 : run test 107248 8 = true := by decide +kernel
/-- Rows 107256 to 107263. -/
theorem rows095 : run test 107256 8 = true := by decide +kernel
/-- Rows 107264 to 107271. -/
theorem rows096 : run test 107264 8 = true := by decide +kernel
/-- Rows 107272 to 107279. -/
theorem rows097 : run test 107272 8 = true := by decide +kernel
/-- Rows 107280 to 107287. -/
theorem rows098 : run test 107280 8 = true := by decide +kernel
/-- Rows 107288 to 107295. -/
theorem rows099 : run test 107288 8 = true := by decide +kernel
/-- Rows 107296 to 107303. -/
theorem rows100 : run test 107296 8 = true := by decide +kernel
/-- Rows 107304 to 107311. -/
theorem rows101 : run test 107304 8 = true := by decide +kernel
/-- Rows 107312 to 107319. -/
theorem rows102 : run test 107312 8 = true := by decide +kernel
/-- Rows 107320 to 107327. -/
theorem rows103 : run test 107320 8 = true := by decide +kernel
/-- Rows 107328 to 107335. -/
theorem rows104 : run test 107328 8 = true := by decide +kernel
/-- Rows 107336 to 107343. -/
theorem rows105 : run test 107336 8 = true := by decide +kernel
/-- Rows 107344 to 107351. -/
theorem rows106 : run test 107344 8 = true := by decide +kernel
/-- Rows 107352 to 107359. -/
theorem rows107 : run test 107352 8 = true := by decide +kernel
/-- Rows 107360 to 107367. -/
theorem rows108 : run test 107360 8 = true := by decide +kernel
/-- Rows 107368 to 107375. -/
theorem rows109 : run test 107368 8 = true := by decide +kernel
/-- Rows 107376 to 107383. -/
theorem rows110 : run test 107376 8 = true := by decide +kernel
/-- Rows 107384 to 107391. -/
theorem rows111 : run test 107384 8 = true := by decide +kernel
/-- Rows 107392 to 107399. -/
theorem rows112 : run test 107392 8 = true := by decide +kernel
/-- Rows 107400 to 107407. -/
theorem rows113 : run test 107400 8 = true := by decide +kernel
/-- Rows 107408 to 107415. -/
theorem rows114 : run test 107408 8 = true := by decide +kernel
/-- Rows 107416 to 107423. -/
theorem rows115 : run test 107416 8 = true := by decide +kernel
/-- Rows 107424 to 107431. -/
theorem rows116 : run test 107424 8 = true := by decide +kernel
/-- Rows 107432 to 107439. -/
theorem rows117 : run test 107432 8 = true := by decide +kernel
/-- Rows 107440 to 107447. -/
theorem rows118 : run test 107440 8 = true := by decide +kernel
/-- Rows 107448 to 107455. -/
theorem rows119 : run test 107448 8 = true := by decide +kernel
/-- Rows 107456 to 107463. -/
theorem rows120 : run test 107456 8 = true := by decide +kernel
/-- Rows 107464 to 107471. -/
theorem rows121 : run test 107464 8 = true := by decide +kernel
/-- Rows 107472 to 107479. -/
theorem rows122 : run test 107472 8 = true := by decide +kernel
/-- Rows 107480 to 107487. -/
theorem rows123 : run test 107480 8 = true := by decide +kernel
/-- Rows 107488 to 107495. -/
theorem rows124 : run test 107488 8 = true := by decide +kernel
/-- Rows 107496 to 107503. -/
theorem rows125 : run test 107496 8 = true := by decide +kernel
/-- Rows 107504 to 107511. -/
theorem rows126 : run test 107504 8 = true := by decide +kernel
/-- Rows 107512 to 107519. -/
theorem rows127 : run test 107512 8 = true := by decide +kernel

/-- Rows 106496 to 106623 pass. -/
theorem upto0016 : Upto test 106496 128 :=
  Upto.nil (p := test) (a := 106496) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 106496 to 106751 pass. -/
theorem upto0032 : Upto test 106496 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 106496 to 106879 pass. -/
theorem upto0048 : Upto test 106496 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 106496 to 107007 pass. -/
theorem upto0064 : Upto test 106496 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 106496 to 107135 pass. -/
theorem upto0080 : Upto test 106496 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 106496 to 107263 pass. -/
theorem upto0096 : Upto test 106496 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 106496 to 107391 pass. -/
theorem upto0112 : Upto test 106496 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 106496 to 107519 pass. -/
theorem rows : Upto test 106496 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part104

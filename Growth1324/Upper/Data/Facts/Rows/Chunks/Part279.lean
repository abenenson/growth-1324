import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part172
import Growth1324.Upper.Data.Rows.Outputs.Part173

/-! Rows 285696 to 286719 of the row test, window 279 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part279` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part279
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[411,413,414,415,416,417,418,419,420,421,423,424,425,426,1115,1116,
    1117,1118,1119],[279],[51,52,53,139,140],[5666,5667,5668,5669,5670,5671,5672,5673,5683,5684,5685,5686,5687,5696,
    5697,5699,5700,5703,5704,5706,5707,5709,5710,5712,5713,5715,5716,5717,5718,5719,5720,5721,5722,5723,5724,5725,
    5726,5727,5728,5729,5732,5733,5736,5739,5740,5742,5745,5746,5747,5748,5749,5750,5751,5752,5753,5754,5755,5756,
    5757,5758,5762,5763,5765,5768,5769,5770,5771,5772,5774,5778,5779,5780,5781,5784,5787,5788,5789,5790,5791,5792,
    5793,5794,5795,5796,5797,5798,5799,5800,5801,5802,5803,5804,5805,5806,5807,5808,5809,5810,5811,5812,5813,5814,
    5815,5816,5817,5818,5819,5820,5821,5822,5823,5824,5825,5826,5827,5828,5829,5830,5831,5832,5833,5834,5835,5836,
    5837,5838,5839,5840,5843,5844,5847,5848,5849,5850,5851,5852,5853,5854,5855,5856,5857,5858,5859,5860,5861,5862,
    5863,5864,5865,5866,5867,5868,5869,5870,5871,5872,5873,5874,5875,5881,5882,5883,5884,5885,5886,5887,5888,5889,
    5897,5898,5901,5904,5907,5908,5909,5910,5911,5913,5914,5916,5917,5918,5919,5920,5921,5923,5926,5927,5928,5929,
    5930,5932,5935,5936,5937,5938,5939,5940,5941,5942,5943,5944,5945,5946,5947,5948,5949,5950,5951,5952,5953,5954,
    5955,13463,13464,13465,13466,13467,13468,13469,13470,13471,13472,13473,13474,13475,13476,13477,13478,13479,13480,
    13481,13482,13483,13484,13485,13486,13487,13488,13489,13490,13491,13492,13493,13494,13495,13496,13497,13498,13499,
    13500,13501,13502,13503,13504,13505,13506,13507,13508,13509,13510,13511,13512],[51,52,53,139,140],[482,483,484,
    485,486,487,488,489,490,491,492,493,494,495,496,497,498,499,500,501,503,505,506,507,508,509,917,918,919,920,921,
    922],[51,52],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 421 (.fork 416 (.fork 414 (.fork 413 (.fork 411 (.one 411 Edges.chunk00411) (.one 413
    Edges.chunk00413)) (.one 414 Edges.chunk00414)) (.fork 415 (.one 415 Edges.chunk00415) (.one 416
    Edges.chunk00416))) (.fork 419 (.fork 418 (.fork 417 (.one 417 Edges.chunk00417) (.one 418 Edges.chunk00418))
    (.one 419 Edges.chunk00419)) (.fork 420 (.one 420 Edges.chunk00420) (.one 421 Edges.chunk00421)))) (.fork 1115
    (.fork 425 (.fork 424 (.fork 423 (.one 423 Edges.chunk00423) (.one 424 Edges.chunk00424)) (.one 425
    Edges.chunk00425)) (.fork 426 (.one 426 Edges.chunk00426) (.one 1115 Edges.chunk01115))) (.fork 1117 (.fork 1116
    (.one 1116 Edges.chunk01116) (.one 1117 Edges.chunk01117)) (.fork 1118 (.one 1118 Edges.chunk01118) (.one 1119
    Edges.chunk01119)))))
  gauge := ChunkTree.get (.one 279 Gauges.chunk00279)
  start := ChunkTree.get (.fork 53 (.fork 52 (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 52
    OutputStarts.chunk00052)) (.one 53 OutputStarts.chunk00053)) (.fork 139 (.one 139 OutputStarts.chunk00139)
    (.one 140 OutputStarts.chunk00140)))
  out := ChunkTree.get (.fork 5848 (.fork 5770 (.fork 5722 (.fork 5700 (.fork 5683 (.fork 5670 (.fork 5668
    (.fork 5667 (.fork 5666 (.one 5666 Outputs.chunk05666) (.one 5667 Outputs.chunk05667)) (.one 5668
    Outputs.chunk05668)) (.fork 5669 (.one 5669 Outputs.chunk05669) (.one 5670 Outputs.chunk05670))) (.fork 5672
    (.fork 5671 (.one 5671 Outputs.chunk05671) (.one 5672 Outputs.chunk05672)) (.fork 5673 (.one 5673
    Outputs.chunk05673) (.one 5683 Outputs.chunk05683)))) (.fork 5687 (.fork 5685 (.fork 5684 (.one 5684
    Outputs.chunk05684) (.one 5685 Outputs.chunk05685)) (.fork 5686 (.one 5686 Outputs.chunk05686) (.one 5687
    Outputs.chunk05687))) (.fork 5697 (.fork 5696 (.one 5696 Outputs.chunk05696) (.one 5697 Outputs.chunk05697))
    (.fork 5699 (.one 5699 Outputs.chunk05699) (.one 5700 Outputs.chunk05700))))) (.fork 5713 (.fork 5707 (.fork 5704
    (.fork 5703 (.one 5703 Outputs.chunk05703) (.one 5704 Outputs.chunk05704)) (.fork 5706 (.one 5706
    Outputs.chunk05706) (.one 5707 Outputs.chunk05707))) (.fork 5710 (.fork 5709 (.one 5709 Outputs.chunk05709)
    (.one 5710 Outputs.chunk05710)) (.fork 5712 (.one 5712 Outputs.chunk05712) (.one 5713 Outputs.chunk05713))))
    (.fork 5718 (.fork 5716 (.fork 5715 (.one 5715 Outputs.chunk05715) (.one 5716 Outputs.chunk05716)) (.fork 5717
    (.one 5717 Outputs.chunk05717) (.one 5718 Outputs.chunk05718))) (.fork 5720 (.fork 5719 (.one 5719
    Outputs.chunk05719) (.one 5720 Outputs.chunk05720)) (.fork 5721 (.one 5721 Outputs.chunk05721) (.one 5722
    Outputs.chunk05722)))))) (.fork 5748 (.fork 5733 (.fork 5727 (.fork 5725 (.fork 5724 (.fork 5723 (.one 5723
    Outputs.chunk05723) (.one 5724 Outputs.chunk05724)) (.one 5725 Outputs.chunk05725)) (.fork 5726 (.one 5726
    Outputs.chunk05726) (.one 5727 Outputs.chunk05727))) (.fork 5729 (.fork 5728 (.one 5728 Outputs.chunk05728)
    (.one 5729 Outputs.chunk05729)) (.fork 5732 (.one 5732 Outputs.chunk05732) (.one 5733 Outputs.chunk05733))))
    (.fork 5742 (.fork 5739 (.fork 5736 (.one 5736 Outputs.chunk05736) (.one 5739 Outputs.chunk05739)) (.fork 5740
    (.one 5740 Outputs.chunk05740) (.one 5742 Outputs.chunk05742))) (.fork 5746 (.fork 5745 (.one 5745
    Outputs.chunk05745) (.one 5746 Outputs.chunk05746)) (.fork 5747 (.one 5747 Outputs.chunk05747) (.one 5748
    Outputs.chunk05748))))) (.fork 5756 (.fork 5752 (.fork 5750 (.fork 5749 (.one 5749 Outputs.chunk05749) (.one 5750
    Outputs.chunk05750)) (.fork 5751 (.one 5751 Outputs.chunk05751) (.one 5752 Outputs.chunk05752))) (.fork 5754
    (.fork 5753 (.one 5753 Outputs.chunk05753) (.one 5754 Outputs.chunk05754)) (.fork 5755 (.one 5755
    Outputs.chunk05755) (.one 5756 Outputs.chunk05756)))) (.fork 5763 (.fork 5758 (.fork 5757 (.one 5757
    Outputs.chunk05757) (.one 5758 Outputs.chunk05758)) (.fork 5762 (.one 5762 Outputs.chunk05762) (.one 5763
    Outputs.chunk05763))) (.fork 5768 (.fork 5765 (.one 5765 Outputs.chunk05765) (.one 5768 Outputs.chunk05768))
    (.fork 5769 (.one 5769 Outputs.chunk05769) (.one 5770 Outputs.chunk05770))))))) (.fork 5811 (.fork 5795
    (.fork 5787 (.fork 5779 (.fork 5774 (.fork 5772 (.fork 5771 (.one 5771 Outputs.chunk05771) (.one 5772
    Outputs.chunk05772)) (.one 5774 Outputs.chunk05774)) (.fork 5778 (.one 5778 Outputs.chunk05778) (.one 5779
    Outputs.chunk05779))) (.fork 5781 (.fork 5780 (.one 5780 Outputs.chunk05780) (.one 5781 Outputs.chunk05781))
    (.fork 5784 (.one 5784 Outputs.chunk05784) (.one 5787 Outputs.chunk05787)))) (.fork 5791 (.fork 5789 (.fork 5788
    (.one 5788 Outputs.chunk05788) (.one 5789 Outputs.chunk05789)) (.fork 5790 (.one 5790 Outputs.chunk05790)
    (.one 5791 Outputs.chunk05791))) (.fork 5793 (.fork 5792 (.one 5792 Outputs.chunk05792) (.one 5793
    Outputs.chunk05793)) (.fork 5794 (.one 5794 Outputs.chunk05794) (.one 5795 Outputs.chunk05795))))) (.fork 5803
    (.fork 5799 (.fork 5797 (.fork 5796 (.one 5796 Outputs.chunk05796) (.one 5797 Outputs.chunk05797)) (.fork 5798
    (.one 5798 Outputs.chunk05798) (.one 5799 Outputs.chunk05799))) (.fork 5801 (.fork 5800 (.one 5800
    Outputs.chunk05800) (.one 5801 Outputs.chunk05801)) (.fork 5802 (.one 5802 Outputs.chunk05802) (.one 5803
    Outputs.chunk05803)))) (.fork 5807 (.fork 5805 (.fork 5804 (.one 5804 Outputs.chunk05804) (.one 5805
    Outputs.chunk05805)) (.fork 5806 (.one 5806 Outputs.chunk05806) (.one 5807 Outputs.chunk05807))) (.fork 5809
    (.fork 5808 (.one 5808 Outputs.chunk05808) (.one 5809 Outputs.chunk05809)) (.fork 5810 (.one 5810
    Outputs.chunk05810) (.one 5811 Outputs.chunk05811)))))) (.fork 5828 (.fork 5820 (.fork 5816 (.fork 5814
    (.fork 5813 (.fork 5812 (.one 5812 Outputs.chunk05812) (.one 5813 Outputs.chunk05813)) (.one 5814
    Outputs.chunk05814)) (.fork 5815 (.one 5815 Outputs.chunk05815) (.one 5816 Outputs.chunk05816))) (.fork 5818
    (.fork 5817 (.one 5817 Outputs.chunk05817) (.one 5818 Outputs.chunk05818)) (.fork 5819 (.one 5819
    Outputs.chunk05819) (.one 5820 Outputs.chunk05820)))) (.fork 5824 (.fork 5822 (.fork 5821 (.one 5821
    Outputs.chunk05821) (.one 5822 Outputs.chunk05822)) (.fork 5823 (.one 5823 Outputs.chunk05823) (.one 5824
    Outputs.chunk05824))) (.fork 5826 (.fork 5825 (.one 5825 Outputs.chunk05825) (.one 5826 Outputs.chunk05826))
    (.fork 5827 (.one 5827 Outputs.chunk05827) (.one 5828 Outputs.chunk05828))))) (.fork 5836 (.fork 5832 (.fork 5830
    (.fork 5829 (.one 5829 Outputs.chunk05829) (.one 5830 Outputs.chunk05830)) (.fork 5831 (.one 5831
    Outputs.chunk05831) (.one 5832 Outputs.chunk05832))) (.fork 5834 (.fork 5833 (.one 5833 Outputs.chunk05833)
    (.one 5834 Outputs.chunk05834)) (.fork 5835 (.one 5835 Outputs.chunk05835) (.one 5836 Outputs.chunk05836))))
    (.fork 5840 (.fork 5838 (.fork 5837 (.one 5837 Outputs.chunk05837) (.one 5838 Outputs.chunk05838)) (.fork 5839
    (.one 5839 Outputs.chunk05839) (.one 5840 Outputs.chunk05840))) (.fork 5844 (.fork 5843 (.one 5843
    Outputs.chunk05843) (.one 5844 Outputs.chunk05844)) (.fork 5847 (.one 5847 Outputs.chunk05847) (.one 5848
    Outputs.chunk05848)))))))) (.fork 5940 (.fork 5886 (.fork 5865 (.fork 5857 (.fork 5853 (.fork 5851 (.fork 5850
    (.fork 5849 (.one 5849 Outputs.chunk05849) (.one 5850 Outputs.chunk05850)) (.one 5851 Outputs.chunk05851))
    (.fork 5852 (.one 5852 Outputs.chunk05852) (.one 5853 Outputs.chunk05853))) (.fork 5855 (.fork 5854 (.one 5854
    Outputs.chunk05854) (.one 5855 Outputs.chunk05855)) (.fork 5856 (.one 5856 Outputs.chunk05856) (.one 5857
    Outputs.chunk05857)))) (.fork 5861 (.fork 5859 (.fork 5858 (.one 5858 Outputs.chunk05858) (.one 5859
    Outputs.chunk05859)) (.fork 5860 (.one 5860 Outputs.chunk05860) (.one 5861 Outputs.chunk05861))) (.fork 5863
    (.fork 5862 (.one 5862 Outputs.chunk05862) (.one 5863 Outputs.chunk05863)) (.fork 5864 (.one 5864
    Outputs.chunk05864) (.one 5865 Outputs.chunk05865))))) (.fork 5873 (.fork 5869 (.fork 5867 (.fork 5866 (.one 5866
    Outputs.chunk05866) (.one 5867 Outputs.chunk05867)) (.fork 5868 (.one 5868 Outputs.chunk05868) (.one 5869
    Outputs.chunk05869))) (.fork 5871 (.fork 5870 (.one 5870 Outputs.chunk05870) (.one 5871 Outputs.chunk05871))
    (.fork 5872 (.one 5872 Outputs.chunk05872) (.one 5873 Outputs.chunk05873)))) (.fork 5882 (.fork 5875 (.fork 5874
    (.one 5874 Outputs.chunk05874) (.one 5875 Outputs.chunk05875)) (.fork 5881 (.one 5881 Outputs.chunk05881)
    (.one 5882 Outputs.chunk05882))) (.fork 5884 (.fork 5883 (.one 5883 Outputs.chunk05883) (.one 5884
    Outputs.chunk05884)) (.fork 5885 (.one 5885 Outputs.chunk05885) (.one 5886 Outputs.chunk05886)))))) (.fork 5918
    (.fork 5908 (.fork 5898 (.fork 5889 (.fork 5888 (.fork 5887 (.one 5887 Outputs.chunk05887) (.one 5888
    Outputs.chunk05888)) (.one 5889 Outputs.chunk05889)) (.fork 5897 (.one 5897 Outputs.chunk05897) (.one 5898
    Outputs.chunk05898))) (.fork 5904 (.fork 5901 (.one 5901 Outputs.chunk05901) (.one 5904 Outputs.chunk05904))
    (.fork 5907 (.one 5907 Outputs.chunk05907) (.one 5908 Outputs.chunk05908)))) (.fork 5913 (.fork 5910 (.fork 5909
    (.one 5909 Outputs.chunk05909) (.one 5910 Outputs.chunk05910)) (.fork 5911 (.one 5911 Outputs.chunk05911)
    (.one 5913 Outputs.chunk05913))) (.fork 5916 (.fork 5914 (.one 5914 Outputs.chunk05914) (.one 5916
    Outputs.chunk05916)) (.fork 5917 (.one 5917 Outputs.chunk05917) (.one 5918 Outputs.chunk05918))))) (.fork 5929
    (.fork 5923 (.fork 5920 (.fork 5919 (.one 5919 Outputs.chunk05919) (.one 5920 Outputs.chunk05920)) (.fork 5921
    (.one 5921 Outputs.chunk05921) (.one 5923 Outputs.chunk05923))) (.fork 5927 (.fork 5926 (.one 5926
    Outputs.chunk05926) (.one 5927 Outputs.chunk05927)) (.fork 5928 (.one 5928 Outputs.chunk05928) (.one 5929
    Outputs.chunk05929)))) (.fork 5936 (.fork 5932 (.fork 5930 (.one 5930 Outputs.chunk05930) (.one 5932
    Outputs.chunk05932)) (.fork 5935 (.one 5935 Outputs.chunk05935) (.one 5936 Outputs.chunk05936))) (.fork 5938
    (.fork 5937 (.one 5937 Outputs.chunk05937) (.one 5938 Outputs.chunk05938)) (.fork 5939 (.one 5939
    Outputs.chunk05939) (.one 5940 Outputs.chunk05940))))))) (.fork 13480 (.fork 13464 (.fork 5949 (.fork 5945
    (.fork 5943 (.fork 5942 (.fork 5941 (.one 5941 Outputs.chunk05941) (.one 5942 Outputs.chunk05942)) (.one 5943
    Outputs.chunk05943)) (.fork 5944 (.one 5944 Outputs.chunk05944) (.one 5945 Outputs.chunk05945))) (.fork 5947
    (.fork 5946 (.one 5946 Outputs.chunk05946) (.one 5947 Outputs.chunk05947)) (.fork 5948 (.one 5948
    Outputs.chunk05948) (.one 5949 Outputs.chunk05949)))) (.fork 5953 (.fork 5951 (.fork 5950 (.one 5950
    Outputs.chunk05950) (.one 5951 Outputs.chunk05951)) (.fork 5952 (.one 5952 Outputs.chunk05952) (.one 5953
    Outputs.chunk05953))) (.fork 5955 (.fork 5954 (.one 5954 Outputs.chunk05954) (.one 5955 Outputs.chunk05955))
    (.fork 13463 (.one 13463 Outputs.chunk13463) (.one 13464 Outputs.chunk13464))))) (.fork 13472 (.fork 13468
    (.fork 13466 (.fork 13465 (.one 13465 Outputs.chunk13465) (.one 13466 Outputs.chunk13466)) (.fork 13467
    (.one 13467 Outputs.chunk13467) (.one 13468 Outputs.chunk13468))) (.fork 13470 (.fork 13469 (.one 13469
    Outputs.chunk13469) (.one 13470 Outputs.chunk13470)) (.fork 13471 (.one 13471 Outputs.chunk13471) (.one 13472
    Outputs.chunk13472)))) (.fork 13476 (.fork 13474 (.fork 13473 (.one 13473 Outputs.chunk13473) (.one 13474
    Outputs.chunk13474)) (.fork 13475 (.one 13475 Outputs.chunk13475) (.one 13476 Outputs.chunk13476))) (.fork 13478
    (.fork 13477 (.one 13477 Outputs.chunk13477) (.one 13478 Outputs.chunk13478)) (.fork 13479 (.one 13479
    Outputs.chunk13479) (.one 13480 Outputs.chunk13480)))))) (.fork 13496 (.fork 13488 (.fork 13484 (.fork 13482
    (.fork 13481 (.one 13481 Outputs.chunk13481) (.one 13482 Outputs.chunk13482)) (.fork 13483 (.one 13483
    Outputs.chunk13483) (.one 13484 Outputs.chunk13484))) (.fork 13486 (.fork 13485 (.one 13485 Outputs.chunk13485)
    (.one 13486 Outputs.chunk13486)) (.fork 13487 (.one 13487 Outputs.chunk13487) (.one 13488 Outputs.chunk13488))))
    (.fork 13492 (.fork 13490 (.fork 13489 (.one 13489 Outputs.chunk13489) (.one 13490 Outputs.chunk13490))
    (.fork 13491 (.one 13491 Outputs.chunk13491) (.one 13492 Outputs.chunk13492))) (.fork 13494 (.fork 13493
    (.one 13493 Outputs.chunk13493) (.one 13494 Outputs.chunk13494)) (.fork 13495 (.one 13495 Outputs.chunk13495)
    (.one 13496 Outputs.chunk13496))))) (.fork 13504 (.fork 13500 (.fork 13498 (.fork 13497 (.one 13497
    Outputs.chunk13497) (.one 13498 Outputs.chunk13498)) (.fork 13499 (.one 13499 Outputs.chunk13499) (.one 13500
    Outputs.chunk13500))) (.fork 13502 (.fork 13501 (.one 13501 Outputs.chunk13501) (.one 13502 Outputs.chunk13502))
    (.fork 13503 (.one 13503 Outputs.chunk13503) (.one 13504 Outputs.chunk13504)))) (.fork 13508 (.fork 13506
    (.fork 13505 (.one 13505 Outputs.chunk13505) (.one 13506 Outputs.chunk13506)) (.fork 13507 (.one 13507
    Outputs.chunk13507) (.one 13508 Outputs.chunk13508))) (.fork 13510 (.fork 13509 (.one 13509 Outputs.chunk13509)
    (.one 13510 Outputs.chunk13510)) (.fork 13511 (.one 13511 Outputs.chunk13511) (.one 13512
    Outputs.chunk13512)))))))))
  cstart := ChunkTree.get (.fork 53 (.fork 52 (.fork 51 (.one 51 CopyStarts.chunk00051) (.one 52
    CopyStarts.chunk00052)) (.one 53 CopyStarts.chunk00053)) (.fork 139 (.one 139 CopyStarts.chunk00139) (.one 140
    CopyStarts.chunk00140)))
  copy := ChunkTree.get (.fork 497 (.fork 489 (.fork 485 (.fork 483 (.fork 482 (.one 482 Copies.chunk00482) (.one 483
    Copies.chunk00483)) (.fork 484 (.one 484 Copies.chunk00484) (.one 485 Copies.chunk00485))) (.fork 487 (.fork 486
    (.one 486 Copies.chunk00486) (.one 487 Copies.chunk00487)) (.fork 488 (.one 488 Copies.chunk00488) (.one 489
    Copies.chunk00489)))) (.fork 493 (.fork 491 (.fork 490 (.one 490 Copies.chunk00490) (.one 491 Copies.chunk00491))
    (.fork 492 (.one 492 Copies.chunk00492) (.one 493 Copies.chunk00493))) (.fork 495 (.fork 494 (.one 494
    Copies.chunk00494) (.one 495 Copies.chunk00495)) (.fork 496 (.one 496 Copies.chunk00496) (.one 497
    Copies.chunk00497))))) (.fork 507 (.fork 501 (.fork 499 (.fork 498 (.one 498 Copies.chunk00498) (.one 499
    Copies.chunk00499)) (.fork 500 (.one 500 Copies.chunk00500) (.one 501 Copies.chunk00501))) (.fork 505 (.fork 503
    (.one 503 Copies.chunk00503) (.one 505 Copies.chunk00505)) (.fork 506 (.one 506 Copies.chunk00506) (.one 507
    Copies.chunk00507)))) (.fork 918 (.fork 509 (.fork 508 (.one 508 Copies.chunk00508) (.one 509 Copies.chunk00509))
    (.fork 917 (.one 917 Copies.chunk00917) (.one 918 Copies.chunk00918))) (.fork 920 (.fork 919 (.one 919
    Copies.chunk00919) (.one 920 Copies.chunk00920)) (.fork 921 (.one 921 Copies.chunk00921) (.one 922
    Copies.chunk00922))))))
  label := ChunkTree.get (.fork 51 (.one 51 Labels.chunk00051) (.one 52 Labels.chunk00052))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 285696 to 285703. -/
theorem rows000 : run test 285696 8 = true := by decide +kernel
/-- Rows 285704 to 285711. -/
theorem rows001 : run test 285704 8 = true := by decide +kernel
/-- Rows 285712 to 285719. -/
theorem rows002 : run test 285712 8 = true := by decide +kernel
/-- Rows 285720 to 285727. -/
theorem rows003 : run test 285720 8 = true := by decide +kernel
/-- Rows 285728 to 285735. -/
theorem rows004 : run test 285728 8 = true := by decide +kernel
/-- Rows 285736 to 285743. -/
theorem rows005 : run test 285736 8 = true := by decide +kernel
/-- Rows 285744 to 285751. -/
theorem rows006 : run test 285744 8 = true := by decide +kernel
/-- Rows 285752 to 285759. -/
theorem rows007 : run test 285752 8 = true := by decide +kernel
/-- Rows 285760 to 285767. -/
theorem rows008 : run test 285760 8 = true := by decide +kernel
/-- Rows 285768 to 285775. -/
theorem rows009 : run test 285768 8 = true := by decide +kernel
/-- Rows 285776 to 285783. -/
theorem rows010 : run test 285776 8 = true := by decide +kernel
/-- Rows 285784 to 285791. -/
theorem rows011 : run test 285784 8 = true := by decide +kernel
/-- Rows 285792 to 285799. -/
theorem rows012 : run test 285792 8 = true := by decide +kernel
/-- Rows 285800 to 285807. -/
theorem rows013 : run test 285800 8 = true := by decide +kernel
/-- Rows 285808 to 285815. -/
theorem rows014 : run test 285808 8 = true := by decide +kernel
/-- Rows 285816 to 285823. -/
theorem rows015 : run test 285816 8 = true := by decide +kernel
/-- Rows 285824 to 285831. -/
theorem rows016 : run test 285824 8 = true := by decide +kernel
/-- Rows 285832 to 285839. -/
theorem rows017 : run test 285832 8 = true := by decide +kernel
/-- Rows 285840 to 285847. -/
theorem rows018 : run test 285840 8 = true := by decide +kernel
/-- Rows 285848 to 285855. -/
theorem rows019 : run test 285848 8 = true := by decide +kernel
/-- Rows 285856 to 285863. -/
theorem rows020 : run test 285856 8 = true := by decide +kernel
/-- Rows 285864 to 285871. -/
theorem rows021 : run test 285864 8 = true := by decide +kernel
/-- Rows 285872 to 285879. -/
theorem rows022 : run test 285872 8 = true := by decide +kernel
/-- Rows 285880 to 285887. -/
theorem rows023 : run test 285880 8 = true := by decide +kernel
/-- Rows 285888 to 285895. -/
theorem rows024 : run test 285888 8 = true := by decide +kernel
/-- Rows 285896 to 285903. -/
theorem rows025 : run test 285896 8 = true := by decide +kernel
/-- Rows 285904 to 285911. -/
theorem rows026 : run test 285904 8 = true := by decide +kernel
/-- Rows 285912 to 285919. -/
theorem rows027 : run test 285912 8 = true := by decide +kernel
/-- Rows 285920 to 285927. -/
theorem rows028 : run test 285920 8 = true := by decide +kernel
/-- Rows 285928 to 285935. -/
theorem rows029 : run test 285928 8 = true := by decide +kernel
/-- Rows 285936 to 285943. -/
theorem rows030 : run test 285936 8 = true := by decide +kernel
/-- Rows 285944 to 285951. -/
theorem rows031 : run test 285944 8 = true := by decide +kernel
/-- Rows 285952 to 285959. -/
theorem rows032 : run test 285952 8 = true := by decide +kernel
/-- Rows 285960 to 285967. -/
theorem rows033 : run test 285960 8 = true := by decide +kernel
/-- Rows 285968 to 285975. -/
theorem rows034 : run test 285968 8 = true := by decide +kernel
/-- Rows 285976 to 285983. -/
theorem rows035 : run test 285976 8 = true := by decide +kernel
/-- Rows 285984 to 285991. -/
theorem rows036 : run test 285984 8 = true := by decide +kernel
/-- Rows 285992 to 285999. -/
theorem rows037 : run test 285992 8 = true := by decide +kernel
/-- Rows 286000 to 286007. -/
theorem rows038 : run test 286000 8 = true := by decide +kernel
/-- Rows 286008 to 286015. -/
theorem rows039 : run test 286008 8 = true := by decide +kernel
/-- Rows 286016 to 286023. -/
theorem rows040 : run test 286016 8 = true := by decide +kernel
/-- Rows 286024 to 286031. -/
theorem rows041 : run test 286024 8 = true := by decide +kernel
/-- Rows 286032 to 286039. -/
theorem rows042 : run test 286032 8 = true := by decide +kernel
/-- Rows 286040 to 286047. -/
theorem rows043 : run test 286040 8 = true := by decide +kernel
/-- Rows 286048 to 286055. -/
theorem rows044 : run test 286048 8 = true := by decide +kernel
/-- Rows 286056 to 286063. -/
theorem rows045 : run test 286056 8 = true := by decide +kernel
/-- Rows 286064 to 286071. -/
theorem rows046 : run test 286064 8 = true := by decide +kernel
/-- Rows 286072 to 286079. -/
theorem rows047 : run test 286072 8 = true := by decide +kernel
/-- Rows 286080 to 286087. -/
theorem rows048 : run test 286080 8 = true := by decide +kernel
/-- Rows 286088 to 286095. -/
theorem rows049 : run test 286088 8 = true := by decide +kernel
/-- Rows 286096 to 286103. -/
theorem rows050 : run test 286096 8 = true := by decide +kernel
/-- Rows 286104 to 286111. -/
theorem rows051 : run test 286104 8 = true := by decide +kernel
/-- Rows 286112 to 286119. -/
theorem rows052 : run test 286112 8 = true := by decide +kernel
/-- Rows 286120 to 286127. -/
theorem rows053 : run test 286120 8 = true := by decide +kernel
/-- Rows 286128 to 286135. -/
theorem rows054 : run test 286128 8 = true := by decide +kernel
/-- Rows 286136 to 286143. -/
theorem rows055 : run test 286136 8 = true := by decide +kernel
/-- Rows 286144 to 286151. -/
theorem rows056 : run test 286144 8 = true := by decide +kernel
/-- Rows 286152 to 286159. -/
theorem rows057 : run test 286152 8 = true := by decide +kernel
/-- Rows 286160 to 286167. -/
theorem rows058 : run test 286160 8 = true := by decide +kernel
/-- Rows 286168 to 286175. -/
theorem rows059 : run test 286168 8 = true := by decide +kernel
/-- Rows 286176 to 286183. -/
theorem rows060 : run test 286176 8 = true := by decide +kernel
/-- Rows 286184 to 286191. -/
theorem rows061 : run test 286184 8 = true := by decide +kernel
/-- Rows 286192 to 286199. -/
theorem rows062 : run test 286192 8 = true := by decide +kernel
/-- Rows 286200 to 286207. -/
theorem rows063 : run test 286200 8 = true := by decide +kernel
/-- Rows 286208 to 286215. -/
theorem rows064 : run test 286208 8 = true := by decide +kernel
/-- Rows 286216 to 286223. -/
theorem rows065 : run test 286216 8 = true := by decide +kernel
/-- Rows 286224 to 286231. -/
theorem rows066 : run test 286224 8 = true := by decide +kernel
/-- Rows 286232 to 286239. -/
theorem rows067 : run test 286232 8 = true := by decide +kernel
/-- Rows 286240 to 286247. -/
theorem rows068 : run test 286240 8 = true := by decide +kernel
/-- Rows 286248 to 286255. -/
theorem rows069 : run test 286248 8 = true := by decide +kernel
/-- Rows 286256 to 286263. -/
theorem rows070 : run test 286256 8 = true := by decide +kernel
/-- Rows 286264 to 286271. -/
theorem rows071 : run test 286264 8 = true := by decide +kernel
/-- Rows 286272 to 286279. -/
theorem rows072 : run test 286272 8 = true := by decide +kernel
/-- Rows 286280 to 286287. -/
theorem rows073 : run test 286280 8 = true := by decide +kernel
/-- Rows 286288 to 286295. -/
theorem rows074 : run test 286288 8 = true := by decide +kernel
/-- Rows 286296 to 286303. -/
theorem rows075 : run test 286296 8 = true := by decide +kernel
/-- Rows 286304 to 286311. -/
theorem rows076 : run test 286304 8 = true := by decide +kernel
/-- Rows 286312 to 286319. -/
theorem rows077 : run test 286312 8 = true := by decide +kernel
/-- Rows 286320 to 286327. -/
theorem rows078 : run test 286320 8 = true := by decide +kernel
/-- Rows 286328 to 286335. -/
theorem rows079 : run test 286328 8 = true := by decide +kernel
/-- Rows 286336 to 286343. -/
theorem rows080 : run test 286336 8 = true := by decide +kernel
/-- Rows 286344 to 286351. -/
theorem rows081 : run test 286344 8 = true := by decide +kernel
/-- Rows 286352 to 286359. -/
theorem rows082 : run test 286352 8 = true := by decide +kernel
/-- Rows 286360 to 286367. -/
theorem rows083 : run test 286360 8 = true := by decide +kernel
/-- Rows 286368 to 286375. -/
theorem rows084 : run test 286368 8 = true := by decide +kernel
/-- Rows 286376 to 286383. -/
theorem rows085 : run test 286376 8 = true := by decide +kernel
/-- Rows 286384 to 286391. -/
theorem rows086 : run test 286384 8 = true := by decide +kernel
/-- Rows 286392 to 286399. -/
theorem rows087 : run test 286392 8 = true := by decide +kernel
/-- Rows 286400 to 286407. -/
theorem rows088 : run test 286400 8 = true := by decide +kernel
/-- Rows 286408 to 286415. -/
theorem rows089 : run test 286408 8 = true := by decide +kernel
/-- Rows 286416 to 286423. -/
theorem rows090 : run test 286416 8 = true := by decide +kernel
/-- Rows 286424 to 286431. -/
theorem rows091 : run test 286424 8 = true := by decide +kernel
/-- Rows 286432 to 286439. -/
theorem rows092 : run test 286432 8 = true := by decide +kernel
/-- Rows 286440 to 286447. -/
theorem rows093 : run test 286440 8 = true := by decide +kernel
/-- Rows 286448 to 286455. -/
theorem rows094 : run test 286448 8 = true := by decide +kernel
/-- Rows 286456 to 286463. -/
theorem rows095 : run test 286456 8 = true := by decide +kernel
/-- Rows 286464 to 286471. -/
theorem rows096 : run test 286464 8 = true := by decide +kernel
/-- Rows 286472 to 286479. -/
theorem rows097 : run test 286472 8 = true := by decide +kernel
/-- Rows 286480 to 286487. -/
theorem rows098 : run test 286480 8 = true := by decide +kernel
/-- Rows 286488 to 286495. -/
theorem rows099 : run test 286488 8 = true := by decide +kernel
/-- Rows 286496 to 286503. -/
theorem rows100 : run test 286496 8 = true := by decide +kernel
/-- Rows 286504 to 286511. -/
theorem rows101 : run test 286504 8 = true := by decide +kernel
/-- Rows 286512 to 286519. -/
theorem rows102 : run test 286512 8 = true := by decide +kernel
/-- Rows 286520 to 286527. -/
theorem rows103 : run test 286520 8 = true := by decide +kernel
/-- Rows 286528 to 286535. -/
theorem rows104 : run test 286528 8 = true := by decide +kernel
/-- Rows 286536 to 286543. -/
theorem rows105 : run test 286536 8 = true := by decide +kernel
/-- Rows 286544 to 286551. -/
theorem rows106 : run test 286544 8 = true := by decide +kernel
/-- Rows 286552 to 286559. -/
theorem rows107 : run test 286552 8 = true := by decide +kernel
/-- Rows 286560 to 286567. -/
theorem rows108 : run test 286560 8 = true := by decide +kernel
/-- Rows 286568 to 286575. -/
theorem rows109 : run test 286568 8 = true := by decide +kernel
/-- Rows 286576 to 286583. -/
theorem rows110 : run test 286576 8 = true := by decide +kernel
/-- Rows 286584 to 286591. -/
theorem rows111 : run test 286584 8 = true := by decide +kernel
/-- Rows 286592 to 286599. -/
theorem rows112 : run test 286592 8 = true := by decide +kernel
/-- Rows 286600 to 286607. -/
theorem rows113 : run test 286600 8 = true := by decide +kernel
/-- Rows 286608 to 286615. -/
theorem rows114 : run test 286608 8 = true := by decide +kernel
/-- Rows 286616 to 286623. -/
theorem rows115 : run test 286616 8 = true := by decide +kernel
/-- Rows 286624 to 286631. -/
theorem rows116 : run test 286624 8 = true := by decide +kernel
/-- Rows 286632 to 286639. -/
theorem rows117 : run test 286632 8 = true := by decide +kernel
/-- Rows 286640 to 286647. -/
theorem rows118 : run test 286640 8 = true := by decide +kernel
/-- Rows 286648 to 286655. -/
theorem rows119 : run test 286648 8 = true := by decide +kernel
/-- Rows 286656 to 286663. -/
theorem rows120 : run test 286656 8 = true := by decide +kernel
/-- Rows 286664 to 286671. -/
theorem rows121 : run test 286664 8 = true := by decide +kernel
/-- Rows 286672 to 286679. -/
theorem rows122 : run test 286672 8 = true := by decide +kernel
/-- Rows 286680 to 286687. -/
theorem rows123 : run test 286680 8 = true := by decide +kernel
/-- Rows 286688 to 286695. -/
theorem rows124 : run test 286688 8 = true := by decide +kernel
/-- Rows 286696 to 286703. -/
theorem rows125 : run test 286696 8 = true := by decide +kernel
/-- Rows 286704 to 286711. -/
theorem rows126 : run test 286704 8 = true := by decide +kernel
/-- Rows 286712 to 286719. -/
theorem rows127 : run test 286712 8 = true := by decide +kernel

/-- Rows 285696 to 285823 pass. -/
theorem upto0016 : Upto test 285696 128 :=
  Upto.nil (p := test) (a := 285696) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 285696 to 285951 pass. -/
theorem upto0032 : Upto test 285696 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 285696 to 286079 pass. -/
theorem upto0048 : Upto test 285696 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 285696 to 286207 pass. -/
theorem upto0064 : Upto test 285696 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 285696 to 286335 pass. -/
theorem upto0080 : Upto test 285696 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 285696 to 286463 pass. -/
theorem upto0096 : Upto test 285696 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 285696 to 286591 pass. -/
theorem upto0112 : Upto test 285696 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 285696 to 286719 pass. -/
theorem rows : Upto test 285696 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part279

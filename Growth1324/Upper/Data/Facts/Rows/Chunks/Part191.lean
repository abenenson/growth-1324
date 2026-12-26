import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part133

/-! Rows 195584 to 196607 of the row test, window 191 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part191` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part191
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[473,474,475,476,477,730,731,732,763,764,765,766,767],[191],[59,91,95,
    96],[6684,6685,6686,6687,6688,6689,6690,6691,6692,6693,6694,6695,6696,6697,6698,6700,6701,6702,6703,6704,6705,
    6706,6707,6708,6709,6710,6711,6712,6713,6714,6715,6716,6717,6718,6719,6720,6721,6722,6723,6724,6725,6726,6727,
    6728,6729,6730,6731,6732,6733,6734,6735,6736,6737,6738,6739,6740,6741,6742,6743,6744,6745,6746,6747,6748,6749,
    6750,6751,6752,6753,6754,6755,6756,6759,6760,6761,6762,6763,6764,6765,6766,6767,6768,6769,6770,6771,6772,6773,
    6774,6775,6776,6778,6779,6780,6781,6782,6783,6784,6785,6786,6787,6788,6789,6790,6791,6792,6793,6794,6795,6796,
    6797,6798,6799,6800,6801,6802,6803,6804,6805,6806,6807,6808,6809,6810,6811,6812,6813,9924,9926,9927,9928,9929,
    9930,9931,9932,9933,9934,9935,9936,9938,9939,9941,9943,9944,9945,9946,9947,9948,9949,10341,10342,10343,10344,
    10345,10346,10347,10348,10349,10350,10351,10352,10353,10354,10355,10356,10357,10358,10359,10360,10361,10362,10363,
    10364,10365,10366,10367,10368,10369,10370,10371,10372,10373,10374,10375,10376,10377,10378,10379,10380,10381,10382,
    10383,10384,10385,10386,10387,10388,10389,10390,10391,10392,10393,10394,10395,10396,10397,10398,10399,10400,10401,
    10402,10403,10404,10405],[59,91,95,96],[547,548,549,550,551,552,697,698,699,700,734],[31,32],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 731 (.fork 476 (.fork 474 (.fork 473 (.one 473 Edges.chunk00473) (.one 474
    Edges.chunk00474)) (.fork 475 (.one 475 Edges.chunk00475) (.one 476 Edges.chunk00476))) (.fork 730 (.fork 477
    (.one 477 Edges.chunk00477) (.one 730 Edges.chunk00730)) (.one 731 Edges.chunk00731))) (.fork 764 (.fork 763
    (.fork 732 (.one 732 Edges.chunk00732) (.one 763 Edges.chunk00763)) (.one 764 Edges.chunk00764)) (.fork 766
    (.fork 765 (.one 765 Edges.chunk00765) (.one 766 Edges.chunk00766)) (.one 767 Edges.chunk00767))))
  gauge := ChunkTree.get (.one 191 Gauges.chunk00191)
  start := ChunkTree.get (.fork 91 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 91 OutputStarts.chunk00091))
    (.fork 95 (.one 95 OutputStarts.chunk00095) (.one 96 OutputStarts.chunk00096)))
  out := ChunkTree.get (.fork 6794 (.fork 6738 (.fork 6711 (.fork 6697 (.fork 6690 (.fork 6687 (.fork 6685
    (.fork 6684 (.one 6684 Outputs.chunk06684) (.one 6685 Outputs.chunk06685)) (.fork 6686 (.one 6686
    Outputs.chunk06686) (.one 6687 Outputs.chunk06687))) (.fork 6689 (.fork 6688 (.one 6688 Outputs.chunk06688)
    (.one 6689 Outputs.chunk06689)) (.one 6690 Outputs.chunk06690))) (.fork 6694 (.fork 6692 (.fork 6691 (.one 6691
    Outputs.chunk06691) (.one 6692 Outputs.chunk06692)) (.fork 6693 (.one 6693 Outputs.chunk06693) (.one 6694
    Outputs.chunk06694))) (.fork 6696 (.fork 6695 (.one 6695 Outputs.chunk06695) (.one 6696 Outputs.chunk06696))
    (.one 6697 Outputs.chunk06697)))) (.fork 6705 (.fork 6702 (.fork 6700 (.fork 6698 (.one 6698 Outputs.chunk06698)
    (.one 6700 Outputs.chunk06700)) (.fork 6701 (.one 6701 Outputs.chunk06701) (.one 6702 Outputs.chunk06702)))
    (.fork 6704 (.fork 6703 (.one 6703 Outputs.chunk06703) (.one 6704 Outputs.chunk06704)) (.one 6705
    Outputs.chunk06705))) (.fork 6708 (.fork 6707 (.fork 6706 (.one 6706 Outputs.chunk06706) (.one 6707
    Outputs.chunk06707)) (.one 6708 Outputs.chunk06708)) (.fork 6710 (.fork 6709 (.one 6709 Outputs.chunk06709)
    (.one 6710 Outputs.chunk06710)) (.one 6711 Outputs.chunk06711))))) (.fork 6725 (.fork 6718 (.fork 6715
    (.fork 6713 (.fork 6712 (.one 6712 Outputs.chunk06712) (.one 6713 Outputs.chunk06713)) (.fork 6714 (.one 6714
    Outputs.chunk06714) (.one 6715 Outputs.chunk06715))) (.fork 6717 (.fork 6716 (.one 6716 Outputs.chunk06716)
    (.one 6717 Outputs.chunk06717)) (.one 6718 Outputs.chunk06718))) (.fork 6722 (.fork 6720 (.fork 6719 (.one 6719
    Outputs.chunk06719) (.one 6720 Outputs.chunk06720)) (.fork 6721 (.one 6721 Outputs.chunk06721) (.one 6722
    Outputs.chunk06722))) (.fork 6724 (.fork 6723 (.one 6723 Outputs.chunk06723) (.one 6724 Outputs.chunk06724))
    (.one 6725 Outputs.chunk06725)))) (.fork 6732 (.fork 6729 (.fork 6727 (.fork 6726 (.one 6726 Outputs.chunk06726)
    (.one 6727 Outputs.chunk06727)) (.fork 6728 (.one 6728 Outputs.chunk06728) (.one 6729 Outputs.chunk06729)))
    (.fork 6731 (.fork 6730 (.one 6730 Outputs.chunk06730) (.one 6731 Outputs.chunk06731)) (.one 6732
    Outputs.chunk06732))) (.fork 6735 (.fork 6734 (.fork 6733 (.one 6733 Outputs.chunk06733) (.one 6734
    Outputs.chunk06734)) (.one 6735 Outputs.chunk06735)) (.fork 6737 (.fork 6736 (.one 6736 Outputs.chunk06736)
    (.one 6737 Outputs.chunk06737)) (.one 6738 Outputs.chunk06738)))))) (.fork 6767 (.fork 6752 (.fork 6745
    (.fork 6742 (.fork 6740 (.fork 6739 (.one 6739 Outputs.chunk06739) (.one 6740 Outputs.chunk06740)) (.fork 6741
    (.one 6741 Outputs.chunk06741) (.one 6742 Outputs.chunk06742))) (.fork 6744 (.fork 6743 (.one 6743
    Outputs.chunk06743) (.one 6744 Outputs.chunk06744)) (.one 6745 Outputs.chunk06745))) (.fork 6749 (.fork 6747
    (.fork 6746 (.one 6746 Outputs.chunk06746) (.one 6747 Outputs.chunk06747)) (.fork 6748 (.one 6748
    Outputs.chunk06748) (.one 6749 Outputs.chunk06749))) (.fork 6751 (.fork 6750 (.one 6750 Outputs.chunk06750)
    (.one 6751 Outputs.chunk06751)) (.one 6752 Outputs.chunk06752)))) (.fork 6761 (.fork 6756 (.fork 6754 (.fork 6753
    (.one 6753 Outputs.chunk06753) (.one 6754 Outputs.chunk06754)) (.fork 6755 (.one 6755 Outputs.chunk06755)
    (.one 6756 Outputs.chunk06756))) (.fork 6760 (.fork 6759 (.one 6759 Outputs.chunk06759) (.one 6760
    Outputs.chunk06760)) (.one 6761 Outputs.chunk06761))) (.fork 6764 (.fork 6763 (.fork 6762 (.one 6762
    Outputs.chunk06762) (.one 6763 Outputs.chunk06763)) (.one 6764 Outputs.chunk06764)) (.fork 6766 (.fork 6765
    (.one 6765 Outputs.chunk06765) (.one 6766 Outputs.chunk06766)) (.one 6767 Outputs.chunk06767))))) (.fork 6781
    (.fork 6774 (.fork 6771 (.fork 6769 (.fork 6768 (.one 6768 Outputs.chunk06768) (.one 6769 Outputs.chunk06769))
    (.fork 6770 (.one 6770 Outputs.chunk06770) (.one 6771 Outputs.chunk06771))) (.fork 6773 (.fork 6772 (.one 6772
    Outputs.chunk06772) (.one 6773 Outputs.chunk06773)) (.one 6774 Outputs.chunk06774))) (.fork 6778 (.fork 6776
    (.fork 6775 (.one 6775 Outputs.chunk06775) (.one 6776 Outputs.chunk06776)) (.one 6778 Outputs.chunk06778))
    (.fork 6780 (.fork 6779 (.one 6779 Outputs.chunk06779) (.one 6780 Outputs.chunk06780)) (.one 6781
    Outputs.chunk06781)))) (.fork 6788 (.fork 6785 (.fork 6783 (.fork 6782 (.one 6782 Outputs.chunk06782) (.one 6783
    Outputs.chunk06783)) (.fork 6784 (.one 6784 Outputs.chunk06784) (.one 6785 Outputs.chunk06785))) (.fork 6787
    (.fork 6786 (.one 6786 Outputs.chunk06786) (.one 6787 Outputs.chunk06787)) (.one 6788 Outputs.chunk06788)))
    (.fork 6791 (.fork 6790 (.fork 6789 (.one 6789 Outputs.chunk06789) (.one 6790 Outputs.chunk06790)) (.one 6791
    Outputs.chunk06791)) (.fork 6793 (.fork 6792 (.one 6792 Outputs.chunk06792) (.one 6793 Outputs.chunk06793))
    (.one 6794 Outputs.chunk06794))))))) (.fork 10352 (.fork 9932 (.fork 6808 (.fork 6801 (.fork 6798 (.fork 6796
    (.fork 6795 (.one 6795 Outputs.chunk06795) (.one 6796 Outputs.chunk06796)) (.fork 6797 (.one 6797
    Outputs.chunk06797) (.one 6798 Outputs.chunk06798))) (.fork 6800 (.fork 6799 (.one 6799 Outputs.chunk06799)
    (.one 6800 Outputs.chunk06800)) (.one 6801 Outputs.chunk06801))) (.fork 6805 (.fork 6803 (.fork 6802 (.one 6802
    Outputs.chunk06802) (.one 6803 Outputs.chunk06803)) (.fork 6804 (.one 6804 Outputs.chunk06804) (.one 6805
    Outputs.chunk06805))) (.fork 6807 (.fork 6806 (.one 6806 Outputs.chunk06806) (.one 6807 Outputs.chunk06807))
    (.one 6808 Outputs.chunk06808)))) (.fork 9926 (.fork 6812 (.fork 6810 (.fork 6809 (.one 6809 Outputs.chunk06809)
    (.one 6810 Outputs.chunk06810)) (.fork 6811 (.one 6811 Outputs.chunk06811) (.one 6812 Outputs.chunk06812)))
    (.fork 9924 (.fork 6813 (.one 6813 Outputs.chunk06813) (.one 9924 Outputs.chunk09924)) (.one 9926
    Outputs.chunk09926))) (.fork 9929 (.fork 9928 (.fork 9927 (.one 9927 Outputs.chunk09927) (.one 9928
    Outputs.chunk09928)) (.one 9929 Outputs.chunk09929)) (.fork 9931 (.fork 9930 (.one 9930 Outputs.chunk09930)
    (.one 9931 Outputs.chunk09931)) (.one 9932 Outputs.chunk09932))))) (.fork 9948 (.fork 9941 (.fork 9936
    (.fork 9934 (.fork 9933 (.one 9933 Outputs.chunk09933) (.one 9934 Outputs.chunk09934)) (.fork 9935 (.one 9935
    Outputs.chunk09935) (.one 9936 Outputs.chunk09936))) (.fork 9939 (.fork 9938 (.one 9938 Outputs.chunk09938)
    (.one 9939 Outputs.chunk09939)) (.one 9941 Outputs.chunk09941))) (.fork 9945 (.fork 9944 (.fork 9943 (.one 9943
    Outputs.chunk09943) (.one 9944 Outputs.chunk09944)) (.one 9945 Outputs.chunk09945)) (.fork 9947 (.fork 9946
    (.one 9946 Outputs.chunk09946) (.one 9947 Outputs.chunk09947)) (.one 9948 Outputs.chunk09948)))) (.fork 10346
    (.fork 10343 (.fork 10341 (.fork 9949 (.one 9949 Outputs.chunk09949) (.one 10341 Outputs.chunk10341))
    (.fork 10342 (.one 10342 Outputs.chunk10342) (.one 10343 Outputs.chunk10343))) (.fork 10345 (.fork 10344
    (.one 10344 Outputs.chunk10344) (.one 10345 Outputs.chunk10345)) (.one 10346 Outputs.chunk10346))) (.fork 10349
    (.fork 10348 (.fork 10347 (.one 10347 Outputs.chunk10347) (.one 10348 Outputs.chunk10348)) (.one 10349
    Outputs.chunk10349)) (.fork 10351 (.fork 10350 (.one 10350 Outputs.chunk10350) (.one 10351 Outputs.chunk10351))
    (.one 10352 Outputs.chunk10352)))))) (.fork 10379 (.fork 10366 (.fork 10359 (.fork 10356 (.fork 10354
    (.fork 10353 (.one 10353 Outputs.chunk10353) (.one 10354 Outputs.chunk10354)) (.fork 10355 (.one 10355
    Outputs.chunk10355) (.one 10356 Outputs.chunk10356))) (.fork 10358 (.fork 10357 (.one 10357 Outputs.chunk10357)
    (.one 10358 Outputs.chunk10358)) (.one 10359 Outputs.chunk10359))) (.fork 10363 (.fork 10361 (.fork 10360
    (.one 10360 Outputs.chunk10360) (.one 10361 Outputs.chunk10361)) (.fork 10362 (.one 10362 Outputs.chunk10362)
    (.one 10363 Outputs.chunk10363))) (.fork 10365 (.fork 10364 (.one 10364 Outputs.chunk10364) (.one 10365
    Outputs.chunk10365)) (.one 10366 Outputs.chunk10366)))) (.fork 10373 (.fork 10370 (.fork 10368 (.fork 10367
    (.one 10367 Outputs.chunk10367) (.one 10368 Outputs.chunk10368)) (.fork 10369 (.one 10369 Outputs.chunk10369)
    (.one 10370 Outputs.chunk10370))) (.fork 10372 (.fork 10371 (.one 10371 Outputs.chunk10371) (.one 10372
    Outputs.chunk10372)) (.one 10373 Outputs.chunk10373))) (.fork 10376 (.fork 10375 (.fork 10374 (.one 10374
    Outputs.chunk10374) (.one 10375 Outputs.chunk10375)) (.one 10376 Outputs.chunk10376)) (.fork 10378 (.fork 10377
    (.one 10377 Outputs.chunk10377) (.one 10378 Outputs.chunk10378)) (.one 10379 Outputs.chunk10379))))) (.fork 10392
    (.fork 10386 (.fork 10383 (.fork 10381 (.fork 10380 (.one 10380 Outputs.chunk10380) (.one 10381
    Outputs.chunk10381)) (.fork 10382 (.one 10382 Outputs.chunk10382) (.one 10383 Outputs.chunk10383))) (.fork 10385
    (.fork 10384 (.one 10384 Outputs.chunk10384) (.one 10385 Outputs.chunk10385)) (.one 10386 Outputs.chunk10386)))
    (.fork 10389 (.fork 10388 (.fork 10387 (.one 10387 Outputs.chunk10387) (.one 10388 Outputs.chunk10388))
    (.one 10389 Outputs.chunk10389)) (.fork 10391 (.fork 10390 (.one 10390 Outputs.chunk10390) (.one 10391
    Outputs.chunk10391)) (.one 10392 Outputs.chunk10392)))) (.fork 10399 (.fork 10396 (.fork 10394 (.fork 10393
    (.one 10393 Outputs.chunk10393) (.one 10394 Outputs.chunk10394)) (.fork 10395 (.one 10395 Outputs.chunk10395)
    (.one 10396 Outputs.chunk10396))) (.fork 10398 (.fork 10397 (.one 10397 Outputs.chunk10397) (.one 10398
    Outputs.chunk10398)) (.one 10399 Outputs.chunk10399))) (.fork 10402 (.fork 10401 (.fork 10400 (.one 10400
    Outputs.chunk10400) (.one 10401 Outputs.chunk10401)) (.one 10402 Outputs.chunk10402)) (.fork 10404 (.fork 10403
    (.one 10403 Outputs.chunk10403) (.one 10404 Outputs.chunk10404)) (.one 10405 Outputs.chunk10405))))))))
  cstart := ChunkTree.get (.fork 91 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 91 CopyStarts.chunk00091))
    (.fork 95 (.one 95 CopyStarts.chunk00095) (.one 96 CopyStarts.chunk00096)))
  copy := ChunkTree.get (.fork 552 (.fork 549 (.fork 548 (.fork 547 (.one 547 Copies.chunk00547) (.one 548
    Copies.chunk00548)) (.one 549 Copies.chunk00549)) (.fork 551 (.fork 550 (.one 550 Copies.chunk00550) (.one 551
    Copies.chunk00551)) (.one 552 Copies.chunk00552))) (.fork 699 (.fork 698 (.fork 697 (.one 697 Copies.chunk00697)
    (.one 698 Copies.chunk00698)) (.one 699 Copies.chunk00699)) (.fork 700 (.one 700 Copies.chunk00700) (.one 734
    Copies.chunk00734))))
  label := ChunkTree.get (.fork 31 (.one 31 Labels.chunk00031) (.one 32 Labels.chunk00032))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 195584 to 195591. -/
theorem rows000 : run test 195584 8 = true := by decide +kernel
/-- Rows 195592 to 195599. -/
theorem rows001 : run test 195592 8 = true := by decide +kernel
/-- Rows 195600 to 195607. -/
theorem rows002 : run test 195600 8 = true := by decide +kernel
/-- Rows 195608 to 195615. -/
theorem rows003 : run test 195608 8 = true := by decide +kernel
/-- Rows 195616 to 195623. -/
theorem rows004 : run test 195616 8 = true := by decide +kernel
/-- Rows 195624 to 195631. -/
theorem rows005 : run test 195624 8 = true := by decide +kernel
/-- Rows 195632 to 195639. -/
theorem rows006 : run test 195632 8 = true := by decide +kernel
/-- Rows 195640 to 195647. -/
theorem rows007 : run test 195640 8 = true := by decide +kernel
/-- Rows 195648 to 195655. -/
theorem rows008 : run test 195648 8 = true := by decide +kernel
/-- Rows 195656 to 195663. -/
theorem rows009 : run test 195656 8 = true := by decide +kernel
/-- Rows 195664 to 195671. -/
theorem rows010 : run test 195664 8 = true := by decide +kernel
/-- Rows 195672 to 195679. -/
theorem rows011 : run test 195672 8 = true := by decide +kernel
/-- Rows 195680 to 195687. -/
theorem rows012 : run test 195680 8 = true := by decide +kernel
/-- Rows 195688 to 195695. -/
theorem rows013 : run test 195688 8 = true := by decide +kernel
/-- Rows 195696 to 195703. -/
theorem rows014 : run test 195696 8 = true := by decide +kernel
/-- Rows 195704 to 195711. -/
theorem rows015 : run test 195704 8 = true := by decide +kernel
/-- Rows 195712 to 195719. -/
theorem rows016 : run test 195712 8 = true := by decide +kernel
/-- Rows 195720 to 195727. -/
theorem rows017 : run test 195720 8 = true := by decide +kernel
/-- Rows 195728 to 195735. -/
theorem rows018 : run test 195728 8 = true := by decide +kernel
/-- Rows 195736 to 195743. -/
theorem rows019 : run test 195736 8 = true := by decide +kernel
/-- Rows 195744 to 195751. -/
theorem rows020 : run test 195744 8 = true := by decide +kernel
/-- Rows 195752 to 195759. -/
theorem rows021 : run test 195752 8 = true := by decide +kernel
/-- Rows 195760 to 195767. -/
theorem rows022 : run test 195760 8 = true := by decide +kernel
/-- Rows 195768 to 195775. -/
theorem rows023 : run test 195768 8 = true := by decide +kernel
/-- Rows 195776 to 195783. -/
theorem rows024 : run test 195776 8 = true := by decide +kernel
/-- Rows 195784 to 195791. -/
theorem rows025 : run test 195784 8 = true := by decide +kernel
/-- Rows 195792 to 195799. -/
theorem rows026 : run test 195792 8 = true := by decide +kernel
/-- Rows 195800 to 195807. -/
theorem rows027 : run test 195800 8 = true := by decide +kernel
/-- Rows 195808 to 195815. -/
theorem rows028 : run test 195808 8 = true := by decide +kernel
/-- Rows 195816 to 195823. -/
theorem rows029 : run test 195816 8 = true := by decide +kernel
/-- Rows 195824 to 195831. -/
theorem rows030 : run test 195824 8 = true := by decide +kernel
/-- Rows 195832 to 195839. -/
theorem rows031 : run test 195832 8 = true := by decide +kernel
/-- Rows 195840 to 195847. -/
theorem rows032 : run test 195840 8 = true := by decide +kernel
/-- Rows 195848 to 195855. -/
theorem rows033 : run test 195848 8 = true := by decide +kernel
/-- Rows 195856 to 195863. -/
theorem rows034 : run test 195856 8 = true := by decide +kernel
/-- Rows 195864 to 195871. -/
theorem rows035 : run test 195864 8 = true := by decide +kernel
/-- Rows 195872 to 195879. -/
theorem rows036 : run test 195872 8 = true := by decide +kernel
/-- Rows 195880 to 195887. -/
theorem rows037 : run test 195880 8 = true := by decide +kernel
/-- Rows 195888 to 195895. -/
theorem rows038 : run test 195888 8 = true := by decide +kernel
/-- Rows 195896 to 195903. -/
theorem rows039 : run test 195896 8 = true := by decide +kernel
/-- Rows 195904 to 195911. -/
theorem rows040 : run test 195904 8 = true := by decide +kernel
/-- Rows 195912 to 195919. -/
theorem rows041 : run test 195912 8 = true := by decide +kernel
/-- Rows 195920 to 195927. -/
theorem rows042 : run test 195920 8 = true := by decide +kernel
/-- Rows 195928 to 195935. -/
theorem rows043 : run test 195928 8 = true := by decide +kernel
/-- Rows 195936 to 195943. -/
theorem rows044 : run test 195936 8 = true := by decide +kernel
/-- Rows 195944 to 195951. -/
theorem rows045 : run test 195944 8 = true := by decide +kernel
/-- Rows 195952 to 195959. -/
theorem rows046 : run test 195952 8 = true := by decide +kernel
/-- Rows 195960 to 195967. -/
theorem rows047 : run test 195960 8 = true := by decide +kernel
/-- Rows 195968 to 195975. -/
theorem rows048 : run test 195968 8 = true := by decide +kernel
/-- Rows 195976 to 195983. -/
theorem rows049 : run test 195976 8 = true := by decide +kernel
/-- Rows 195984 to 195991. -/
theorem rows050 : run test 195984 8 = true := by decide +kernel
/-- Rows 195992 to 195999. -/
theorem rows051 : run test 195992 8 = true := by decide +kernel
/-- Rows 196000 to 196007. -/
theorem rows052 : run test 196000 8 = true := by decide +kernel
/-- Rows 196008 to 196015. -/
theorem rows053 : run test 196008 8 = true := by decide +kernel
/-- Rows 196016 to 196023. -/
theorem rows054 : run test 196016 8 = true := by decide +kernel
/-- Rows 196024 to 196031. -/
theorem rows055 : run test 196024 8 = true := by decide +kernel
/-- Rows 196032 to 196039. -/
theorem rows056 : run test 196032 8 = true := by decide +kernel
/-- Rows 196040 to 196047. -/
theorem rows057 : run test 196040 8 = true := by decide +kernel
/-- Rows 196048 to 196055. -/
theorem rows058 : run test 196048 8 = true := by decide +kernel
/-- Rows 196056 to 196063. -/
theorem rows059 : run test 196056 8 = true := by decide +kernel
/-- Rows 196064 to 196071. -/
theorem rows060 : run test 196064 8 = true := by decide +kernel
/-- Rows 196072 to 196079. -/
theorem rows061 : run test 196072 8 = true := by decide +kernel
/-- Rows 196080 to 196087. -/
theorem rows062 : run test 196080 8 = true := by decide +kernel
/-- Rows 196088 to 196095. -/
theorem rows063 : run test 196088 8 = true := by decide +kernel
/-- Rows 196096 to 196103. -/
theorem rows064 : run test 196096 8 = true := by decide +kernel
/-- Rows 196104 to 196111. -/
theorem rows065 : run test 196104 8 = true := by decide +kernel
/-- Rows 196112 to 196119. -/
theorem rows066 : run test 196112 8 = true := by decide +kernel
/-- Rows 196120 to 196127. -/
theorem rows067 : run test 196120 8 = true := by decide +kernel
/-- Rows 196128 to 196135. -/
theorem rows068 : run test 196128 8 = true := by decide +kernel
/-- Rows 196136 to 196143. -/
theorem rows069 : run test 196136 8 = true := by decide +kernel
/-- Rows 196144 to 196151. -/
theorem rows070 : run test 196144 8 = true := by decide +kernel
/-- Rows 196152 to 196159. -/
theorem rows071 : run test 196152 8 = true := by decide +kernel
/-- Rows 196160 to 196167. -/
theorem rows072 : run test 196160 8 = true := by decide +kernel
/-- Rows 196168 to 196175. -/
theorem rows073 : run test 196168 8 = true := by decide +kernel
/-- Rows 196176 to 196183. -/
theorem rows074 : run test 196176 8 = true := by decide +kernel
/-- Rows 196184 to 196191. -/
theorem rows075 : run test 196184 8 = true := by decide +kernel
/-- Rows 196192 to 196199. -/
theorem rows076 : run test 196192 8 = true := by decide +kernel
/-- Rows 196200 to 196207. -/
theorem rows077 : run test 196200 8 = true := by decide +kernel
/-- Rows 196208 to 196215. -/
theorem rows078 : run test 196208 8 = true := by decide +kernel
/-- Rows 196216 to 196223. -/
theorem rows079 : run test 196216 8 = true := by decide +kernel
/-- Rows 196224 to 196231. -/
theorem rows080 : run test 196224 8 = true := by decide +kernel
/-- Rows 196232 to 196239. -/
theorem rows081 : run test 196232 8 = true := by decide +kernel
/-- Rows 196240 to 196247. -/
theorem rows082 : run test 196240 8 = true := by decide +kernel
/-- Rows 196248 to 196255. -/
theorem rows083 : run test 196248 8 = true := by decide +kernel
/-- Rows 196256 to 196263. -/
theorem rows084 : run test 196256 8 = true := by decide +kernel
/-- Rows 196264 to 196271. -/
theorem rows085 : run test 196264 8 = true := by decide +kernel
/-- Rows 196272 to 196279. -/
theorem rows086 : run test 196272 8 = true := by decide +kernel
/-- Rows 196280 to 196287. -/
theorem rows087 : run test 196280 8 = true := by decide +kernel
/-- Rows 196288 to 196295. -/
theorem rows088 : run test 196288 8 = true := by decide +kernel
/-- Rows 196296 to 196303. -/
theorem rows089 : run test 196296 8 = true := by decide +kernel
/-- Rows 196304 to 196311. -/
theorem rows090 : run test 196304 8 = true := by decide +kernel
/-- Rows 196312 to 196319. -/
theorem rows091 : run test 196312 8 = true := by decide +kernel
/-- Rows 196320 to 196327. -/
theorem rows092 : run test 196320 8 = true := by decide +kernel
/-- Rows 196328 to 196335. -/
theorem rows093 : run test 196328 8 = true := by decide +kernel
/-- Rows 196336 to 196343. -/
theorem rows094 : run test 196336 8 = true := by decide +kernel
/-- Rows 196344 to 196351. -/
theorem rows095 : run test 196344 8 = true := by decide +kernel
/-- Rows 196352 to 196359. -/
theorem rows096 : run test 196352 8 = true := by decide +kernel
/-- Rows 196360 to 196367. -/
theorem rows097 : run test 196360 8 = true := by decide +kernel
/-- Rows 196368 to 196375. -/
theorem rows098 : run test 196368 8 = true := by decide +kernel
/-- Rows 196376 to 196383. -/
theorem rows099 : run test 196376 8 = true := by decide +kernel
/-- Rows 196384 to 196391. -/
theorem rows100 : run test 196384 8 = true := by decide +kernel
/-- Rows 196392 to 196399. -/
theorem rows101 : run test 196392 8 = true := by decide +kernel
/-- Rows 196400 to 196407. -/
theorem rows102 : run test 196400 8 = true := by decide +kernel
/-- Rows 196408 to 196415. -/
theorem rows103 : run test 196408 8 = true := by decide +kernel
/-- Rows 196416 to 196423. -/
theorem rows104 : run test 196416 8 = true := by decide +kernel
/-- Rows 196424 to 196431. -/
theorem rows105 : run test 196424 8 = true := by decide +kernel
/-- Rows 196432 to 196439. -/
theorem rows106 : run test 196432 8 = true := by decide +kernel
/-- Rows 196440 to 196447. -/
theorem rows107 : run test 196440 8 = true := by decide +kernel
/-- Rows 196448 to 196455. -/
theorem rows108 : run test 196448 8 = true := by decide +kernel
/-- Rows 196456 to 196463. -/
theorem rows109 : run test 196456 8 = true := by decide +kernel
/-- Rows 196464 to 196471. -/
theorem rows110 : run test 196464 8 = true := by decide +kernel
/-- Rows 196472 to 196479. -/
theorem rows111 : run test 196472 8 = true := by decide +kernel
/-- Rows 196480 to 196487. -/
theorem rows112 : run test 196480 8 = true := by decide +kernel
/-- Rows 196488 to 196495. -/
theorem rows113 : run test 196488 8 = true := by decide +kernel
/-- Rows 196496 to 196503. -/
theorem rows114 : run test 196496 8 = true := by decide +kernel
/-- Rows 196504 to 196511. -/
theorem rows115 : run test 196504 8 = true := by decide +kernel
/-- Rows 196512 to 196519. -/
theorem rows116 : run test 196512 8 = true := by decide +kernel
/-- Rows 196520 to 196527. -/
theorem rows117 : run test 196520 8 = true := by decide +kernel
/-- Rows 196528 to 196535. -/
theorem rows118 : run test 196528 8 = true := by decide +kernel
/-- Rows 196536 to 196543. -/
theorem rows119 : run test 196536 8 = true := by decide +kernel
/-- Rows 196544 to 196551. -/
theorem rows120 : run test 196544 8 = true := by decide +kernel
/-- Rows 196552 to 196559. -/
theorem rows121 : run test 196552 8 = true := by decide +kernel
/-- Rows 196560 to 196567. -/
theorem rows122 : run test 196560 8 = true := by decide +kernel
/-- Rows 196568 to 196575. -/
theorem rows123 : run test 196568 8 = true := by decide +kernel
/-- Rows 196576 to 196583. -/
theorem rows124 : run test 196576 8 = true := by decide +kernel
/-- Rows 196584 to 196591. -/
theorem rows125 : run test 196584 8 = true := by decide +kernel
/-- Rows 196592 to 196599. -/
theorem rows126 : run test 196592 8 = true := by decide +kernel
/-- Rows 196600 to 196607. -/
theorem rows127 : run test 196600 8 = true := by decide +kernel

/-- Rows 195584 to 195711 pass. -/
theorem upto0016 : Upto test 195584 128 :=
  Upto.nil (p := test) (a := 195584) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 195584 to 195839 pass. -/
theorem upto0032 : Upto test 195584 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 195584 to 195967 pass. -/
theorem upto0048 : Upto test 195584 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 195584 to 196095 pass. -/
theorem upto0064 : Upto test 195584 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 195584 to 196223 pass. -/
theorem upto0080 : Upto test 195584 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 195584 to 196351 pass. -/
theorem upto0096 : Upto test 195584 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 195584 to 196479 pass. -/
theorem upto0112 : Upto test 195584 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 195584 to 196607 pass. -/
theorem rows : Upto test 195584 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part191

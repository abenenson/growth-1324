import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Records.Part015
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Blocks.Part015
import Growth1324.Upper.Data.Rows.Blocks.Part016
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part130
import Growth1324.Upper.Data.Rows.Outputs.Part135
import Growth1324.Upper.Data.Rows.Outputs.Part168
import Growth1324.Upper.Data.Rows.Outputs.Part198
import Growth1324.Upper.Data.Rows.Outputs.Part199
import Growth1324.Upper.Data.Rows.Outputs.Part204

/-! Rows 380928 to 381951 of the row test, window 372 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part372` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part372
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[736,737,738,739,741,742,743,745,746,748,755,759,760,761,763,764,766,
    769,776,777,779,780,782,789,814,815,827,828,829,830,831,833,834,836,837,839,840,842,849,1087,1088,1089,1090,1410,
    1411,1412,1413,1414,1415,1416,1421,1422,1487,1488,1489,1490,1491],[372],[92,93,97,135,176,177,185,186],[10054,
    10150,10536,13148,15498,15499,15500,15501,15502,15503,15504,15505,15506,15507,15508,15509,15510,15511,15512,15513,
    15514,15515,15516,15518,15519,15520,15521,15522,15525,15526,15527,15528,15529,15530,15531,15558,15559,15560,15561,
    15562,15563,15564,15565,15566,15567,15970,15971,15972,15973,15974,15975,15976,15977,15978,15979,15980,15981,15982,
    15983,15984,15985,15986,15987,15988],[92,93,94,95,96,97,98,101,103,104,105,106,135,136,185,186],[706,707,708,709,
    710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,727,728,729,730,731,732,733,734,735,736,737,738,739,
    740,741,742,743,744,746,747,748,751,752,753,754,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,
    776,777,778,779,780,781,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,1165,1166],
    [106,107],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 829 (.fork 763 (.fork 745 (.fork 739 (.fork 737 (.fork 736 (.one 736 Edges.chunk00736)
    (.one 737 Edges.chunk00737)) (.fork 738 (.one 738 Edges.chunk00738) (.one 739 Edges.chunk00739))) (.fork 742
    (.fork 741 (.one 741 Edges.chunk00741) (.one 742 Edges.chunk00742)) (.fork 743 (.one 743 Edges.chunk00743)
    (.one 745 Edges.chunk00745)))) (.fork 759 (.fork 748 (.fork 746 (.one 746 Edges.chunk00746) (.one 748
    Edges.chunk00748)) (.fork 755 (.one 755 Edges.chunk00755) (.one 759 Edges.chunk00759))) (.fork 761 (.fork 760
    (.one 760 Edges.chunk00760) (.one 761 Edges.chunk00761)) (.one 763 Edges.chunk00763)))) (.fork 780 (.fork 776
    (.fork 766 (.fork 764 (.one 764 Edges.chunk00764) (.one 766 Edges.chunk00766)) (.fork 769 (.one 769
    Edges.chunk00769) (.one 776 Edges.chunk00776))) (.fork 779 (.fork 777 (.one 777 Edges.chunk00777) (.one 779
    Edges.chunk00779)) (.one 780 Edges.chunk00780))) (.fork 815 (.fork 789 (.fork 782 (.one 782 Edges.chunk00782)
    (.one 789 Edges.chunk00789)) (.fork 814 (.one 814 Edges.chunk00814) (.one 815 Edges.chunk00815))) (.fork 828
    (.fork 827 (.one 827 Edges.chunk00827) (.one 828 Edges.chunk00828)) (.one 829 Edges.chunk00829))))) (.fork 1090
    (.fork 839 (.fork 834 (.fork 831 (.fork 830 (.one 830 Edges.chunk00830) (.one 831 Edges.chunk00831)) (.fork 833
    (.one 833 Edges.chunk00833) (.one 834 Edges.chunk00834))) (.fork 837 (.fork 836 (.one 836 Edges.chunk00836)
    (.one 837 Edges.chunk00837)) (.one 839 Edges.chunk00839))) (.fork 1087 (.fork 842 (.fork 840 (.one 840
    Edges.chunk00840) (.one 842 Edges.chunk00842)) (.fork 849 (.one 849 Edges.chunk00849) (.one 1087
    Edges.chunk01087))) (.fork 1089 (.fork 1088 (.one 1088 Edges.chunk01088) (.one 1089 Edges.chunk01089)) (.one 1090
    Edges.chunk01090)))) (.fork 1416 (.fork 1413 (.fork 1411 (.fork 1410 (.one 1410 Edges.chunk01410) (.one 1411
    Edges.chunk01411)) (.fork 1412 (.one 1412 Edges.chunk01412) (.one 1413 Edges.chunk01413))) (.fork 1415
    (.fork 1414 (.one 1414 Edges.chunk01414) (.one 1415 Edges.chunk01415)) (.one 1416 Edges.chunk01416))) (.fork 1488
    (.fork 1422 (.fork 1421 (.one 1421 Edges.chunk01421) (.one 1422 Edges.chunk01422)) (.fork 1487 (.one 1487
    Edges.chunk01487) (.one 1488 Edges.chunk01488))) (.fork 1490 (.fork 1489 (.one 1489 Edges.chunk01489) (.one 1490
    Edges.chunk01490)) (.one 1491 Edges.chunk01491))))))
  gauge := ChunkTree.get (.one 372 Gauges.chunk00372)
  start := ChunkTree.get (.fork 135 (.fork 93 (.fork 92 (.one 92 OutputStarts.chunk00092) (.one 93
    OutputStarts.chunk00093)) (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 135 OutputStarts.chunk00135)))
    (.fork 177 (.fork 176 (.one 176 OutputStarts.chunk00176) (.one 177 OutputStarts.chunk00177)) (.fork 185 (.one 185
    OutputStarts.chunk00185) (.one 186 OutputStarts.chunk00186))))
  out := ChunkTree.get (.fork 15528 (.fork 15509 (.fork 15501 (.fork 13148 (.fork 10150 (.fork 10054 (.one 10054
    Outputs.chunk10054) (.one 10150 Outputs.chunk10150)) (.fork 10536 (.one 10536 Outputs.chunk10536) (.one 13148
    Outputs.chunk13148))) (.fork 15499 (.fork 15498 (.one 15498 Outputs.chunk15498) (.one 15499 Outputs.chunk15499))
    (.fork 15500 (.one 15500 Outputs.chunk15500) (.one 15501 Outputs.chunk15501)))) (.fork 15505 (.fork 15503
    (.fork 15502 (.one 15502 Outputs.chunk15502) (.one 15503 Outputs.chunk15503)) (.fork 15504 (.one 15504
    Outputs.chunk15504) (.one 15505 Outputs.chunk15505))) (.fork 15507 (.fork 15506 (.one 15506 Outputs.chunk15506)
    (.one 15507 Outputs.chunk15507)) (.fork 15508 (.one 15508 Outputs.chunk15508) (.one 15509 Outputs.chunk15509)))))
    (.fork 15518 (.fork 15513 (.fork 15511 (.fork 15510 (.one 15510 Outputs.chunk15510) (.one 15511
    Outputs.chunk15511)) (.fork 15512 (.one 15512 Outputs.chunk15512) (.one 15513 Outputs.chunk15513))) (.fork 15515
    (.fork 15514 (.one 15514 Outputs.chunk15514) (.one 15515 Outputs.chunk15515)) (.fork 15516 (.one 15516
    Outputs.chunk15516) (.one 15518 Outputs.chunk15518)))) (.fork 15522 (.fork 15520 (.fork 15519 (.one 15519
    Outputs.chunk15519) (.one 15520 Outputs.chunk15520)) (.fork 15521 (.one 15521 Outputs.chunk15521) (.one 15522
    Outputs.chunk15522))) (.fork 15526 (.fork 15525 (.one 15525 Outputs.chunk15525) (.one 15526 Outputs.chunk15526))
    (.fork 15527 (.one 15527 Outputs.chunk15527) (.one 15528 Outputs.chunk15528)))))) (.fork 15972 (.fork 15562
    (.fork 15558 (.fork 15530 (.fork 15529 (.one 15529 Outputs.chunk15529) (.one 15530 Outputs.chunk15530))
    (.fork 15531 (.one 15531 Outputs.chunk15531) (.one 15558 Outputs.chunk15558))) (.fork 15560 (.fork 15559
    (.one 15559 Outputs.chunk15559) (.one 15560 Outputs.chunk15560)) (.fork 15561 (.one 15561 Outputs.chunk15561)
    (.one 15562 Outputs.chunk15562)))) (.fork 15566 (.fork 15564 (.fork 15563 (.one 15563 Outputs.chunk15563)
    (.one 15564 Outputs.chunk15564)) (.fork 15565 (.one 15565 Outputs.chunk15565) (.one 15566 Outputs.chunk15566)))
    (.fork 15970 (.fork 15567 (.one 15567 Outputs.chunk15567) (.one 15970 Outputs.chunk15970)) (.fork 15971
    (.one 15971 Outputs.chunk15971) (.one 15972 Outputs.chunk15972))))) (.fork 15980 (.fork 15976 (.fork 15974
    (.fork 15973 (.one 15973 Outputs.chunk15973) (.one 15974 Outputs.chunk15974)) (.fork 15975 (.one 15975
    Outputs.chunk15975) (.one 15976 Outputs.chunk15976))) (.fork 15978 (.fork 15977 (.one 15977 Outputs.chunk15977)
    (.one 15978 Outputs.chunk15978)) (.fork 15979 (.one 15979 Outputs.chunk15979) (.one 15980 Outputs.chunk15980))))
    (.fork 15984 (.fork 15982 (.fork 15981 (.one 15981 Outputs.chunk15981) (.one 15982 Outputs.chunk15982))
    (.fork 15983 (.one 15983 Outputs.chunk15983) (.one 15984 Outputs.chunk15984))) (.fork 15986 (.fork 15985
    (.one 15985 Outputs.chunk15985) (.one 15986 Outputs.chunk15986)) (.fork 15987 (.one 15987 Outputs.chunk15987)
    (.one 15988 Outputs.chunk15988)))))))
  cstart := ChunkTree.get (.fork 101 (.fork 95 (.fork 93 (.fork 92 (.one 92 CopyStarts.chunk00092) (.one 93
    CopyStarts.chunk00093)) (.fork 94 (.one 94 CopyStarts.chunk00094) (.one 95 CopyStarts.chunk00095))) (.fork 97
    (.fork 96 (.one 96 CopyStarts.chunk00096) (.one 97 CopyStarts.chunk00097)) (.fork 98 (.one 98
    CopyStarts.chunk00098) (.one 101 CopyStarts.chunk00101)))) (.fork 106 (.fork 104 (.fork 103 (.one 103
    CopyStarts.chunk00103) (.one 104 CopyStarts.chunk00104)) (.fork 105 (.one 105 CopyStarts.chunk00105) (.one 106
    CopyStarts.chunk00106))) (.fork 136 (.fork 135 (.one 135 CopyStarts.chunk00135) (.one 136 CopyStarts.chunk00136))
    (.fork 185 (.one 185 CopyStarts.chunk00185) (.one 186 CopyStarts.chunk00186)))))
  copy := ChunkTree.get (.fork 754 (.fork 729 (.fork 716 (.fork 711 (.fork 708 (.fork 707 (.fork 706 (.one 706
    Copies.chunk00706) (.one 707 Copies.chunk00707)) (.one 708 Copies.chunk00708)) (.fork 710 (.fork 709 (.one 709
    Copies.chunk00709) (.one 710 Copies.chunk00710)) (.one 711 Copies.chunk00711))) (.fork 714 (.fork 713 (.fork 712
    (.one 712 Copies.chunk00712) (.one 713 Copies.chunk00713)) (.one 714 Copies.chunk00714)) (.fork 715 (.one 715
    Copies.chunk00715) (.one 716 Copies.chunk00716)))) (.fork 722 (.fork 719 (.fork 718 (.fork 717 (.one 717
    Copies.chunk00717) (.one 718 Copies.chunk00718)) (.one 719 Copies.chunk00719)) (.fork 721 (.fork 720 (.one 720
    Copies.chunk00720) (.one 721 Copies.chunk00721)) (.one 722 Copies.chunk00722))) (.fork 727 (.fork 724 (.fork 723
    (.one 723 Copies.chunk00723) (.one 724 Copies.chunk00724)) (.one 727 Copies.chunk00727)) (.fork 728 (.one 728
    Copies.chunk00728) (.one 729 Copies.chunk00729))))) (.fork 740 (.fork 735 (.fork 732 (.fork 731 (.fork 730
    (.one 730 Copies.chunk00730) (.one 731 Copies.chunk00731)) (.one 732 Copies.chunk00732)) (.fork 734 (.fork 733
    (.one 733 Copies.chunk00733) (.one 734 Copies.chunk00734)) (.one 735 Copies.chunk00735))) (.fork 738 (.fork 737
    (.fork 736 (.one 736 Copies.chunk00736) (.one 737 Copies.chunk00737)) (.one 738 Copies.chunk00738)) (.fork 739
    (.one 739 Copies.chunk00739) (.one 740 Copies.chunk00740)))) (.fork 747 (.fork 743 (.fork 742 (.fork 741
    (.one 741 Copies.chunk00741) (.one 742 Copies.chunk00742)) (.one 743 Copies.chunk00743)) (.fork 746 (.fork 744
    (.one 744 Copies.chunk00744) (.one 746 Copies.chunk00746)) (.one 747 Copies.chunk00747))) (.fork 752 (.fork 751
    (.fork 748 (.one 748 Copies.chunk00748) (.one 751 Copies.chunk00751)) (.one 752 Copies.chunk00752)) (.fork 753
    (.one 753 Copies.chunk00753) (.one 754 Copies.chunk00754)))))) (.fork 781 (.fork 770 (.fork 765 (.fork 762
    (.fork 761 (.fork 760 (.one 760 Copies.chunk00760) (.one 761 Copies.chunk00761)) (.one 762 Copies.chunk00762))
    (.fork 764 (.fork 763 (.one 763 Copies.chunk00763) (.one 764 Copies.chunk00764)) (.one 765 Copies.chunk00765)))
    (.fork 768 (.fork 767 (.fork 766 (.one 766 Copies.chunk00766) (.one 767 Copies.chunk00767)) (.one 768
    Copies.chunk00768)) (.fork 769 (.one 769 Copies.chunk00769) (.one 770 Copies.chunk00770)))) (.fork 776 (.fork 773
    (.fork 772 (.fork 771 (.one 771 Copies.chunk00771) (.one 772 Copies.chunk00772)) (.one 773 Copies.chunk00773))
    (.fork 775 (.fork 774 (.one 774 Copies.chunk00774) (.one 775 Copies.chunk00775)) (.one 776 Copies.chunk00776)))
    (.fork 779 (.fork 778 (.fork 777 (.one 777 Copies.chunk00777) (.one 778 Copies.chunk00778)) (.one 779
    Copies.chunk00779)) (.fork 780 (.one 780 Copies.chunk00780) (.one 781 Copies.chunk00781))))) (.fork 879
    (.fork 874 (.fork 871 (.fork 870 (.fork 869 (.one 869 Copies.chunk00869) (.one 870 Copies.chunk00870)) (.one 871
    Copies.chunk00871)) (.fork 873 (.fork 872 (.one 872 Copies.chunk00872) (.one 873 Copies.chunk00873)) (.one 874
    Copies.chunk00874))) (.fork 877 (.fork 876 (.fork 875 (.one 875 Copies.chunk00875) (.one 876 Copies.chunk00876))
    (.one 877 Copies.chunk00877)) (.fork 878 (.one 878 Copies.chunk00878) (.one 879 Copies.chunk00879)))) (.fork 884
    (.fork 882 (.fork 881 (.fork 880 (.one 880 Copies.chunk00880) (.one 881 Copies.chunk00881)) (.one 882
    Copies.chunk00882)) (.fork 883 (.one 883 Copies.chunk00883) (.one 884 Copies.chunk00884))) (.fork 887 (.fork 886
    (.fork 885 (.one 885 Copies.chunk00885) (.one 886 Copies.chunk00886)) (.one 887 Copies.chunk00887)) (.fork 1165
    (.one 1165 Copies.chunk01165) (.one 1166 Copies.chunk01166)))))))
  label := ChunkTree.get (.fork 106 (.one 106 Labels.chunk00106) (.one 107 Labels.chunk00107))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 380928 to 380935. -/
theorem rows000 : run test 380928 8 = true := by decide +kernel
/-- Rows 380936 to 380943. -/
theorem rows001 : run test 380936 8 = true := by decide +kernel
/-- Rows 380944 to 380951. -/
theorem rows002 : run test 380944 8 = true := by decide +kernel
/-- Rows 380952 to 380959. -/
theorem rows003 : run test 380952 8 = true := by decide +kernel
/-- Rows 380960 to 380967. -/
theorem rows004 : run test 380960 8 = true := by decide +kernel
/-- Rows 380968 to 380975. -/
theorem rows005 : run test 380968 8 = true := by decide +kernel
/-- Rows 380976 to 380983. -/
theorem rows006 : run test 380976 8 = true := by decide +kernel
/-- Rows 380984 to 380991. -/
theorem rows007 : run test 380984 8 = true := by decide +kernel
/-- Rows 380992 to 380999. -/
theorem rows008 : run test 380992 8 = true := by decide +kernel
/-- Rows 381000 to 381007. -/
theorem rows009 : run test 381000 8 = true := by decide +kernel
/-- Rows 381008 to 381015. -/
theorem rows010 : run test 381008 8 = true := by decide +kernel
/-- Rows 381016 to 381023. -/
theorem rows011 : run test 381016 8 = true := by decide +kernel
/-- Rows 381024 to 381031. -/
theorem rows012 : run test 381024 8 = true := by decide +kernel
/-- Rows 381032 to 381039. -/
theorem rows013 : run test 381032 8 = true := by decide +kernel
/-- Rows 381040 to 381047. -/
theorem rows014 : run test 381040 8 = true := by decide +kernel
/-- Rows 381048 to 381055. -/
theorem rows015 : run test 381048 8 = true := by decide +kernel
/-- Rows 381056 to 381063. -/
theorem rows016 : run test 381056 8 = true := by decide +kernel
/-- Rows 381064 to 381071. -/
theorem rows017 : run test 381064 8 = true := by decide +kernel
/-- Rows 381072 to 381079. -/
theorem rows018 : run test 381072 8 = true := by decide +kernel
/-- Rows 381080 to 381087. -/
theorem rows019 : run test 381080 8 = true := by decide +kernel
/-- Rows 381088 to 381095. -/
theorem rows020 : run test 381088 8 = true := by decide +kernel
/-- Rows 381096 to 381103. -/
theorem rows021 : run test 381096 8 = true := by decide +kernel
/-- Rows 381104 to 381111. -/
theorem rows022 : run test 381104 8 = true := by decide +kernel
/-- Rows 381112 to 381119. -/
theorem rows023 : run test 381112 8 = true := by decide +kernel
/-- Rows 381120 to 381127. -/
theorem rows024 : run test 381120 8 = true := by decide +kernel
/-- Rows 381128 to 381135. -/
theorem rows025 : run test 381128 8 = true := by decide +kernel
/-- Rows 381136 to 381143. -/
theorem rows026 : run test 381136 8 = true := by decide +kernel
/-- Rows 381144 to 381151. -/
theorem rows027 : run test 381144 8 = true := by decide +kernel
/-- Rows 381152 to 381159. -/
theorem rows028 : run test 381152 8 = true := by decide +kernel
/-- Rows 381160 to 381167. -/
theorem rows029 : run test 381160 8 = true := by decide +kernel
/-- Rows 381168 to 381175. -/
theorem rows030 : run test 381168 8 = true := by decide +kernel
/-- Rows 381176 to 381183. -/
theorem rows031 : run test 381176 8 = true := by decide +kernel
/-- Rows 381184 to 381191. -/
theorem rows032 : run test 381184 8 = true := by decide +kernel
/-- Rows 381192 to 381199. -/
theorem rows033 : run test 381192 8 = true := by decide +kernel
/-- Rows 381200 to 381207. -/
theorem rows034 : run test 381200 8 = true := by decide +kernel
/-- Rows 381208 to 381215. -/
theorem rows035 : run test 381208 8 = true := by decide +kernel
/-- Rows 381216 to 381223. -/
theorem rows036 : run test 381216 8 = true := by decide +kernel
/-- Rows 381224 to 381231. -/
theorem rows037 : run test 381224 8 = true := by decide +kernel
/-- Rows 381232 to 381239. -/
theorem rows038 : run test 381232 8 = true := by decide +kernel
/-- Rows 381240 to 381247. -/
theorem rows039 : run test 381240 8 = true := by decide +kernel
/-- Rows 381248 to 381255. -/
theorem rows040 : run test 381248 8 = true := by decide +kernel
/-- Rows 381256 to 381263. -/
theorem rows041 : run test 381256 8 = true := by decide +kernel
/-- Rows 381264 to 381271. -/
theorem rows042 : run test 381264 8 = true := by decide +kernel
/-- Rows 381272 to 381279. -/
theorem rows043 : run test 381272 8 = true := by decide +kernel
/-- Rows 381280 to 381287. -/
theorem rows044 : run test 381280 8 = true := by decide +kernel
/-- Rows 381288 to 381295. -/
theorem rows045 : run test 381288 8 = true := by decide +kernel
/-- Rows 381296 to 381303. -/
theorem rows046 : run test 381296 8 = true := by decide +kernel
/-- Rows 381304 to 381311. -/
theorem rows047 : run test 381304 8 = true := by decide +kernel
/-- Rows 381312 to 381319. -/
theorem rows048 : run test 381312 8 = true := by decide +kernel
/-- Rows 381320 to 381327. -/
theorem rows049 : run test 381320 8 = true := by decide +kernel
/-- Rows 381328 to 381335. -/
theorem rows050 : run test 381328 8 = true := by decide +kernel
/-- Rows 381336 to 381343. -/
theorem rows051 : run test 381336 8 = true := by decide +kernel
/-- Rows 381344 to 381351. -/
theorem rows052 : run test 381344 8 = true := by decide +kernel
/-- Rows 381352 to 381359. -/
theorem rows053 : run test 381352 8 = true := by decide +kernel
/-- Rows 381360 to 381367. -/
theorem rows054 : run test 381360 8 = true := by decide +kernel
/-- Rows 381368 to 381375. -/
theorem rows055 : run test 381368 8 = true := by decide +kernel
/-- Rows 381376 to 381383. -/
theorem rows056 : run test 381376 8 = true := by decide +kernel
/-- Rows 381384 to 381391. -/
theorem rows057 : run test 381384 8 = true := by decide +kernel
/-- Rows 381392 to 381399. -/
theorem rows058 : run test 381392 8 = true := by decide +kernel
/-- Rows 381400 to 381407. -/
theorem rows059 : run test 381400 8 = true := by decide +kernel
/-- Rows 381408 to 381415. -/
theorem rows060 : run test 381408 8 = true := by decide +kernel
/-- Rows 381416 to 381423. -/
theorem rows061 : run test 381416 8 = true := by decide +kernel
/-- Rows 381424 to 381431. -/
theorem rows062 : run test 381424 8 = true := by decide +kernel
/-- Rows 381432 to 381439. -/
theorem rows063 : run test 381432 8 = true := by decide +kernel
/-- Rows 381440 to 381447. -/
theorem rows064 : run test 381440 8 = true := by decide +kernel
/-- Rows 381448 to 381455. -/
theorem rows065 : run test 381448 8 = true := by decide +kernel
/-- Rows 381456 to 381463. -/
theorem rows066 : run test 381456 8 = true := by decide +kernel
/-- Rows 381464 to 381471. -/
theorem rows067 : run test 381464 8 = true := by decide +kernel
/-- Rows 381472 to 381479. -/
theorem rows068 : run test 381472 8 = true := by decide +kernel
/-- Rows 381480 to 381487. -/
theorem rows069 : run test 381480 8 = true := by decide +kernel
/-- Rows 381488 to 381495. -/
theorem rows070 : run test 381488 8 = true := by decide +kernel
/-- Rows 381496 to 381503. -/
theorem rows071 : run test 381496 8 = true := by decide +kernel
/-- Rows 381504 to 381511. -/
theorem rows072 : run test 381504 8 = true := by decide +kernel
/-- Rows 381512 to 381519. -/
theorem rows073 : run test 381512 8 = true := by decide +kernel
/-- Rows 381520 to 381527. -/
theorem rows074 : run test 381520 8 = true := by decide +kernel
/-- Rows 381528 to 381535. -/
theorem rows075 : run test 381528 8 = true := by decide +kernel
/-- Rows 381536 to 381543. -/
theorem rows076 : run test 381536 8 = true := by decide +kernel
/-- Rows 381544 to 381551. -/
theorem rows077 : run test 381544 8 = true := by decide +kernel
/-- Rows 381552 to 381559. -/
theorem rows078 : run test 381552 8 = true := by decide +kernel
/-- Rows 381560 to 381567. -/
theorem rows079 : run test 381560 8 = true := by decide +kernel
/-- Rows 381568 to 381575. -/
theorem rows080 : run test 381568 8 = true := by decide +kernel
/-- Rows 381576 to 381583. -/
theorem rows081 : run test 381576 8 = true := by decide +kernel
/-- Rows 381584 to 381591. -/
theorem rows082 : run test 381584 8 = true := by decide +kernel
/-- Rows 381592 to 381599. -/
theorem rows083 : run test 381592 8 = true := by decide +kernel
/-- Rows 381600 to 381607. -/
theorem rows084 : run test 381600 8 = true := by decide +kernel
/-- Rows 381608 to 381615. -/
theorem rows085 : run test 381608 8 = true := by decide +kernel
/-- Rows 381616 to 381623. -/
theorem rows086 : run test 381616 8 = true := by decide +kernel
/-- Rows 381624 to 381631. -/
theorem rows087 : run test 381624 8 = true := by decide +kernel
/-- Rows 381632 to 381639. -/
theorem rows088 : run test 381632 8 = true := by decide +kernel
/-- Rows 381640 to 381647. -/
theorem rows089 : run test 381640 8 = true := by decide +kernel
/-- Rows 381648 to 381655. -/
theorem rows090 : run test 381648 8 = true := by decide +kernel
/-- Rows 381656 to 381663. -/
theorem rows091 : run test 381656 8 = true := by decide +kernel
/-- Rows 381664 to 381671. -/
theorem rows092 : run test 381664 8 = true := by decide +kernel
/-- Rows 381672 to 381679. -/
theorem rows093 : run test 381672 8 = true := by decide +kernel
/-- Rows 381680 to 381687. -/
theorem rows094 : run test 381680 8 = true := by decide +kernel
/-- Rows 381688 to 381695. -/
theorem rows095 : run test 381688 8 = true := by decide +kernel
/-- Rows 381696 to 381703. -/
theorem rows096 : run test 381696 8 = true := by decide +kernel
/-- Rows 381704 to 381711. -/
theorem rows097 : run test 381704 8 = true := by decide +kernel
/-- Rows 381712 to 381719. -/
theorem rows098 : run test 381712 8 = true := by decide +kernel
/-- Rows 381720 to 381727. -/
theorem rows099 : run test 381720 8 = true := by decide +kernel
/-- Rows 381728 to 381735. -/
theorem rows100 : run test 381728 8 = true := by decide +kernel
/-- Rows 381736 to 381743. -/
theorem rows101 : run test 381736 8 = true := by decide +kernel
/-- Rows 381744 to 381751. -/
theorem rows102 : run test 381744 8 = true := by decide +kernel
/-- Rows 381752 to 381759. -/
theorem rows103 : run test 381752 8 = true := by decide +kernel
/-- Rows 381760 to 381767. -/
theorem rows104 : run test 381760 8 = true := by decide +kernel
/-- Rows 381768 to 381775. -/
theorem rows105 : run test 381768 8 = true := by decide +kernel
/-- Rows 381776 to 381783. -/
theorem rows106 : run test 381776 8 = true := by decide +kernel
/-- Rows 381784 to 381791. -/
theorem rows107 : run test 381784 8 = true := by decide +kernel
/-- Rows 381792 to 381799. -/
theorem rows108 : run test 381792 8 = true := by decide +kernel
/-- Rows 381800 to 381807. -/
theorem rows109 : run test 381800 8 = true := by decide +kernel
/-- Rows 381808 to 381815. -/
theorem rows110 : run test 381808 8 = true := by decide +kernel
/-- Rows 381816 to 381823. -/
theorem rows111 : run test 381816 8 = true := by decide +kernel
/-- Rows 381824 to 381831. -/
theorem rows112 : run test 381824 8 = true := by decide +kernel
/-- Rows 381832 to 381839. -/
theorem rows113 : run test 381832 8 = true := by decide +kernel
/-- Rows 381840 to 381847. -/
theorem rows114 : run test 381840 8 = true := by decide +kernel
/-- Rows 381848 to 381855. -/
theorem rows115 : run test 381848 8 = true := by decide +kernel
/-- Rows 381856 to 381863. -/
theorem rows116 : run test 381856 8 = true := by decide +kernel
/-- Rows 381864 to 381871. -/
theorem rows117 : run test 381864 8 = true := by decide +kernel
/-- Rows 381872 to 381879. -/
theorem rows118 : run test 381872 8 = true := by decide +kernel
/-- Rows 381880 to 381887. -/
theorem rows119 : run test 381880 8 = true := by decide +kernel
/-- Rows 381888 to 381895. -/
theorem rows120 : run test 381888 8 = true := by decide +kernel
/-- Rows 381896 to 381903. -/
theorem rows121 : run test 381896 8 = true := by decide +kernel
/-- Rows 381904 to 381911. -/
theorem rows122 : run test 381904 8 = true := by decide +kernel
/-- Rows 381912 to 381919. -/
theorem rows123 : run test 381912 8 = true := by decide +kernel
/-- Rows 381920 to 381927. -/
theorem rows124 : run test 381920 8 = true := by decide +kernel
/-- Rows 381928 to 381935. -/
theorem rows125 : run test 381928 8 = true := by decide +kernel
/-- Rows 381936 to 381943. -/
theorem rows126 : run test 381936 8 = true := by decide +kernel
/-- Rows 381944 to 381951. -/
theorem rows127 : run test 381944 8 = true := by decide +kernel

/-- Rows 380928 to 381055 pass. -/
theorem upto0016 : Upto test 380928 128 :=
  Upto.nil (p := test) (a := 380928) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 380928 to 381183 pass. -/
theorem upto0032 : Upto test 380928 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 380928 to 381311 pass. -/
theorem upto0048 : Upto test 380928 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 380928 to 381439 pass. -/
theorem upto0064 : Upto test 380928 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 380928 to 381567 pass. -/
theorem upto0080 : Upto test 380928 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 380928 to 381695 pass. -/
theorem upto0096 : Upto test 380928 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 380928 to 381823 pass. -/
theorem upto0112 : Upto test 380928 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 380928 to 381951 pass. -/
theorem rows : Upto test 380928 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part372

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part001
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part003
import Growth1324.Upper.Data.Rows.Outputs.Part004
import Growth1324.Upper.Data.Rows.Outputs.Part009
import Growth1324.Upper.Data.Rows.Outputs.Part010
import Growth1324.Upper.Data.Rows.Outputs.Part011

/-! Rows 6144 to 7167 of the row test, window 6 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part006` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part006
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[1,7,8,9,10,11,24,25,26,27],[6],[0,1,3],[35,36,37,38,39,40,41,42,48,
    49,50,51,52,53,54,249,250,251,252,253,254,255,256,261,262,263,264,265,266,267,268,285,286,287,288,289,290,291,292,
    293,294,295,296,297,298,299,300,301,302,303,304,305,308,309,310,311,312,315,316,317,318,319,320,323,324,325,326,
    327,331,332,333,334,335,336,337,338,339,340,341,342,345,346,347,348,349,352,353,354,355,356,363,370,768,769,770,
    771,772,773,774,775,776,777,778,779,780,781,782,783,784,785,786,787,788,789,790,791,792,793,794,795,796,797,798,
    799,800,801,802,803,804,805,806,807,808,809,810,811,812,813,814,815,816,817,818,819,820,821,822,823,824,825,826,
    827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,845,846,847,848,849,850,851,852,853,854,
    855,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,
    883,884,885,886,887,888,889,890,891,892,893,894,895],[0,1,3],[21,26,91,92,93,94,95,96,97,98],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 10 (.fork 8 (.fork 7 (.fork 1 (.one 1 Edges.chunk00001) (.one 7 Edges.chunk00007))
    (.one 8 Edges.chunk00008)) (.fork 9 (.one 9 Edges.chunk00009) (.one 10 Edges.chunk00010))) (.fork 25 (.fork 24
    (.fork 11 (.one 11 Edges.chunk00011) (.one 24 Edges.chunk00024)) (.one 25 Edges.chunk00025)) (.fork 26 (.one 26
    Edges.chunk00026) (.one 27 Edges.chunk00027))))
  gauge := ChunkTree.get (.one 6 Gauges.chunk00006)
  start := ChunkTree.get (.fork 1 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 1 OutputStarts.chunk00001)) (.one 3
    OutputStarts.chunk00003))
  out := ChunkTree.get (.fork 785 (.fork 310 (.fork 265 (.fork 53 (.fork 41 (.fork 38 (.fork 36 (.fork 35 (.one 35
    Outputs.chunk00035) (.one 36 Outputs.chunk00036)) (.fork 37 (.one 37 Outputs.chunk00037) (.one 38
    Outputs.chunk00038))) (.fork 40 (.fork 39 (.one 39 Outputs.chunk00039) (.one 40 Outputs.chunk00040)) (.one 41
    Outputs.chunk00041))) (.fork 50 (.fork 48 (.fork 42 (.one 42 Outputs.chunk00042) (.one 48 Outputs.chunk00048))
    (.fork 49 (.one 49 Outputs.chunk00049) (.one 50 Outputs.chunk00050))) (.fork 52 (.fork 51 (.one 51
    Outputs.chunk00051) (.one 52 Outputs.chunk00052)) (.one 53 Outputs.chunk00053)))) (.fork 254 (.fork 251
    (.fork 249 (.fork 54 (.one 54 Outputs.chunk00054) (.one 249 Outputs.chunk00249)) (.fork 250 (.one 250
    Outputs.chunk00250) (.one 251 Outputs.chunk00251))) (.fork 253 (.fork 252 (.one 252 Outputs.chunk00252) (.one 253
    Outputs.chunk00253)) (.one 254 Outputs.chunk00254))) (.fork 262 (.fork 256 (.fork 255 (.one 255
    Outputs.chunk00255) (.one 256 Outputs.chunk00256)) (.fork 261 (.one 261 Outputs.chunk00261) (.one 262
    Outputs.chunk00262))) (.fork 264 (.fork 263 (.one 263 Outputs.chunk00263) (.one 264 Outputs.chunk00264))
    (.one 265 Outputs.chunk00265))))) (.fork 295 (.fork 288 (.fork 285 (.fork 267 (.fork 266 (.one 266
    Outputs.chunk00266) (.one 267 Outputs.chunk00267)) (.fork 268 (.one 268 Outputs.chunk00268) (.one 285
    Outputs.chunk00285))) (.fork 287 (.fork 286 (.one 286 Outputs.chunk00286) (.one 287 Outputs.chunk00287))
    (.one 288 Outputs.chunk00288))) (.fork 292 (.fork 290 (.fork 289 (.one 289 Outputs.chunk00289) (.one 290
    Outputs.chunk00290)) (.fork 291 (.one 291 Outputs.chunk00291) (.one 292 Outputs.chunk00292))) (.fork 294
    (.fork 293 (.one 293 Outputs.chunk00293) (.one 294 Outputs.chunk00294)) (.one 295 Outputs.chunk00295))))
    (.fork 302 (.fork 299 (.fork 297 (.fork 296 (.one 296 Outputs.chunk00296) (.one 297 Outputs.chunk00297))
    (.fork 298 (.one 298 Outputs.chunk00298) (.one 299 Outputs.chunk00299))) (.fork 301 (.fork 300 (.one 300
    Outputs.chunk00300) (.one 301 Outputs.chunk00301)) (.one 302 Outputs.chunk00302))) (.fork 305 (.fork 304
    (.fork 303 (.one 303 Outputs.chunk00303) (.one 304 Outputs.chunk00304)) (.one 305 Outputs.chunk00305)) (.fork 309
    (.fork 308 (.one 308 Outputs.chunk00308) (.one 309 Outputs.chunk00309)) (.one 310 Outputs.chunk00310))))))
    (.fork 347 (.fork 331 (.fork 319 (.fork 316 (.fork 312 (.fork 311 (.one 311 Outputs.chunk00311) (.one 312
    Outputs.chunk00312)) (.fork 315 (.one 315 Outputs.chunk00315) (.one 316 Outputs.chunk00316))) (.fork 318
    (.fork 317 (.one 317 Outputs.chunk00317) (.one 318 Outputs.chunk00318)) (.one 319 Outputs.chunk00319)))
    (.fork 325 (.fork 323 (.fork 320 (.one 320 Outputs.chunk00320) (.one 323 Outputs.chunk00323)) (.fork 324
    (.one 324 Outputs.chunk00324) (.one 325 Outputs.chunk00325))) (.fork 327 (.fork 326 (.one 326 Outputs.chunk00326)
    (.one 327 Outputs.chunk00327)) (.one 331 Outputs.chunk00331)))) (.fork 338 (.fork 335 (.fork 333 (.fork 332
    (.one 332 Outputs.chunk00332) (.one 333 Outputs.chunk00333)) (.fork 334 (.one 334 Outputs.chunk00334) (.one 335
    Outputs.chunk00335))) (.fork 337 (.fork 336 (.one 336 Outputs.chunk00336) (.one 337 Outputs.chunk00337))
    (.one 338 Outputs.chunk00338))) (.fork 342 (.fork 340 (.fork 339 (.one 339 Outputs.chunk00339) (.one 340
    Outputs.chunk00340)) (.fork 341 (.one 341 Outputs.chunk00341) (.one 342 Outputs.chunk00342))) (.fork 346
    (.fork 345 (.one 345 Outputs.chunk00345) (.one 346 Outputs.chunk00346)) (.one 347 Outputs.chunk00347)))))
    (.fork 772 (.fork 356 (.fork 353 (.fork 349 (.fork 348 (.one 348 Outputs.chunk00348) (.one 349
    Outputs.chunk00349)) (.fork 352 (.one 352 Outputs.chunk00352) (.one 353 Outputs.chunk00353))) (.fork 355
    (.fork 354 (.one 354 Outputs.chunk00354) (.one 355 Outputs.chunk00355)) (.one 356 Outputs.chunk00356)))
    (.fork 769 (.fork 370 (.fork 363 (.one 363 Outputs.chunk00363) (.one 370 Outputs.chunk00370)) (.fork 768
    (.one 768 Outputs.chunk00768) (.one 769 Outputs.chunk00769))) (.fork 771 (.fork 770 (.one 770 Outputs.chunk00770)
    (.one 771 Outputs.chunk00771)) (.one 772 Outputs.chunk00772)))) (.fork 779 (.fork 776 (.fork 774 (.fork 773
    (.one 773 Outputs.chunk00773) (.one 774 Outputs.chunk00774)) (.fork 775 (.one 775 Outputs.chunk00775) (.one 776
    Outputs.chunk00776))) (.fork 778 (.fork 777 (.one 777 Outputs.chunk00777) (.one 778 Outputs.chunk00778))
    (.one 779 Outputs.chunk00779))) (.fork 782 (.fork 781 (.fork 780 (.one 780 Outputs.chunk00780) (.one 781
    Outputs.chunk00781)) (.one 782 Outputs.chunk00782)) (.fork 784 (.fork 783 (.one 783 Outputs.chunk00783) (.one 784
    Outputs.chunk00784)) (.one 785 Outputs.chunk00785))))))) (.fork 840 (.fork 813 (.fork 799 (.fork 792 (.fork 789
    (.fork 787 (.fork 786 (.one 786 Outputs.chunk00786) (.one 787 Outputs.chunk00787)) (.fork 788 (.one 788
    Outputs.chunk00788) (.one 789 Outputs.chunk00789))) (.fork 791 (.fork 790 (.one 790 Outputs.chunk00790) (.one 791
    Outputs.chunk00791)) (.one 792 Outputs.chunk00792))) (.fork 796 (.fork 794 (.fork 793 (.one 793
    Outputs.chunk00793) (.one 794 Outputs.chunk00794)) (.fork 795 (.one 795 Outputs.chunk00795) (.one 796
    Outputs.chunk00796))) (.fork 798 (.fork 797 (.one 797 Outputs.chunk00797) (.one 798 Outputs.chunk00798))
    (.one 799 Outputs.chunk00799)))) (.fork 806 (.fork 803 (.fork 801 (.fork 800 (.one 800 Outputs.chunk00800)
    (.one 801 Outputs.chunk00801)) (.fork 802 (.one 802 Outputs.chunk00802) (.one 803 Outputs.chunk00803)))
    (.fork 805 (.fork 804 (.one 804 Outputs.chunk00804) (.one 805 Outputs.chunk00805)) (.one 806
    Outputs.chunk00806))) (.fork 810 (.fork 808 (.fork 807 (.one 807 Outputs.chunk00807) (.one 808
    Outputs.chunk00808)) (.fork 809 (.one 809 Outputs.chunk00809) (.one 810 Outputs.chunk00810))) (.fork 812
    (.fork 811 (.one 811 Outputs.chunk00811) (.one 812 Outputs.chunk00812)) (.one 813 Outputs.chunk00813)))))
    (.fork 827 (.fork 820 (.fork 817 (.fork 815 (.fork 814 (.one 814 Outputs.chunk00814) (.one 815
    Outputs.chunk00815)) (.fork 816 (.one 816 Outputs.chunk00816) (.one 817 Outputs.chunk00817))) (.fork 819
    (.fork 818 (.one 818 Outputs.chunk00818) (.one 819 Outputs.chunk00819)) (.one 820 Outputs.chunk00820)))
    (.fork 824 (.fork 822 (.fork 821 (.one 821 Outputs.chunk00821) (.one 822 Outputs.chunk00822)) (.fork 823
    (.one 823 Outputs.chunk00823) (.one 824 Outputs.chunk00824))) (.fork 826 (.fork 825 (.one 825 Outputs.chunk00825)
    (.one 826 Outputs.chunk00826)) (.one 827 Outputs.chunk00827)))) (.fork 834 (.fork 831 (.fork 829 (.fork 828
    (.one 828 Outputs.chunk00828) (.one 829 Outputs.chunk00829)) (.fork 830 (.one 830 Outputs.chunk00830) (.one 831
    Outputs.chunk00831))) (.fork 833 (.fork 832 (.one 832 Outputs.chunk00832) (.one 833 Outputs.chunk00833))
    (.one 834 Outputs.chunk00834))) (.fork 837 (.fork 836 (.fork 835 (.one 835 Outputs.chunk00835) (.one 836
    Outputs.chunk00836)) (.one 837 Outputs.chunk00837)) (.fork 839 (.fork 838 (.one 838 Outputs.chunk00838) (.one 839
    Outputs.chunk00839)) (.one 840 Outputs.chunk00840)))))) (.fork 868 (.fork 854 (.fork 847 (.fork 844 (.fork 842
    (.fork 841 (.one 841 Outputs.chunk00841) (.one 842 Outputs.chunk00842)) (.fork 843 (.one 843 Outputs.chunk00843)
    (.one 844 Outputs.chunk00844))) (.fork 846 (.fork 845 (.one 845 Outputs.chunk00845) (.one 846
    Outputs.chunk00846)) (.one 847 Outputs.chunk00847))) (.fork 851 (.fork 849 (.fork 848 (.one 848
    Outputs.chunk00848) (.one 849 Outputs.chunk00849)) (.fork 850 (.one 850 Outputs.chunk00850) (.one 851
    Outputs.chunk00851))) (.fork 853 (.fork 852 (.one 852 Outputs.chunk00852) (.one 853 Outputs.chunk00853))
    (.one 854 Outputs.chunk00854)))) (.fork 861 (.fork 858 (.fork 856 (.fork 855 (.one 855 Outputs.chunk00855)
    (.one 856 Outputs.chunk00856)) (.fork 857 (.one 857 Outputs.chunk00857) (.one 858 Outputs.chunk00858)))
    (.fork 860 (.fork 859 (.one 859 Outputs.chunk00859) (.one 860 Outputs.chunk00860)) (.one 861
    Outputs.chunk00861))) (.fork 865 (.fork 863 (.fork 862 (.one 862 Outputs.chunk00862) (.one 863
    Outputs.chunk00863)) (.fork 864 (.one 864 Outputs.chunk00864) (.one 865 Outputs.chunk00865))) (.fork 867
    (.fork 866 (.one 866 Outputs.chunk00866) (.one 867 Outputs.chunk00867)) (.one 868 Outputs.chunk00868)))))
    (.fork 882 (.fork 875 (.fork 872 (.fork 870 (.fork 869 (.one 869 Outputs.chunk00869) (.one 870
    Outputs.chunk00870)) (.fork 871 (.one 871 Outputs.chunk00871) (.one 872 Outputs.chunk00872))) (.fork 874
    (.fork 873 (.one 873 Outputs.chunk00873) (.one 874 Outputs.chunk00874)) (.one 875 Outputs.chunk00875)))
    (.fork 879 (.fork 877 (.fork 876 (.one 876 Outputs.chunk00876) (.one 877 Outputs.chunk00877)) (.fork 878
    (.one 878 Outputs.chunk00878) (.one 879 Outputs.chunk00879))) (.fork 881 (.fork 880 (.one 880 Outputs.chunk00880)
    (.one 881 Outputs.chunk00881)) (.one 882 Outputs.chunk00882)))) (.fork 889 (.fork 886 (.fork 884 (.fork 883
    (.one 883 Outputs.chunk00883) (.one 884 Outputs.chunk00884)) (.fork 885 (.one 885 Outputs.chunk00885) (.one 886
    Outputs.chunk00886))) (.fork 888 (.fork 887 (.one 887 Outputs.chunk00887) (.one 888 Outputs.chunk00888))
    (.one 889 Outputs.chunk00889))) (.fork 892 (.fork 891 (.fork 890 (.one 890 Outputs.chunk00890) (.one 891
    Outputs.chunk00891)) (.one 892 Outputs.chunk00892)) (.fork 894 (.fork 893 (.one 893 Outputs.chunk00893) (.one 894
    Outputs.chunk00894)) (.one 895 Outputs.chunk00895))))))))
  cstart := ChunkTree.get (.fork 1 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 1 CopyStarts.chunk00001)) (.one 3
    CopyStarts.chunk00003))
  copy := ChunkTree.get (.fork 93 (.fork 91 (.fork 26 (.fork 21 (.one 21 Copies.chunk00021) (.one 26
    Copies.chunk00026)) (.one 91 Copies.chunk00091)) (.fork 92 (.one 92 Copies.chunk00092) (.one 93
    Copies.chunk00093))) (.fork 96 (.fork 95 (.fork 94 (.one 94 Copies.chunk00094) (.one 95 Copies.chunk00095))
    (.one 96 Copies.chunk00096)) (.fork 97 (.one 97 Copies.chunk00097) (.one 98 Copies.chunk00098))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 6144 to 6151. -/
theorem rows000 : run test 6144 8 = true := by decide +kernel
/-- Rows 6152 to 6159. -/
theorem rows001 : run test 6152 8 = true := by decide +kernel
/-- Rows 6160 to 6167. -/
theorem rows002 : run test 6160 8 = true := by decide +kernel
/-- Rows 6168 to 6175. -/
theorem rows003 : run test 6168 8 = true := by decide +kernel
/-- Rows 6176 to 6183. -/
theorem rows004 : run test 6176 8 = true := by decide +kernel
/-- Rows 6184 to 6191. -/
theorem rows005 : run test 6184 8 = true := by decide +kernel
/-- Rows 6192 to 6199. -/
theorem rows006 : run test 6192 8 = true := by decide +kernel
/-- Rows 6200 to 6207. -/
theorem rows007 : run test 6200 8 = true := by decide +kernel
/-- Rows 6208 to 6215. -/
theorem rows008 : run test 6208 8 = true := by decide +kernel
/-- Rows 6216 to 6223. -/
theorem rows009 : run test 6216 8 = true := by decide +kernel
/-- Rows 6224 to 6231. -/
theorem rows010 : run test 6224 8 = true := by decide +kernel
/-- Rows 6232 to 6239. -/
theorem rows011 : run test 6232 8 = true := by decide +kernel
/-- Rows 6240 to 6247. -/
theorem rows012 : run test 6240 8 = true := by decide +kernel
/-- Rows 6248 to 6255. -/
theorem rows013 : run test 6248 8 = true := by decide +kernel
/-- Rows 6256 to 6263. -/
theorem rows014 : run test 6256 8 = true := by decide +kernel
/-- Rows 6264 to 6271. -/
theorem rows015 : run test 6264 8 = true := by decide +kernel
/-- Rows 6272 to 6279. -/
theorem rows016 : run test 6272 8 = true := by decide +kernel
/-- Rows 6280 to 6287. -/
theorem rows017 : run test 6280 8 = true := by decide +kernel
/-- Rows 6288 to 6295. -/
theorem rows018 : run test 6288 8 = true := by decide +kernel
/-- Rows 6296 to 6303. -/
theorem rows019 : run test 6296 8 = true := by decide +kernel
/-- Rows 6304 to 6311. -/
theorem rows020 : run test 6304 8 = true := by decide +kernel
/-- Rows 6312 to 6319. -/
theorem rows021 : run test 6312 8 = true := by decide +kernel
/-- Rows 6320 to 6327. -/
theorem rows022 : run test 6320 8 = true := by decide +kernel
/-- Rows 6328 to 6335. -/
theorem rows023 : run test 6328 8 = true := by decide +kernel
/-- Rows 6336 to 6343. -/
theorem rows024 : run test 6336 8 = true := by decide +kernel
/-- Rows 6344 to 6351. -/
theorem rows025 : run test 6344 8 = true := by decide +kernel
/-- Rows 6352 to 6359. -/
theorem rows026 : run test 6352 8 = true := by decide +kernel
/-- Rows 6360 to 6367. -/
theorem rows027 : run test 6360 8 = true := by decide +kernel
/-- Rows 6368 to 6375. -/
theorem rows028 : run test 6368 8 = true := by decide +kernel
/-- Rows 6376 to 6383. -/
theorem rows029 : run test 6376 8 = true := by decide +kernel
/-- Rows 6384 to 6391. -/
theorem rows030 : run test 6384 8 = true := by decide +kernel
/-- Rows 6392 to 6399. -/
theorem rows031 : run test 6392 8 = true := by decide +kernel
/-- Rows 6400 to 6407. -/
theorem rows032 : run test 6400 8 = true := by decide +kernel
/-- Rows 6408 to 6415. -/
theorem rows033 : run test 6408 8 = true := by decide +kernel
/-- Rows 6416 to 6423. -/
theorem rows034 : run test 6416 8 = true := by decide +kernel
/-- Rows 6424 to 6431. -/
theorem rows035 : run test 6424 8 = true := by decide +kernel
/-- Rows 6432 to 6439. -/
theorem rows036 : run test 6432 8 = true := by decide +kernel
/-- Rows 6440 to 6447. -/
theorem rows037 : run test 6440 8 = true := by decide +kernel
/-- Rows 6448 to 6455. -/
theorem rows038 : run test 6448 8 = true := by decide +kernel
/-- Rows 6456 to 6463. -/
theorem rows039 : run test 6456 8 = true := by decide +kernel
/-- Rows 6464 to 6471. -/
theorem rows040 : run test 6464 8 = true := by decide +kernel
/-- Rows 6472 to 6479. -/
theorem rows041 : run test 6472 8 = true := by decide +kernel
/-- Rows 6480 to 6487. -/
theorem rows042 : run test 6480 8 = true := by decide +kernel
/-- Rows 6488 to 6495. -/
theorem rows043 : run test 6488 8 = true := by decide +kernel
/-- Rows 6496 to 6503. -/
theorem rows044 : run test 6496 8 = true := by decide +kernel
/-- Rows 6504 to 6511. -/
theorem rows045 : run test 6504 8 = true := by decide +kernel
/-- Rows 6512 to 6519. -/
theorem rows046 : run test 6512 8 = true := by decide +kernel
/-- Rows 6520 to 6527. -/
theorem rows047 : run test 6520 8 = true := by decide +kernel
/-- Rows 6528 to 6535. -/
theorem rows048 : run test 6528 8 = true := by decide +kernel
/-- Rows 6536 to 6543. -/
theorem rows049 : run test 6536 8 = true := by decide +kernel
/-- Rows 6544 to 6551. -/
theorem rows050 : run test 6544 8 = true := by decide +kernel
/-- Rows 6552 to 6559. -/
theorem rows051 : run test 6552 8 = true := by decide +kernel
/-- Rows 6560 to 6567. -/
theorem rows052 : run test 6560 8 = true := by decide +kernel
/-- Rows 6568 to 6575. -/
theorem rows053 : run test 6568 8 = true := by decide +kernel
/-- Rows 6576 to 6583. -/
theorem rows054 : run test 6576 8 = true := by decide +kernel
/-- Rows 6584 to 6591. -/
theorem rows055 : run test 6584 8 = true := by decide +kernel
/-- Rows 6592 to 6599. -/
theorem rows056 : run test 6592 8 = true := by decide +kernel
/-- Rows 6600 to 6607. -/
theorem rows057 : run test 6600 8 = true := by decide +kernel
/-- Rows 6608 to 6615. -/
theorem rows058 : run test 6608 8 = true := by decide +kernel
/-- Rows 6616 to 6623. -/
theorem rows059 : run test 6616 8 = true := by decide +kernel
/-- Rows 6624 to 6631. -/
theorem rows060 : run test 6624 8 = true := by decide +kernel
/-- Rows 6632 to 6639. -/
theorem rows061 : run test 6632 8 = true := by decide +kernel
/-- Rows 6640 to 6647. -/
theorem rows062 : run test 6640 8 = true := by decide +kernel
/-- Rows 6648 to 6655. -/
theorem rows063 : run test 6648 8 = true := by decide +kernel
/-- Rows 6656 to 6663. -/
theorem rows064 : run test 6656 8 = true := by decide +kernel
/-- Rows 6664 to 6671. -/
theorem rows065 : run test 6664 8 = true := by decide +kernel
/-- Rows 6672 to 6679. -/
theorem rows066 : run test 6672 8 = true := by decide +kernel
/-- Rows 6680 to 6687. -/
theorem rows067 : run test 6680 8 = true := by decide +kernel
/-- Rows 6688 to 6695. -/
theorem rows068 : run test 6688 8 = true := by decide +kernel
/-- Rows 6696 to 6703. -/
theorem rows069 : run test 6696 8 = true := by decide +kernel
/-- Rows 6704 to 6711. -/
theorem rows070 : run test 6704 8 = true := by decide +kernel
/-- Rows 6712 to 6719. -/
theorem rows071 : run test 6712 8 = true := by decide +kernel
/-- Rows 6720 to 6727. -/
theorem rows072 : run test 6720 8 = true := by decide +kernel
/-- Rows 6728 to 6735. -/
theorem rows073 : run test 6728 8 = true := by decide +kernel
/-- Rows 6736 to 6743. -/
theorem rows074 : run test 6736 8 = true := by decide +kernel
/-- Rows 6744 to 6751. -/
theorem rows075 : run test 6744 8 = true := by decide +kernel
/-- Rows 6752 to 6759. -/
theorem rows076 : run test 6752 8 = true := by decide +kernel
/-- Rows 6760 to 6767. -/
theorem rows077 : run test 6760 8 = true := by decide +kernel
/-- Rows 6768 to 6775. -/
theorem rows078 : run test 6768 8 = true := by decide +kernel
/-- Rows 6776 to 6783. -/
theorem rows079 : run test 6776 8 = true := by decide +kernel
/-- Rows 6784 to 6791. -/
theorem rows080 : run test 6784 8 = true := by decide +kernel
/-- Rows 6792 to 6799. -/
theorem rows081 : run test 6792 8 = true := by decide +kernel
/-- Rows 6800 to 6807. -/
theorem rows082 : run test 6800 8 = true := by decide +kernel
/-- Rows 6808 to 6815. -/
theorem rows083 : run test 6808 8 = true := by decide +kernel
/-- Rows 6816 to 6823. -/
theorem rows084 : run test 6816 8 = true := by decide +kernel
/-- Rows 6824 to 6831. -/
theorem rows085 : run test 6824 8 = true := by decide +kernel
/-- Rows 6832 to 6839. -/
theorem rows086 : run test 6832 8 = true := by decide +kernel
/-- Rows 6840 to 6847. -/
theorem rows087 : run test 6840 8 = true := by decide +kernel
/-- Rows 6848 to 6855. -/
theorem rows088 : run test 6848 8 = true := by decide +kernel
/-- Rows 6856 to 6863. -/
theorem rows089 : run test 6856 8 = true := by decide +kernel
/-- Rows 6864 to 6871. -/
theorem rows090 : run test 6864 8 = true := by decide +kernel
/-- Rows 6872 to 6879. -/
theorem rows091 : run test 6872 8 = true := by decide +kernel
/-- Rows 6880 to 6887. -/
theorem rows092 : run test 6880 8 = true := by decide +kernel
/-- Rows 6888 to 6895. -/
theorem rows093 : run test 6888 8 = true := by decide +kernel
/-- Rows 6896 to 6903. -/
theorem rows094 : run test 6896 8 = true := by decide +kernel
/-- Rows 6904 to 6911. -/
theorem rows095 : run test 6904 8 = true := by decide +kernel
/-- Rows 6912 to 6919. -/
theorem rows096 : run test 6912 8 = true := by decide +kernel
/-- Rows 6920 to 6927. -/
theorem rows097 : run test 6920 8 = true := by decide +kernel
/-- Rows 6928 to 6935. -/
theorem rows098 : run test 6928 8 = true := by decide +kernel
/-- Rows 6936 to 6943. -/
theorem rows099 : run test 6936 8 = true := by decide +kernel
/-- Rows 6944 to 6951. -/
theorem rows100 : run test 6944 8 = true := by decide +kernel
/-- Rows 6952 to 6959. -/
theorem rows101 : run test 6952 8 = true := by decide +kernel
/-- Rows 6960 to 6967. -/
theorem rows102 : run test 6960 8 = true := by decide +kernel
/-- Rows 6968 to 6975. -/
theorem rows103 : run test 6968 8 = true := by decide +kernel
/-- Rows 6976 to 6983. -/
theorem rows104 : run test 6976 8 = true := by decide +kernel
/-- Rows 6984 to 6991. -/
theorem rows105 : run test 6984 8 = true := by decide +kernel
/-- Rows 6992 to 6999. -/
theorem rows106 : run test 6992 8 = true := by decide +kernel
/-- Rows 7000 to 7007. -/
theorem rows107 : run test 7000 8 = true := by decide +kernel
/-- Rows 7008 to 7015. -/
theorem rows108 : run test 7008 8 = true := by decide +kernel
/-- Rows 7016 to 7023. -/
theorem rows109 : run test 7016 8 = true := by decide +kernel
/-- Rows 7024 to 7031. -/
theorem rows110 : run test 7024 8 = true := by decide +kernel
/-- Rows 7032 to 7039. -/
theorem rows111 : run test 7032 8 = true := by decide +kernel
/-- Rows 7040 to 7047. -/
theorem rows112 : run test 7040 8 = true := by decide +kernel
/-- Rows 7048 to 7055. -/
theorem rows113 : run test 7048 8 = true := by decide +kernel
/-- Rows 7056 to 7063. -/
theorem rows114 : run test 7056 8 = true := by decide +kernel
/-- Rows 7064 to 7071. -/
theorem rows115 : run test 7064 8 = true := by decide +kernel
/-- Rows 7072 to 7079. -/
theorem rows116 : run test 7072 8 = true := by decide +kernel
/-- Rows 7080 to 7087. -/
theorem rows117 : run test 7080 8 = true := by decide +kernel
/-- Rows 7088 to 7095. -/
theorem rows118 : run test 7088 8 = true := by decide +kernel
/-- Rows 7096 to 7103. -/
theorem rows119 : run test 7096 8 = true := by decide +kernel
/-- Rows 7104 to 7111. -/
theorem rows120 : run test 7104 8 = true := by decide +kernel
/-- Rows 7112 to 7119. -/
theorem rows121 : run test 7112 8 = true := by decide +kernel
/-- Rows 7120 to 7127. -/
theorem rows122 : run test 7120 8 = true := by decide +kernel
/-- Rows 7128 to 7135. -/
theorem rows123 : run test 7128 8 = true := by decide +kernel
/-- Rows 7136 to 7143. -/
theorem rows124 : run test 7136 8 = true := by decide +kernel
/-- Rows 7144 to 7151. -/
theorem rows125 : run test 7144 8 = true := by decide +kernel
/-- Rows 7152 to 7159. -/
theorem rows126 : run test 7152 8 = true := by decide +kernel
/-- Rows 7160 to 7167. -/
theorem rows127 : run test 7160 8 = true := by decide +kernel

/-- Rows 6144 to 6271 pass. -/
theorem upto0016 : Upto test 6144 128 :=
  Upto.nil (p := test) (a := 6144) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 6144 to 6399 pass. -/
theorem upto0032 : Upto test 6144 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 6144 to 6527 pass. -/
theorem upto0048 : Upto test 6144 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 6144 to 6655 pass. -/
theorem upto0064 : Upto test 6144 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 6144 to 6783 pass. -/
theorem upto0080 : Upto test 6144 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 6144 to 6911 pass. -/
theorem upto0096 : Upto test 6144 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 6144 to 7039 pass. -/
theorem upto0112 : Upto test 6144 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 6144 to 7167 pass. -/
theorem rows : Upto test 6144 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part006

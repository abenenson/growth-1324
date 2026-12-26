import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126
import Growth1324.Upper.Data.Rows.Outputs.Part127

/-! Rows 186368 to 187391 of the row test, window 182 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part182` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part182
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[401,402,403,404,405,406,717,718,719,721,725,726,727,728,729,730,731],
    [182],[50,89,90,91],[5442,5446,5447,5450,5451,5455,5456,5459,5460,5464,5467,5468,5470,5471,5474,5475,5477,5478,
    5479,5480,5481,5482,5483,5484,5485,5496,5497,5500,5501,5503,5504,5507,5510,5511,5512,5513,5514,5515,5516,5517,
    5518,5529,5530,5533,5534,5536,5537,9802,9803,9804,9805,9806,9807,9808,9809,9815,9816,9817,9818,9819,9820,9821,
    9822,9828,9829,9830,9831,9832,9833,9834,9835,9858,9859,9860,9861,9862,9863,9864,9865,9866,9867,9868,9869,9870,
    9871,9872,9874,9876,9878,9880,9881,9882,9883,9884,9885,9886,9887,9888,9889,9890,9891,9892,9893,9894,9895,9896,
    9897,9898,9899,9900,9901,9902,9903,9904,9905,9906,9907,9908,9909,9910,9911,9912,9913,9914,9915,9916,9917,9918,
    9919,9920,9921,9922,9923,9924,9925,9926,9927,9928,9929,9930,9931,9932,9933,9934,9935,9936,9937,9938,9939,9940,
    9941,9942,9943,9944],[50,89,90,91],[445,447,449,450,451,452,454,455,456,457,458,459,460,462,463,464,465,466,468,
    469,470,686,688,689,690,691,692,693,694,695,696,697,698,699],[27,28],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 719 (.fork 405 (.fork 403 (.fork 402 (.fork 401 (.one 401 Edges.chunk00401) (.one 402
    Edges.chunk00402)) (.one 403 Edges.chunk00403)) (.fork 404 (.one 404 Edges.chunk00404) (.one 405
    Edges.chunk00405))) (.fork 717 (.fork 406 (.one 406 Edges.chunk00406) (.one 717 Edges.chunk00717)) (.fork 718
    (.one 718 Edges.chunk00718) (.one 719 Edges.chunk00719)))) (.fork 727 (.fork 725 (.fork 721 (.one 721
    Edges.chunk00721) (.one 725 Edges.chunk00725)) (.fork 726 (.one 726 Edges.chunk00726) (.one 727
    Edges.chunk00727))) (.fork 729 (.fork 728 (.one 728 Edges.chunk00728) (.one 729 Edges.chunk00729)) (.fork 730
    (.one 730 Edges.chunk00730) (.one 731 Edges.chunk00731)))))
  gauge := ChunkTree.get (.one 182 Gauges.chunk00182)
  start := ChunkTree.get (.fork 89 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 89 OutputStarts.chunk00089))
    (.fork 90 (.one 90 OutputStarts.chunk00090) (.one 91 OutputStarts.chunk00091)))
  out := ChunkTree.get (.fork 9863 (.fork 5516 (.fork 5480 (.fork 5464 (.fork 5451 (.fork 5447 (.fork 5446
    (.fork 5442 (.one 5442 Outputs.chunk05442) (.one 5446 Outputs.chunk05446)) (.one 5447 Outputs.chunk05447))
    (.fork 5450 (.one 5450 Outputs.chunk05450) (.one 5451 Outputs.chunk05451))) (.fork 5459 (.fork 5456 (.fork 5455
    (.one 5455 Outputs.chunk05455) (.one 5456 Outputs.chunk05456)) (.one 5459 Outputs.chunk05459)) (.fork 5460
    (.one 5460 Outputs.chunk05460) (.one 5464 Outputs.chunk05464)))) (.fork 5474 (.fork 5470 (.fork 5468 (.fork 5467
    (.one 5467 Outputs.chunk05467) (.one 5468 Outputs.chunk05468)) (.one 5470 Outputs.chunk05470)) (.fork 5471
    (.one 5471 Outputs.chunk05471) (.one 5474 Outputs.chunk05474))) (.fork 5478 (.fork 5477 (.fork 5475 (.one 5475
    Outputs.chunk05475) (.one 5477 Outputs.chunk05477)) (.one 5478 Outputs.chunk05478)) (.fork 5479 (.one 5479
    Outputs.chunk05479) (.one 5480 Outputs.chunk05480))))) (.fork 5503 (.fork 5485 (.fork 5483 (.fork 5482
    (.fork 5481 (.one 5481 Outputs.chunk05481) (.one 5482 Outputs.chunk05482)) (.one 5483 Outputs.chunk05483))
    (.fork 5484 (.one 5484 Outputs.chunk05484) (.one 5485 Outputs.chunk05485))) (.fork 5500 (.fork 5497 (.fork 5496
    (.one 5496 Outputs.chunk05496) (.one 5497 Outputs.chunk05497)) (.one 5500 Outputs.chunk05500)) (.fork 5501
    (.one 5501 Outputs.chunk05501) (.one 5503 Outputs.chunk05503)))) (.fork 5512 (.fork 5510 (.fork 5507 (.fork 5504
    (.one 5504 Outputs.chunk05504) (.one 5507 Outputs.chunk05507)) (.one 5510 Outputs.chunk05510)) (.fork 5511
    (.one 5511 Outputs.chunk05511) (.one 5512 Outputs.chunk05512))) (.fork 5514 (.fork 5513 (.one 5513
    Outputs.chunk05513) (.one 5514 Outputs.chunk05514)) (.fork 5515 (.one 5515 Outputs.chunk05515) (.one 5516
    Outputs.chunk05516)))))) (.fork 9817 (.fork 9803 (.fork 5533 (.fork 5529 (.fork 5518 (.fork 5517 (.one 5517
    Outputs.chunk05517) (.one 5518 Outputs.chunk05518)) (.one 5529 Outputs.chunk05529)) (.fork 5530 (.one 5530
    Outputs.chunk05530) (.one 5533 Outputs.chunk05533))) (.fork 5537 (.fork 5536 (.fork 5534 (.one 5534
    Outputs.chunk05534) (.one 5536 Outputs.chunk05536)) (.one 5537 Outputs.chunk05537)) (.fork 9802 (.one 9802
    Outputs.chunk09802) (.one 9803 Outputs.chunk09803)))) (.fork 9808 (.fork 9806 (.fork 9805 (.fork 9804 (.one 9804
    Outputs.chunk09804) (.one 9805 Outputs.chunk09805)) (.one 9806 Outputs.chunk09806)) (.fork 9807 (.one 9807
    Outputs.chunk09807) (.one 9808 Outputs.chunk09808))) (.fork 9815 (.fork 9809 (.one 9809 Outputs.chunk09809)
    (.one 9815 Outputs.chunk09815)) (.fork 9816 (.one 9816 Outputs.chunk09816) (.one 9817 Outputs.chunk09817)))))
    (.fork 9832 (.fork 9822 (.fork 9820 (.fork 9819 (.fork 9818 (.one 9818 Outputs.chunk09818) (.one 9819
    Outputs.chunk09819)) (.one 9820 Outputs.chunk09820)) (.fork 9821 (.one 9821 Outputs.chunk09821) (.one 9822
    Outputs.chunk09822))) (.fork 9830 (.fork 9829 (.fork 9828 (.one 9828 Outputs.chunk09828) (.one 9829
    Outputs.chunk09829)) (.one 9830 Outputs.chunk09830)) (.fork 9831 (.one 9831 Outputs.chunk09831) (.one 9832
    Outputs.chunk09832)))) (.fork 9859 (.fork 9835 (.fork 9834 (.fork 9833 (.one 9833 Outputs.chunk09833) (.one 9834
    Outputs.chunk09834)) (.one 9835 Outputs.chunk09835)) (.fork 9858 (.one 9858 Outputs.chunk09858) (.one 9859
    Outputs.chunk09859))) (.fork 9861 (.fork 9860 (.one 9860 Outputs.chunk09860) (.one 9861 Outputs.chunk09861))
    (.fork 9862 (.one 9862 Outputs.chunk09862) (.one 9863 Outputs.chunk09863))))))) (.fork 9906 (.fork 9887
    (.fork 9874 (.fork 9868 (.fork 9866 (.fork 9865 (.fork 9864 (.one 9864 Outputs.chunk09864) (.one 9865
    Outputs.chunk09865)) (.one 9866 Outputs.chunk09866)) (.fork 9867 (.one 9867 Outputs.chunk09867) (.one 9868
    Outputs.chunk09868))) (.fork 9871 (.fork 9870 (.fork 9869 (.one 9869 Outputs.chunk09869) (.one 9870
    Outputs.chunk09870)) (.one 9871 Outputs.chunk09871)) (.fork 9872 (.one 9872 Outputs.chunk09872) (.one 9874
    Outputs.chunk09874)))) (.fork 9882 (.fork 9880 (.fork 9878 (.fork 9876 (.one 9876 Outputs.chunk09876) (.one 9878
    Outputs.chunk09878)) (.one 9880 Outputs.chunk09880)) (.fork 9881 (.one 9881 Outputs.chunk09881) (.one 9882
    Outputs.chunk09882))) (.fork 9885 (.fork 9884 (.fork 9883 (.one 9883 Outputs.chunk09883) (.one 9884
    Outputs.chunk09884)) (.one 9885 Outputs.chunk09885)) (.fork 9886 (.one 9886 Outputs.chunk09886) (.one 9887
    Outputs.chunk09887))))) (.fork 9897 (.fork 9892 (.fork 9890 (.fork 9889 (.fork 9888 (.one 9888
    Outputs.chunk09888) (.one 9889 Outputs.chunk09889)) (.one 9890 Outputs.chunk09890)) (.fork 9891 (.one 9891
    Outputs.chunk09891) (.one 9892 Outputs.chunk09892))) (.fork 9895 (.fork 9894 (.fork 9893 (.one 9893
    Outputs.chunk09893) (.one 9894 Outputs.chunk09894)) (.one 9895 Outputs.chunk09895)) (.fork 9896 (.one 9896
    Outputs.chunk09896) (.one 9897 Outputs.chunk09897)))) (.fork 9902 (.fork 9900 (.fork 9899 (.fork 9898 (.one 9898
    Outputs.chunk09898) (.one 9899 Outputs.chunk09899)) (.one 9900 Outputs.chunk09900)) (.fork 9901 (.one 9901
    Outputs.chunk09901) (.one 9902 Outputs.chunk09902))) (.fork 9904 (.fork 9903 (.one 9903 Outputs.chunk09903)
    (.one 9904 Outputs.chunk09904)) (.fork 9905 (.one 9905 Outputs.chunk09905) (.one 9906 Outputs.chunk09906))))))
    (.fork 9925 (.fork 9916 (.fork 9911 (.fork 9909 (.fork 9908 (.fork 9907 (.one 9907 Outputs.chunk09907) (.one 9908
    Outputs.chunk09908)) (.one 9909 Outputs.chunk09909)) (.fork 9910 (.one 9910 Outputs.chunk09910) (.one 9911
    Outputs.chunk09911))) (.fork 9914 (.fork 9913 (.fork 9912 (.one 9912 Outputs.chunk09912) (.one 9913
    Outputs.chunk09913)) (.one 9914 Outputs.chunk09914)) (.fork 9915 (.one 9915 Outputs.chunk09915) (.one 9916
    Outputs.chunk09916)))) (.fork 9921 (.fork 9919 (.fork 9918 (.fork 9917 (.one 9917 Outputs.chunk09917) (.one 9918
    Outputs.chunk09918)) (.one 9919 Outputs.chunk09919)) (.fork 9920 (.one 9920 Outputs.chunk09920) (.one 9921
    Outputs.chunk09921))) (.fork 9923 (.fork 9922 (.one 9922 Outputs.chunk09922) (.one 9923 Outputs.chunk09923))
    (.fork 9924 (.one 9924 Outputs.chunk09924) (.one 9925 Outputs.chunk09925))))) (.fork 9935 (.fork 9930 (.fork 9928
    (.fork 9927 (.fork 9926 (.one 9926 Outputs.chunk09926) (.one 9927 Outputs.chunk09927)) (.one 9928
    Outputs.chunk09928)) (.fork 9929 (.one 9929 Outputs.chunk09929) (.one 9930 Outputs.chunk09930))) (.fork 9933
    (.fork 9932 (.fork 9931 (.one 9931 Outputs.chunk09931) (.one 9932 Outputs.chunk09932)) (.one 9933
    Outputs.chunk09933)) (.fork 9934 (.one 9934 Outputs.chunk09934) (.one 9935 Outputs.chunk09935)))) (.fork 9940
    (.fork 9938 (.fork 9937 (.fork 9936 (.one 9936 Outputs.chunk09936) (.one 9937 Outputs.chunk09937)) (.one 9938
    Outputs.chunk09938)) (.fork 9939 (.one 9939 Outputs.chunk09939) (.one 9940 Outputs.chunk09940))) (.fork 9942
    (.fork 9941 (.one 9941 Outputs.chunk09941) (.one 9942 Outputs.chunk09942)) (.fork 9943 (.one 9943
    Outputs.chunk09943) (.one 9944 Outputs.chunk09944))))))))
  cstart := ChunkTree.get (.fork 89 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 89 CopyStarts.chunk00089))
    (.fork 90 (.one 90 CopyStarts.chunk00090) (.one 91 CopyStarts.chunk00091)))
  copy := ChunkTree.get (.fork 465 (.fork 456 (.fork 451 (.fork 449 (.fork 447 (.fork 445 (.one 445
    Copies.chunk00445) (.one 447 Copies.chunk00447)) (.one 449 Copies.chunk00449)) (.fork 450 (.one 450
    Copies.chunk00450) (.one 451 Copies.chunk00451))) (.fork 454 (.fork 452 (.one 452 Copies.chunk00452) (.one 454
    Copies.chunk00454)) (.fork 455 (.one 455 Copies.chunk00455) (.one 456 Copies.chunk00456)))) (.fork 460 (.fork 458
    (.fork 457 (.one 457 Copies.chunk00457) (.one 458 Copies.chunk00458)) (.fork 459 (.one 459 Copies.chunk00459)
    (.one 460 Copies.chunk00460))) (.fork 463 (.fork 462 (.one 462 Copies.chunk00462) (.one 463 Copies.chunk00463))
    (.fork 464 (.one 464 Copies.chunk00464) (.one 465 Copies.chunk00465))))) (.fork 691 (.fork 686 (.fork 469
    (.fork 468 (.fork 466 (.one 466 Copies.chunk00466) (.one 468 Copies.chunk00468)) (.one 469 Copies.chunk00469))
    (.fork 470 (.one 470 Copies.chunk00470) (.one 686 Copies.chunk00686))) (.fork 689 (.fork 688 (.one 688
    Copies.chunk00688) (.one 689 Copies.chunk00689)) (.fork 690 (.one 690 Copies.chunk00690) (.one 691
    Copies.chunk00691)))) (.fork 695 (.fork 693 (.fork 692 (.one 692 Copies.chunk00692) (.one 693 Copies.chunk00693))
    (.fork 694 (.one 694 Copies.chunk00694) (.one 695 Copies.chunk00695))) (.fork 697 (.fork 696 (.one 696
    Copies.chunk00696) (.one 697 Copies.chunk00697)) (.fork 698 (.one 698 Copies.chunk00698) (.one 699
    Copies.chunk00699))))))
  label := ChunkTree.get (.fork 27 (.one 27 Labels.chunk00027) (.one 28 Labels.chunk00028))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 186368 to 186375. -/
theorem rows000 : run test 186368 8 = true := by decide +kernel
/-- Rows 186376 to 186383. -/
theorem rows001 : run test 186376 8 = true := by decide +kernel
/-- Rows 186384 to 186391. -/
theorem rows002 : run test 186384 8 = true := by decide +kernel
/-- Rows 186392 to 186399. -/
theorem rows003 : run test 186392 8 = true := by decide +kernel
/-- Rows 186400 to 186407. -/
theorem rows004 : run test 186400 8 = true := by decide +kernel
/-- Rows 186408 to 186415. -/
theorem rows005 : run test 186408 8 = true := by decide +kernel
/-- Rows 186416 to 186423. -/
theorem rows006 : run test 186416 8 = true := by decide +kernel
/-- Rows 186424 to 186431. -/
theorem rows007 : run test 186424 8 = true := by decide +kernel
/-- Rows 186432 to 186439. -/
theorem rows008 : run test 186432 8 = true := by decide +kernel
/-- Rows 186440 to 186447. -/
theorem rows009 : run test 186440 8 = true := by decide +kernel
/-- Rows 186448 to 186455. -/
theorem rows010 : run test 186448 8 = true := by decide +kernel
/-- Rows 186456 to 186463. -/
theorem rows011 : run test 186456 8 = true := by decide +kernel
/-- Rows 186464 to 186471. -/
theorem rows012 : run test 186464 8 = true := by decide +kernel
/-- Rows 186472 to 186479. -/
theorem rows013 : run test 186472 8 = true := by decide +kernel
/-- Rows 186480 to 186487. -/
theorem rows014 : run test 186480 8 = true := by decide +kernel
/-- Rows 186488 to 186495. -/
theorem rows015 : run test 186488 8 = true := by decide +kernel
/-- Rows 186496 to 186503. -/
theorem rows016 : run test 186496 8 = true := by decide +kernel
/-- Rows 186504 to 186511. -/
theorem rows017 : run test 186504 8 = true := by decide +kernel
/-- Rows 186512 to 186519. -/
theorem rows018 : run test 186512 8 = true := by decide +kernel
/-- Rows 186520 to 186527. -/
theorem rows019 : run test 186520 8 = true := by decide +kernel
/-- Rows 186528 to 186535. -/
theorem rows020 : run test 186528 8 = true := by decide +kernel
/-- Rows 186536 to 186543. -/
theorem rows021 : run test 186536 8 = true := by decide +kernel
/-- Rows 186544 to 186551. -/
theorem rows022 : run test 186544 8 = true := by decide +kernel
/-- Rows 186552 to 186559. -/
theorem rows023 : run test 186552 8 = true := by decide +kernel
/-- Rows 186560 to 186567. -/
theorem rows024 : run test 186560 8 = true := by decide +kernel
/-- Rows 186568 to 186575. -/
theorem rows025 : run test 186568 8 = true := by decide +kernel
/-- Rows 186576 to 186583. -/
theorem rows026 : run test 186576 8 = true := by decide +kernel
/-- Rows 186584 to 186591. -/
theorem rows027 : run test 186584 8 = true := by decide +kernel
/-- Rows 186592 to 186599. -/
theorem rows028 : run test 186592 8 = true := by decide +kernel
/-- Rows 186600 to 186607. -/
theorem rows029 : run test 186600 8 = true := by decide +kernel
/-- Rows 186608 to 186615. -/
theorem rows030 : run test 186608 8 = true := by decide +kernel
/-- Rows 186616 to 186623. -/
theorem rows031 : run test 186616 8 = true := by decide +kernel
/-- Rows 186624 to 186631. -/
theorem rows032 : run test 186624 8 = true := by decide +kernel
/-- Rows 186632 to 186639. -/
theorem rows033 : run test 186632 8 = true := by decide +kernel
/-- Rows 186640 to 186647. -/
theorem rows034 : run test 186640 8 = true := by decide +kernel
/-- Rows 186648 to 186655. -/
theorem rows035 : run test 186648 8 = true := by decide +kernel
/-- Rows 186656 to 186663. -/
theorem rows036 : run test 186656 8 = true := by decide +kernel
/-- Rows 186664 to 186671. -/
theorem rows037 : run test 186664 8 = true := by decide +kernel
/-- Rows 186672 to 186679. -/
theorem rows038 : run test 186672 8 = true := by decide +kernel
/-- Rows 186680 to 186687. -/
theorem rows039 : run test 186680 8 = true := by decide +kernel
/-- Rows 186688 to 186695. -/
theorem rows040 : run test 186688 8 = true := by decide +kernel
/-- Rows 186696 to 186703. -/
theorem rows041 : run test 186696 8 = true := by decide +kernel
/-- Rows 186704 to 186711. -/
theorem rows042 : run test 186704 8 = true := by decide +kernel
/-- Rows 186712 to 186719. -/
theorem rows043 : run test 186712 8 = true := by decide +kernel
/-- Rows 186720 to 186727. -/
theorem rows044 : run test 186720 8 = true := by decide +kernel
/-- Rows 186728 to 186735. -/
theorem rows045 : run test 186728 8 = true := by decide +kernel
/-- Rows 186736 to 186743. -/
theorem rows046 : run test 186736 8 = true := by decide +kernel
/-- Rows 186744 to 186751. -/
theorem rows047 : run test 186744 8 = true := by decide +kernel
/-- Rows 186752 to 186759. -/
theorem rows048 : run test 186752 8 = true := by decide +kernel
/-- Rows 186760 to 186767. -/
theorem rows049 : run test 186760 8 = true := by decide +kernel
/-- Rows 186768 to 186775. -/
theorem rows050 : run test 186768 8 = true := by decide +kernel
/-- Rows 186776 to 186783. -/
theorem rows051 : run test 186776 8 = true := by decide +kernel
/-- Rows 186784 to 186791. -/
theorem rows052 : run test 186784 8 = true := by decide +kernel
/-- Rows 186792 to 186799. -/
theorem rows053 : run test 186792 8 = true := by decide +kernel
/-- Rows 186800 to 186807. -/
theorem rows054 : run test 186800 8 = true := by decide +kernel
/-- Rows 186808 to 186815. -/
theorem rows055 : run test 186808 8 = true := by decide +kernel
/-- Rows 186816 to 186823. -/
theorem rows056 : run test 186816 8 = true := by decide +kernel
/-- Rows 186824 to 186831. -/
theorem rows057 : run test 186824 8 = true := by decide +kernel
/-- Rows 186832 to 186839. -/
theorem rows058 : run test 186832 8 = true := by decide +kernel
/-- Rows 186840 to 186847. -/
theorem rows059 : run test 186840 8 = true := by decide +kernel
/-- Rows 186848 to 186855. -/
theorem rows060 : run test 186848 8 = true := by decide +kernel
/-- Rows 186856 to 186863. -/
theorem rows061 : run test 186856 8 = true := by decide +kernel
/-- Rows 186864 to 186871. -/
theorem rows062 : run test 186864 8 = true := by decide +kernel
/-- Rows 186872 to 186879. -/
theorem rows063 : run test 186872 8 = true := by decide +kernel
/-- Rows 186880 to 186887. -/
theorem rows064 : run test 186880 8 = true := by decide +kernel
/-- Rows 186888 to 186895. -/
theorem rows065 : run test 186888 8 = true := by decide +kernel
/-- Rows 186896 to 186903. -/
theorem rows066 : run test 186896 8 = true := by decide +kernel
/-- Rows 186904 to 186911. -/
theorem rows067 : run test 186904 8 = true := by decide +kernel
/-- Rows 186912 to 186919. -/
theorem rows068 : run test 186912 8 = true := by decide +kernel
/-- Rows 186920 to 186927. -/
theorem rows069 : run test 186920 8 = true := by decide +kernel
/-- Rows 186928 to 186935. -/
theorem rows070 : run test 186928 8 = true := by decide +kernel
/-- Rows 186936 to 186943. -/
theorem rows071 : run test 186936 8 = true := by decide +kernel
/-- Rows 186944 to 186951. -/
theorem rows072 : run test 186944 8 = true := by decide +kernel
/-- Rows 186952 to 186959. -/
theorem rows073 : run test 186952 8 = true := by decide +kernel
/-- Rows 186960 to 186967. -/
theorem rows074 : run test 186960 8 = true := by decide +kernel
/-- Rows 186968 to 186975. -/
theorem rows075 : run test 186968 8 = true := by decide +kernel
/-- Rows 186976 to 186983. -/
theorem rows076 : run test 186976 8 = true := by decide +kernel
/-- Rows 186984 to 186991. -/
theorem rows077 : run test 186984 8 = true := by decide +kernel
/-- Rows 186992 to 186999. -/
theorem rows078 : run test 186992 8 = true := by decide +kernel
/-- Rows 187000 to 187007. -/
theorem rows079 : run test 187000 8 = true := by decide +kernel
/-- Rows 187008 to 187015. -/
theorem rows080 : run test 187008 8 = true := by decide +kernel
/-- Rows 187016 to 187023. -/
theorem rows081 : run test 187016 8 = true := by decide +kernel
/-- Rows 187024 to 187031. -/
theorem rows082 : run test 187024 8 = true := by decide +kernel
/-- Rows 187032 to 187039. -/
theorem rows083 : run test 187032 8 = true := by decide +kernel
/-- Rows 187040 to 187047. -/
theorem rows084 : run test 187040 8 = true := by decide +kernel
/-- Rows 187048 to 187055. -/
theorem rows085 : run test 187048 8 = true := by decide +kernel
/-- Rows 187056 to 187063. -/
theorem rows086 : run test 187056 8 = true := by decide +kernel
/-- Rows 187064 to 187071. -/
theorem rows087 : run test 187064 8 = true := by decide +kernel
/-- Rows 187072 to 187079. -/
theorem rows088 : run test 187072 8 = true := by decide +kernel
/-- Rows 187080 to 187087. -/
theorem rows089 : run test 187080 8 = true := by decide +kernel
/-- Rows 187088 to 187095. -/
theorem rows090 : run test 187088 8 = true := by decide +kernel
/-- Rows 187096 to 187103. -/
theorem rows091 : run test 187096 8 = true := by decide +kernel
/-- Rows 187104 to 187111. -/
theorem rows092 : run test 187104 8 = true := by decide +kernel
/-- Rows 187112 to 187119. -/
theorem rows093 : run test 187112 8 = true := by decide +kernel
/-- Rows 187120 to 187127. -/
theorem rows094 : run test 187120 8 = true := by decide +kernel
/-- Rows 187128 to 187135. -/
theorem rows095 : run test 187128 8 = true := by decide +kernel
/-- Rows 187136 to 187143. -/
theorem rows096 : run test 187136 8 = true := by decide +kernel
/-- Rows 187144 to 187151. -/
theorem rows097 : run test 187144 8 = true := by decide +kernel
/-- Rows 187152 to 187159. -/
theorem rows098 : run test 187152 8 = true := by decide +kernel
/-- Rows 187160 to 187167. -/
theorem rows099 : run test 187160 8 = true := by decide +kernel
/-- Rows 187168 to 187175. -/
theorem rows100 : run test 187168 8 = true := by decide +kernel
/-- Rows 187176 to 187183. -/
theorem rows101 : run test 187176 8 = true := by decide +kernel
/-- Rows 187184 to 187191. -/
theorem rows102 : run test 187184 8 = true := by decide +kernel
/-- Rows 187192 to 187199. -/
theorem rows103 : run test 187192 8 = true := by decide +kernel
/-- Rows 187200 to 187207. -/
theorem rows104 : run test 187200 8 = true := by decide +kernel
/-- Rows 187208 to 187215. -/
theorem rows105 : run test 187208 8 = true := by decide +kernel
/-- Rows 187216 to 187223. -/
theorem rows106 : run test 187216 8 = true := by decide +kernel
/-- Rows 187224 to 187231. -/
theorem rows107 : run test 187224 8 = true := by decide +kernel
/-- Rows 187232 to 187239. -/
theorem rows108 : run test 187232 8 = true := by decide +kernel
/-- Rows 187240 to 187247. -/
theorem rows109 : run test 187240 8 = true := by decide +kernel
/-- Rows 187248 to 187255. -/
theorem rows110 : run test 187248 8 = true := by decide +kernel
/-- Rows 187256 to 187263. -/
theorem rows111 : run test 187256 8 = true := by decide +kernel
/-- Rows 187264 to 187271. -/
theorem rows112 : run test 187264 8 = true := by decide +kernel
/-- Rows 187272 to 187279. -/
theorem rows113 : run test 187272 8 = true := by decide +kernel
/-- Rows 187280 to 187287. -/
theorem rows114 : run test 187280 8 = true := by decide +kernel
/-- Rows 187288 to 187295. -/
theorem rows115 : run test 187288 8 = true := by decide +kernel
/-- Rows 187296 to 187303. -/
theorem rows116 : run test 187296 8 = true := by decide +kernel
/-- Rows 187304 to 187311. -/
theorem rows117 : run test 187304 8 = true := by decide +kernel
/-- Rows 187312 to 187319. -/
theorem rows118 : run test 187312 8 = true := by decide +kernel
/-- Rows 187320 to 187327. -/
theorem rows119 : run test 187320 8 = true := by decide +kernel
/-- Rows 187328 to 187335. -/
theorem rows120 : run test 187328 8 = true := by decide +kernel
/-- Rows 187336 to 187343. -/
theorem rows121 : run test 187336 8 = true := by decide +kernel
/-- Rows 187344 to 187351. -/
theorem rows122 : run test 187344 8 = true := by decide +kernel
/-- Rows 187352 to 187359. -/
theorem rows123 : run test 187352 8 = true := by decide +kernel
/-- Rows 187360 to 187367. -/
theorem rows124 : run test 187360 8 = true := by decide +kernel
/-- Rows 187368 to 187375. -/
theorem rows125 : run test 187368 8 = true := by decide +kernel
/-- Rows 187376 to 187383. -/
theorem rows126 : run test 187376 8 = true := by decide +kernel
/-- Rows 187384 to 187391. -/
theorem rows127 : run test 187384 8 = true := by decide +kernel

/-- Rows 186368 to 186495 pass. -/
theorem upto0016 : Upto test 186368 128 :=
  Upto.nil (p := test) (a := 186368) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 186368 to 186623 pass. -/
theorem upto0032 : Upto test 186368 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 186368 to 186751 pass. -/
theorem upto0048 : Upto test 186368 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 186368 to 186879 pass. -/
theorem upto0064 : Upto test 186368 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 186368 to 187007 pass. -/
theorem upto0080 : Upto test 186368 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 186368 to 187135 pass. -/
theorem upto0096 : Upto test 186368 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 186368 to 187263 pass. -/
theorem upto0112 : Upto test 186368 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 186368 to 187391 pass. -/
theorem rows : Upto test 186368 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part182

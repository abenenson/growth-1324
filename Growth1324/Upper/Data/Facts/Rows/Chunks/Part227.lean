import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part151

/-! Rows 232448 to 233471 of the row test, window 227 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part227` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part227
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[403,404,405,406,730,731,906,907,908,909,910,911],[227],[50,91,113,
    114],[5482,5483,5484,5485,5496,5497,5500,5501,5503,5504,5507,5511,5512,5513,5514,5515,5516,5517,5518,5529,5530,
    9913,9914,9915,9916,9919,9921,9922,9923,9924,9926,9927,9928,9929,9930,9931,9932,9933,9934,9935,9936,9938,9939,
    11772,11773,11774,11775,11778,11779,11780,11781,11782,11783,11784,11785,11786,11787,11788,11789,11790,11791,11792,
    11793,11794,11795,11796,11797,11798,11799,11800,11801,11802,11803,11804,11805,11806,11807,11808,11809,11810,11811,
    11812,11813,11814,11815,11816,11817,11818,11819,11820,11821,11822,11823,11824,11825,11826,11827,11828,11829,11830,
    11831,11832,11833,11834,11835,11836,11837,11838,11839,11840,11841,11842,11843,11844],[50,91,113,114],[461,462,463,
    464,465,466,467,468,696,697,698,807,808,811],[38],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 731 (.fork 405 (.fork 404 (.fork 403 (.one 403 Edges.chunk00403) (.one 404
    Edges.chunk00404)) (.one 405 Edges.chunk00405)) (.fork 730 (.fork 406 (.one 406 Edges.chunk00406) (.one 730
    Edges.chunk00730)) (.one 731 Edges.chunk00731))) (.fork 908 (.fork 907 (.fork 906 (.one 906 Edges.chunk00906)
    (.one 907 Edges.chunk00907)) (.one 908 Edges.chunk00908)) (.fork 910 (.fork 909 (.one 909 Edges.chunk00909)
    (.one 910 Edges.chunk00910)) (.one 911 Edges.chunk00911))))
  gauge := ChunkTree.get (.one 227 Gauges.chunk00227)
  start := ChunkTree.get (.fork 91 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 91 OutputStarts.chunk00091))
    (.fork 113 (.one 113 OutputStarts.chunk00113) (.one 114 OutputStarts.chunk00114)))
  out := ChunkTree.get (.fork 11787 (.fork 9923 (.fork 5514 (.fork 5501 (.fork 5485 (.fork 5483 (.fork 5482
    (.one 5482 Outputs.chunk05482) (.one 5483 Outputs.chunk05483)) (.fork 5484 (.one 5484 Outputs.chunk05484)
    (.one 5485 Outputs.chunk05485))) (.fork 5497 (.fork 5496 (.one 5496 Outputs.chunk05496) (.one 5497
    Outputs.chunk05497)) (.fork 5500 (.one 5500 Outputs.chunk05500) (.one 5501 Outputs.chunk05501)))) (.fork 5511
    (.fork 5504 (.fork 5503 (.one 5503 Outputs.chunk05503) (.one 5504 Outputs.chunk05504)) (.fork 5507 (.one 5507
    Outputs.chunk05507) (.one 5511 Outputs.chunk05511))) (.fork 5513 (.fork 5512 (.one 5512 Outputs.chunk05512)
    (.one 5513 Outputs.chunk05513)) (.one 5514 Outputs.chunk05514)))) (.fork 9913 (.fork 5518 (.fork 5516 (.fork 5515
    (.one 5515 Outputs.chunk05515) (.one 5516 Outputs.chunk05516)) (.fork 5517 (.one 5517 Outputs.chunk05517)
    (.one 5518 Outputs.chunk05518))) (.fork 5530 (.fork 5529 (.one 5529 Outputs.chunk05529) (.one 5530
    Outputs.chunk05530)) (.one 9913 Outputs.chunk09913))) (.fork 9919 (.fork 9915 (.fork 9914 (.one 9914
    Outputs.chunk09914) (.one 9915 Outputs.chunk09915)) (.fork 9916 (.one 9916 Outputs.chunk09916) (.one 9919
    Outputs.chunk09919))) (.fork 9922 (.fork 9921 (.one 9921 Outputs.chunk09921) (.one 9922 Outputs.chunk09922))
    (.one 9923 Outputs.chunk09923))))) (.fork 9939 (.fork 9931 (.fork 9928 (.fork 9926 (.fork 9924 (.one 9924
    Outputs.chunk09924) (.one 9926 Outputs.chunk09926)) (.fork 9927 (.one 9927 Outputs.chunk09927) (.one 9928
    Outputs.chunk09928))) (.fork 9930 (.fork 9929 (.one 9929 Outputs.chunk09929) (.one 9930 Outputs.chunk09930))
    (.one 9931 Outputs.chunk09931))) (.fork 9935 (.fork 9933 (.fork 9932 (.one 9932 Outputs.chunk09932) (.one 9933
    Outputs.chunk09933)) (.fork 9934 (.one 9934 Outputs.chunk09934) (.one 9935 Outputs.chunk09935))) (.fork 9938
    (.fork 9936 (.one 9936 Outputs.chunk09936) (.one 9938 Outputs.chunk09938)) (.one 9939 Outputs.chunk09939))))
    (.fork 11780 (.fork 11775 (.fork 11773 (.fork 11772 (.one 11772 Outputs.chunk11772) (.one 11773
    Outputs.chunk11773)) (.fork 11774 (.one 11774 Outputs.chunk11774) (.one 11775 Outputs.chunk11775))) (.fork 11779
    (.fork 11778 (.one 11778 Outputs.chunk11778) (.one 11779 Outputs.chunk11779)) (.one 11780 Outputs.chunk11780)))
    (.fork 11784 (.fork 11782 (.fork 11781 (.one 11781 Outputs.chunk11781) (.one 11782 Outputs.chunk11782))
    (.fork 11783 (.one 11783 Outputs.chunk11783) (.one 11784 Outputs.chunk11784))) (.fork 11786 (.fork 11785
    (.one 11785 Outputs.chunk11785) (.one 11786 Outputs.chunk11786)) (.one 11787 Outputs.chunk11787))))))
    (.fork 11816 (.fork 11802 (.fork 11795 (.fork 11791 (.fork 11789 (.fork 11788 (.one 11788 Outputs.chunk11788)
    (.one 11789 Outputs.chunk11789)) (.fork 11790 (.one 11790 Outputs.chunk11790) (.one 11791 Outputs.chunk11791)))
    (.fork 11793 (.fork 11792 (.one 11792 Outputs.chunk11792) (.one 11793 Outputs.chunk11793)) (.fork 11794
    (.one 11794 Outputs.chunk11794) (.one 11795 Outputs.chunk11795)))) (.fork 11799 (.fork 11797 (.fork 11796
    (.one 11796 Outputs.chunk11796) (.one 11797 Outputs.chunk11797)) (.fork 11798 (.one 11798 Outputs.chunk11798)
    (.one 11799 Outputs.chunk11799))) (.fork 11801 (.fork 11800 (.one 11800 Outputs.chunk11800) (.one 11801
    Outputs.chunk11801)) (.one 11802 Outputs.chunk11802)))) (.fork 11809 (.fork 11806 (.fork 11804 (.fork 11803
    (.one 11803 Outputs.chunk11803) (.one 11804 Outputs.chunk11804)) (.fork 11805 (.one 11805 Outputs.chunk11805)
    (.one 11806 Outputs.chunk11806))) (.fork 11808 (.fork 11807 (.one 11807 Outputs.chunk11807) (.one 11808
    Outputs.chunk11808)) (.one 11809 Outputs.chunk11809))) (.fork 11813 (.fork 11811 (.fork 11810 (.one 11810
    Outputs.chunk11810) (.one 11811 Outputs.chunk11811)) (.fork 11812 (.one 11812 Outputs.chunk11812) (.one 11813
    Outputs.chunk11813))) (.fork 11815 (.fork 11814 (.one 11814 Outputs.chunk11814) (.one 11815 Outputs.chunk11815))
    (.one 11816 Outputs.chunk11816))))) (.fork 11830 (.fork 11823 (.fork 11820 (.fork 11818 (.fork 11817 (.one 11817
    Outputs.chunk11817) (.one 11818 Outputs.chunk11818)) (.fork 11819 (.one 11819 Outputs.chunk11819) (.one 11820
    Outputs.chunk11820))) (.fork 11822 (.fork 11821 (.one 11821 Outputs.chunk11821) (.one 11822 Outputs.chunk11822))
    (.one 11823 Outputs.chunk11823))) (.fork 11827 (.fork 11825 (.fork 11824 (.one 11824 Outputs.chunk11824)
    (.one 11825 Outputs.chunk11825)) (.fork 11826 (.one 11826 Outputs.chunk11826) (.one 11827 Outputs.chunk11827)))
    (.fork 11829 (.fork 11828 (.one 11828 Outputs.chunk11828) (.one 11829 Outputs.chunk11829)) (.one 11830
    Outputs.chunk11830)))) (.fork 11837 (.fork 11834 (.fork 11832 (.fork 11831 (.one 11831 Outputs.chunk11831)
    (.one 11832 Outputs.chunk11832)) (.fork 11833 (.one 11833 Outputs.chunk11833) (.one 11834 Outputs.chunk11834)))
    (.fork 11836 (.fork 11835 (.one 11835 Outputs.chunk11835) (.one 11836 Outputs.chunk11836)) (.one 11837
    Outputs.chunk11837))) (.fork 11841 (.fork 11839 (.fork 11838 (.one 11838 Outputs.chunk11838) (.one 11839
    Outputs.chunk11839)) (.fork 11840 (.one 11840 Outputs.chunk11840) (.one 11841 Outputs.chunk11841))) (.fork 11843
    (.fork 11842 (.one 11842 Outputs.chunk11842) (.one 11843 Outputs.chunk11843)) (.one 11844
    Outputs.chunk11844)))))))
  cstart := ChunkTree.get (.fork 91 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 91 CopyStarts.chunk00091))
    (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 114 CopyStarts.chunk00114)))
  copy := ChunkTree.get (.fork 467 (.fork 464 (.fork 462 (.fork 461 (.one 461 Copies.chunk00461) (.one 462
    Copies.chunk00462)) (.fork 463 (.one 463 Copies.chunk00463) (.one 464 Copies.chunk00464))) (.fork 466 (.fork 465
    (.one 465 Copies.chunk00465) (.one 466 Copies.chunk00466)) (.one 467 Copies.chunk00467))) (.fork 698 (.fork 696
    (.fork 468 (.one 468 Copies.chunk00468) (.one 696 Copies.chunk00696)) (.fork 697 (.one 697 Copies.chunk00697)
    (.one 698 Copies.chunk00698))) (.fork 808 (.fork 807 (.one 807 Copies.chunk00807) (.one 808 Copies.chunk00808))
    (.one 811 Copies.chunk00811))))
  label := ChunkTree.get (.one 38 Labels.chunk00038)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 232448 to 232455. -/
theorem rows000 : run test 232448 8 = true := by decide +kernel
/-- Rows 232456 to 232463. -/
theorem rows001 : run test 232456 8 = true := by decide +kernel
/-- Rows 232464 to 232471. -/
theorem rows002 : run test 232464 8 = true := by decide +kernel
/-- Rows 232472 to 232479. -/
theorem rows003 : run test 232472 8 = true := by decide +kernel
/-- Rows 232480 to 232487. -/
theorem rows004 : run test 232480 8 = true := by decide +kernel
/-- Rows 232488 to 232495. -/
theorem rows005 : run test 232488 8 = true := by decide +kernel
/-- Rows 232496 to 232503. -/
theorem rows006 : run test 232496 8 = true := by decide +kernel
/-- Rows 232504 to 232511. -/
theorem rows007 : run test 232504 8 = true := by decide +kernel
/-- Rows 232512 to 232519. -/
theorem rows008 : run test 232512 8 = true := by decide +kernel
/-- Rows 232520 to 232527. -/
theorem rows009 : run test 232520 8 = true := by decide +kernel
/-- Rows 232528 to 232535. -/
theorem rows010 : run test 232528 8 = true := by decide +kernel
/-- Rows 232536 to 232543. -/
theorem rows011 : run test 232536 8 = true := by decide +kernel
/-- Rows 232544 to 232551. -/
theorem rows012 : run test 232544 8 = true := by decide +kernel
/-- Rows 232552 to 232559. -/
theorem rows013 : run test 232552 8 = true := by decide +kernel
/-- Rows 232560 to 232567. -/
theorem rows014 : run test 232560 8 = true := by decide +kernel
/-- Rows 232568 to 232575. -/
theorem rows015 : run test 232568 8 = true := by decide +kernel
/-- Rows 232576 to 232583. -/
theorem rows016 : run test 232576 8 = true := by decide +kernel
/-- Rows 232584 to 232591. -/
theorem rows017 : run test 232584 8 = true := by decide +kernel
/-- Rows 232592 to 232599. -/
theorem rows018 : run test 232592 8 = true := by decide +kernel
/-- Rows 232600 to 232607. -/
theorem rows019 : run test 232600 8 = true := by decide +kernel
/-- Rows 232608 to 232615. -/
theorem rows020 : run test 232608 8 = true := by decide +kernel
/-- Rows 232616 to 232623. -/
theorem rows021 : run test 232616 8 = true := by decide +kernel
/-- Rows 232624 to 232631. -/
theorem rows022 : run test 232624 8 = true := by decide +kernel
/-- Rows 232632 to 232639. -/
theorem rows023 : run test 232632 8 = true := by decide +kernel
/-- Rows 232640 to 232647. -/
theorem rows024 : run test 232640 8 = true := by decide +kernel
/-- Rows 232648 to 232655. -/
theorem rows025 : run test 232648 8 = true := by decide +kernel
/-- Rows 232656 to 232663. -/
theorem rows026 : run test 232656 8 = true := by decide +kernel
/-- Rows 232664 to 232671. -/
theorem rows027 : run test 232664 8 = true := by decide +kernel
/-- Rows 232672 to 232679. -/
theorem rows028 : run test 232672 8 = true := by decide +kernel
/-- Rows 232680 to 232687. -/
theorem rows029 : run test 232680 8 = true := by decide +kernel
/-- Rows 232688 to 232695. -/
theorem rows030 : run test 232688 8 = true := by decide +kernel
/-- Rows 232696 to 232703. -/
theorem rows031 : run test 232696 8 = true := by decide +kernel
/-- Rows 232704 to 232711. -/
theorem rows032 : run test 232704 8 = true := by decide +kernel
/-- Rows 232712 to 232719. -/
theorem rows033 : run test 232712 8 = true := by decide +kernel
/-- Rows 232720 to 232727. -/
theorem rows034 : run test 232720 8 = true := by decide +kernel
/-- Rows 232728 to 232735. -/
theorem rows035 : run test 232728 8 = true := by decide +kernel
/-- Rows 232736 to 232743. -/
theorem rows036 : run test 232736 8 = true := by decide +kernel
/-- Rows 232744 to 232751. -/
theorem rows037 : run test 232744 8 = true := by decide +kernel
/-- Rows 232752 to 232759. -/
theorem rows038 : run test 232752 8 = true := by decide +kernel
/-- Rows 232760 to 232767. -/
theorem rows039 : run test 232760 8 = true := by decide +kernel
/-- Rows 232768 to 232775. -/
theorem rows040 : run test 232768 8 = true := by decide +kernel
/-- Rows 232776 to 232783. -/
theorem rows041 : run test 232776 8 = true := by decide +kernel
/-- Rows 232784 to 232791. -/
theorem rows042 : run test 232784 8 = true := by decide +kernel
/-- Rows 232792 to 232799. -/
theorem rows043 : run test 232792 8 = true := by decide +kernel
/-- Rows 232800 to 232807. -/
theorem rows044 : run test 232800 8 = true := by decide +kernel
/-- Rows 232808 to 232815. -/
theorem rows045 : run test 232808 8 = true := by decide +kernel
/-- Rows 232816 to 232823. -/
theorem rows046 : run test 232816 8 = true := by decide +kernel
/-- Rows 232824 to 232831. -/
theorem rows047 : run test 232824 8 = true := by decide +kernel
/-- Rows 232832 to 232839. -/
theorem rows048 : run test 232832 8 = true := by decide +kernel
/-- Rows 232840 to 232847. -/
theorem rows049 : run test 232840 8 = true := by decide +kernel
/-- Rows 232848 to 232855. -/
theorem rows050 : run test 232848 8 = true := by decide +kernel
/-- Rows 232856 to 232863. -/
theorem rows051 : run test 232856 8 = true := by decide +kernel
/-- Rows 232864 to 232871. -/
theorem rows052 : run test 232864 8 = true := by decide +kernel
/-- Rows 232872 to 232879. -/
theorem rows053 : run test 232872 8 = true := by decide +kernel
/-- Rows 232880 to 232887. -/
theorem rows054 : run test 232880 8 = true := by decide +kernel
/-- Rows 232888 to 232895. -/
theorem rows055 : run test 232888 8 = true := by decide +kernel
/-- Rows 232896 to 232903. -/
theorem rows056 : run test 232896 8 = true := by decide +kernel
/-- Rows 232904 to 232911. -/
theorem rows057 : run test 232904 8 = true := by decide +kernel
/-- Rows 232912 to 232919. -/
theorem rows058 : run test 232912 8 = true := by decide +kernel
/-- Rows 232920 to 232927. -/
theorem rows059 : run test 232920 8 = true := by decide +kernel
/-- Rows 232928 to 232935. -/
theorem rows060 : run test 232928 8 = true := by decide +kernel
/-- Rows 232936 to 232943. -/
theorem rows061 : run test 232936 8 = true := by decide +kernel
/-- Rows 232944 to 232951. -/
theorem rows062 : run test 232944 8 = true := by decide +kernel
/-- Rows 232952 to 232959. -/
theorem rows063 : run test 232952 8 = true := by decide +kernel
/-- Rows 232960 to 232967. -/
theorem rows064 : run test 232960 8 = true := by decide +kernel
/-- Rows 232968 to 232975. -/
theorem rows065 : run test 232968 8 = true := by decide +kernel
/-- Rows 232976 to 232983. -/
theorem rows066 : run test 232976 8 = true := by decide +kernel
/-- Rows 232984 to 232991. -/
theorem rows067 : run test 232984 8 = true := by decide +kernel
/-- Rows 232992 to 232999. -/
theorem rows068 : run test 232992 8 = true := by decide +kernel
/-- Rows 233000 to 233007. -/
theorem rows069 : run test 233000 8 = true := by decide +kernel
/-- Rows 233008 to 233015. -/
theorem rows070 : run test 233008 8 = true := by decide +kernel
/-- Rows 233016 to 233023. -/
theorem rows071 : run test 233016 8 = true := by decide +kernel
/-- Rows 233024 to 233031. -/
theorem rows072 : run test 233024 8 = true := by decide +kernel
/-- Rows 233032 to 233039. -/
theorem rows073 : run test 233032 8 = true := by decide +kernel
/-- Rows 233040 to 233047. -/
theorem rows074 : run test 233040 8 = true := by decide +kernel
/-- Rows 233048 to 233055. -/
theorem rows075 : run test 233048 8 = true := by decide +kernel
/-- Rows 233056 to 233063. -/
theorem rows076 : run test 233056 8 = true := by decide +kernel
/-- Rows 233064 to 233071. -/
theorem rows077 : run test 233064 8 = true := by decide +kernel
/-- Rows 233072 to 233079. -/
theorem rows078 : run test 233072 8 = true := by decide +kernel
/-- Rows 233080 to 233087. -/
theorem rows079 : run test 233080 8 = true := by decide +kernel
/-- Rows 233088 to 233095. -/
theorem rows080 : run test 233088 8 = true := by decide +kernel
/-- Rows 233096 to 233103. -/
theorem rows081 : run test 233096 8 = true := by decide +kernel
/-- Rows 233104 to 233111. -/
theorem rows082 : run test 233104 8 = true := by decide +kernel
/-- Rows 233112 to 233119. -/
theorem rows083 : run test 233112 8 = true := by decide +kernel
/-- Rows 233120 to 233127. -/
theorem rows084 : run test 233120 8 = true := by decide +kernel
/-- Rows 233128 to 233135. -/
theorem rows085 : run test 233128 8 = true := by decide +kernel
/-- Rows 233136 to 233143. -/
theorem rows086 : run test 233136 8 = true := by decide +kernel
/-- Rows 233144 to 233151. -/
theorem rows087 : run test 233144 8 = true := by decide +kernel
/-- Rows 233152 to 233159. -/
theorem rows088 : run test 233152 8 = true := by decide +kernel
/-- Rows 233160 to 233167. -/
theorem rows089 : run test 233160 8 = true := by decide +kernel
/-- Rows 233168 to 233175. -/
theorem rows090 : run test 233168 8 = true := by decide +kernel
/-- Rows 233176 to 233183. -/
theorem rows091 : run test 233176 8 = true := by decide +kernel
/-- Rows 233184 to 233191. -/
theorem rows092 : run test 233184 8 = true := by decide +kernel
/-- Rows 233192 to 233199. -/
theorem rows093 : run test 233192 8 = true := by decide +kernel
/-- Rows 233200 to 233207. -/
theorem rows094 : run test 233200 8 = true := by decide +kernel
/-- Rows 233208 to 233215. -/
theorem rows095 : run test 233208 8 = true := by decide +kernel
/-- Rows 233216 to 233223. -/
theorem rows096 : run test 233216 8 = true := by decide +kernel
/-- Rows 233224 to 233231. -/
theorem rows097 : run test 233224 8 = true := by decide +kernel
/-- Rows 233232 to 233239. -/
theorem rows098 : run test 233232 8 = true := by decide +kernel
/-- Rows 233240 to 233247. -/
theorem rows099 : run test 233240 8 = true := by decide +kernel
/-- Rows 233248 to 233255. -/
theorem rows100 : run test 233248 8 = true := by decide +kernel
/-- Rows 233256 to 233263. -/
theorem rows101 : run test 233256 8 = true := by decide +kernel
/-- Rows 233264 to 233271. -/
theorem rows102 : run test 233264 8 = true := by decide +kernel
/-- Rows 233272 to 233279. -/
theorem rows103 : run test 233272 8 = true := by decide +kernel
/-- Rows 233280 to 233287. -/
theorem rows104 : run test 233280 8 = true := by decide +kernel
/-- Rows 233288 to 233295. -/
theorem rows105 : run test 233288 8 = true := by decide +kernel
/-- Rows 233296 to 233303. -/
theorem rows106 : run test 233296 8 = true := by decide +kernel
/-- Rows 233304 to 233311. -/
theorem rows107 : run test 233304 8 = true := by decide +kernel
/-- Rows 233312 to 233319. -/
theorem rows108 : run test 233312 8 = true := by decide +kernel
/-- Rows 233320 to 233327. -/
theorem rows109 : run test 233320 8 = true := by decide +kernel
/-- Rows 233328 to 233335. -/
theorem rows110 : run test 233328 8 = true := by decide +kernel
/-- Rows 233336 to 233343. -/
theorem rows111 : run test 233336 8 = true := by decide +kernel
/-- Rows 233344 to 233351. -/
theorem rows112 : run test 233344 8 = true := by decide +kernel
/-- Rows 233352 to 233359. -/
theorem rows113 : run test 233352 8 = true := by decide +kernel
/-- Rows 233360 to 233367. -/
theorem rows114 : run test 233360 8 = true := by decide +kernel
/-- Rows 233368 to 233375. -/
theorem rows115 : run test 233368 8 = true := by decide +kernel
/-- Rows 233376 to 233383. -/
theorem rows116 : run test 233376 8 = true := by decide +kernel
/-- Rows 233384 to 233391. -/
theorem rows117 : run test 233384 8 = true := by decide +kernel
/-- Rows 233392 to 233399. -/
theorem rows118 : run test 233392 8 = true := by decide +kernel
/-- Rows 233400 to 233407. -/
theorem rows119 : run test 233400 8 = true := by decide +kernel
/-- Rows 233408 to 233415. -/
theorem rows120 : run test 233408 8 = true := by decide +kernel
/-- Rows 233416 to 233423. -/
theorem rows121 : run test 233416 8 = true := by decide +kernel
/-- Rows 233424 to 233431. -/
theorem rows122 : run test 233424 8 = true := by decide +kernel
/-- Rows 233432 to 233439. -/
theorem rows123 : run test 233432 8 = true := by decide +kernel
/-- Rows 233440 to 233447. -/
theorem rows124 : run test 233440 8 = true := by decide +kernel
/-- Rows 233448 to 233455. -/
theorem rows125 : run test 233448 8 = true := by decide +kernel
/-- Rows 233456 to 233463. -/
theorem rows126 : run test 233456 8 = true := by decide +kernel
/-- Rows 233464 to 233471. -/
theorem rows127 : run test 233464 8 = true := by decide +kernel

/-- Rows 232448 to 232575 pass. -/
theorem upto0016 : Upto test 232448 128 :=
  Upto.nil (p := test) (a := 232448) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 232448 to 232703 pass. -/
theorem upto0032 : Upto test 232448 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 232448 to 232831 pass. -/
theorem upto0048 : Upto test 232448 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 232448 to 232959 pass. -/
theorem upto0064 : Upto test 232448 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 232448 to 233087 pass. -/
theorem upto0080 : Upto test 232448 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 232448 to 233215 pass. -/
theorem upto0096 : Upto test 232448 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 232448 to 233343 pass. -/
theorem upto0112 : Upto test 232448 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 232448 to 233471 pass. -/
theorem rows : Upto test 232448 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part227

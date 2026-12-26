import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part004
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part048
import Growth1324.Upper.Data.Rows.Outputs.Part049
import Growth1324.Upper.Data.Rows.Outputs.Part050

/-! Rows 82944 to 83967 of the row test, window 81 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part081` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part081
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[320,321,322,323,324,325,326,327],[81],[40,41],[3791,3792,3793,3794,
    3795,3796,3797,3798,3799,3802,3803,3804,3805,3806,3807,3808,3809,3811,3812,3813,3814,3815,3816,3817,3818,3819,
    3820,3821,3822,3823,3824,3825,3826,3827,3828,3829,3830,3831,3832,3833,3834,3835,3836,3837,3838,3839,3840,3841,
    3842,3843,3844,3845,3846,3847,3848,3849,3850,3851,3852,3853,3854,3855,3856,3857,3858,3859,3860,3861,3862,3863,
    3864,3865,3866,3867,3868,3869,3870,3871,3872,3873,3874,3875,3876,3877,3878,3879,3880,3881,3882,3883,3884,3885,
    3886,3887,3888,3889,3890,3891,3892,3893,3894,3895,3896,3897,3898,3899,3900,3901,3902,3903,3904,3905,3906,3907,
    3908,3909,3910,3911,3912,3913,3914,3915,3916,3917,3918,3919,3920,3921,3922,3923,3924,3925,3926,3927,3928,3929,
    3930,3931,3932,3933],[40,41],[367,368,369,370,371,372,373,374,375,376],[5],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 323 (.fork 321 (.fork 320 (.one 320 Edges.chunk00320) (.one 321 Edges.chunk00321))
    (.fork 322 (.one 322 Edges.chunk00322) (.one 323 Edges.chunk00323))) (.fork 325 (.fork 324 (.one 324
    Edges.chunk00324) (.one 325 Edges.chunk00325)) (.fork 326 (.one 326 Edges.chunk00326) (.one 327
    Edges.chunk00327))))
  gauge := ChunkTree.get (.one 81 Gauges.chunk00081)
  start := ChunkTree.get (.fork 40 (.one 40 OutputStarts.chunk00040) (.one 41 OutputStarts.chunk00041))
  out := ChunkTree.get (.fork 3863 (.fork 3828 (.fork 3811 (.fork 3799 (.fork 3795 (.fork 3793 (.fork 3792
    (.fork 3791 (.one 3791 Outputs.chunk03791) (.one 3792 Outputs.chunk03792)) (.one 3793 Outputs.chunk03793))
    (.fork 3794 (.one 3794 Outputs.chunk03794) (.one 3795 Outputs.chunk03795))) (.fork 3797 (.fork 3796 (.one 3796
    Outputs.chunk03796) (.one 3797 Outputs.chunk03797)) (.fork 3798 (.one 3798 Outputs.chunk03798) (.one 3799
    Outputs.chunk03799)))) (.fork 3806 (.fork 3804 (.fork 3803 (.fork 3802 (.one 3802 Outputs.chunk03802) (.one 3803
    Outputs.chunk03803)) (.one 3804 Outputs.chunk03804)) (.fork 3805 (.one 3805 Outputs.chunk03805) (.one 3806
    Outputs.chunk03806))) (.fork 3808 (.fork 3807 (.one 3807 Outputs.chunk03807) (.one 3808 Outputs.chunk03808))
    (.fork 3809 (.one 3809 Outputs.chunk03809) (.one 3811 Outputs.chunk03811))))) (.fork 3820 (.fork 3816 (.fork 3814
    (.fork 3813 (.fork 3812 (.one 3812 Outputs.chunk03812) (.one 3813 Outputs.chunk03813)) (.one 3814
    Outputs.chunk03814)) (.fork 3815 (.one 3815 Outputs.chunk03815) (.one 3816 Outputs.chunk03816))) (.fork 3818
    (.fork 3817 (.one 3817 Outputs.chunk03817) (.one 3818 Outputs.chunk03818)) (.fork 3819 (.one 3819
    Outputs.chunk03819) (.one 3820 Outputs.chunk03820)))) (.fork 3824 (.fork 3822 (.fork 3821 (.one 3821
    Outputs.chunk03821) (.one 3822 Outputs.chunk03822)) (.fork 3823 (.one 3823 Outputs.chunk03823) (.one 3824
    Outputs.chunk03824))) (.fork 3826 (.fork 3825 (.one 3825 Outputs.chunk03825) (.one 3826 Outputs.chunk03826))
    (.fork 3827 (.one 3827 Outputs.chunk03827) (.one 3828 Outputs.chunk03828)))))) (.fork 3846 (.fork 3837
    (.fork 3833 (.fork 3831 (.fork 3830 (.fork 3829 (.one 3829 Outputs.chunk03829) (.one 3830 Outputs.chunk03830))
    (.one 3831 Outputs.chunk03831)) (.fork 3832 (.one 3832 Outputs.chunk03832) (.one 3833 Outputs.chunk03833)))
    (.fork 3835 (.fork 3834 (.one 3834 Outputs.chunk03834) (.one 3835 Outputs.chunk03835)) (.fork 3836 (.one 3836
    Outputs.chunk03836) (.one 3837 Outputs.chunk03837)))) (.fork 3842 (.fork 3840 (.fork 3839 (.fork 3838 (.one 3838
    Outputs.chunk03838) (.one 3839 Outputs.chunk03839)) (.one 3840 Outputs.chunk03840)) (.fork 3841 (.one 3841
    Outputs.chunk03841) (.one 3842 Outputs.chunk03842))) (.fork 3844 (.fork 3843 (.one 3843 Outputs.chunk03843)
    (.one 3844 Outputs.chunk03844)) (.fork 3845 (.one 3845 Outputs.chunk03845) (.one 3846 Outputs.chunk03846)))))
    (.fork 3855 (.fork 3851 (.fork 3849 (.fork 3848 (.fork 3847 (.one 3847 Outputs.chunk03847) (.one 3848
    Outputs.chunk03848)) (.one 3849 Outputs.chunk03849)) (.fork 3850 (.one 3850 Outputs.chunk03850) (.one 3851
    Outputs.chunk03851))) (.fork 3853 (.fork 3852 (.one 3852 Outputs.chunk03852) (.one 3853 Outputs.chunk03853))
    (.fork 3854 (.one 3854 Outputs.chunk03854) (.one 3855 Outputs.chunk03855)))) (.fork 3859 (.fork 3857 (.fork 3856
    (.one 3856 Outputs.chunk03856) (.one 3857 Outputs.chunk03857)) (.fork 3858 (.one 3858 Outputs.chunk03858)
    (.one 3859 Outputs.chunk03859))) (.fork 3861 (.fork 3860 (.one 3860 Outputs.chunk03860) (.one 3861
    Outputs.chunk03861)) (.fork 3862 (.one 3862 Outputs.chunk03862) (.one 3863 Outputs.chunk03863))))))) (.fork 3898
    (.fork 3881 (.fork 3872 (.fork 3868 (.fork 3866 (.fork 3865 (.fork 3864 (.one 3864 Outputs.chunk03864) (.one 3865
    Outputs.chunk03865)) (.one 3866 Outputs.chunk03866)) (.fork 3867 (.one 3867 Outputs.chunk03867) (.one 3868
    Outputs.chunk03868))) (.fork 3870 (.fork 3869 (.one 3869 Outputs.chunk03869) (.one 3870 Outputs.chunk03870))
    (.fork 3871 (.one 3871 Outputs.chunk03871) (.one 3872 Outputs.chunk03872)))) (.fork 3877 (.fork 3875 (.fork 3874
    (.fork 3873 (.one 3873 Outputs.chunk03873) (.one 3874 Outputs.chunk03874)) (.one 3875 Outputs.chunk03875))
    (.fork 3876 (.one 3876 Outputs.chunk03876) (.one 3877 Outputs.chunk03877))) (.fork 3879 (.fork 3878 (.one 3878
    Outputs.chunk03878) (.one 3879 Outputs.chunk03879)) (.fork 3880 (.one 3880 Outputs.chunk03880) (.one 3881
    Outputs.chunk03881))))) (.fork 3890 (.fork 3886 (.fork 3884 (.fork 3883 (.fork 3882 (.one 3882
    Outputs.chunk03882) (.one 3883 Outputs.chunk03883)) (.one 3884 Outputs.chunk03884)) (.fork 3885 (.one 3885
    Outputs.chunk03885) (.one 3886 Outputs.chunk03886))) (.fork 3888 (.fork 3887 (.one 3887 Outputs.chunk03887)
    (.one 3888 Outputs.chunk03888)) (.fork 3889 (.one 3889 Outputs.chunk03889) (.one 3890 Outputs.chunk03890))))
    (.fork 3894 (.fork 3892 (.fork 3891 (.one 3891 Outputs.chunk03891) (.one 3892 Outputs.chunk03892)) (.fork 3893
    (.one 3893 Outputs.chunk03893) (.one 3894 Outputs.chunk03894))) (.fork 3896 (.fork 3895 (.one 3895
    Outputs.chunk03895) (.one 3896 Outputs.chunk03896)) (.fork 3897 (.one 3897 Outputs.chunk03897) (.one 3898
    Outputs.chunk03898)))))) (.fork 3916 (.fork 3907 (.fork 3903 (.fork 3901 (.fork 3900 (.fork 3899 (.one 3899
    Outputs.chunk03899) (.one 3900 Outputs.chunk03900)) (.one 3901 Outputs.chunk03901)) (.fork 3902 (.one 3902
    Outputs.chunk03902) (.one 3903 Outputs.chunk03903))) (.fork 3905 (.fork 3904 (.one 3904 Outputs.chunk03904)
    (.one 3905 Outputs.chunk03905)) (.fork 3906 (.one 3906 Outputs.chunk03906) (.one 3907 Outputs.chunk03907))))
    (.fork 3912 (.fork 3910 (.fork 3909 (.fork 3908 (.one 3908 Outputs.chunk03908) (.one 3909 Outputs.chunk03909))
    (.one 3910 Outputs.chunk03910)) (.fork 3911 (.one 3911 Outputs.chunk03911) (.one 3912 Outputs.chunk03912)))
    (.fork 3914 (.fork 3913 (.one 3913 Outputs.chunk03913) (.one 3914 Outputs.chunk03914)) (.fork 3915 (.one 3915
    Outputs.chunk03915) (.one 3916 Outputs.chunk03916))))) (.fork 3925 (.fork 3921 (.fork 3919 (.fork 3918
    (.fork 3917 (.one 3917 Outputs.chunk03917) (.one 3918 Outputs.chunk03918)) (.one 3919 Outputs.chunk03919))
    (.fork 3920 (.one 3920 Outputs.chunk03920) (.one 3921 Outputs.chunk03921))) (.fork 3923 (.fork 3922 (.one 3922
    Outputs.chunk03922) (.one 3923 Outputs.chunk03923)) (.fork 3924 (.one 3924 Outputs.chunk03924) (.one 3925
    Outputs.chunk03925)))) (.fork 3929 (.fork 3927 (.fork 3926 (.one 3926 Outputs.chunk03926) (.one 3927
    Outputs.chunk03927)) (.fork 3928 (.one 3928 Outputs.chunk03928) (.one 3929 Outputs.chunk03929))) (.fork 3931
    (.fork 3930 (.one 3930 Outputs.chunk03930) (.one 3931 Outputs.chunk03931)) (.fork 3932 (.one 3932
    Outputs.chunk03932) (.one 3933 Outputs.chunk03933))))))))
  cstart := ChunkTree.get (.fork 40 (.one 40 CopyStarts.chunk00040) (.one 41 CopyStarts.chunk00041))
  copy := ChunkTree.get (.fork 371 (.fork 369 (.fork 368 (.fork 367 (.one 367 Copies.chunk00367) (.one 368
    Copies.chunk00368)) (.one 369 Copies.chunk00369)) (.fork 370 (.one 370 Copies.chunk00370) (.one 371
    Copies.chunk00371))) (.fork 374 (.fork 373 (.fork 372 (.one 372 Copies.chunk00372) (.one 373 Copies.chunk00373))
    (.one 374 Copies.chunk00374)) (.fork 375 (.one 375 Copies.chunk00375) (.one 376 Copies.chunk00376))))
  label := ChunkTree.get (.one 5 Labels.chunk00005)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 82944 to 82951. -/
theorem rows000 : run test 82944 8 = true := by decide +kernel
/-- Rows 82952 to 82959. -/
theorem rows001 : run test 82952 8 = true := by decide +kernel
/-- Rows 82960 to 82967. -/
theorem rows002 : run test 82960 8 = true := by decide +kernel
/-- Rows 82968 to 82975. -/
theorem rows003 : run test 82968 8 = true := by decide +kernel
/-- Rows 82976 to 82983. -/
theorem rows004 : run test 82976 8 = true := by decide +kernel
/-- Rows 82984 to 82991. -/
theorem rows005 : run test 82984 8 = true := by decide +kernel
/-- Rows 82992 to 82999. -/
theorem rows006 : run test 82992 8 = true := by decide +kernel
/-- Rows 83000 to 83007. -/
theorem rows007 : run test 83000 8 = true := by decide +kernel
/-- Rows 83008 to 83015. -/
theorem rows008 : run test 83008 8 = true := by decide +kernel
/-- Rows 83016 to 83023. -/
theorem rows009 : run test 83016 8 = true := by decide +kernel
/-- Rows 83024 to 83031. -/
theorem rows010 : run test 83024 8 = true := by decide +kernel
/-- Rows 83032 to 83039. -/
theorem rows011 : run test 83032 8 = true := by decide +kernel
/-- Rows 83040 to 83047. -/
theorem rows012 : run test 83040 8 = true := by decide +kernel
/-- Rows 83048 to 83055. -/
theorem rows013 : run test 83048 8 = true := by decide +kernel
/-- Rows 83056 to 83063. -/
theorem rows014 : run test 83056 8 = true := by decide +kernel
/-- Rows 83064 to 83071. -/
theorem rows015 : run test 83064 8 = true := by decide +kernel
/-- Rows 83072 to 83079. -/
theorem rows016 : run test 83072 8 = true := by decide +kernel
/-- Rows 83080 to 83087. -/
theorem rows017 : run test 83080 8 = true := by decide +kernel
/-- Rows 83088 to 83095. -/
theorem rows018 : run test 83088 8 = true := by decide +kernel
/-- Rows 83096 to 83103. -/
theorem rows019 : run test 83096 8 = true := by decide +kernel
/-- Rows 83104 to 83111. -/
theorem rows020 : run test 83104 8 = true := by decide +kernel
/-- Rows 83112 to 83119. -/
theorem rows021 : run test 83112 8 = true := by decide +kernel
/-- Rows 83120 to 83127. -/
theorem rows022 : run test 83120 8 = true := by decide +kernel
/-- Rows 83128 to 83135. -/
theorem rows023 : run test 83128 8 = true := by decide +kernel
/-- Rows 83136 to 83143. -/
theorem rows024 : run test 83136 8 = true := by decide +kernel
/-- Rows 83144 to 83151. -/
theorem rows025 : run test 83144 8 = true := by decide +kernel
/-- Rows 83152 to 83159. -/
theorem rows026 : run test 83152 8 = true := by decide +kernel
/-- Rows 83160 to 83167. -/
theorem rows027 : run test 83160 8 = true := by decide +kernel
/-- Rows 83168 to 83175. -/
theorem rows028 : run test 83168 8 = true := by decide +kernel
/-- Rows 83176 to 83183. -/
theorem rows029 : run test 83176 8 = true := by decide +kernel
/-- Rows 83184 to 83191. -/
theorem rows030 : run test 83184 8 = true := by decide +kernel
/-- Rows 83192 to 83199. -/
theorem rows031 : run test 83192 8 = true := by decide +kernel
/-- Rows 83200 to 83207. -/
theorem rows032 : run test 83200 8 = true := by decide +kernel
/-- Rows 83208 to 83215. -/
theorem rows033 : run test 83208 8 = true := by decide +kernel
/-- Rows 83216 to 83223. -/
theorem rows034 : run test 83216 8 = true := by decide +kernel
/-- Rows 83224 to 83231. -/
theorem rows035 : run test 83224 8 = true := by decide +kernel
/-- Rows 83232 to 83239. -/
theorem rows036 : run test 83232 8 = true := by decide +kernel
/-- Rows 83240 to 83247. -/
theorem rows037 : run test 83240 8 = true := by decide +kernel
/-- Rows 83248 to 83255. -/
theorem rows038 : run test 83248 8 = true := by decide +kernel
/-- Rows 83256 to 83263. -/
theorem rows039 : run test 83256 8 = true := by decide +kernel
/-- Rows 83264 to 83271. -/
theorem rows040 : run test 83264 8 = true := by decide +kernel
/-- Rows 83272 to 83279. -/
theorem rows041 : run test 83272 8 = true := by decide +kernel
/-- Rows 83280 to 83287. -/
theorem rows042 : run test 83280 8 = true := by decide +kernel
/-- Rows 83288 to 83295. -/
theorem rows043 : run test 83288 8 = true := by decide +kernel
/-- Rows 83296 to 83303. -/
theorem rows044 : run test 83296 8 = true := by decide +kernel
/-- Rows 83304 to 83311. -/
theorem rows045 : run test 83304 8 = true := by decide +kernel
/-- Rows 83312 to 83319. -/
theorem rows046 : run test 83312 8 = true := by decide +kernel
/-- Rows 83320 to 83327. -/
theorem rows047 : run test 83320 8 = true := by decide +kernel
/-- Rows 83328 to 83335. -/
theorem rows048 : run test 83328 8 = true := by decide +kernel
/-- Rows 83336 to 83343. -/
theorem rows049 : run test 83336 8 = true := by decide +kernel
/-- Rows 83344 to 83351. -/
theorem rows050 : run test 83344 8 = true := by decide +kernel
/-- Rows 83352 to 83359. -/
theorem rows051 : run test 83352 8 = true := by decide +kernel
/-- Rows 83360 to 83367. -/
theorem rows052 : run test 83360 8 = true := by decide +kernel
/-- Rows 83368 to 83375. -/
theorem rows053 : run test 83368 8 = true := by decide +kernel
/-- Rows 83376 to 83383. -/
theorem rows054 : run test 83376 8 = true := by decide +kernel
/-- Rows 83384 to 83391. -/
theorem rows055 : run test 83384 8 = true := by decide +kernel
/-- Rows 83392 to 83399. -/
theorem rows056 : run test 83392 8 = true := by decide +kernel
/-- Rows 83400 to 83407. -/
theorem rows057 : run test 83400 8 = true := by decide +kernel
/-- Rows 83408 to 83415. -/
theorem rows058 : run test 83408 8 = true := by decide +kernel
/-- Rows 83416 to 83423. -/
theorem rows059 : run test 83416 8 = true := by decide +kernel
/-- Rows 83424 to 83431. -/
theorem rows060 : run test 83424 8 = true := by decide +kernel
/-- Rows 83432 to 83439. -/
theorem rows061 : run test 83432 8 = true := by decide +kernel
/-- Rows 83440 to 83447. -/
theorem rows062 : run test 83440 8 = true := by decide +kernel
/-- Rows 83448 to 83455. -/
theorem rows063 : run test 83448 8 = true := by decide +kernel
/-- Rows 83456 to 83463. -/
theorem rows064 : run test 83456 8 = true := by decide +kernel
/-- Rows 83464 to 83471. -/
theorem rows065 : run test 83464 8 = true := by decide +kernel
/-- Rows 83472 to 83479. -/
theorem rows066 : run test 83472 8 = true := by decide +kernel
/-- Rows 83480 to 83487. -/
theorem rows067 : run test 83480 8 = true := by decide +kernel
/-- Rows 83488 to 83495. -/
theorem rows068 : run test 83488 8 = true := by decide +kernel
/-- Rows 83496 to 83503. -/
theorem rows069 : run test 83496 8 = true := by decide +kernel
/-- Rows 83504 to 83511. -/
theorem rows070 : run test 83504 8 = true := by decide +kernel
/-- Rows 83512 to 83519. -/
theorem rows071 : run test 83512 8 = true := by decide +kernel
/-- Rows 83520 to 83527. -/
theorem rows072 : run test 83520 8 = true := by decide +kernel
/-- Rows 83528 to 83535. -/
theorem rows073 : run test 83528 8 = true := by decide +kernel
/-- Rows 83536 to 83543. -/
theorem rows074 : run test 83536 8 = true := by decide +kernel
/-- Rows 83544 to 83551. -/
theorem rows075 : run test 83544 8 = true := by decide +kernel
/-- Rows 83552 to 83559. -/
theorem rows076 : run test 83552 8 = true := by decide +kernel
/-- Rows 83560 to 83567. -/
theorem rows077 : run test 83560 8 = true := by decide +kernel
/-- Rows 83568 to 83575. -/
theorem rows078 : run test 83568 8 = true := by decide +kernel
/-- Rows 83576 to 83583. -/
theorem rows079 : run test 83576 8 = true := by decide +kernel
/-- Rows 83584 to 83591. -/
theorem rows080 : run test 83584 8 = true := by decide +kernel
/-- Rows 83592 to 83599. -/
theorem rows081 : run test 83592 8 = true := by decide +kernel
/-- Rows 83600 to 83607. -/
theorem rows082 : run test 83600 8 = true := by decide +kernel
/-- Rows 83608 to 83615. -/
theorem rows083 : run test 83608 8 = true := by decide +kernel
/-- Rows 83616 to 83623. -/
theorem rows084 : run test 83616 8 = true := by decide +kernel
/-- Rows 83624 to 83631. -/
theorem rows085 : run test 83624 8 = true := by decide +kernel
/-- Rows 83632 to 83639. -/
theorem rows086 : run test 83632 8 = true := by decide +kernel
/-- Rows 83640 to 83647. -/
theorem rows087 : run test 83640 8 = true := by decide +kernel
/-- Rows 83648 to 83655. -/
theorem rows088 : run test 83648 8 = true := by decide +kernel
/-- Rows 83656 to 83663. -/
theorem rows089 : run test 83656 8 = true := by decide +kernel
/-- Rows 83664 to 83671. -/
theorem rows090 : run test 83664 8 = true := by decide +kernel
/-- Rows 83672 to 83679. -/
theorem rows091 : run test 83672 8 = true := by decide +kernel
/-- Rows 83680 to 83687. -/
theorem rows092 : run test 83680 8 = true := by decide +kernel
/-- Rows 83688 to 83695. -/
theorem rows093 : run test 83688 8 = true := by decide +kernel
/-- Rows 83696 to 83703. -/
theorem rows094 : run test 83696 8 = true := by decide +kernel
/-- Rows 83704 to 83711. -/
theorem rows095 : run test 83704 8 = true := by decide +kernel
/-- Rows 83712 to 83719. -/
theorem rows096 : run test 83712 8 = true := by decide +kernel
/-- Rows 83720 to 83727. -/
theorem rows097 : run test 83720 8 = true := by decide +kernel
/-- Rows 83728 to 83735. -/
theorem rows098 : run test 83728 8 = true := by decide +kernel
/-- Rows 83736 to 83743. -/
theorem rows099 : run test 83736 8 = true := by decide +kernel
/-- Rows 83744 to 83751. -/
theorem rows100 : run test 83744 8 = true := by decide +kernel
/-- Rows 83752 to 83759. -/
theorem rows101 : run test 83752 8 = true := by decide +kernel
/-- Rows 83760 to 83767. -/
theorem rows102 : run test 83760 8 = true := by decide +kernel
/-- Rows 83768 to 83775. -/
theorem rows103 : run test 83768 8 = true := by decide +kernel
/-- Rows 83776 to 83783. -/
theorem rows104 : run test 83776 8 = true := by decide +kernel
/-- Rows 83784 to 83791. -/
theorem rows105 : run test 83784 8 = true := by decide +kernel
/-- Rows 83792 to 83799. -/
theorem rows106 : run test 83792 8 = true := by decide +kernel
/-- Rows 83800 to 83807. -/
theorem rows107 : run test 83800 8 = true := by decide +kernel
/-- Rows 83808 to 83815. -/
theorem rows108 : run test 83808 8 = true := by decide +kernel
/-- Rows 83816 to 83823. -/
theorem rows109 : run test 83816 8 = true := by decide +kernel
/-- Rows 83824 to 83831. -/
theorem rows110 : run test 83824 8 = true := by decide +kernel
/-- Rows 83832 to 83839. -/
theorem rows111 : run test 83832 8 = true := by decide +kernel
/-- Rows 83840 to 83847. -/
theorem rows112 : run test 83840 8 = true := by decide +kernel
/-- Rows 83848 to 83855. -/
theorem rows113 : run test 83848 8 = true := by decide +kernel
/-- Rows 83856 to 83863. -/
theorem rows114 : run test 83856 8 = true := by decide +kernel
/-- Rows 83864 to 83871. -/
theorem rows115 : run test 83864 8 = true := by decide +kernel
/-- Rows 83872 to 83879. -/
theorem rows116 : run test 83872 8 = true := by decide +kernel
/-- Rows 83880 to 83887. -/
theorem rows117 : run test 83880 8 = true := by decide +kernel
/-- Rows 83888 to 83895. -/
theorem rows118 : run test 83888 8 = true := by decide +kernel
/-- Rows 83896 to 83903. -/
theorem rows119 : run test 83896 8 = true := by decide +kernel
/-- Rows 83904 to 83911. -/
theorem rows120 : run test 83904 8 = true := by decide +kernel
/-- Rows 83912 to 83919. -/
theorem rows121 : run test 83912 8 = true := by decide +kernel
/-- Rows 83920 to 83927. -/
theorem rows122 : run test 83920 8 = true := by decide +kernel
/-- Rows 83928 to 83935. -/
theorem rows123 : run test 83928 8 = true := by decide +kernel
/-- Rows 83936 to 83943. -/
theorem rows124 : run test 83936 8 = true := by decide +kernel
/-- Rows 83944 to 83951. -/
theorem rows125 : run test 83944 8 = true := by decide +kernel
/-- Rows 83952 to 83959. -/
theorem rows126 : run test 83952 8 = true := by decide +kernel
/-- Rows 83960 to 83967. -/
theorem rows127 : run test 83960 8 = true := by decide +kernel

/-- Rows 82944 to 83071 pass. -/
theorem upto0016 : Upto test 82944 128 :=
  Upto.nil (p := test) (a := 82944) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 82944 to 83199 pass. -/
theorem upto0032 : Upto test 82944 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 82944 to 83327 pass. -/
theorem upto0048 : Upto test 82944 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 82944 to 83455 pass. -/
theorem upto0064 : Upto test 82944 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 82944 to 83583 pass. -/
theorem upto0080 : Upto test 82944 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 82944 to 83711 pass. -/
theorem upto0096 : Upto test 82944 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 82944 to 83839 pass. -/
theorem upto0112 : Upto test 82944 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 82944 to 83967 pass. -/
theorem rows : Upto test 82944 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part081

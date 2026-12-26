import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076

/-! Rows 108544 to 109567 of the row test, window 106 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part106` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part106
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[328,329,330,331,332,414,415,416,421,423,424,425,426,427],[106],[41,
    51,52,53],[3934,3935,3938,3939,3943,3944,3945,3946,3947,3948,3949,3950,3951,3953,3954,3955,3956,3957,3958,3959,
    3960,3961,3963,3964,3965,3966,3967,3968,3969,3970,3971,3974,3975,3976,3977,3978,3979,3980,3981,3982,3983,3984,
    3985,3986,3987,3988,3989,3990,3991,3992,3993,3994,3995,3996,3997,3998,3999,4000,4001,4002,4003,4004,4005,4006,
    4007,4008,4009,4010,4011,4012,4013,4014,4015,4016,4017,4018,4019,4020,4021,4022,4023,4024,4025,4026,4027,4028,
    4029,4030,4042,4043,4044,4045,4046,4047,5702,5705,5706,5708,5709,5712,5713,5714,5715,5716,5717,5718,5719,5731,
    5868,5869,5870,5871,5872,5873,5874,5875,5883,5884,5885,5886,5887,5888,5889,5890,5891,5892,5894,5895,5896,5897,
    5898,5899,5900,5901,5902,5903,5904,5905,5906,5907,5908,5909,5910,5911,5912,5913,5914,5915,5916,5917,5918,5919,
    5920,5921,5922,5923,5924,5925,5926,5927,5928,5929,5930,5931,5932,5933,5934,5935,5936,5937,5938,5939,5940,5941,
    5942,5943,5944,5945,5946,5947,5948,5949,5950,5951,5952,5953,5954,5955,5956,5957,5958,5959,5960,5961,5962,5963,
    5964,5965,5966,5967,5968,5969,5970,5971,5972,5973,5974,5975,5976,5977,5978,5979,5980,5981,5982,5983,5984,5985,
    5986,5987,5988,5989,5990,5991,5992,5993,5994,5995],[41,51,52,53],[377,379,381,382,384,386,387,388,389,391,392,484,
    485,486,487,489,501,502,503,504,505,506,507,508,509],[12,13],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 415 (.fork 331 (.fork 329 (.fork 328 (.one 328 Edges.chunk00328) (.one 329
    Edges.chunk00329)) (.fork 330 (.one 330 Edges.chunk00330) (.one 331 Edges.chunk00331))) (.fork 414 (.fork 332
    (.one 332 Edges.chunk00332) (.one 414 Edges.chunk00414)) (.one 415 Edges.chunk00415))) (.fork 424 (.fork 421
    (.fork 416 (.one 416 Edges.chunk00416) (.one 421 Edges.chunk00421)) (.fork 423 (.one 423 Edges.chunk00423)
    (.one 424 Edges.chunk00424))) (.fork 426 (.fork 425 (.one 425 Edges.chunk00425) (.one 426 Edges.chunk00426))
    (.one 427 Edges.chunk00427))))
  gauge := ChunkTree.get (.one 106 Gauges.chunk00106)
  start := ChunkTree.get (.fork 51 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 51 OutputStarts.chunk00051))
    (.fork 52 (.one 52 OutputStarts.chunk00052) (.one 53 OutputStarts.chunk00053)))
  out := ChunkTree.get (.fork 5873 (.fork 3999 (.fork 3969 (.fork 3954 (.fork 3946 (.fork 3939 (.fork 3935
    (.fork 3934 (.one 3934 Outputs.chunk03934) (.one 3935 Outputs.chunk03935)) (.fork 3938 (.one 3938
    Outputs.chunk03938) (.one 3939 Outputs.chunk03939))) (.fork 3944 (.fork 3943 (.one 3943 Outputs.chunk03943)
    (.one 3944 Outputs.chunk03944)) (.fork 3945 (.one 3945 Outputs.chunk03945) (.one 3946 Outputs.chunk03946))))
    (.fork 3950 (.fork 3948 (.fork 3947 (.one 3947 Outputs.chunk03947) (.one 3948 Outputs.chunk03948)) (.fork 3949
    (.one 3949 Outputs.chunk03949) (.one 3950 Outputs.chunk03950))) (.fork 3953 (.fork 3951 (.one 3951
    Outputs.chunk03951) (.one 3953 Outputs.chunk03953)) (.one 3954 Outputs.chunk03954)))) (.fork 3961 (.fork 3958
    (.fork 3956 (.fork 3955 (.one 3955 Outputs.chunk03955) (.one 3956 Outputs.chunk03956)) (.fork 3957 (.one 3957
    Outputs.chunk03957) (.one 3958 Outputs.chunk03958))) (.fork 3960 (.fork 3959 (.one 3959 Outputs.chunk03959)
    (.one 3960 Outputs.chunk03960)) (.one 3961 Outputs.chunk03961))) (.fork 3966 (.fork 3964 (.fork 3963 (.one 3963
    Outputs.chunk03963) (.one 3964 Outputs.chunk03964)) (.fork 3965 (.one 3965 Outputs.chunk03965) (.one 3966
    Outputs.chunk03966))) (.fork 3968 (.fork 3967 (.one 3967 Outputs.chunk03967) (.one 3968 Outputs.chunk03968))
    (.one 3969 Outputs.chunk03969))))) (.fork 3985 (.fork 3978 (.fork 3975 (.fork 3971 (.fork 3970 (.one 3970
    Outputs.chunk03970) (.one 3971 Outputs.chunk03971)) (.fork 3974 (.one 3974 Outputs.chunk03974) (.one 3975
    Outputs.chunk03975))) (.fork 3977 (.fork 3976 (.one 3976 Outputs.chunk03976) (.one 3977 Outputs.chunk03977))
    (.one 3978 Outputs.chunk03978))) (.fork 3982 (.fork 3980 (.fork 3979 (.one 3979 Outputs.chunk03979) (.one 3980
    Outputs.chunk03980)) (.fork 3981 (.one 3981 Outputs.chunk03981) (.one 3982 Outputs.chunk03982))) (.fork 3984
    (.fork 3983 (.one 3983 Outputs.chunk03983) (.one 3984 Outputs.chunk03984)) (.one 3985 Outputs.chunk03985))))
    (.fork 3992 (.fork 3989 (.fork 3987 (.fork 3986 (.one 3986 Outputs.chunk03986) (.one 3987 Outputs.chunk03987))
    (.fork 3988 (.one 3988 Outputs.chunk03988) (.one 3989 Outputs.chunk03989))) (.fork 3991 (.fork 3990 (.one 3990
    Outputs.chunk03990) (.one 3991 Outputs.chunk03991)) (.one 3992 Outputs.chunk03992))) (.fork 3996 (.fork 3994
    (.fork 3993 (.one 3993 Outputs.chunk03993) (.one 3994 Outputs.chunk03994)) (.fork 3995 (.one 3995
    Outputs.chunk03995) (.one 3996 Outputs.chunk03996))) (.fork 3998 (.fork 3997 (.one 3997 Outputs.chunk03997)
    (.one 3998 Outputs.chunk03998)) (.one 3999 Outputs.chunk03999)))))) (.fork 4028 (.fork 4014 (.fork 4007
    (.fork 4003 (.fork 4001 (.fork 4000 (.one 4000 Outputs.chunk04000) (.one 4001 Outputs.chunk04001)) (.fork 4002
    (.one 4002 Outputs.chunk04002) (.one 4003 Outputs.chunk04003))) (.fork 4005 (.fork 4004 (.one 4004
    Outputs.chunk04004) (.one 4005 Outputs.chunk04005)) (.fork 4006 (.one 4006 Outputs.chunk04006) (.one 4007
    Outputs.chunk04007)))) (.fork 4011 (.fork 4009 (.fork 4008 (.one 4008 Outputs.chunk04008) (.one 4009
    Outputs.chunk04009)) (.fork 4010 (.one 4010 Outputs.chunk04010) (.one 4011 Outputs.chunk04011))) (.fork 4013
    (.fork 4012 (.one 4012 Outputs.chunk04012) (.one 4013 Outputs.chunk04013)) (.one 4014 Outputs.chunk04014))))
    (.fork 4021 (.fork 4018 (.fork 4016 (.fork 4015 (.one 4015 Outputs.chunk04015) (.one 4016 Outputs.chunk04016))
    (.fork 4017 (.one 4017 Outputs.chunk04017) (.one 4018 Outputs.chunk04018))) (.fork 4020 (.fork 4019 (.one 4019
    Outputs.chunk04019) (.one 4020 Outputs.chunk04020)) (.one 4021 Outputs.chunk04021))) (.fork 4025 (.fork 4023
    (.fork 4022 (.one 4022 Outputs.chunk04022) (.one 4023 Outputs.chunk04023)) (.fork 4024 (.one 4024
    Outputs.chunk04024) (.one 4025 Outputs.chunk04025))) (.fork 4027 (.fork 4026 (.one 4026 Outputs.chunk04026)
    (.one 4027 Outputs.chunk04027)) (.one 4028 Outputs.chunk04028))))) (.fork 5712 (.fork 4046 (.fork 4043
    (.fork 4030 (.fork 4029 (.one 4029 Outputs.chunk04029) (.one 4030 Outputs.chunk04030)) (.fork 4042 (.one 4042
    Outputs.chunk04042) (.one 4043 Outputs.chunk04043))) (.fork 4045 (.fork 4044 (.one 4044 Outputs.chunk04044)
    (.one 4045 Outputs.chunk04045)) (.one 4046 Outputs.chunk04046))) (.fork 5706 (.fork 5702 (.fork 4047 (.one 4047
    Outputs.chunk04047) (.one 5702 Outputs.chunk05702)) (.fork 5705 (.one 5705 Outputs.chunk05705) (.one 5706
    Outputs.chunk05706))) (.fork 5709 (.fork 5708 (.one 5708 Outputs.chunk05708) (.one 5709 Outputs.chunk05709))
    (.one 5712 Outputs.chunk05712)))) (.fork 5719 (.fork 5716 (.fork 5714 (.fork 5713 (.one 5713 Outputs.chunk05713)
    (.one 5714 Outputs.chunk05714)) (.fork 5715 (.one 5715 Outputs.chunk05715) (.one 5716 Outputs.chunk05716)))
    (.fork 5718 (.fork 5717 (.one 5717 Outputs.chunk05717) (.one 5718 Outputs.chunk05718)) (.one 5719
    Outputs.chunk05719))) (.fork 5870 (.fork 5868 (.fork 5731 (.one 5731 Outputs.chunk05731) (.one 5868
    Outputs.chunk05868)) (.fork 5869 (.one 5869 Outputs.chunk05869) (.one 5870 Outputs.chunk05870))) (.fork 5872
    (.fork 5871 (.one 5871 Outputs.chunk05871) (.one 5872 Outputs.chunk05872)) (.one 5873 Outputs.chunk05873)))))))
    (.fork 5938 (.fork 5910 (.fork 5896 (.fork 5888 (.fork 5884 (.fork 5875 (.fork 5874 (.one 5874
    Outputs.chunk05874) (.one 5875 Outputs.chunk05875)) (.fork 5883 (.one 5883 Outputs.chunk05883) (.one 5884
    Outputs.chunk05884))) (.fork 5886 (.fork 5885 (.one 5885 Outputs.chunk05885) (.one 5886 Outputs.chunk05886))
    (.fork 5887 (.one 5887 Outputs.chunk05887) (.one 5888 Outputs.chunk05888)))) (.fork 5892 (.fork 5890 (.fork 5889
    (.one 5889 Outputs.chunk05889) (.one 5890 Outputs.chunk05890)) (.fork 5891 (.one 5891 Outputs.chunk05891)
    (.one 5892 Outputs.chunk05892))) (.fork 5895 (.fork 5894 (.one 5894 Outputs.chunk05894) (.one 5895
    Outputs.chunk05895)) (.one 5896 Outputs.chunk05896)))) (.fork 5903 (.fork 5900 (.fork 5898 (.fork 5897 (.one 5897
    Outputs.chunk05897) (.one 5898 Outputs.chunk05898)) (.fork 5899 (.one 5899 Outputs.chunk05899) (.one 5900
    Outputs.chunk05900))) (.fork 5902 (.fork 5901 (.one 5901 Outputs.chunk05901) (.one 5902 Outputs.chunk05902))
    (.one 5903 Outputs.chunk05903))) (.fork 5907 (.fork 5905 (.fork 5904 (.one 5904 Outputs.chunk05904) (.one 5905
    Outputs.chunk05905)) (.fork 5906 (.one 5906 Outputs.chunk05906) (.one 5907 Outputs.chunk05907))) (.fork 5909
    (.fork 5908 (.one 5908 Outputs.chunk05908) (.one 5909 Outputs.chunk05909)) (.one 5910 Outputs.chunk05910)))))
    (.fork 5924 (.fork 5917 (.fork 5914 (.fork 5912 (.fork 5911 (.one 5911 Outputs.chunk05911) (.one 5912
    Outputs.chunk05912)) (.fork 5913 (.one 5913 Outputs.chunk05913) (.one 5914 Outputs.chunk05914))) (.fork 5916
    (.fork 5915 (.one 5915 Outputs.chunk05915) (.one 5916 Outputs.chunk05916)) (.one 5917 Outputs.chunk05917)))
    (.fork 5921 (.fork 5919 (.fork 5918 (.one 5918 Outputs.chunk05918) (.one 5919 Outputs.chunk05919)) (.fork 5920
    (.one 5920 Outputs.chunk05920) (.one 5921 Outputs.chunk05921))) (.fork 5923 (.fork 5922 (.one 5922
    Outputs.chunk05922) (.one 5923 Outputs.chunk05923)) (.one 5924 Outputs.chunk05924)))) (.fork 5931 (.fork 5928
    (.fork 5926 (.fork 5925 (.one 5925 Outputs.chunk05925) (.one 5926 Outputs.chunk05926)) (.fork 5927 (.one 5927
    Outputs.chunk05927) (.one 5928 Outputs.chunk05928))) (.fork 5930 (.fork 5929 (.one 5929 Outputs.chunk05929)
    (.one 5930 Outputs.chunk05930)) (.one 5931 Outputs.chunk05931))) (.fork 5935 (.fork 5933 (.fork 5932 (.one 5932
    Outputs.chunk05932) (.one 5933 Outputs.chunk05933)) (.fork 5934 (.one 5934 Outputs.chunk05934) (.one 5935
    Outputs.chunk05935))) (.fork 5937 (.fork 5936 (.one 5936 Outputs.chunk05936) (.one 5937 Outputs.chunk05937))
    (.one 5938 Outputs.chunk05938)))))) (.fork 5967 (.fork 5953 (.fork 5946 (.fork 5942 (.fork 5940 (.fork 5939
    (.one 5939 Outputs.chunk05939) (.one 5940 Outputs.chunk05940)) (.fork 5941 (.one 5941 Outputs.chunk05941)
    (.one 5942 Outputs.chunk05942))) (.fork 5944 (.fork 5943 (.one 5943 Outputs.chunk05943) (.one 5944
    Outputs.chunk05944)) (.fork 5945 (.one 5945 Outputs.chunk05945) (.one 5946 Outputs.chunk05946)))) (.fork 5950
    (.fork 5948 (.fork 5947 (.one 5947 Outputs.chunk05947) (.one 5948 Outputs.chunk05948)) (.fork 5949 (.one 5949
    Outputs.chunk05949) (.one 5950 Outputs.chunk05950))) (.fork 5952 (.fork 5951 (.one 5951 Outputs.chunk05951)
    (.one 5952 Outputs.chunk05952)) (.one 5953 Outputs.chunk05953)))) (.fork 5960 (.fork 5957 (.fork 5955 (.fork 5954
    (.one 5954 Outputs.chunk05954) (.one 5955 Outputs.chunk05955)) (.fork 5956 (.one 5956 Outputs.chunk05956)
    (.one 5957 Outputs.chunk05957))) (.fork 5959 (.fork 5958 (.one 5958 Outputs.chunk05958) (.one 5959
    Outputs.chunk05959)) (.one 5960 Outputs.chunk05960))) (.fork 5964 (.fork 5962 (.fork 5961 (.one 5961
    Outputs.chunk05961) (.one 5962 Outputs.chunk05962)) (.fork 5963 (.one 5963 Outputs.chunk05963) (.one 5964
    Outputs.chunk05964))) (.fork 5966 (.fork 5965 (.one 5965 Outputs.chunk05965) (.one 5966 Outputs.chunk05966))
    (.one 5967 Outputs.chunk05967))))) (.fork 5981 (.fork 5974 (.fork 5971 (.fork 5969 (.fork 5968 (.one 5968
    Outputs.chunk05968) (.one 5969 Outputs.chunk05969)) (.fork 5970 (.one 5970 Outputs.chunk05970) (.one 5971
    Outputs.chunk05971))) (.fork 5973 (.fork 5972 (.one 5972 Outputs.chunk05972) (.one 5973 Outputs.chunk05973))
    (.one 5974 Outputs.chunk05974))) (.fork 5978 (.fork 5976 (.fork 5975 (.one 5975 Outputs.chunk05975) (.one 5976
    Outputs.chunk05976)) (.fork 5977 (.one 5977 Outputs.chunk05977) (.one 5978 Outputs.chunk05978))) (.fork 5980
    (.fork 5979 (.one 5979 Outputs.chunk05979) (.one 5980 Outputs.chunk05980)) (.one 5981 Outputs.chunk05981))))
    (.fork 5988 (.fork 5985 (.fork 5983 (.fork 5982 (.one 5982 Outputs.chunk05982) (.one 5983 Outputs.chunk05983))
    (.fork 5984 (.one 5984 Outputs.chunk05984) (.one 5985 Outputs.chunk05985))) (.fork 5987 (.fork 5986 (.one 5986
    Outputs.chunk05986) (.one 5987 Outputs.chunk05987)) (.one 5988 Outputs.chunk05988))) (.fork 5992 (.fork 5990
    (.fork 5989 (.one 5989 Outputs.chunk05989) (.one 5990 Outputs.chunk05990)) (.fork 5991 (.one 5991
    Outputs.chunk05991) (.one 5992 Outputs.chunk05992))) (.fork 5994 (.fork 5993 (.one 5993 Outputs.chunk05993)
    (.one 5994 Outputs.chunk05994)) (.one 5995 Outputs.chunk05995))))))))
  cstart := ChunkTree.get (.fork 51 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 51 CopyStarts.chunk00051))
    (.fork 52 (.one 52 CopyStarts.chunk00052) (.one 53 CopyStarts.chunk00053)))
  copy := ChunkTree.get (.fork 485 (.fork 387 (.fork 382 (.fork 379 (.fork 377 (.one 377 Copies.chunk00377) (.one 379
    Copies.chunk00379)) (.fork 381 (.one 381 Copies.chunk00381) (.one 382 Copies.chunk00382))) (.fork 386 (.fork 384
    (.one 384 Copies.chunk00384) (.one 386 Copies.chunk00386)) (.one 387 Copies.chunk00387))) (.fork 391 (.fork 389
    (.fork 388 (.one 388 Copies.chunk00388) (.one 389 Copies.chunk00389)) (.one 391 Copies.chunk00391)) (.fork 484
    (.fork 392 (.one 392 Copies.chunk00392) (.one 484 Copies.chunk00484)) (.one 485 Copies.chunk00485)))) (.fork 503
    (.fork 489 (.fork 487 (.fork 486 (.one 486 Copies.chunk00486) (.one 487 Copies.chunk00487)) (.one 489
    Copies.chunk00489)) (.fork 502 (.fork 501 (.one 501 Copies.chunk00501) (.one 502 Copies.chunk00502)) (.one 503
    Copies.chunk00503))) (.fork 506 (.fork 505 (.fork 504 (.one 504 Copies.chunk00504) (.one 505 Copies.chunk00505))
    (.one 506 Copies.chunk00506)) (.fork 508 (.fork 507 (.one 507 Copies.chunk00507) (.one 508 Copies.chunk00508))
    (.one 509 Copies.chunk00509)))))
  label := ChunkTree.get (.fork 12 (.one 12 Labels.chunk00012) (.one 13 Labels.chunk00013))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 108544 to 108551. -/
theorem rows000 : run test 108544 8 = true := by decide +kernel
/-- Rows 108552 to 108559. -/
theorem rows001 : run test 108552 8 = true := by decide +kernel
/-- Rows 108560 to 108567. -/
theorem rows002 : run test 108560 8 = true := by decide +kernel
/-- Rows 108568 to 108575. -/
theorem rows003 : run test 108568 8 = true := by decide +kernel
/-- Rows 108576 to 108583. -/
theorem rows004 : run test 108576 8 = true := by decide +kernel
/-- Rows 108584 to 108591. -/
theorem rows005 : run test 108584 8 = true := by decide +kernel
/-- Rows 108592 to 108599. -/
theorem rows006 : run test 108592 8 = true := by decide +kernel
/-- Rows 108600 to 108607. -/
theorem rows007 : run test 108600 8 = true := by decide +kernel
/-- Rows 108608 to 108615. -/
theorem rows008 : run test 108608 8 = true := by decide +kernel
/-- Rows 108616 to 108623. -/
theorem rows009 : run test 108616 8 = true := by decide +kernel
/-- Rows 108624 to 108631. -/
theorem rows010 : run test 108624 8 = true := by decide +kernel
/-- Rows 108632 to 108639. -/
theorem rows011 : run test 108632 8 = true := by decide +kernel
/-- Rows 108640 to 108647. -/
theorem rows012 : run test 108640 8 = true := by decide +kernel
/-- Rows 108648 to 108655. -/
theorem rows013 : run test 108648 8 = true := by decide +kernel
/-- Rows 108656 to 108663. -/
theorem rows014 : run test 108656 8 = true := by decide +kernel
/-- Rows 108664 to 108671. -/
theorem rows015 : run test 108664 8 = true := by decide +kernel
/-- Rows 108672 to 108679. -/
theorem rows016 : run test 108672 8 = true := by decide +kernel
/-- Rows 108680 to 108687. -/
theorem rows017 : run test 108680 8 = true := by decide +kernel
/-- Rows 108688 to 108695. -/
theorem rows018 : run test 108688 8 = true := by decide +kernel
/-- Rows 108696 to 108703. -/
theorem rows019 : run test 108696 8 = true := by decide +kernel
/-- Rows 108704 to 108711. -/
theorem rows020 : run test 108704 8 = true := by decide +kernel
/-- Rows 108712 to 108719. -/
theorem rows021 : run test 108712 8 = true := by decide +kernel
/-- Rows 108720 to 108727. -/
theorem rows022 : run test 108720 8 = true := by decide +kernel
/-- Rows 108728 to 108735. -/
theorem rows023 : run test 108728 8 = true := by decide +kernel
/-- Rows 108736 to 108743. -/
theorem rows024 : run test 108736 8 = true := by decide +kernel
/-- Rows 108744 to 108751. -/
theorem rows025 : run test 108744 8 = true := by decide +kernel
/-- Rows 108752 to 108759. -/
theorem rows026 : run test 108752 8 = true := by decide +kernel
/-- Rows 108760 to 108767. -/
theorem rows027 : run test 108760 8 = true := by decide +kernel
/-- Rows 108768 to 108775. -/
theorem rows028 : run test 108768 8 = true := by decide +kernel
/-- Rows 108776 to 108783. -/
theorem rows029 : run test 108776 8 = true := by decide +kernel
/-- Rows 108784 to 108791. -/
theorem rows030 : run test 108784 8 = true := by decide +kernel
/-- Rows 108792 to 108799. -/
theorem rows031 : run test 108792 8 = true := by decide +kernel
/-- Rows 108800 to 108807. -/
theorem rows032 : run test 108800 8 = true := by decide +kernel
/-- Rows 108808 to 108815. -/
theorem rows033 : run test 108808 8 = true := by decide +kernel
/-- Rows 108816 to 108823. -/
theorem rows034 : run test 108816 8 = true := by decide +kernel
/-- Rows 108824 to 108831. -/
theorem rows035 : run test 108824 8 = true := by decide +kernel
/-- Rows 108832 to 108839. -/
theorem rows036 : run test 108832 8 = true := by decide +kernel
/-- Rows 108840 to 108847. -/
theorem rows037 : run test 108840 8 = true := by decide +kernel
/-- Rows 108848 to 108855. -/
theorem rows038 : run test 108848 8 = true := by decide +kernel
/-- Rows 108856 to 108863. -/
theorem rows039 : run test 108856 8 = true := by decide +kernel
/-- Rows 108864 to 108871. -/
theorem rows040 : run test 108864 8 = true := by decide +kernel
/-- Rows 108872 to 108879. -/
theorem rows041 : run test 108872 8 = true := by decide +kernel
/-- Rows 108880 to 108887. -/
theorem rows042 : run test 108880 8 = true := by decide +kernel
/-- Rows 108888 to 108895. -/
theorem rows043 : run test 108888 8 = true := by decide +kernel
/-- Rows 108896 to 108903. -/
theorem rows044 : run test 108896 8 = true := by decide +kernel
/-- Rows 108904 to 108911. -/
theorem rows045 : run test 108904 8 = true := by decide +kernel
/-- Rows 108912 to 108919. -/
theorem rows046 : run test 108912 8 = true := by decide +kernel
/-- Rows 108920 to 108927. -/
theorem rows047 : run test 108920 8 = true := by decide +kernel
/-- Rows 108928 to 108935. -/
theorem rows048 : run test 108928 8 = true := by decide +kernel
/-- Rows 108936 to 108943. -/
theorem rows049 : run test 108936 8 = true := by decide +kernel
/-- Rows 108944 to 108951. -/
theorem rows050 : run test 108944 8 = true := by decide +kernel
/-- Rows 108952 to 108959. -/
theorem rows051 : run test 108952 8 = true := by decide +kernel
/-- Rows 108960 to 108967. -/
theorem rows052 : run test 108960 8 = true := by decide +kernel
/-- Rows 108968 to 108975. -/
theorem rows053 : run test 108968 8 = true := by decide +kernel
/-- Rows 108976 to 108983. -/
theorem rows054 : run test 108976 8 = true := by decide +kernel
/-- Rows 108984 to 108991. -/
theorem rows055 : run test 108984 8 = true := by decide +kernel
/-- Rows 108992 to 108999. -/
theorem rows056 : run test 108992 8 = true := by decide +kernel
/-- Rows 109000 to 109007. -/
theorem rows057 : run test 109000 8 = true := by decide +kernel
/-- Rows 109008 to 109015. -/
theorem rows058 : run test 109008 8 = true := by decide +kernel
/-- Rows 109016 to 109023. -/
theorem rows059 : run test 109016 8 = true := by decide +kernel
/-- Rows 109024 to 109031. -/
theorem rows060 : run test 109024 8 = true := by decide +kernel
/-- Rows 109032 to 109039. -/
theorem rows061 : run test 109032 8 = true := by decide +kernel
/-- Rows 109040 to 109047. -/
theorem rows062 : run test 109040 8 = true := by decide +kernel
/-- Rows 109048 to 109055. -/
theorem rows063 : run test 109048 8 = true := by decide +kernel
/-- Rows 109056 to 109063. -/
theorem rows064 : run test 109056 8 = true := by decide +kernel
/-- Rows 109064 to 109071. -/
theorem rows065 : run test 109064 8 = true := by decide +kernel
/-- Rows 109072 to 109079. -/
theorem rows066 : run test 109072 8 = true := by decide +kernel
/-- Rows 109080 to 109087. -/
theorem rows067 : run test 109080 8 = true := by decide +kernel
/-- Rows 109088 to 109095. -/
theorem rows068 : run test 109088 8 = true := by decide +kernel
/-- Rows 109096 to 109103. -/
theorem rows069 : run test 109096 8 = true := by decide +kernel
/-- Rows 109104 to 109111. -/
theorem rows070 : run test 109104 8 = true := by decide +kernel
/-- Rows 109112 to 109119. -/
theorem rows071 : run test 109112 8 = true := by decide +kernel
/-- Rows 109120 to 109127. -/
theorem rows072 : run test 109120 8 = true := by decide +kernel
/-- Rows 109128 to 109135. -/
theorem rows073 : run test 109128 8 = true := by decide +kernel
/-- Rows 109136 to 109143. -/
theorem rows074 : run test 109136 8 = true := by decide +kernel
/-- Rows 109144 to 109151. -/
theorem rows075 : run test 109144 8 = true := by decide +kernel
/-- Rows 109152 to 109159. -/
theorem rows076 : run test 109152 8 = true := by decide +kernel
/-- Rows 109160 to 109167. -/
theorem rows077 : run test 109160 8 = true := by decide +kernel
/-- Rows 109168 to 109175. -/
theorem rows078 : run test 109168 8 = true := by decide +kernel
/-- Rows 109176 to 109183. -/
theorem rows079 : run test 109176 8 = true := by decide +kernel
/-- Rows 109184 to 109191. -/
theorem rows080 : run test 109184 8 = true := by decide +kernel
/-- Rows 109192 to 109199. -/
theorem rows081 : run test 109192 8 = true := by decide +kernel
/-- Rows 109200 to 109207. -/
theorem rows082 : run test 109200 8 = true := by decide +kernel
/-- Rows 109208 to 109215. -/
theorem rows083 : run test 109208 8 = true := by decide +kernel
/-- Rows 109216 to 109223. -/
theorem rows084 : run test 109216 8 = true := by decide +kernel
/-- Rows 109224 to 109231. -/
theorem rows085 : run test 109224 8 = true := by decide +kernel
/-- Rows 109232 to 109239. -/
theorem rows086 : run test 109232 8 = true := by decide +kernel
/-- Rows 109240 to 109247. -/
theorem rows087 : run test 109240 8 = true := by decide +kernel
/-- Rows 109248 to 109255. -/
theorem rows088 : run test 109248 8 = true := by decide +kernel
/-- Rows 109256 to 109263. -/
theorem rows089 : run test 109256 8 = true := by decide +kernel
/-- Rows 109264 to 109271. -/
theorem rows090 : run test 109264 8 = true := by decide +kernel
/-- Rows 109272 to 109279. -/
theorem rows091 : run test 109272 8 = true := by decide +kernel
/-- Rows 109280 to 109287. -/
theorem rows092 : run test 109280 8 = true := by decide +kernel
/-- Rows 109288 to 109295. -/
theorem rows093 : run test 109288 8 = true := by decide +kernel
/-- Rows 109296 to 109303. -/
theorem rows094 : run test 109296 8 = true := by decide +kernel
/-- Rows 109304 to 109311. -/
theorem rows095 : run test 109304 8 = true := by decide +kernel
/-- Rows 109312 to 109319. -/
theorem rows096 : run test 109312 8 = true := by decide +kernel
/-- Rows 109320 to 109327. -/
theorem rows097 : run test 109320 8 = true := by decide +kernel
/-- Rows 109328 to 109335. -/
theorem rows098 : run test 109328 8 = true := by decide +kernel
/-- Rows 109336 to 109343. -/
theorem rows099 : run test 109336 8 = true := by decide +kernel
/-- Rows 109344 to 109351. -/
theorem rows100 : run test 109344 8 = true := by decide +kernel
/-- Rows 109352 to 109359. -/
theorem rows101 : run test 109352 8 = true := by decide +kernel
/-- Rows 109360 to 109367. -/
theorem rows102 : run test 109360 8 = true := by decide +kernel
/-- Rows 109368 to 109375. -/
theorem rows103 : run test 109368 8 = true := by decide +kernel
/-- Rows 109376 to 109383. -/
theorem rows104 : run test 109376 8 = true := by decide +kernel
/-- Rows 109384 to 109391. -/
theorem rows105 : run test 109384 8 = true := by decide +kernel
/-- Rows 109392 to 109399. -/
theorem rows106 : run test 109392 8 = true := by decide +kernel
/-- Rows 109400 to 109407. -/
theorem rows107 : run test 109400 8 = true := by decide +kernel
/-- Rows 109408 to 109415. -/
theorem rows108 : run test 109408 8 = true := by decide +kernel
/-- Rows 109416 to 109423. -/
theorem rows109 : run test 109416 8 = true := by decide +kernel
/-- Rows 109424 to 109431. -/
theorem rows110 : run test 109424 8 = true := by decide +kernel
/-- Rows 109432 to 109439. -/
theorem rows111 : run test 109432 8 = true := by decide +kernel
/-- Rows 109440 to 109447. -/
theorem rows112 : run test 109440 8 = true := by decide +kernel
/-- Rows 109448 to 109455. -/
theorem rows113 : run test 109448 8 = true := by decide +kernel
/-- Rows 109456 to 109463. -/
theorem rows114 : run test 109456 8 = true := by decide +kernel
/-- Rows 109464 to 109471. -/
theorem rows115 : run test 109464 8 = true := by decide +kernel
/-- Rows 109472 to 109479. -/
theorem rows116 : run test 109472 8 = true := by decide +kernel
/-- Rows 109480 to 109487. -/
theorem rows117 : run test 109480 8 = true := by decide +kernel
/-- Rows 109488 to 109495. -/
theorem rows118 : run test 109488 8 = true := by decide +kernel
/-- Rows 109496 to 109503. -/
theorem rows119 : run test 109496 8 = true := by decide +kernel
/-- Rows 109504 to 109511. -/
theorem rows120 : run test 109504 8 = true := by decide +kernel
/-- Rows 109512 to 109519. -/
theorem rows121 : run test 109512 8 = true := by decide +kernel
/-- Rows 109520 to 109527. -/
theorem rows122 : run test 109520 8 = true := by decide +kernel
/-- Rows 109528 to 109535. -/
theorem rows123 : run test 109528 8 = true := by decide +kernel
/-- Rows 109536 to 109543. -/
theorem rows124 : run test 109536 8 = true := by decide +kernel
/-- Rows 109544 to 109551. -/
theorem rows125 : run test 109544 8 = true := by decide +kernel
/-- Rows 109552 to 109559. -/
theorem rows126 : run test 109552 8 = true := by decide +kernel
/-- Rows 109560 to 109567. -/
theorem rows127 : run test 109560 8 = true := by decide +kernel

/-- Rows 108544 to 108671 pass. -/
theorem upto0016 : Upto test 108544 128 :=
  Upto.nil (p := test) (a := 108544) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 108544 to 108799 pass. -/
theorem upto0032 : Upto test 108544 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 108544 to 108927 pass. -/
theorem upto0048 : Upto test 108544 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 108544 to 109055 pass. -/
theorem upto0064 : Upto test 108544 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 108544 to 109183 pass. -/
theorem upto0080 : Upto test 108544 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 108544 to 109311 pass. -/
theorem upto0096 : Upto test 108544 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 108544 to 109439 pass. -/
theorem upto0112 : Upto test 108544 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 108544 to 109567 pass. -/
theorem rows : Upto test 108544 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part106

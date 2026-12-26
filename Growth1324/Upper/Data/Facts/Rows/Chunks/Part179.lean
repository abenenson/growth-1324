import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part063
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125

/-! Rows 183296 to 184319 of the row test, window 179 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part179` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part179
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[363,364,365,366,367,707,708,715,716,717,718,719],[179],[45,88,89,90],
    [4920,4921,4922,4923,4924,4925,4926,4927,4928,4929,4930,4931,4932,4933,4934,4935,4936,4937,4938,4939,4940,4941,
    4942,4943,4944,4945,4946,4947,4948,4949,4950,4951,4952,4953,4954,4955,4956,4957,4958,4959,4960,4961,4962,4963,
    4964,4965,4966,4967,4970,4971,4972,4973,4974,4975,4976,4977,4978,4979,4980,4981,4982,4983,4984,4985,4986,4987,
    4988,4989,4990,4991,4992,4993,4994,4995,4996,4997,4998,4999,5000,5001,5002,5003,5004,5005,5006,5007,5008,5009,
    5010,5011,5012,5013,5014,5015,5016,5017,5018,5019,5020,5021,5022,5023,5024,5025,5026,5027,5028,5029,5030,5031,
    5032,5033,5034,5035,5036,5037,5038,5039,5040,5041,5042,5043,5044,5045,5046,5047,5048,5049,9655,9656,9657,9658,
    9659,9660,9661,9662,9664,9665,9667,9668,9669,9670,9671,9672,9673,9674,9675,9676,9764,9765,9766,9767,9768,9769,
    9770,9771,9772,9773,9774,9775,9776,9777,9778,9779,9782,9783,9784,9785,9786,9787,9788,9789,9790,9791,9792,9793,
    9794,9795,9796,9797,9798,9799,9800,9801,9802,9803,9804,9805,9806,9807,9808,9809,9810,9811,9812,9813,9814,9815,
    9816,9817,9818,9819,9820,9821,9822,9823],[45,88,89,90],[429,430,676,677,678,685,686],[27],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 707 (.fork 365 (.fork 364 (.fork 363 (.one 363 Edges.chunk00363) (.one 364
    Edges.chunk00364)) (.one 365 Edges.chunk00365)) (.fork 367 (.fork 366 (.one 366 Edges.chunk00366) (.one 367
    Edges.chunk00367)) (.one 707 Edges.chunk00707))) (.fork 716 (.fork 715 (.fork 708 (.one 708 Edges.chunk00708)
    (.one 715 Edges.chunk00715)) (.one 716 Edges.chunk00716)) (.fork 718 (.fork 717 (.one 717 Edges.chunk00717)
    (.one 718 Edges.chunk00718)) (.one 719 Edges.chunk00719))))
  gauge := ChunkTree.get (.one 179 Gauges.chunk00179)
  start := ChunkTree.get (.fork 88 (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 88 OutputStarts.chunk00088))
    (.fork 89 (.one 89 OutputStarts.chunk00089) (.one 90 OutputStarts.chunk00090)))
  out := ChunkTree.get (.fork 5024 (.fork 4973 (.fork 4945 (.fork 4932 (.fork 4926 (.fork 4923 (.fork 4921
    (.fork 4920 (.one 4920 Outputs.chunk04920) (.one 4921 Outputs.chunk04921)) (.fork 4922 (.one 4922
    Outputs.chunk04922) (.one 4923 Outputs.chunk04923))) (.fork 4925 (.fork 4924 (.one 4924 Outputs.chunk04924)
    (.one 4925 Outputs.chunk04925)) (.one 4926 Outputs.chunk04926))) (.fork 4929 (.fork 4928 (.fork 4927 (.one 4927
    Outputs.chunk04927) (.one 4928 Outputs.chunk04928)) (.one 4929 Outputs.chunk04929)) (.fork 4931 (.fork 4930
    (.one 4930 Outputs.chunk04930) (.one 4931 Outputs.chunk04931)) (.one 4932 Outputs.chunk04932)))) (.fork 4939
    (.fork 4936 (.fork 4934 (.fork 4933 (.one 4933 Outputs.chunk04933) (.one 4934 Outputs.chunk04934)) (.fork 4935
    (.one 4935 Outputs.chunk04935) (.one 4936 Outputs.chunk04936))) (.fork 4938 (.fork 4937 (.one 4937
    Outputs.chunk04937) (.one 4938 Outputs.chunk04938)) (.one 4939 Outputs.chunk04939))) (.fork 4942 (.fork 4941
    (.fork 4940 (.one 4940 Outputs.chunk04940) (.one 4941 Outputs.chunk04941)) (.one 4942 Outputs.chunk04942))
    (.fork 4944 (.fork 4943 (.one 4943 Outputs.chunk04943) (.one 4944 Outputs.chunk04944)) (.one 4945
    Outputs.chunk04945))))) (.fork 4958 (.fork 4952 (.fork 4949 (.fork 4947 (.fork 4946 (.one 4946
    Outputs.chunk04946) (.one 4947 Outputs.chunk04947)) (.fork 4948 (.one 4948 Outputs.chunk04948) (.one 4949
    Outputs.chunk04949))) (.fork 4951 (.fork 4950 (.one 4950 Outputs.chunk04950) (.one 4951 Outputs.chunk04951))
    (.one 4952 Outputs.chunk04952))) (.fork 4955 (.fork 4954 (.fork 4953 (.one 4953 Outputs.chunk04953) (.one 4954
    Outputs.chunk04954)) (.one 4955 Outputs.chunk04955)) (.fork 4957 (.fork 4956 (.one 4956 Outputs.chunk04956)
    (.one 4957 Outputs.chunk04957)) (.one 4958 Outputs.chunk04958)))) (.fork 4965 (.fork 4962 (.fork 4960 (.fork 4959
    (.one 4959 Outputs.chunk04959) (.one 4960 Outputs.chunk04960)) (.fork 4961 (.one 4961 Outputs.chunk04961)
    (.one 4962 Outputs.chunk04962))) (.fork 4964 (.fork 4963 (.one 4963 Outputs.chunk04963) (.one 4964
    Outputs.chunk04964)) (.one 4965 Outputs.chunk04965))) (.fork 4970 (.fork 4967 (.fork 4966 (.one 4966
    Outputs.chunk04966) (.one 4967 Outputs.chunk04967)) (.one 4970 Outputs.chunk04970)) (.fork 4972 (.fork 4971
    (.one 4971 Outputs.chunk04971) (.one 4972 Outputs.chunk04972)) (.one 4973 Outputs.chunk04973)))))) (.fork 4999
    (.fork 4986 (.fork 4980 (.fork 4977 (.fork 4975 (.fork 4974 (.one 4974 Outputs.chunk04974) (.one 4975
    Outputs.chunk04975)) (.fork 4976 (.one 4976 Outputs.chunk04976) (.one 4977 Outputs.chunk04977))) (.fork 4979
    (.fork 4978 (.one 4978 Outputs.chunk04978) (.one 4979 Outputs.chunk04979)) (.one 4980 Outputs.chunk04980)))
    (.fork 4983 (.fork 4982 (.fork 4981 (.one 4981 Outputs.chunk04981) (.one 4982 Outputs.chunk04982)) (.one 4983
    Outputs.chunk04983)) (.fork 4985 (.fork 4984 (.one 4984 Outputs.chunk04984) (.one 4985 Outputs.chunk04985))
    (.one 4986 Outputs.chunk04986)))) (.fork 4993 (.fork 4990 (.fork 4988 (.fork 4987 (.one 4987 Outputs.chunk04987)
    (.one 4988 Outputs.chunk04988)) (.fork 4989 (.one 4989 Outputs.chunk04989) (.one 4990 Outputs.chunk04990)))
    (.fork 4992 (.fork 4991 (.one 4991 Outputs.chunk04991) (.one 4992 Outputs.chunk04992)) (.one 4993
    Outputs.chunk04993))) (.fork 4996 (.fork 4995 (.fork 4994 (.one 4994 Outputs.chunk04994) (.one 4995
    Outputs.chunk04995)) (.one 4996 Outputs.chunk04996)) (.fork 4998 (.fork 4997 (.one 4997 Outputs.chunk04997)
    (.one 4998 Outputs.chunk04998)) (.one 4999 Outputs.chunk04999))))) (.fork 5012 (.fork 5006 (.fork 5003
    (.fork 5001 (.fork 5000 (.one 5000 Outputs.chunk05000) (.one 5001 Outputs.chunk05001)) (.fork 5002 (.one 5002
    Outputs.chunk05002) (.one 5003 Outputs.chunk05003))) (.fork 5005 (.fork 5004 (.one 5004 Outputs.chunk05004)
    (.one 5005 Outputs.chunk05005)) (.one 5006 Outputs.chunk05006))) (.fork 5009 (.fork 5008 (.fork 5007 (.one 5007
    Outputs.chunk05007) (.one 5008 Outputs.chunk05008)) (.one 5009 Outputs.chunk05009)) (.fork 5011 (.fork 5010
    (.one 5010 Outputs.chunk05010) (.one 5011 Outputs.chunk05011)) (.one 5012 Outputs.chunk05012)))) (.fork 5018
    (.fork 5015 (.fork 5014 (.fork 5013 (.one 5013 Outputs.chunk05013) (.one 5014 Outputs.chunk05014)) (.one 5015
    Outputs.chunk05015)) (.fork 5017 (.fork 5016 (.one 5016 Outputs.chunk05016) (.one 5017 Outputs.chunk05017))
    (.one 5018 Outputs.chunk05018))) (.fork 5021 (.fork 5020 (.fork 5019 (.one 5019 Outputs.chunk05019) (.one 5020
    Outputs.chunk05020)) (.one 5021 Outputs.chunk05021)) (.fork 5023 (.fork 5022 (.one 5022 Outputs.chunk05022)
    (.one 5023 Outputs.chunk05023)) (.one 5024 Outputs.chunk05024))))))) (.fork 9770 (.fork 9655 (.fork 5037
    (.fork 5031 (.fork 5028 (.fork 5026 (.fork 5025 (.one 5025 Outputs.chunk05025) (.one 5026 Outputs.chunk05026))
    (.fork 5027 (.one 5027 Outputs.chunk05027) (.one 5028 Outputs.chunk05028))) (.fork 5030 (.fork 5029 (.one 5029
    Outputs.chunk05029) (.one 5030 Outputs.chunk05030)) (.one 5031 Outputs.chunk05031))) (.fork 5034 (.fork 5033
    (.fork 5032 (.one 5032 Outputs.chunk05032) (.one 5033 Outputs.chunk05033)) (.one 5034 Outputs.chunk05034))
    (.fork 5036 (.fork 5035 (.one 5035 Outputs.chunk05035) (.one 5036 Outputs.chunk05036)) (.one 5037
    Outputs.chunk05037)))) (.fork 5044 (.fork 5041 (.fork 5039 (.fork 5038 (.one 5038 Outputs.chunk05038) (.one 5039
    Outputs.chunk05039)) (.fork 5040 (.one 5040 Outputs.chunk05040) (.one 5041 Outputs.chunk05041))) (.fork 5043
    (.fork 5042 (.one 5042 Outputs.chunk05042) (.one 5043 Outputs.chunk05043)) (.one 5044 Outputs.chunk05044)))
    (.fork 5047 (.fork 5046 (.fork 5045 (.one 5045 Outputs.chunk05045) (.one 5046 Outputs.chunk05046)) (.one 5047
    Outputs.chunk05047)) (.fork 5049 (.fork 5048 (.one 5048 Outputs.chunk05048) (.one 5049 Outputs.chunk05049))
    (.one 9655 Outputs.chunk09655))))) (.fork 9670 (.fork 9662 (.fork 9659 (.fork 9657 (.fork 9656 (.one 9656
    Outputs.chunk09656) (.one 9657 Outputs.chunk09657)) (.fork 9658 (.one 9658 Outputs.chunk09658) (.one 9659
    Outputs.chunk09659))) (.fork 9661 (.fork 9660 (.one 9660 Outputs.chunk09660) (.one 9661 Outputs.chunk09661))
    (.one 9662 Outputs.chunk09662))) (.fork 9667 (.fork 9665 (.fork 9664 (.one 9664 Outputs.chunk09664) (.one 9665
    Outputs.chunk09665)) (.one 9667 Outputs.chunk09667)) (.fork 9669 (.fork 9668 (.one 9668 Outputs.chunk09668)
    (.one 9669 Outputs.chunk09669)) (.one 9670 Outputs.chunk09670)))) (.fork 9764 (.fork 9674 (.fork 9672 (.fork 9671
    (.one 9671 Outputs.chunk09671) (.one 9672 Outputs.chunk09672)) (.fork 9673 (.one 9673 Outputs.chunk09673)
    (.one 9674 Outputs.chunk09674))) (.fork 9676 (.fork 9675 (.one 9675 Outputs.chunk09675) (.one 9676
    Outputs.chunk09676)) (.one 9764 Outputs.chunk09764))) (.fork 9767 (.fork 9766 (.fork 9765 (.one 9765
    Outputs.chunk09765) (.one 9766 Outputs.chunk09766)) (.one 9767 Outputs.chunk09767)) (.fork 9769 (.fork 9768
    (.one 9768 Outputs.chunk09768) (.one 9769 Outputs.chunk09769)) (.one 9770 Outputs.chunk09770)))))) (.fork 9798
    (.fork 9785 (.fork 9777 (.fork 9774 (.fork 9772 (.fork 9771 (.one 9771 Outputs.chunk09771) (.one 9772
    Outputs.chunk09772)) (.fork 9773 (.one 9773 Outputs.chunk09773) (.one 9774 Outputs.chunk09774))) (.fork 9776
    (.fork 9775 (.one 9775 Outputs.chunk09775) (.one 9776 Outputs.chunk09776)) (.one 9777 Outputs.chunk09777)))
    (.fork 9782 (.fork 9779 (.fork 9778 (.one 9778 Outputs.chunk09778) (.one 9779 Outputs.chunk09779)) (.one 9782
    Outputs.chunk09782)) (.fork 9784 (.fork 9783 (.one 9783 Outputs.chunk09783) (.one 9784 Outputs.chunk09784))
    (.one 9785 Outputs.chunk09785)))) (.fork 9792 (.fork 9789 (.fork 9787 (.fork 9786 (.one 9786 Outputs.chunk09786)
    (.one 9787 Outputs.chunk09787)) (.fork 9788 (.one 9788 Outputs.chunk09788) (.one 9789 Outputs.chunk09789)))
    (.fork 9791 (.fork 9790 (.one 9790 Outputs.chunk09790) (.one 9791 Outputs.chunk09791)) (.one 9792
    Outputs.chunk09792))) (.fork 9795 (.fork 9794 (.fork 9793 (.one 9793 Outputs.chunk09793) (.one 9794
    Outputs.chunk09794)) (.one 9795 Outputs.chunk09795)) (.fork 9797 (.fork 9796 (.one 9796 Outputs.chunk09796)
    (.one 9797 Outputs.chunk09797)) (.one 9798 Outputs.chunk09798))))) (.fork 9811 (.fork 9805 (.fork 9802
    (.fork 9800 (.fork 9799 (.one 9799 Outputs.chunk09799) (.one 9800 Outputs.chunk09800)) (.fork 9801 (.one 9801
    Outputs.chunk09801) (.one 9802 Outputs.chunk09802))) (.fork 9804 (.fork 9803 (.one 9803 Outputs.chunk09803)
    (.one 9804 Outputs.chunk09804)) (.one 9805 Outputs.chunk09805))) (.fork 9808 (.fork 9807 (.fork 9806 (.one 9806
    Outputs.chunk09806) (.one 9807 Outputs.chunk09807)) (.one 9808 Outputs.chunk09808)) (.fork 9810 (.fork 9809
    (.one 9809 Outputs.chunk09809) (.one 9810 Outputs.chunk09810)) (.one 9811 Outputs.chunk09811)))) (.fork 9817
    (.fork 9814 (.fork 9813 (.fork 9812 (.one 9812 Outputs.chunk09812) (.one 9813 Outputs.chunk09813)) (.one 9814
    Outputs.chunk09814)) (.fork 9816 (.fork 9815 (.one 9815 Outputs.chunk09815) (.one 9816 Outputs.chunk09816))
    (.one 9817 Outputs.chunk09817))) (.fork 9820 (.fork 9819 (.fork 9818 (.one 9818 Outputs.chunk09818) (.one 9819
    Outputs.chunk09819)) (.one 9820 Outputs.chunk09820)) (.fork 9822 (.fork 9821 (.one 9821 Outputs.chunk09821)
    (.one 9822 Outputs.chunk09822)) (.one 9823 Outputs.chunk09823))))))))
  cstart := ChunkTree.get (.fork 88 (.fork 45 (.one 45 CopyStarts.chunk00045) (.one 88 CopyStarts.chunk00088))
    (.fork 89 (.one 89 CopyStarts.chunk00089) (.one 90 CopyStarts.chunk00090)))
  copy := ChunkTree.get (.fork 677 (.fork 430 (.fork 429 (.one 429 Copies.chunk00429) (.one 430 Copies.chunk00430))
    (.fork 676 (.one 676 Copies.chunk00676) (.one 677 Copies.chunk00677))) (.fork 685 (.fork 678 (.one 678
    Copies.chunk00678) (.one 685 Copies.chunk00685)) (.one 686 Copies.chunk00686)))
  label := ChunkTree.get (.one 27 Labels.chunk00027)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 183296 to 183303. -/
theorem rows000 : run test 183296 8 = true := by decide +kernel
/-- Rows 183304 to 183311. -/
theorem rows001 : run test 183304 8 = true := by decide +kernel
/-- Rows 183312 to 183319. -/
theorem rows002 : run test 183312 8 = true := by decide +kernel
/-- Rows 183320 to 183327. -/
theorem rows003 : run test 183320 8 = true := by decide +kernel
/-- Rows 183328 to 183335. -/
theorem rows004 : run test 183328 8 = true := by decide +kernel
/-- Rows 183336 to 183343. -/
theorem rows005 : run test 183336 8 = true := by decide +kernel
/-- Rows 183344 to 183351. -/
theorem rows006 : run test 183344 8 = true := by decide +kernel
/-- Rows 183352 to 183359. -/
theorem rows007 : run test 183352 8 = true := by decide +kernel
/-- Rows 183360 to 183367. -/
theorem rows008 : run test 183360 8 = true := by decide +kernel
/-- Rows 183368 to 183375. -/
theorem rows009 : run test 183368 8 = true := by decide +kernel
/-- Rows 183376 to 183383. -/
theorem rows010 : run test 183376 8 = true := by decide +kernel
/-- Rows 183384 to 183391. -/
theorem rows011 : run test 183384 8 = true := by decide +kernel
/-- Rows 183392 to 183399. -/
theorem rows012 : run test 183392 8 = true := by decide +kernel
/-- Rows 183400 to 183407. -/
theorem rows013 : run test 183400 8 = true := by decide +kernel
/-- Rows 183408 to 183415. -/
theorem rows014 : run test 183408 8 = true := by decide +kernel
/-- Rows 183416 to 183423. -/
theorem rows015 : run test 183416 8 = true := by decide +kernel
/-- Rows 183424 to 183431. -/
theorem rows016 : run test 183424 8 = true := by decide +kernel
/-- Rows 183432 to 183439. -/
theorem rows017 : run test 183432 8 = true := by decide +kernel
/-- Rows 183440 to 183447. -/
theorem rows018 : run test 183440 8 = true := by decide +kernel
/-- Rows 183448 to 183455. -/
theorem rows019 : run test 183448 8 = true := by decide +kernel
/-- Rows 183456 to 183463. -/
theorem rows020 : run test 183456 8 = true := by decide +kernel
/-- Rows 183464 to 183471. -/
theorem rows021 : run test 183464 8 = true := by decide +kernel
/-- Rows 183472 to 183479. -/
theorem rows022 : run test 183472 8 = true := by decide +kernel
/-- Rows 183480 to 183487. -/
theorem rows023 : run test 183480 8 = true := by decide +kernel
/-- Rows 183488 to 183495. -/
theorem rows024 : run test 183488 8 = true := by decide +kernel
/-- Rows 183496 to 183503. -/
theorem rows025 : run test 183496 8 = true := by decide +kernel
/-- Rows 183504 to 183511. -/
theorem rows026 : run test 183504 8 = true := by decide +kernel
/-- Rows 183512 to 183519. -/
theorem rows027 : run test 183512 8 = true := by decide +kernel
/-- Rows 183520 to 183527. -/
theorem rows028 : run test 183520 8 = true := by decide +kernel
/-- Rows 183528 to 183535. -/
theorem rows029 : run test 183528 8 = true := by decide +kernel
/-- Rows 183536 to 183543. -/
theorem rows030 : run test 183536 8 = true := by decide +kernel
/-- Rows 183544 to 183551. -/
theorem rows031 : run test 183544 8 = true := by decide +kernel
/-- Rows 183552 to 183559. -/
theorem rows032 : run test 183552 8 = true := by decide +kernel
/-- Rows 183560 to 183567. -/
theorem rows033 : run test 183560 8 = true := by decide +kernel
/-- Rows 183568 to 183575. -/
theorem rows034 : run test 183568 8 = true := by decide +kernel
/-- Rows 183576 to 183583. -/
theorem rows035 : run test 183576 8 = true := by decide +kernel
/-- Rows 183584 to 183591. -/
theorem rows036 : run test 183584 8 = true := by decide +kernel
/-- Rows 183592 to 183599. -/
theorem rows037 : run test 183592 8 = true := by decide +kernel
/-- Rows 183600 to 183607. -/
theorem rows038 : run test 183600 8 = true := by decide +kernel
/-- Rows 183608 to 183615. -/
theorem rows039 : run test 183608 8 = true := by decide +kernel
/-- Rows 183616 to 183623. -/
theorem rows040 : run test 183616 8 = true := by decide +kernel
/-- Rows 183624 to 183631. -/
theorem rows041 : run test 183624 8 = true := by decide +kernel
/-- Rows 183632 to 183639. -/
theorem rows042 : run test 183632 8 = true := by decide +kernel
/-- Rows 183640 to 183647. -/
theorem rows043 : run test 183640 8 = true := by decide +kernel
/-- Rows 183648 to 183655. -/
theorem rows044 : run test 183648 8 = true := by decide +kernel
/-- Rows 183656 to 183663. -/
theorem rows045 : run test 183656 8 = true := by decide +kernel
/-- Rows 183664 to 183671. -/
theorem rows046 : run test 183664 8 = true := by decide +kernel
/-- Rows 183672 to 183679. -/
theorem rows047 : run test 183672 8 = true := by decide +kernel
/-- Rows 183680 to 183687. -/
theorem rows048 : run test 183680 8 = true := by decide +kernel
/-- Rows 183688 to 183695. -/
theorem rows049 : run test 183688 8 = true := by decide +kernel
/-- Rows 183696 to 183703. -/
theorem rows050 : run test 183696 8 = true := by decide +kernel
/-- Rows 183704 to 183711. -/
theorem rows051 : run test 183704 8 = true := by decide +kernel
/-- Rows 183712 to 183719. -/
theorem rows052 : run test 183712 8 = true := by decide +kernel
/-- Rows 183720 to 183727. -/
theorem rows053 : run test 183720 8 = true := by decide +kernel
/-- Rows 183728 to 183735. -/
theorem rows054 : run test 183728 8 = true := by decide +kernel
/-- Rows 183736 to 183743. -/
theorem rows055 : run test 183736 8 = true := by decide +kernel
/-- Rows 183744 to 183751. -/
theorem rows056 : run test 183744 8 = true := by decide +kernel
/-- Rows 183752 to 183759. -/
theorem rows057 : run test 183752 8 = true := by decide +kernel
/-- Rows 183760 to 183767. -/
theorem rows058 : run test 183760 8 = true := by decide +kernel
/-- Rows 183768 to 183775. -/
theorem rows059 : run test 183768 8 = true := by decide +kernel
/-- Rows 183776 to 183783. -/
theorem rows060 : run test 183776 8 = true := by decide +kernel
/-- Rows 183784 to 183791. -/
theorem rows061 : run test 183784 8 = true := by decide +kernel
/-- Rows 183792 to 183799. -/
theorem rows062 : run test 183792 8 = true := by decide +kernel
/-- Rows 183800 to 183807. -/
theorem rows063 : run test 183800 8 = true := by decide +kernel
/-- Rows 183808 to 183815. -/
theorem rows064 : run test 183808 8 = true := by decide +kernel
/-- Rows 183816 to 183823. -/
theorem rows065 : run test 183816 8 = true := by decide +kernel
/-- Rows 183824 to 183831. -/
theorem rows066 : run test 183824 8 = true := by decide +kernel
/-- Rows 183832 to 183839. -/
theorem rows067 : run test 183832 8 = true := by decide +kernel
/-- Rows 183840 to 183847. -/
theorem rows068 : run test 183840 8 = true := by decide +kernel
/-- Rows 183848 to 183855. -/
theorem rows069 : run test 183848 8 = true := by decide +kernel
/-- Rows 183856 to 183863. -/
theorem rows070 : run test 183856 8 = true := by decide +kernel
/-- Rows 183864 to 183871. -/
theorem rows071 : run test 183864 8 = true := by decide +kernel
/-- Rows 183872 to 183879. -/
theorem rows072 : run test 183872 8 = true := by decide +kernel
/-- Rows 183880 to 183887. -/
theorem rows073 : run test 183880 8 = true := by decide +kernel
/-- Rows 183888 to 183895. -/
theorem rows074 : run test 183888 8 = true := by decide +kernel
/-- Rows 183896 to 183903. -/
theorem rows075 : run test 183896 8 = true := by decide +kernel
/-- Rows 183904 to 183911. -/
theorem rows076 : run test 183904 8 = true := by decide +kernel
/-- Rows 183912 to 183919. -/
theorem rows077 : run test 183912 8 = true := by decide +kernel
/-- Rows 183920 to 183927. -/
theorem rows078 : run test 183920 8 = true := by decide +kernel
/-- Rows 183928 to 183935. -/
theorem rows079 : run test 183928 8 = true := by decide +kernel
/-- Rows 183936 to 183943. -/
theorem rows080 : run test 183936 8 = true := by decide +kernel
/-- Rows 183944 to 183951. -/
theorem rows081 : run test 183944 8 = true := by decide +kernel
/-- Rows 183952 to 183959. -/
theorem rows082 : run test 183952 8 = true := by decide +kernel
/-- Rows 183960 to 183967. -/
theorem rows083 : run test 183960 8 = true := by decide +kernel
/-- Rows 183968 to 183975. -/
theorem rows084 : run test 183968 8 = true := by decide +kernel
/-- Rows 183976 to 183983. -/
theorem rows085 : run test 183976 8 = true := by decide +kernel
/-- Rows 183984 to 183991. -/
theorem rows086 : run test 183984 8 = true := by decide +kernel
/-- Rows 183992 to 183999. -/
theorem rows087 : run test 183992 8 = true := by decide +kernel
/-- Rows 184000 to 184007. -/
theorem rows088 : run test 184000 8 = true := by decide +kernel
/-- Rows 184008 to 184015. -/
theorem rows089 : run test 184008 8 = true := by decide +kernel
/-- Rows 184016 to 184023. -/
theorem rows090 : run test 184016 8 = true := by decide +kernel
/-- Rows 184024 to 184031. -/
theorem rows091 : run test 184024 8 = true := by decide +kernel
/-- Rows 184032 to 184039. -/
theorem rows092 : run test 184032 8 = true := by decide +kernel
/-- Rows 184040 to 184047. -/
theorem rows093 : run test 184040 8 = true := by decide +kernel
/-- Rows 184048 to 184055. -/
theorem rows094 : run test 184048 8 = true := by decide +kernel
/-- Rows 184056 to 184063. -/
theorem rows095 : run test 184056 8 = true := by decide +kernel
/-- Rows 184064 to 184071. -/
theorem rows096 : run test 184064 8 = true := by decide +kernel
/-- Rows 184072 to 184079. -/
theorem rows097 : run test 184072 8 = true := by decide +kernel
/-- Rows 184080 to 184087. -/
theorem rows098 : run test 184080 8 = true := by decide +kernel
/-- Rows 184088 to 184095. -/
theorem rows099 : run test 184088 8 = true := by decide +kernel
/-- Rows 184096 to 184103. -/
theorem rows100 : run test 184096 8 = true := by decide +kernel
/-- Rows 184104 to 184111. -/
theorem rows101 : run test 184104 8 = true := by decide +kernel
/-- Rows 184112 to 184119. -/
theorem rows102 : run test 184112 8 = true := by decide +kernel
/-- Rows 184120 to 184127. -/
theorem rows103 : run test 184120 8 = true := by decide +kernel
/-- Rows 184128 to 184135. -/
theorem rows104 : run test 184128 8 = true := by decide +kernel
/-- Rows 184136 to 184143. -/
theorem rows105 : run test 184136 8 = true := by decide +kernel
/-- Rows 184144 to 184151. -/
theorem rows106 : run test 184144 8 = true := by decide +kernel
/-- Rows 184152 to 184159. -/
theorem rows107 : run test 184152 8 = true := by decide +kernel
/-- Rows 184160 to 184167. -/
theorem rows108 : run test 184160 8 = true := by decide +kernel
/-- Rows 184168 to 184175. -/
theorem rows109 : run test 184168 8 = true := by decide +kernel
/-- Rows 184176 to 184183. -/
theorem rows110 : run test 184176 8 = true := by decide +kernel
/-- Rows 184184 to 184191. -/
theorem rows111 : run test 184184 8 = true := by decide +kernel
/-- Rows 184192 to 184199. -/
theorem rows112 : run test 184192 8 = true := by decide +kernel
/-- Rows 184200 to 184207. -/
theorem rows113 : run test 184200 8 = true := by decide +kernel
/-- Rows 184208 to 184215. -/
theorem rows114 : run test 184208 8 = true := by decide +kernel
/-- Rows 184216 to 184223. -/
theorem rows115 : run test 184216 8 = true := by decide +kernel
/-- Rows 184224 to 184231. -/
theorem rows116 : run test 184224 8 = true := by decide +kernel
/-- Rows 184232 to 184239. -/
theorem rows117 : run test 184232 8 = true := by decide +kernel
/-- Rows 184240 to 184247. -/
theorem rows118 : run test 184240 8 = true := by decide +kernel
/-- Rows 184248 to 184255. -/
theorem rows119 : run test 184248 8 = true := by decide +kernel
/-- Rows 184256 to 184263. -/
theorem rows120 : run test 184256 8 = true := by decide +kernel
/-- Rows 184264 to 184271. -/
theorem rows121 : run test 184264 8 = true := by decide +kernel
/-- Rows 184272 to 184279. -/
theorem rows122 : run test 184272 8 = true := by decide +kernel
/-- Rows 184280 to 184287. -/
theorem rows123 : run test 184280 8 = true := by decide +kernel
/-- Rows 184288 to 184295. -/
theorem rows124 : run test 184288 8 = true := by decide +kernel
/-- Rows 184296 to 184303. -/
theorem rows125 : run test 184296 8 = true := by decide +kernel
/-- Rows 184304 to 184311. -/
theorem rows126 : run test 184304 8 = true := by decide +kernel
/-- Rows 184312 to 184319. -/
theorem rows127 : run test 184312 8 = true := by decide +kernel

/-- Rows 183296 to 183423 pass. -/
theorem upto0016 : Upto test 183296 128 :=
  Upto.nil (p := test) (a := 183296) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 183296 to 183551 pass. -/
theorem upto0032 : Upto test 183296 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 183296 to 183679 pass. -/
theorem upto0048 : Upto test 183296 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 183296 to 183807 pass. -/
theorem upto0064 : Upto test 183296 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 183296 to 183935 pass. -/
theorem upto0080 : Upto test 183296 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 183296 to 184063 pass. -/
theorem upto0096 : Upto test 183296 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 183296 to 184191 pass. -/
theorem upto0112 : Upto test 183296 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 183296 to 184319 pass. -/
theorem rows : Upto test 183296 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part179

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part050
import Growth1324.Upper.Data.Rows.Outputs.Part051
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part076
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part092
import Growth1324.Upper.Data.Rows.Outputs.Part098
import Growth1324.Upper.Data.Rows.Outputs.Part099
import Growth1324.Upper.Data.Rows.Outputs.Part100

/-! Rows 135168 to 136191 of the row test, window 132 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part132` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part132
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[329,425,499,500,527,528,529,530,531],[132],[41,53,62,65,66],[3958,
    3959,3960,3961,3963,3964,3965,3966,3967,3968,3969,3970,3971,3974,3975,3976,3977,3978,3979,3980,5917,5918,5919,
    5920,5922,5923,5924,5925,5926,5927,5928,5929,5930,5931,5932,5933,5934,5935,5936,5937,7161,7162,7163,7164,7166,
    7169,7170,7171,7172,7173,7176,7180,7181,7686,7693,7701,7708,7709,7710,7711,7712,7713,7714,7715,7716,7717,7718,
    7719,7720,7721,7722,7723,7724,7725,7726,7727,7728,7729,7730,7731,7732,7733,7734,7735,7736,7737,7738,7739,7740,
    7741,7742,7743,7744,7745,7746,7747,7748,7749,7750,7751,7752,7753,7754,7755,7756,7757,7758,7759,7760,7761,7762,
    7763,7764,7765,7766,7767,7768,7769,7770,7771,7772,7773,7774,7775,7776,7777,7778,7779,7780,7781,7782,7783,7784,
    7785,7786,7787,7788,7789,7790,7791,7792,7793,7794,7795,7796,7797,7798,7799,7800,7801,7802,7803,7804,7805,7806,
    7807,7808,7809,7810,7811,7812,7813,7814,7815,7816,7817,7818,7819,7820,7821,7822,7823,7824,7825,7826,7827,7828,
    7829,7830,7831,7832,7833,7834,7835,7836,7837],[41,53,62,66],[386,387,388,389,508,509,563],[17],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 527 (.fork 499 (.fork 425 (.fork 329 (.one 329 Edges.chunk00329) (.one 425
    Edges.chunk00425)) (.one 499 Edges.chunk00499)) (.fork 500 (.one 500 Edges.chunk00500) (.one 527
    Edges.chunk00527))) (.fork 529 (.fork 528 (.one 528 Edges.chunk00528) (.one 529 Edges.chunk00529)) (.fork 530
    (.one 530 Edges.chunk00530) (.one 531 Edges.chunk00531))))
  gauge := ChunkTree.get (.one 132 Gauges.chunk00132)
  start := ChunkTree.get (.fork 62 (.fork 53 (.fork 41 (.one 41 OutputStarts.chunk00041) (.one 53
    OutputStarts.chunk00053)) (.one 62 OutputStarts.chunk00062)) (.fork 65 (.one 65 OutputStarts.chunk00065) (.one 66
    OutputStarts.chunk00066)))
  out := ChunkTree.get (.fork 7744 (.fork 7170 (.fork 5920 (.fork 3970 (.fork 3964 (.fork 3960 (.fork 3959
    (.fork 3958 (.one 3958 Outputs.chunk03958) (.one 3959 Outputs.chunk03959)) (.one 3960 Outputs.chunk03960))
    (.fork 3963 (.fork 3961 (.one 3961 Outputs.chunk03961) (.one 3963 Outputs.chunk03963)) (.one 3964
    Outputs.chunk03964))) (.fork 3967 (.fork 3966 (.fork 3965 (.one 3965 Outputs.chunk03965) (.one 3966
    Outputs.chunk03966)) (.one 3967 Outputs.chunk03967)) (.fork 3969 (.fork 3968 (.one 3968 Outputs.chunk03968)
    (.one 3969 Outputs.chunk03969)) (.one 3970 Outputs.chunk03970)))) (.fork 3978 (.fork 3975 (.fork 3974 (.fork 3971
    (.one 3971 Outputs.chunk03971) (.one 3974 Outputs.chunk03974)) (.one 3975 Outputs.chunk03975)) (.fork 3977
    (.fork 3976 (.one 3976 Outputs.chunk03976) (.one 3977 Outputs.chunk03977)) (.one 3978 Outputs.chunk03978)))
    (.fork 5917 (.fork 3980 (.fork 3979 (.one 3979 Outputs.chunk03979) (.one 3980 Outputs.chunk03980)) (.one 5917
    Outputs.chunk05917)) (.fork 5919 (.fork 5918 (.one 5918 Outputs.chunk05918) (.one 5919 Outputs.chunk05919))
    (.one 5920 Outputs.chunk05920))))) (.fork 5933 (.fork 5927 (.fork 5924 (.fork 5923 (.fork 5922 (.one 5922
    Outputs.chunk05922) (.one 5923 Outputs.chunk05923)) (.one 5924 Outputs.chunk05924)) (.fork 5926 (.fork 5925
    (.one 5925 Outputs.chunk05925) (.one 5926 Outputs.chunk05926)) (.one 5927 Outputs.chunk05927))) (.fork 5930
    (.fork 5929 (.fork 5928 (.one 5928 Outputs.chunk05928) (.one 5929 Outputs.chunk05929)) (.one 5930
    Outputs.chunk05930)) (.fork 5932 (.fork 5931 (.one 5931 Outputs.chunk05931) (.one 5932 Outputs.chunk05932))
    (.one 5933 Outputs.chunk05933)))) (.fork 7162 (.fork 5936 (.fork 5935 (.fork 5934 (.one 5934 Outputs.chunk05934)
    (.one 5935 Outputs.chunk05935)) (.one 5936 Outputs.chunk05936)) (.fork 7161 (.fork 5937 (.one 5937
    Outputs.chunk05937) (.one 7161 Outputs.chunk07161)) (.one 7162 Outputs.chunk07162))) (.fork 7166 (.fork 7164
    (.fork 7163 (.one 7163 Outputs.chunk07163) (.one 7164 Outputs.chunk07164)) (.one 7166 Outputs.chunk07166))
    (.fork 7169 (.one 7169 Outputs.chunk07169) (.one 7170 Outputs.chunk07170)))))) (.fork 7721 (.fork 7710
    (.fork 7181 (.fork 7173 (.fork 7172 (.fork 7171 (.one 7171 Outputs.chunk07171) (.one 7172 Outputs.chunk07172))
    (.one 7173 Outputs.chunk07173)) (.fork 7180 (.fork 7176 (.one 7176 Outputs.chunk07176) (.one 7180
    Outputs.chunk07180)) (.one 7181 Outputs.chunk07181))) (.fork 7701 (.fork 7693 (.fork 7686 (.one 7686
    Outputs.chunk07686) (.one 7693 Outputs.chunk07693)) (.one 7701 Outputs.chunk07701)) (.fork 7709 (.fork 7708
    (.one 7708 Outputs.chunk07708) (.one 7709 Outputs.chunk07709)) (.one 7710 Outputs.chunk07710)))) (.fork 7716
    (.fork 7713 (.fork 7712 (.fork 7711 (.one 7711 Outputs.chunk07711) (.one 7712 Outputs.chunk07712)) (.one 7713
    Outputs.chunk07713)) (.fork 7715 (.fork 7714 (.one 7714 Outputs.chunk07714) (.one 7715 Outputs.chunk07715))
    (.one 7716 Outputs.chunk07716))) (.fork 7719 (.fork 7718 (.fork 7717 (.one 7717 Outputs.chunk07717) (.one 7718
    Outputs.chunk07718)) (.one 7719 Outputs.chunk07719)) (.fork 7720 (.one 7720 Outputs.chunk07720) (.one 7721
    Outputs.chunk07721))))) (.fork 7733 (.fork 7727 (.fork 7724 (.fork 7723 (.fork 7722 (.one 7722
    Outputs.chunk07722) (.one 7723 Outputs.chunk07723)) (.one 7724 Outputs.chunk07724)) (.fork 7726 (.fork 7725
    (.one 7725 Outputs.chunk07725) (.one 7726 Outputs.chunk07726)) (.one 7727 Outputs.chunk07727))) (.fork 7730
    (.fork 7729 (.fork 7728 (.one 7728 Outputs.chunk07728) (.one 7729 Outputs.chunk07729)) (.one 7730
    Outputs.chunk07730)) (.fork 7732 (.fork 7731 (.one 7731 Outputs.chunk07731) (.one 7732 Outputs.chunk07732))
    (.one 7733 Outputs.chunk07733)))) (.fork 7739 (.fork 7736 (.fork 7735 (.fork 7734 (.one 7734 Outputs.chunk07734)
    (.one 7735 Outputs.chunk07735)) (.one 7736 Outputs.chunk07736)) (.fork 7738 (.fork 7737 (.one 7737
    Outputs.chunk07737) (.one 7738 Outputs.chunk07738)) (.one 7739 Outputs.chunk07739))) (.fork 7742 (.fork 7741
    (.fork 7740 (.one 7740 Outputs.chunk07740) (.one 7741 Outputs.chunk07741)) (.one 7742 Outputs.chunk07742))
    (.fork 7743 (.one 7743 Outputs.chunk07743) (.one 7744 Outputs.chunk07744))))))) (.fork 7791 (.fork 7768
    (.fork 7756 (.fork 7750 (.fork 7747 (.fork 7746 (.fork 7745 (.one 7745 Outputs.chunk07745) (.one 7746
    Outputs.chunk07746)) (.one 7747 Outputs.chunk07747)) (.fork 7749 (.fork 7748 (.one 7748 Outputs.chunk07748)
    (.one 7749 Outputs.chunk07749)) (.one 7750 Outputs.chunk07750))) (.fork 7753 (.fork 7752 (.fork 7751 (.one 7751
    Outputs.chunk07751) (.one 7752 Outputs.chunk07752)) (.one 7753 Outputs.chunk07753)) (.fork 7755 (.fork 7754
    (.one 7754 Outputs.chunk07754) (.one 7755 Outputs.chunk07755)) (.one 7756 Outputs.chunk07756)))) (.fork 7762
    (.fork 7759 (.fork 7758 (.fork 7757 (.one 7757 Outputs.chunk07757) (.one 7758 Outputs.chunk07758)) (.one 7759
    Outputs.chunk07759)) (.fork 7761 (.fork 7760 (.one 7760 Outputs.chunk07760) (.one 7761 Outputs.chunk07761))
    (.one 7762 Outputs.chunk07762))) (.fork 7765 (.fork 7764 (.fork 7763 (.one 7763 Outputs.chunk07763) (.one 7764
    Outputs.chunk07764)) (.one 7765 Outputs.chunk07765)) (.fork 7767 (.fork 7766 (.one 7766 Outputs.chunk07766)
    (.one 7767 Outputs.chunk07767)) (.one 7768 Outputs.chunk07768))))) (.fork 7780 (.fork 7774 (.fork 7771
    (.fork 7770 (.fork 7769 (.one 7769 Outputs.chunk07769) (.one 7770 Outputs.chunk07770)) (.one 7771
    Outputs.chunk07771)) (.fork 7773 (.fork 7772 (.one 7772 Outputs.chunk07772) (.one 7773 Outputs.chunk07773))
    (.one 7774 Outputs.chunk07774))) (.fork 7777 (.fork 7776 (.fork 7775 (.one 7775 Outputs.chunk07775) (.one 7776
    Outputs.chunk07776)) (.one 7777 Outputs.chunk07777)) (.fork 7779 (.fork 7778 (.one 7778 Outputs.chunk07778)
    (.one 7779 Outputs.chunk07779)) (.one 7780 Outputs.chunk07780)))) (.fork 7786 (.fork 7783 (.fork 7782 (.fork 7781
    (.one 7781 Outputs.chunk07781) (.one 7782 Outputs.chunk07782)) (.one 7783 Outputs.chunk07783)) (.fork 7785
    (.fork 7784 (.one 7784 Outputs.chunk07784) (.one 7785 Outputs.chunk07785)) (.one 7786 Outputs.chunk07786)))
    (.fork 7789 (.fork 7788 (.fork 7787 (.one 7787 Outputs.chunk07787) (.one 7788 Outputs.chunk07788)) (.one 7789
    Outputs.chunk07789)) (.fork 7790 (.one 7790 Outputs.chunk07790) (.one 7791 Outputs.chunk07791)))))) (.fork 7814
    (.fork 7803 (.fork 7797 (.fork 7794 (.fork 7793 (.fork 7792 (.one 7792 Outputs.chunk07792) (.one 7793
    Outputs.chunk07793)) (.one 7794 Outputs.chunk07794)) (.fork 7796 (.fork 7795 (.one 7795 Outputs.chunk07795)
    (.one 7796 Outputs.chunk07796)) (.one 7797 Outputs.chunk07797))) (.fork 7800 (.fork 7799 (.fork 7798 (.one 7798
    Outputs.chunk07798) (.one 7799 Outputs.chunk07799)) (.one 7800 Outputs.chunk07800)) (.fork 7802 (.fork 7801
    (.one 7801 Outputs.chunk07801) (.one 7802 Outputs.chunk07802)) (.one 7803 Outputs.chunk07803)))) (.fork 7809
    (.fork 7806 (.fork 7805 (.fork 7804 (.one 7804 Outputs.chunk07804) (.one 7805 Outputs.chunk07805)) (.one 7806
    Outputs.chunk07806)) (.fork 7808 (.fork 7807 (.one 7807 Outputs.chunk07807) (.one 7808 Outputs.chunk07808))
    (.one 7809 Outputs.chunk07809))) (.fork 7812 (.fork 7811 (.fork 7810 (.one 7810 Outputs.chunk07810) (.one 7811
    Outputs.chunk07811)) (.one 7812 Outputs.chunk07812)) (.fork 7813 (.one 7813 Outputs.chunk07813) (.one 7814
    Outputs.chunk07814))))) (.fork 7826 (.fork 7820 (.fork 7817 (.fork 7816 (.fork 7815 (.one 7815
    Outputs.chunk07815) (.one 7816 Outputs.chunk07816)) (.one 7817 Outputs.chunk07817)) (.fork 7819 (.fork 7818
    (.one 7818 Outputs.chunk07818) (.one 7819 Outputs.chunk07819)) (.one 7820 Outputs.chunk07820))) (.fork 7823
    (.fork 7822 (.fork 7821 (.one 7821 Outputs.chunk07821) (.one 7822 Outputs.chunk07822)) (.one 7823
    Outputs.chunk07823)) (.fork 7825 (.fork 7824 (.one 7824 Outputs.chunk07824) (.one 7825 Outputs.chunk07825))
    (.one 7826 Outputs.chunk07826)))) (.fork 7832 (.fork 7829 (.fork 7828 (.fork 7827 (.one 7827 Outputs.chunk07827)
    (.one 7828 Outputs.chunk07828)) (.one 7829 Outputs.chunk07829)) (.fork 7831 (.fork 7830 (.one 7830
    Outputs.chunk07830) (.one 7831 Outputs.chunk07831)) (.one 7832 Outputs.chunk07832))) (.fork 7835 (.fork 7834
    (.fork 7833 (.one 7833 Outputs.chunk07833) (.one 7834 Outputs.chunk07834)) (.one 7835 Outputs.chunk07835))
    (.fork 7836 (.one 7836 Outputs.chunk07836) (.one 7837 Outputs.chunk07837))))))))
  cstart := ChunkTree.get (.fork 53 (.fork 41 (.one 41 CopyStarts.chunk00041) (.one 53 CopyStarts.chunk00053))
    (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 66 CopyStarts.chunk00066)))
  copy := ChunkTree.get (.fork 389 (.fork 387 (.fork 386 (.one 386 Copies.chunk00386) (.one 387 Copies.chunk00387))
    (.fork 388 (.one 388 Copies.chunk00388) (.one 389 Copies.chunk00389))) (.fork 509 (.fork 508 (.one 508
    Copies.chunk00508) (.one 509 Copies.chunk00509)) (.one 563 Copies.chunk00563)))
  label := ChunkTree.get (.one 17 Labels.chunk00017)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 135168 to 135175. -/
theorem rows000 : run test 135168 8 = true := by decide +kernel
/-- Rows 135176 to 135183. -/
theorem rows001 : run test 135176 8 = true := by decide +kernel
/-- Rows 135184 to 135191. -/
theorem rows002 : run test 135184 8 = true := by decide +kernel
/-- Rows 135192 to 135199. -/
theorem rows003 : run test 135192 8 = true := by decide +kernel
/-- Rows 135200 to 135207. -/
theorem rows004 : run test 135200 8 = true := by decide +kernel
/-- Rows 135208 to 135215. -/
theorem rows005 : run test 135208 8 = true := by decide +kernel
/-- Rows 135216 to 135223. -/
theorem rows006 : run test 135216 8 = true := by decide +kernel
/-- Rows 135224 to 135231. -/
theorem rows007 : run test 135224 8 = true := by decide +kernel
/-- Rows 135232 to 135239. -/
theorem rows008 : run test 135232 8 = true := by decide +kernel
/-- Rows 135240 to 135247. -/
theorem rows009 : run test 135240 8 = true := by decide +kernel
/-- Rows 135248 to 135255. -/
theorem rows010 : run test 135248 8 = true := by decide +kernel
/-- Rows 135256 to 135263. -/
theorem rows011 : run test 135256 8 = true := by decide +kernel
/-- Rows 135264 to 135271. -/
theorem rows012 : run test 135264 8 = true := by decide +kernel
/-- Rows 135272 to 135279. -/
theorem rows013 : run test 135272 8 = true := by decide +kernel
/-- Rows 135280 to 135287. -/
theorem rows014 : run test 135280 8 = true := by decide +kernel
/-- Rows 135288 to 135295. -/
theorem rows015 : run test 135288 8 = true := by decide +kernel
/-- Rows 135296 to 135303. -/
theorem rows016 : run test 135296 8 = true := by decide +kernel
/-- Rows 135304 to 135311. -/
theorem rows017 : run test 135304 8 = true := by decide +kernel
/-- Rows 135312 to 135319. -/
theorem rows018 : run test 135312 8 = true := by decide +kernel
/-- Rows 135320 to 135327. -/
theorem rows019 : run test 135320 8 = true := by decide +kernel
/-- Rows 135328 to 135335. -/
theorem rows020 : run test 135328 8 = true := by decide +kernel
/-- Rows 135336 to 135343. -/
theorem rows021 : run test 135336 8 = true := by decide +kernel
/-- Rows 135344 to 135351. -/
theorem rows022 : run test 135344 8 = true := by decide +kernel
/-- Rows 135352 to 135359. -/
theorem rows023 : run test 135352 8 = true := by decide +kernel
/-- Rows 135360 to 135367. -/
theorem rows024 : run test 135360 8 = true := by decide +kernel
/-- Rows 135368 to 135375. -/
theorem rows025 : run test 135368 8 = true := by decide +kernel
/-- Rows 135376 to 135383. -/
theorem rows026 : run test 135376 8 = true := by decide +kernel
/-- Rows 135384 to 135391. -/
theorem rows027 : run test 135384 8 = true := by decide +kernel
/-- Rows 135392 to 135399. -/
theorem rows028 : run test 135392 8 = true := by decide +kernel
/-- Rows 135400 to 135407. -/
theorem rows029 : run test 135400 8 = true := by decide +kernel
/-- Rows 135408 to 135415. -/
theorem rows030 : run test 135408 8 = true := by decide +kernel
/-- Rows 135416 to 135423. -/
theorem rows031 : run test 135416 8 = true := by decide +kernel
/-- Rows 135424 to 135431. -/
theorem rows032 : run test 135424 8 = true := by decide +kernel
/-- Rows 135432 to 135439. -/
theorem rows033 : run test 135432 8 = true := by decide +kernel
/-- Rows 135440 to 135447. -/
theorem rows034 : run test 135440 8 = true := by decide +kernel
/-- Rows 135448 to 135455. -/
theorem rows035 : run test 135448 8 = true := by decide +kernel
/-- Rows 135456 to 135463. -/
theorem rows036 : run test 135456 8 = true := by decide +kernel
/-- Rows 135464 to 135471. -/
theorem rows037 : run test 135464 8 = true := by decide +kernel
/-- Rows 135472 to 135479. -/
theorem rows038 : run test 135472 8 = true := by decide +kernel
/-- Rows 135480 to 135487. -/
theorem rows039 : run test 135480 8 = true := by decide +kernel
/-- Rows 135488 to 135495. -/
theorem rows040 : run test 135488 8 = true := by decide +kernel
/-- Rows 135496 to 135503. -/
theorem rows041 : run test 135496 8 = true := by decide +kernel
/-- Rows 135504 to 135511. -/
theorem rows042 : run test 135504 8 = true := by decide +kernel
/-- Rows 135512 to 135519. -/
theorem rows043 : run test 135512 8 = true := by decide +kernel
/-- Rows 135520 to 135527. -/
theorem rows044 : run test 135520 8 = true := by decide +kernel
/-- Rows 135528 to 135535. -/
theorem rows045 : run test 135528 8 = true := by decide +kernel
/-- Rows 135536 to 135543. -/
theorem rows046 : run test 135536 8 = true := by decide +kernel
/-- Rows 135544 to 135551. -/
theorem rows047 : run test 135544 8 = true := by decide +kernel
/-- Rows 135552 to 135559. -/
theorem rows048 : run test 135552 8 = true := by decide +kernel
/-- Rows 135560 to 135567. -/
theorem rows049 : run test 135560 8 = true := by decide +kernel
/-- Rows 135568 to 135575. -/
theorem rows050 : run test 135568 8 = true := by decide +kernel
/-- Rows 135576 to 135583. -/
theorem rows051 : run test 135576 8 = true := by decide +kernel
/-- Rows 135584 to 135591. -/
theorem rows052 : run test 135584 8 = true := by decide +kernel
/-- Rows 135592 to 135599. -/
theorem rows053 : run test 135592 8 = true := by decide +kernel
/-- Rows 135600 to 135607. -/
theorem rows054 : run test 135600 8 = true := by decide +kernel
/-- Rows 135608 to 135615. -/
theorem rows055 : run test 135608 8 = true := by decide +kernel
/-- Rows 135616 to 135623. -/
theorem rows056 : run test 135616 8 = true := by decide +kernel
/-- Rows 135624 to 135631. -/
theorem rows057 : run test 135624 8 = true := by decide +kernel
/-- Rows 135632 to 135639. -/
theorem rows058 : run test 135632 8 = true := by decide +kernel
/-- Rows 135640 to 135647. -/
theorem rows059 : run test 135640 8 = true := by decide +kernel
/-- Rows 135648 to 135655. -/
theorem rows060 : run test 135648 8 = true := by decide +kernel
/-- Rows 135656 to 135663. -/
theorem rows061 : run test 135656 8 = true := by decide +kernel
/-- Rows 135664 to 135671. -/
theorem rows062 : run test 135664 8 = true := by decide +kernel
/-- Rows 135672 to 135679. -/
theorem rows063 : run test 135672 8 = true := by decide +kernel
/-- Rows 135680 to 135687. -/
theorem rows064 : run test 135680 8 = true := by decide +kernel
/-- Rows 135688 to 135695. -/
theorem rows065 : run test 135688 8 = true := by decide +kernel
/-- Rows 135696 to 135703. -/
theorem rows066 : run test 135696 8 = true := by decide +kernel
/-- Rows 135704 to 135711. -/
theorem rows067 : run test 135704 8 = true := by decide +kernel
/-- Rows 135712 to 135719. -/
theorem rows068 : run test 135712 8 = true := by decide +kernel
/-- Rows 135720 to 135727. -/
theorem rows069 : run test 135720 8 = true := by decide +kernel
/-- Rows 135728 to 135735. -/
theorem rows070 : run test 135728 8 = true := by decide +kernel
/-- Rows 135736 to 135743. -/
theorem rows071 : run test 135736 8 = true := by decide +kernel
/-- Rows 135744 to 135751. -/
theorem rows072 : run test 135744 8 = true := by decide +kernel
/-- Rows 135752 to 135759. -/
theorem rows073 : run test 135752 8 = true := by decide +kernel
/-- Rows 135760 to 135767. -/
theorem rows074 : run test 135760 8 = true := by decide +kernel
/-- Rows 135768 to 135775. -/
theorem rows075 : run test 135768 8 = true := by decide +kernel
/-- Rows 135776 to 135783. -/
theorem rows076 : run test 135776 8 = true := by decide +kernel
/-- Rows 135784 to 135791. -/
theorem rows077 : run test 135784 8 = true := by decide +kernel
/-- Rows 135792 to 135799. -/
theorem rows078 : run test 135792 8 = true := by decide +kernel
/-- Rows 135800 to 135807. -/
theorem rows079 : run test 135800 8 = true := by decide +kernel
/-- Rows 135808 to 135815. -/
theorem rows080 : run test 135808 8 = true := by decide +kernel
/-- Rows 135816 to 135823. -/
theorem rows081 : run test 135816 8 = true := by decide +kernel
/-- Rows 135824 to 135831. -/
theorem rows082 : run test 135824 8 = true := by decide +kernel
/-- Rows 135832 to 135839. -/
theorem rows083 : run test 135832 8 = true := by decide +kernel
/-- Rows 135840 to 135847. -/
theorem rows084 : run test 135840 8 = true := by decide +kernel
/-- Rows 135848 to 135855. -/
theorem rows085 : run test 135848 8 = true := by decide +kernel
/-- Rows 135856 to 135863. -/
theorem rows086 : run test 135856 8 = true := by decide +kernel
/-- Rows 135864 to 135871. -/
theorem rows087 : run test 135864 8 = true := by decide +kernel
/-- Rows 135872 to 135879. -/
theorem rows088 : run test 135872 8 = true := by decide +kernel
/-- Rows 135880 to 135887. -/
theorem rows089 : run test 135880 8 = true := by decide +kernel
/-- Rows 135888 to 135895. -/
theorem rows090 : run test 135888 8 = true := by decide +kernel
/-- Rows 135896 to 135903. -/
theorem rows091 : run test 135896 8 = true := by decide +kernel
/-- Rows 135904 to 135911. -/
theorem rows092 : run test 135904 8 = true := by decide +kernel
/-- Rows 135912 to 135919. -/
theorem rows093 : run test 135912 8 = true := by decide +kernel
/-- Rows 135920 to 135927. -/
theorem rows094 : run test 135920 8 = true := by decide +kernel
/-- Rows 135928 to 135935. -/
theorem rows095 : run test 135928 8 = true := by decide +kernel
/-- Rows 135936 to 135943. -/
theorem rows096 : run test 135936 8 = true := by decide +kernel
/-- Rows 135944 to 135951. -/
theorem rows097 : run test 135944 8 = true := by decide +kernel
/-- Rows 135952 to 135959. -/
theorem rows098 : run test 135952 8 = true := by decide +kernel
/-- Rows 135960 to 135967. -/
theorem rows099 : run test 135960 8 = true := by decide +kernel
/-- Rows 135968 to 135975. -/
theorem rows100 : run test 135968 8 = true := by decide +kernel
/-- Rows 135976 to 135983. -/
theorem rows101 : run test 135976 8 = true := by decide +kernel
/-- Rows 135984 to 135991. -/
theorem rows102 : run test 135984 8 = true := by decide +kernel
/-- Rows 135992 to 135999. -/
theorem rows103 : run test 135992 8 = true := by decide +kernel
/-- Rows 136000 to 136007. -/
theorem rows104 : run test 136000 8 = true := by decide +kernel
/-- Rows 136008 to 136015. -/
theorem rows105 : run test 136008 8 = true := by decide +kernel
/-- Rows 136016 to 136023. -/
theorem rows106 : run test 136016 8 = true := by decide +kernel
/-- Rows 136024 to 136031. -/
theorem rows107 : run test 136024 8 = true := by decide +kernel
/-- Rows 136032 to 136039. -/
theorem rows108 : run test 136032 8 = true := by decide +kernel
/-- Rows 136040 to 136047. -/
theorem rows109 : run test 136040 8 = true := by decide +kernel
/-- Rows 136048 to 136055. -/
theorem rows110 : run test 136048 8 = true := by decide +kernel
/-- Rows 136056 to 136063. -/
theorem rows111 : run test 136056 8 = true := by decide +kernel
/-- Rows 136064 to 136071. -/
theorem rows112 : run test 136064 8 = true := by decide +kernel
/-- Rows 136072 to 136079. -/
theorem rows113 : run test 136072 8 = true := by decide +kernel
/-- Rows 136080 to 136087. -/
theorem rows114 : run test 136080 8 = true := by decide +kernel
/-- Rows 136088 to 136095. -/
theorem rows115 : run test 136088 8 = true := by decide +kernel
/-- Rows 136096 to 136103. -/
theorem rows116 : run test 136096 8 = true := by decide +kernel
/-- Rows 136104 to 136111. -/
theorem rows117 : run test 136104 8 = true := by decide +kernel
/-- Rows 136112 to 136119. -/
theorem rows118 : run test 136112 8 = true := by decide +kernel
/-- Rows 136120 to 136127. -/
theorem rows119 : run test 136120 8 = true := by decide +kernel
/-- Rows 136128 to 136135. -/
theorem rows120 : run test 136128 8 = true := by decide +kernel
/-- Rows 136136 to 136143. -/
theorem rows121 : run test 136136 8 = true := by decide +kernel
/-- Rows 136144 to 136151. -/
theorem rows122 : run test 136144 8 = true := by decide +kernel
/-- Rows 136152 to 136159. -/
theorem rows123 : run test 136152 8 = true := by decide +kernel
/-- Rows 136160 to 136167. -/
theorem rows124 : run test 136160 8 = true := by decide +kernel
/-- Rows 136168 to 136175. -/
theorem rows125 : run test 136168 8 = true := by decide +kernel
/-- Rows 136176 to 136183. -/
theorem rows126 : run test 136176 8 = true := by decide +kernel
/-- Rows 136184 to 136191. -/
theorem rows127 : run test 136184 8 = true := by decide +kernel

/-- Rows 135168 to 135295 pass. -/
theorem upto0016 : Upto test 135168 128 :=
  Upto.nil (p := test) (a := 135168) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 135168 to 135423 pass. -/
theorem upto0032 : Upto test 135168 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 135168 to 135551 pass. -/
theorem upto0048 : Upto test 135168 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 135168 to 135679 pass. -/
theorem upto0064 : Upto test 135168 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 135168 to 135807 pass. -/
theorem upto0080 : Upto test 135168 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 135168 to 135935 pass. -/
theorem upto0096 : Upto test 135168 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 135168 to 136063 pass. -/
theorem upto0112 : Upto test 135168 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 135168 to 136191 pass. -/
theorem rows : Upto test 135168 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part132

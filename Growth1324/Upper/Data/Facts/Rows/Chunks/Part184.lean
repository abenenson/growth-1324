import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129

/-! Rows 188416 to 189439 of the row test, window 184 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part184` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part184
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[414,415,416,417,418,733,735,736,737,738,739],[184],[51,52,91,92],
    [5695,5698,5699,5702,5705,5706,5708,5709,5712,5713,5714,5715,5716,5717,5718,5719,5731,5732,5735,5738,5739,5741,
    5742,5743,5744,5745,5746,5747,5748,5749,5761,5762,5764,5765,5766,5767,5768,5769,5770,5771,5772,5773,5774,5775,
    5776,5777,5778,5779,5780,5781,5783,5784,5785,5786,5787,5788,5789,5790,5791,5792,5793,5794,5795,5796,5797,5798,
    5799,5800,5801,5802,5803,5804,9974,9975,9976,9977,9978,9979,9980,9981,9988,9989,9990,9991,9992,9993,9994,9995,
    9996,9997,9999,10000,10001,10002,10003,10004,10005,10006,10007,10008,10009,10010,10011,10012,10013,10014,10015,
    10016,10017,10018,10019,10020,10021,10022,10023,10024,10025,10026,10027,10028,10029,10030,10031,10032,10033,10034,
    10035,10036,10037,10038,10039,10040,10041,10042,10043,10044,10045,10046,10047,10048,10049,10050,10051,10052,10053,
    10054,10055,10056,10057,10058,10059,10060,10061,10062,10063,10064,10065,10066,10067,10068,10069,10070],[51,52,91,
    92],[481,482,483,484,485,486,487,489,490,491,492,494,495,496,497,498,702,703,704,705,706,707,708,709,710,711,713],
    [29],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 733 (.fork 416 (.fork 415 (.fork 414 (.one 414 Edges.chunk00414) (.one 415
    Edges.chunk00415)) (.one 416 Edges.chunk00416)) (.fork 418 (.fork 417 (.one 417 Edges.chunk00417) (.one 418
    Edges.chunk00418)) (.one 733 Edges.chunk00733))) (.fork 737 (.fork 736 (.fork 735 (.one 735 Edges.chunk00735)
    (.one 736 Edges.chunk00736)) (.one 737 Edges.chunk00737)) (.fork 738 (.one 738 Edges.chunk00738) (.one 739
    Edges.chunk00739))))
  gauge := ChunkTree.get (.one 184 Gauges.chunk00184)
  start := ChunkTree.get (.fork 52 (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 52 OutputStarts.chunk00052))
    (.fork 91 (.one 91 OutputStarts.chunk00091) (.one 92 OutputStarts.chunk00092)))
  out := ChunkTree.get (.fork 9988 (.fork 5772 (.fork 5739 (.fork 5714 (.fork 5706 (.fork 5699 (.fork 5698
    (.fork 5695 (.one 5695 Outputs.chunk05695) (.one 5698 Outputs.chunk05698)) (.one 5699 Outputs.chunk05699))
    (.fork 5705 (.fork 5702 (.one 5702 Outputs.chunk05702) (.one 5705 Outputs.chunk05705)) (.one 5706
    Outputs.chunk05706))) (.fork 5712 (.fork 5709 (.fork 5708 (.one 5708 Outputs.chunk05708) (.one 5709
    Outputs.chunk05709)) (.one 5712 Outputs.chunk05712)) (.fork 5713 (.one 5713 Outputs.chunk05713) (.one 5714
    Outputs.chunk05714)))) (.fork 5719 (.fork 5717 (.fork 5716 (.fork 5715 (.one 5715 Outputs.chunk05715) (.one 5716
    Outputs.chunk05716)) (.one 5717 Outputs.chunk05717)) (.fork 5718 (.one 5718 Outputs.chunk05718) (.one 5719
    Outputs.chunk05719))) (.fork 5735 (.fork 5732 (.fork 5731 (.one 5731 Outputs.chunk05731) (.one 5732
    Outputs.chunk05732)) (.one 5735 Outputs.chunk05735)) (.fork 5738 (.one 5738 Outputs.chunk05738) (.one 5739
    Outputs.chunk05739))))) (.fork 5761 (.fork 5745 (.fork 5743 (.fork 5742 (.fork 5741 (.one 5741
    Outputs.chunk05741) (.one 5742 Outputs.chunk05742)) (.one 5743 Outputs.chunk05743)) (.fork 5744 (.one 5744
    Outputs.chunk05744) (.one 5745 Outputs.chunk05745))) (.fork 5748 (.fork 5747 (.fork 5746 (.one 5746
    Outputs.chunk05746) (.one 5747 Outputs.chunk05747)) (.one 5748 Outputs.chunk05748)) (.fork 5749 (.one 5749
    Outputs.chunk05749) (.one 5761 Outputs.chunk05761)))) (.fork 5767 (.fork 5765 (.fork 5764 (.fork 5762 (.one 5762
    Outputs.chunk05762) (.one 5764 Outputs.chunk05764)) (.one 5765 Outputs.chunk05765)) (.fork 5766 (.one 5766
    Outputs.chunk05766) (.one 5767 Outputs.chunk05767))) (.fork 5770 (.fork 5769 (.fork 5768 (.one 5768
    Outputs.chunk05768) (.one 5769 Outputs.chunk05769)) (.one 5770 Outputs.chunk05770)) (.fork 5771 (.one 5771
    Outputs.chunk05771) (.one 5772 Outputs.chunk05772)))))) (.fork 5793 (.fork 5783 (.fork 5777 (.fork 5775
    (.fork 5774 (.fork 5773 (.one 5773 Outputs.chunk05773) (.one 5774 Outputs.chunk05774)) (.one 5775
    Outputs.chunk05775)) (.fork 5776 (.one 5776 Outputs.chunk05776) (.one 5777 Outputs.chunk05777))) (.fork 5780
    (.fork 5779 (.fork 5778 (.one 5778 Outputs.chunk05778) (.one 5779 Outputs.chunk05779)) (.one 5780
    Outputs.chunk05780)) (.fork 5781 (.one 5781 Outputs.chunk05781) (.one 5783 Outputs.chunk05783)))) (.fork 5788
    (.fork 5786 (.fork 5785 (.fork 5784 (.one 5784 Outputs.chunk05784) (.one 5785 Outputs.chunk05785)) (.one 5786
    Outputs.chunk05786)) (.fork 5787 (.one 5787 Outputs.chunk05787) (.one 5788 Outputs.chunk05788))) (.fork 5791
    (.fork 5790 (.fork 5789 (.one 5789 Outputs.chunk05789) (.one 5790 Outputs.chunk05790)) (.one 5791
    Outputs.chunk05791)) (.fork 5792 (.one 5792 Outputs.chunk05792) (.one 5793 Outputs.chunk05793))))) (.fork 5803
    (.fork 5798 (.fork 5796 (.fork 5795 (.fork 5794 (.one 5794 Outputs.chunk05794) (.one 5795 Outputs.chunk05795))
    (.one 5796 Outputs.chunk05796)) (.fork 5797 (.one 5797 Outputs.chunk05797) (.one 5798 Outputs.chunk05798)))
    (.fork 5801 (.fork 5800 (.fork 5799 (.one 5799 Outputs.chunk05799) (.one 5800 Outputs.chunk05800)) (.one 5801
    Outputs.chunk05801)) (.fork 5802 (.one 5802 Outputs.chunk05802) (.one 5803 Outputs.chunk05803)))) (.fork 9977
    (.fork 9975 (.fork 9974 (.fork 5804 (.one 5804 Outputs.chunk05804) (.one 9974 Outputs.chunk09974)) (.one 9975
    Outputs.chunk09975)) (.fork 9976 (.one 9976 Outputs.chunk09976) (.one 9977 Outputs.chunk09977))) (.fork 9980
    (.fork 9979 (.fork 9978 (.one 9978 Outputs.chunk09978) (.one 9979 Outputs.chunk09979)) (.one 9980
    Outputs.chunk09980)) (.fork 9981 (.one 9981 Outputs.chunk09981) (.one 9988 Outputs.chunk09988))))))) (.fork 10030
    (.fork 10010 (.fork 10000 (.fork 9994 (.fork 9991 (.fork 9990 (.fork 9989 (.one 9989 Outputs.chunk09989)
    (.one 9990 Outputs.chunk09990)) (.one 9991 Outputs.chunk09991)) (.fork 9993 (.fork 9992 (.one 9992
    Outputs.chunk09992) (.one 9993 Outputs.chunk09993)) (.one 9994 Outputs.chunk09994))) (.fork 9997 (.fork 9996
    (.fork 9995 (.one 9995 Outputs.chunk09995) (.one 9996 Outputs.chunk09996)) (.one 9997 Outputs.chunk09997))
    (.fork 9999 (.one 9999 Outputs.chunk09999) (.one 10000 Outputs.chunk10000)))) (.fork 10005 (.fork 10003
    (.fork 10002 (.fork 10001 (.one 10001 Outputs.chunk10001) (.one 10002 Outputs.chunk10002)) (.one 10003
    Outputs.chunk10003)) (.fork 10004 (.one 10004 Outputs.chunk10004) (.one 10005 Outputs.chunk10005))) (.fork 10008
    (.fork 10007 (.fork 10006 (.one 10006 Outputs.chunk10006) (.one 10007 Outputs.chunk10007)) (.one 10008
    Outputs.chunk10008)) (.fork 10009 (.one 10009 Outputs.chunk10009) (.one 10010 Outputs.chunk10010)))))
    (.fork 10020 (.fork 10015 (.fork 10013 (.fork 10012 (.fork 10011 (.one 10011 Outputs.chunk10011) (.one 10012
    Outputs.chunk10012)) (.one 10013 Outputs.chunk10013)) (.fork 10014 (.one 10014 Outputs.chunk10014) (.one 10015
    Outputs.chunk10015))) (.fork 10018 (.fork 10017 (.fork 10016 (.one 10016 Outputs.chunk10016) (.one 10017
    Outputs.chunk10017)) (.one 10018 Outputs.chunk10018)) (.fork 10019 (.one 10019 Outputs.chunk10019) (.one 10020
    Outputs.chunk10020)))) (.fork 10025 (.fork 10023 (.fork 10022 (.fork 10021 (.one 10021 Outputs.chunk10021)
    (.one 10022 Outputs.chunk10022)) (.one 10023 Outputs.chunk10023)) (.fork 10024 (.one 10024 Outputs.chunk10024)
    (.one 10025 Outputs.chunk10025))) (.fork 10028 (.fork 10027 (.fork 10026 (.one 10026 Outputs.chunk10026)
    (.one 10027 Outputs.chunk10027)) (.one 10028 Outputs.chunk10028)) (.fork 10029 (.one 10029 Outputs.chunk10029)
    (.one 10030 Outputs.chunk10030)))))) (.fork 10050 (.fork 10040 (.fork 10035 (.fork 10033 (.fork 10032
    (.fork 10031 (.one 10031 Outputs.chunk10031) (.one 10032 Outputs.chunk10032)) (.one 10033 Outputs.chunk10033))
    (.fork 10034 (.one 10034 Outputs.chunk10034) (.one 10035 Outputs.chunk10035))) (.fork 10038 (.fork 10037
    (.fork 10036 (.one 10036 Outputs.chunk10036) (.one 10037 Outputs.chunk10037)) (.one 10038 Outputs.chunk10038))
    (.fork 10039 (.one 10039 Outputs.chunk10039) (.one 10040 Outputs.chunk10040)))) (.fork 10045 (.fork 10043
    (.fork 10042 (.fork 10041 (.one 10041 Outputs.chunk10041) (.one 10042 Outputs.chunk10042)) (.one 10043
    Outputs.chunk10043)) (.fork 10044 (.one 10044 Outputs.chunk10044) (.one 10045 Outputs.chunk10045))) (.fork 10048
    (.fork 10047 (.fork 10046 (.one 10046 Outputs.chunk10046) (.one 10047 Outputs.chunk10047)) (.one 10048
    Outputs.chunk10048)) (.fork 10049 (.one 10049 Outputs.chunk10049) (.one 10050 Outputs.chunk10050)))))
    (.fork 10060 (.fork 10055 (.fork 10053 (.fork 10052 (.fork 10051 (.one 10051 Outputs.chunk10051) (.one 10052
    Outputs.chunk10052)) (.one 10053 Outputs.chunk10053)) (.fork 10054 (.one 10054 Outputs.chunk10054) (.one 10055
    Outputs.chunk10055))) (.fork 10058 (.fork 10057 (.fork 10056 (.one 10056 Outputs.chunk10056) (.one 10057
    Outputs.chunk10057)) (.one 10058 Outputs.chunk10058)) (.fork 10059 (.one 10059 Outputs.chunk10059) (.one 10060
    Outputs.chunk10060)))) (.fork 10065 (.fork 10063 (.fork 10062 (.fork 10061 (.one 10061 Outputs.chunk10061)
    (.one 10062 Outputs.chunk10062)) (.one 10063 Outputs.chunk10063)) (.fork 10064 (.one 10064 Outputs.chunk10064)
    (.one 10065 Outputs.chunk10065))) (.fork 10068 (.fork 10067 (.fork 10066 (.one 10066 Outputs.chunk10066)
    (.one 10067 Outputs.chunk10067)) (.one 10068 Outputs.chunk10068)) (.fork 10069 (.one 10069 Outputs.chunk10069)
    (.one 10070 Outputs.chunk10070))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 51 (.one 51 CopyStarts.chunk00051) (.one 52 CopyStarts.chunk00052))
    (.fork 91 (.one 91 CopyStarts.chunk00091) (.one 92 CopyStarts.chunk00092)))
  copy := ChunkTree.get (.fork 496 (.fork 487 (.fork 484 (.fork 482 (.fork 481 (.one 481 Copies.chunk00481) (.one 482
    Copies.chunk00482)) (.fork 483 (.one 483 Copies.chunk00483) (.one 484 Copies.chunk00484))) (.fork 486 (.fork 485
    (.one 485 Copies.chunk00485) (.one 486 Copies.chunk00486)) (.one 487 Copies.chunk00487))) (.fork 492 (.fork 490
    (.fork 489 (.one 489 Copies.chunk00489) (.one 490 Copies.chunk00490)) (.fork 491 (.one 491 Copies.chunk00491)
    (.one 492 Copies.chunk00492))) (.fork 495 (.fork 494 (.one 494 Copies.chunk00494) (.one 495 Copies.chunk00495))
    (.one 496 Copies.chunk00496)))) (.fork 706 (.fork 703 (.fork 498 (.fork 497 (.one 497 Copies.chunk00497)
    (.one 498 Copies.chunk00498)) (.fork 702 (.one 702 Copies.chunk00702) (.one 703 Copies.chunk00703))) (.fork 705
    (.fork 704 (.one 704 Copies.chunk00704) (.one 705 Copies.chunk00705)) (.one 706 Copies.chunk00706))) (.fork 709
    (.fork 708 (.fork 707 (.one 707 Copies.chunk00707) (.one 708 Copies.chunk00708)) (.one 709 Copies.chunk00709))
    (.fork 711 (.fork 710 (.one 710 Copies.chunk00710) (.one 711 Copies.chunk00711)) (.one 713 Copies.chunk00713)))))
  label := ChunkTree.get (.one 29 Labels.chunk00029)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 188416 to 188423. -/
theorem rows000 : run test 188416 8 = true := by decide +kernel
/-- Rows 188424 to 188431. -/
theorem rows001 : run test 188424 8 = true := by decide +kernel
/-- Rows 188432 to 188439. -/
theorem rows002 : run test 188432 8 = true := by decide +kernel
/-- Rows 188440 to 188447. -/
theorem rows003 : run test 188440 8 = true := by decide +kernel
/-- Rows 188448 to 188455. -/
theorem rows004 : run test 188448 8 = true := by decide +kernel
/-- Rows 188456 to 188463. -/
theorem rows005 : run test 188456 8 = true := by decide +kernel
/-- Rows 188464 to 188471. -/
theorem rows006 : run test 188464 8 = true := by decide +kernel
/-- Rows 188472 to 188479. -/
theorem rows007 : run test 188472 8 = true := by decide +kernel
/-- Rows 188480 to 188487. -/
theorem rows008 : run test 188480 8 = true := by decide +kernel
/-- Rows 188488 to 188495. -/
theorem rows009 : run test 188488 8 = true := by decide +kernel
/-- Rows 188496 to 188503. -/
theorem rows010 : run test 188496 8 = true := by decide +kernel
/-- Rows 188504 to 188511. -/
theorem rows011 : run test 188504 8 = true := by decide +kernel
/-- Rows 188512 to 188519. -/
theorem rows012 : run test 188512 8 = true := by decide +kernel
/-- Rows 188520 to 188527. -/
theorem rows013 : run test 188520 8 = true := by decide +kernel
/-- Rows 188528 to 188535. -/
theorem rows014 : run test 188528 8 = true := by decide +kernel
/-- Rows 188536 to 188543. -/
theorem rows015 : run test 188536 8 = true := by decide +kernel
/-- Rows 188544 to 188551. -/
theorem rows016 : run test 188544 8 = true := by decide +kernel
/-- Rows 188552 to 188559. -/
theorem rows017 : run test 188552 8 = true := by decide +kernel
/-- Rows 188560 to 188567. -/
theorem rows018 : run test 188560 8 = true := by decide +kernel
/-- Rows 188568 to 188575. -/
theorem rows019 : run test 188568 8 = true := by decide +kernel
/-- Rows 188576 to 188583. -/
theorem rows020 : run test 188576 8 = true := by decide +kernel
/-- Rows 188584 to 188591. -/
theorem rows021 : run test 188584 8 = true := by decide +kernel
/-- Rows 188592 to 188599. -/
theorem rows022 : run test 188592 8 = true := by decide +kernel
/-- Rows 188600 to 188607. -/
theorem rows023 : run test 188600 8 = true := by decide +kernel
/-- Rows 188608 to 188615. -/
theorem rows024 : run test 188608 8 = true := by decide +kernel
/-- Rows 188616 to 188623. -/
theorem rows025 : run test 188616 8 = true := by decide +kernel
/-- Rows 188624 to 188631. -/
theorem rows026 : run test 188624 8 = true := by decide +kernel
/-- Rows 188632 to 188639. -/
theorem rows027 : run test 188632 8 = true := by decide +kernel
/-- Rows 188640 to 188647. -/
theorem rows028 : run test 188640 8 = true := by decide +kernel
/-- Rows 188648 to 188655. -/
theorem rows029 : run test 188648 8 = true := by decide +kernel
/-- Rows 188656 to 188663. -/
theorem rows030 : run test 188656 8 = true := by decide +kernel
/-- Rows 188664 to 188671. -/
theorem rows031 : run test 188664 8 = true := by decide +kernel
/-- Rows 188672 to 188679. -/
theorem rows032 : run test 188672 8 = true := by decide +kernel
/-- Rows 188680 to 188687. -/
theorem rows033 : run test 188680 8 = true := by decide +kernel
/-- Rows 188688 to 188695. -/
theorem rows034 : run test 188688 8 = true := by decide +kernel
/-- Rows 188696 to 188703. -/
theorem rows035 : run test 188696 8 = true := by decide +kernel
/-- Rows 188704 to 188711. -/
theorem rows036 : run test 188704 8 = true := by decide +kernel
/-- Rows 188712 to 188719. -/
theorem rows037 : run test 188712 8 = true := by decide +kernel
/-- Rows 188720 to 188727. -/
theorem rows038 : run test 188720 8 = true := by decide +kernel
/-- Rows 188728 to 188735. -/
theorem rows039 : run test 188728 8 = true := by decide +kernel
/-- Rows 188736 to 188743. -/
theorem rows040 : run test 188736 8 = true := by decide +kernel
/-- Rows 188744 to 188751. -/
theorem rows041 : run test 188744 8 = true := by decide +kernel
/-- Rows 188752 to 188759. -/
theorem rows042 : run test 188752 8 = true := by decide +kernel
/-- Rows 188760 to 188767. -/
theorem rows043 : run test 188760 8 = true := by decide +kernel
/-- Rows 188768 to 188775. -/
theorem rows044 : run test 188768 8 = true := by decide +kernel
/-- Rows 188776 to 188783. -/
theorem rows045 : run test 188776 8 = true := by decide +kernel
/-- Rows 188784 to 188791. -/
theorem rows046 : run test 188784 8 = true := by decide +kernel
/-- Rows 188792 to 188799. -/
theorem rows047 : run test 188792 8 = true := by decide +kernel
/-- Rows 188800 to 188807. -/
theorem rows048 : run test 188800 8 = true := by decide +kernel
/-- Rows 188808 to 188815. -/
theorem rows049 : run test 188808 8 = true := by decide +kernel
/-- Rows 188816 to 188823. -/
theorem rows050 : run test 188816 8 = true := by decide +kernel
/-- Rows 188824 to 188831. -/
theorem rows051 : run test 188824 8 = true := by decide +kernel
/-- Rows 188832 to 188839. -/
theorem rows052 : run test 188832 8 = true := by decide +kernel
/-- Rows 188840 to 188847. -/
theorem rows053 : run test 188840 8 = true := by decide +kernel
/-- Rows 188848 to 188855. -/
theorem rows054 : run test 188848 8 = true := by decide +kernel
/-- Rows 188856 to 188863. -/
theorem rows055 : run test 188856 8 = true := by decide +kernel
/-- Rows 188864 to 188871. -/
theorem rows056 : run test 188864 8 = true := by decide +kernel
/-- Rows 188872 to 188879. -/
theorem rows057 : run test 188872 8 = true := by decide +kernel
/-- Rows 188880 to 188887. -/
theorem rows058 : run test 188880 8 = true := by decide +kernel
/-- Rows 188888 to 188895. -/
theorem rows059 : run test 188888 8 = true := by decide +kernel
/-- Rows 188896 to 188903. -/
theorem rows060 : run test 188896 8 = true := by decide +kernel
/-- Rows 188904 to 188911. -/
theorem rows061 : run test 188904 8 = true := by decide +kernel
/-- Rows 188912 to 188919. -/
theorem rows062 : run test 188912 8 = true := by decide +kernel
/-- Rows 188920 to 188927. -/
theorem rows063 : run test 188920 8 = true := by decide +kernel
/-- Rows 188928 to 188935. -/
theorem rows064 : run test 188928 8 = true := by decide +kernel
/-- Rows 188936 to 188943. -/
theorem rows065 : run test 188936 8 = true := by decide +kernel
/-- Rows 188944 to 188951. -/
theorem rows066 : run test 188944 8 = true := by decide +kernel
/-- Rows 188952 to 188959. -/
theorem rows067 : run test 188952 8 = true := by decide +kernel
/-- Rows 188960 to 188967. -/
theorem rows068 : run test 188960 8 = true := by decide +kernel
/-- Rows 188968 to 188975. -/
theorem rows069 : run test 188968 8 = true := by decide +kernel
/-- Rows 188976 to 188983. -/
theorem rows070 : run test 188976 8 = true := by decide +kernel
/-- Rows 188984 to 188991. -/
theorem rows071 : run test 188984 8 = true := by decide +kernel
/-- Rows 188992 to 188999. -/
theorem rows072 : run test 188992 8 = true := by decide +kernel
/-- Rows 189000 to 189007. -/
theorem rows073 : run test 189000 8 = true := by decide +kernel
/-- Rows 189008 to 189015. -/
theorem rows074 : run test 189008 8 = true := by decide +kernel
/-- Rows 189016 to 189023. -/
theorem rows075 : run test 189016 8 = true := by decide +kernel
/-- Rows 189024 to 189031. -/
theorem rows076 : run test 189024 8 = true := by decide +kernel
/-- Rows 189032 to 189039. -/
theorem rows077 : run test 189032 8 = true := by decide +kernel
/-- Rows 189040 to 189047. -/
theorem rows078 : run test 189040 8 = true := by decide +kernel
/-- Rows 189048 to 189055. -/
theorem rows079 : run test 189048 8 = true := by decide +kernel
/-- Rows 189056 to 189063. -/
theorem rows080 : run test 189056 8 = true := by decide +kernel
/-- Rows 189064 to 189071. -/
theorem rows081 : run test 189064 8 = true := by decide +kernel
/-- Rows 189072 to 189079. -/
theorem rows082 : run test 189072 8 = true := by decide +kernel
/-- Rows 189080 to 189087. -/
theorem rows083 : run test 189080 8 = true := by decide +kernel
/-- Rows 189088 to 189095. -/
theorem rows084 : run test 189088 8 = true := by decide +kernel
/-- Rows 189096 to 189103. -/
theorem rows085 : run test 189096 8 = true := by decide +kernel
/-- Rows 189104 to 189111. -/
theorem rows086 : run test 189104 8 = true := by decide +kernel
/-- Rows 189112 to 189119. -/
theorem rows087 : run test 189112 8 = true := by decide +kernel
/-- Rows 189120 to 189127. -/
theorem rows088 : run test 189120 8 = true := by decide +kernel
/-- Rows 189128 to 189135. -/
theorem rows089 : run test 189128 8 = true := by decide +kernel
/-- Rows 189136 to 189143. -/
theorem rows090 : run test 189136 8 = true := by decide +kernel
/-- Rows 189144 to 189151. -/
theorem rows091 : run test 189144 8 = true := by decide +kernel
/-- Rows 189152 to 189159. -/
theorem rows092 : run test 189152 8 = true := by decide +kernel
/-- Rows 189160 to 189167. -/
theorem rows093 : run test 189160 8 = true := by decide +kernel
/-- Rows 189168 to 189175. -/
theorem rows094 : run test 189168 8 = true := by decide +kernel
/-- Rows 189176 to 189183. -/
theorem rows095 : run test 189176 8 = true := by decide +kernel
/-- Rows 189184 to 189191. -/
theorem rows096 : run test 189184 8 = true := by decide +kernel
/-- Rows 189192 to 189199. -/
theorem rows097 : run test 189192 8 = true := by decide +kernel
/-- Rows 189200 to 189207. -/
theorem rows098 : run test 189200 8 = true := by decide +kernel
/-- Rows 189208 to 189215. -/
theorem rows099 : run test 189208 8 = true := by decide +kernel
/-- Rows 189216 to 189223. -/
theorem rows100 : run test 189216 8 = true := by decide +kernel
/-- Rows 189224 to 189231. -/
theorem rows101 : run test 189224 8 = true := by decide +kernel
/-- Rows 189232 to 189239. -/
theorem rows102 : run test 189232 8 = true := by decide +kernel
/-- Rows 189240 to 189247. -/
theorem rows103 : run test 189240 8 = true := by decide +kernel
/-- Rows 189248 to 189255. -/
theorem rows104 : run test 189248 8 = true := by decide +kernel
/-- Rows 189256 to 189263. -/
theorem rows105 : run test 189256 8 = true := by decide +kernel
/-- Rows 189264 to 189271. -/
theorem rows106 : run test 189264 8 = true := by decide +kernel
/-- Rows 189272 to 189279. -/
theorem rows107 : run test 189272 8 = true := by decide +kernel
/-- Rows 189280 to 189287. -/
theorem rows108 : run test 189280 8 = true := by decide +kernel
/-- Rows 189288 to 189295. -/
theorem rows109 : run test 189288 8 = true := by decide +kernel
/-- Rows 189296 to 189303. -/
theorem rows110 : run test 189296 8 = true := by decide +kernel
/-- Rows 189304 to 189311. -/
theorem rows111 : run test 189304 8 = true := by decide +kernel
/-- Rows 189312 to 189319. -/
theorem rows112 : run test 189312 8 = true := by decide +kernel
/-- Rows 189320 to 189327. -/
theorem rows113 : run test 189320 8 = true := by decide +kernel
/-- Rows 189328 to 189335. -/
theorem rows114 : run test 189328 8 = true := by decide +kernel
/-- Rows 189336 to 189343. -/
theorem rows115 : run test 189336 8 = true := by decide +kernel
/-- Rows 189344 to 189351. -/
theorem rows116 : run test 189344 8 = true := by decide +kernel
/-- Rows 189352 to 189359. -/
theorem rows117 : run test 189352 8 = true := by decide +kernel
/-- Rows 189360 to 189367. -/
theorem rows118 : run test 189360 8 = true := by decide +kernel
/-- Rows 189368 to 189375. -/
theorem rows119 : run test 189368 8 = true := by decide +kernel
/-- Rows 189376 to 189383. -/
theorem rows120 : run test 189376 8 = true := by decide +kernel
/-- Rows 189384 to 189391. -/
theorem rows121 : run test 189384 8 = true := by decide +kernel
/-- Rows 189392 to 189399. -/
theorem rows122 : run test 189392 8 = true := by decide +kernel
/-- Rows 189400 to 189407. -/
theorem rows123 : run test 189400 8 = true := by decide +kernel
/-- Rows 189408 to 189415. -/
theorem rows124 : run test 189408 8 = true := by decide +kernel
/-- Rows 189416 to 189423. -/
theorem rows125 : run test 189416 8 = true := by decide +kernel
/-- Rows 189424 to 189431. -/
theorem rows126 : run test 189424 8 = true := by decide +kernel
/-- Rows 189432 to 189439. -/
theorem rows127 : run test 189432 8 = true := by decide +kernel

/-- Rows 188416 to 188543 pass. -/
theorem upto0016 : Upto test 188416 128 :=
  Upto.nil (p := test) (a := 188416) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 188416 to 188671 pass. -/
theorem upto0032 : Upto test 188416 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 188416 to 188799 pass. -/
theorem upto0048 : Upto test 188416 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 188416 to 188927 pass. -/
theorem upto0064 : Upto test 188416 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 188416 to 189055 pass. -/
theorem upto0080 : Upto test 188416 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 188416 to 189183 pass. -/
theorem upto0096 : Upto test 188416 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 188416 to 189311 pass. -/
theorem upto0112 : Upto test 188416 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 188416 to 189439 pass. -/
theorem rows : Upto test 188416 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part184

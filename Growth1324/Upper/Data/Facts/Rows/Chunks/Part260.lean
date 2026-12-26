import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Records.Part011
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Blocks.Part011
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part102
import Growth1324.Upper.Data.Rows.Outputs.Part104
import Growth1324.Upper.Data.Rows.Outputs.Part119
import Growth1324.Upper.Data.Rows.Outputs.Part137
import Growth1324.Upper.Data.Rows.Outputs.Part139
import Growth1324.Upper.Data.Rows.Outputs.Part156
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part161
import Growth1324.Upper.Data.Rows.Outputs.Part163
import Growth1324.Upper.Data.Rows.Outputs.Part164

/-! Rows 266240 to 267263 of the row test, window 260 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part260` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part260
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[546,547,561,687,688,800,802,827,828,946,948,961,1006,1008,1039,1040,
    1041,1042,1043],[260],[68,70,85,86,100,103,118,120,125,126,129,130],[8003,8004,8005,8006,8007,8008,8009,8155,8156,
    8157,8158,8159,8160,9338,9341,9342,9344,9345,9348,9349,9351,10702,10703,10704,10705,10706,10707,10708,10709,10717,
    10718,10719,10720,10721,10722,10894,10895,10897,10898,10899,10900,10901,10902,10904,12169,12173,12174,12185,12186,
    12187,12188,12291,12292,12293,12294,12295,12296,12594,12608,12777,12778,12779,12780,12781,12782,12783,12784,12785,
    12786,12787,12788,12789,12790,12791,12792,12793,12794,12795,12796,12797,12798,12799,12800,12801,12802,12803,12804,
    12805,12806,12807,12808,12809,12810,12811,12812,12813,12814,12815,12816,12817,12818,12819,12820,12821,12822,12823,
    12824,12825,12826],[68,85,86,100,103,118,120,130],[582,583,584,626,627,628,629,630,631,632,749,760,761,762,763,
    828,829,833,841,842,843],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 946 (.fork 688 (.fork 561 (.fork 547 (.fork 546 (.one 546 Edges.chunk00546) (.one 547
    Edges.chunk00547)) (.one 561 Edges.chunk00561)) (.fork 687 (.one 687 Edges.chunk00687) (.one 688
    Edges.chunk00688))) (.fork 827 (.fork 802 (.fork 800 (.one 800 Edges.chunk00800) (.one 802 Edges.chunk00802))
    (.one 827 Edges.chunk00827)) (.fork 828 (.one 828 Edges.chunk00828) (.one 946 Edges.chunk00946)))) (.fork 1039
    (.fork 1006 (.fork 961 (.fork 948 (.one 948 Edges.chunk00948) (.one 961 Edges.chunk00961)) (.one 1006
    Edges.chunk01006)) (.fork 1008 (.one 1008 Edges.chunk01008) (.one 1039 Edges.chunk01039))) (.fork 1041
    (.fork 1040 (.one 1040 Edges.chunk01040) (.one 1041 Edges.chunk01041)) (.fork 1042 (.one 1042 Edges.chunk01042)
    (.one 1043 Edges.chunk01043)))))
  gauge := ChunkTree.get (.one 260 Gauges.chunk00260)
  start := ChunkTree.get (.fork 103 (.fork 85 (.fork 70 (.fork 68 (.one 68 OutputStarts.chunk00068) (.one 70
    OutputStarts.chunk00070)) (.one 85 OutputStarts.chunk00085)) (.fork 100 (.fork 86 (.one 86
    OutputStarts.chunk00086) (.one 100 OutputStarts.chunk00100)) (.one 103 OutputStarts.chunk00103))) (.fork 125
    (.fork 120 (.fork 118 (.one 118 OutputStarts.chunk00118) (.one 120 OutputStarts.chunk00120)) (.one 125
    OutputStarts.chunk00125)) (.fork 129 (.fork 126 (.one 126 OutputStarts.chunk00126) (.one 129
    OutputStarts.chunk00129)) (.one 130 OutputStarts.chunk00130))))
  out := ChunkTree.get (.fork 12294 (.fork 10708 (.fork 9338 (.fork 8009 (.fork 8006 (.fork 8004 (.fork 8003
    (.one 8003 Outputs.chunk08003) (.one 8004 Outputs.chunk08004)) (.fork 8005 (.one 8005 Outputs.chunk08005)
    (.one 8006 Outputs.chunk08006))) (.fork 8008 (.fork 8007 (.one 8007 Outputs.chunk08007) (.one 8008
    Outputs.chunk08008)) (.one 8009 Outputs.chunk08009))) (.fork 8158 (.fork 8156 (.fork 8155 (.one 8155
    Outputs.chunk08155) (.one 8156 Outputs.chunk08156)) (.fork 8157 (.one 8157 Outputs.chunk08157) (.one 8158
    Outputs.chunk08158))) (.fork 8160 (.fork 8159 (.one 8159 Outputs.chunk08159) (.one 8160 Outputs.chunk08160))
    (.one 9338 Outputs.chunk09338)))) (.fork 9351 (.fork 9345 (.fork 9342 (.fork 9341 (.one 9341 Outputs.chunk09341)
    (.one 9342 Outputs.chunk09342)) (.fork 9344 (.one 9344 Outputs.chunk09344) (.one 9345 Outputs.chunk09345)))
    (.fork 9349 (.fork 9348 (.one 9348 Outputs.chunk09348) (.one 9349 Outputs.chunk09349)) (.one 9351
    Outputs.chunk09351))) (.fork 10705 (.fork 10703 (.fork 10702 (.one 10702 Outputs.chunk10702) (.one 10703
    Outputs.chunk10703)) (.fork 10704 (.one 10704 Outputs.chunk10704) (.one 10705 Outputs.chunk10705))) (.fork 10707
    (.fork 10706 (.one 10706 Outputs.chunk10706) (.one 10707 Outputs.chunk10707)) (.one 10708 Outputs.chunk10708)))))
    (.fork 10901 (.fork 10722 (.fork 10719 (.fork 10717 (.fork 10709 (.one 10709 Outputs.chunk10709) (.one 10717
    Outputs.chunk10717)) (.fork 10718 (.one 10718 Outputs.chunk10718) (.one 10719 Outputs.chunk10719))) (.fork 10721
    (.fork 10720 (.one 10720 Outputs.chunk10720) (.one 10721 Outputs.chunk10721)) (.one 10722 Outputs.chunk10722)))
    (.fork 10898 (.fork 10895 (.fork 10894 (.one 10894 Outputs.chunk10894) (.one 10895 Outputs.chunk10895))
    (.fork 10897 (.one 10897 Outputs.chunk10897) (.one 10898 Outputs.chunk10898))) (.fork 10900 (.fork 10899
    (.one 10899 Outputs.chunk10899) (.one 10900 Outputs.chunk10900)) (.one 10901 Outputs.chunk10901)))) (.fork 12186
    (.fork 12173 (.fork 10904 (.fork 10902 (.one 10902 Outputs.chunk10902) (.one 10904 Outputs.chunk10904))
    (.fork 12169 (.one 12169 Outputs.chunk12169) (.one 12173 Outputs.chunk12173))) (.fork 12185 (.fork 12174
    (.one 12174 Outputs.chunk12174) (.one 12185 Outputs.chunk12185)) (.one 12186 Outputs.chunk12186))) (.fork 12291
    (.fork 12188 (.fork 12187 (.one 12187 Outputs.chunk12187) (.one 12188 Outputs.chunk12188)) (.one 12291
    Outputs.chunk12291)) (.fork 12293 (.fork 12292 (.one 12292 Outputs.chunk12292) (.one 12293 Outputs.chunk12293))
    (.one 12294 Outputs.chunk12294)))))) (.fork 12799 (.fork 12786 (.fork 12779 (.fork 12608 (.fork 12296
    (.fork 12295 (.one 12295 Outputs.chunk12295) (.one 12296 Outputs.chunk12296)) (.fork 12594 (.one 12594
    Outputs.chunk12594) (.one 12608 Outputs.chunk12608))) (.fork 12778 (.fork 12777 (.one 12777 Outputs.chunk12777)
    (.one 12778 Outputs.chunk12778)) (.one 12779 Outputs.chunk12779))) (.fork 12783 (.fork 12781 (.fork 12780
    (.one 12780 Outputs.chunk12780) (.one 12781 Outputs.chunk12781)) (.fork 12782 (.one 12782 Outputs.chunk12782)
    (.one 12783 Outputs.chunk12783))) (.fork 12785 (.fork 12784 (.one 12784 Outputs.chunk12784) (.one 12785
    Outputs.chunk12785)) (.one 12786 Outputs.chunk12786)))) (.fork 12793 (.fork 12790 (.fork 12788 (.fork 12787
    (.one 12787 Outputs.chunk12787) (.one 12788 Outputs.chunk12788)) (.fork 12789 (.one 12789 Outputs.chunk12789)
    (.one 12790 Outputs.chunk12790))) (.fork 12792 (.fork 12791 (.one 12791 Outputs.chunk12791) (.one 12792
    Outputs.chunk12792)) (.one 12793 Outputs.chunk12793))) (.fork 12796 (.fork 12795 (.fork 12794 (.one 12794
    Outputs.chunk12794) (.one 12795 Outputs.chunk12795)) (.one 12796 Outputs.chunk12796)) (.fork 12798 (.fork 12797
    (.one 12797 Outputs.chunk12797) (.one 12798 Outputs.chunk12798)) (.one 12799 Outputs.chunk12799))))) (.fork 12813
    (.fork 12806 (.fork 12803 (.fork 12801 (.fork 12800 (.one 12800 Outputs.chunk12800) (.one 12801
    Outputs.chunk12801)) (.fork 12802 (.one 12802 Outputs.chunk12802) (.one 12803 Outputs.chunk12803))) (.fork 12805
    (.fork 12804 (.one 12804 Outputs.chunk12804) (.one 12805 Outputs.chunk12805)) (.one 12806 Outputs.chunk12806)))
    (.fork 12810 (.fork 12808 (.fork 12807 (.one 12807 Outputs.chunk12807) (.one 12808 Outputs.chunk12808))
    (.fork 12809 (.one 12809 Outputs.chunk12809) (.one 12810 Outputs.chunk12810))) (.fork 12812 (.fork 12811
    (.one 12811 Outputs.chunk12811) (.one 12812 Outputs.chunk12812)) (.one 12813 Outputs.chunk12813)))) (.fork 12820
    (.fork 12817 (.fork 12815 (.fork 12814 (.one 12814 Outputs.chunk12814) (.one 12815 Outputs.chunk12815))
    (.fork 12816 (.one 12816 Outputs.chunk12816) (.one 12817 Outputs.chunk12817))) (.fork 12819 (.fork 12818
    (.one 12818 Outputs.chunk12818) (.one 12819 Outputs.chunk12819)) (.one 12820 Outputs.chunk12820))) (.fork 12823
    (.fork 12822 (.fork 12821 (.one 12821 Outputs.chunk12821) (.one 12822 Outputs.chunk12822)) (.one 12823
    Outputs.chunk12823)) (.fork 12825 (.fork 12824 (.one 12824 Outputs.chunk12824) (.one 12825 Outputs.chunk12825))
    (.one 12826 Outputs.chunk12826)))))))
  cstart := ChunkTree.get (.fork 100 (.fork 85 (.fork 68 (.one 68 CopyStarts.chunk00068) (.one 85
    CopyStarts.chunk00085)) (.fork 86 (.one 86 CopyStarts.chunk00086) (.one 100 CopyStarts.chunk00100))) (.fork 118
    (.fork 103 (.one 103 CopyStarts.chunk00103) (.one 118 CopyStarts.chunk00118)) (.fork 120 (.one 120
    CopyStarts.chunk00120) (.one 130 CopyStarts.chunk00130))))
  copy := ChunkTree.get (.fork 749 (.fork 628 (.fork 584 (.fork 583 (.fork 582 (.one 582 Copies.chunk00582) (.one 583
    Copies.chunk00583)) (.one 584 Copies.chunk00584)) (.fork 627 (.fork 626 (.one 626 Copies.chunk00626) (.one 627
    Copies.chunk00627)) (.one 628 Copies.chunk00628))) (.fork 631 (.fork 630 (.fork 629 (.one 629 Copies.chunk00629)
    (.one 630 Copies.chunk00630)) (.one 631 Copies.chunk00631)) (.fork 632 (.one 632 Copies.chunk00632) (.one 749
    Copies.chunk00749)))) (.fork 828 (.fork 762 (.fork 761 (.fork 760 (.one 760 Copies.chunk00760) (.one 761
    Copies.chunk00761)) (.one 762 Copies.chunk00762)) (.fork 763 (.one 763 Copies.chunk00763) (.one 828
    Copies.chunk00828))) (.fork 841 (.fork 833 (.fork 829 (.one 829 Copies.chunk00829) (.one 833 Copies.chunk00833))
    (.one 841 Copies.chunk00841)) (.fork 842 (.one 842 Copies.chunk00842) (.one 843 Copies.chunk00843)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 266240 to 266247. -/
theorem rows000 : run test 266240 8 = true := by decide +kernel
/-- Rows 266248 to 266255. -/
theorem rows001 : run test 266248 8 = true := by decide +kernel
/-- Rows 266256 to 266263. -/
theorem rows002 : run test 266256 8 = true := by decide +kernel
/-- Rows 266264 to 266271. -/
theorem rows003 : run test 266264 8 = true := by decide +kernel
/-- Rows 266272 to 266279. -/
theorem rows004 : run test 266272 8 = true := by decide +kernel
/-- Rows 266280 to 266287. -/
theorem rows005 : run test 266280 8 = true := by decide +kernel
/-- Rows 266288 to 266295. -/
theorem rows006 : run test 266288 8 = true := by decide +kernel
/-- Rows 266296 to 266303. -/
theorem rows007 : run test 266296 8 = true := by decide +kernel
/-- Rows 266304 to 266311. -/
theorem rows008 : run test 266304 8 = true := by decide +kernel
/-- Rows 266312 to 266319. -/
theorem rows009 : run test 266312 8 = true := by decide +kernel
/-- Rows 266320 to 266327. -/
theorem rows010 : run test 266320 8 = true := by decide +kernel
/-- Rows 266328 to 266335. -/
theorem rows011 : run test 266328 8 = true := by decide +kernel
/-- Rows 266336 to 266343. -/
theorem rows012 : run test 266336 8 = true := by decide +kernel
/-- Rows 266344 to 266351. -/
theorem rows013 : run test 266344 8 = true := by decide +kernel
/-- Rows 266352 to 266359. -/
theorem rows014 : run test 266352 8 = true := by decide +kernel
/-- Rows 266360 to 266367. -/
theorem rows015 : run test 266360 8 = true := by decide +kernel
/-- Rows 266368 to 266375. -/
theorem rows016 : run test 266368 8 = true := by decide +kernel
/-- Rows 266376 to 266383. -/
theorem rows017 : run test 266376 8 = true := by decide +kernel
/-- Rows 266384 to 266391. -/
theorem rows018 : run test 266384 8 = true := by decide +kernel
/-- Rows 266392 to 266399. -/
theorem rows019 : run test 266392 8 = true := by decide +kernel
/-- Rows 266400 to 266407. -/
theorem rows020 : run test 266400 8 = true := by decide +kernel
/-- Rows 266408 to 266415. -/
theorem rows021 : run test 266408 8 = true := by decide +kernel
/-- Rows 266416 to 266423. -/
theorem rows022 : run test 266416 8 = true := by decide +kernel
/-- Rows 266424 to 266431. -/
theorem rows023 : run test 266424 8 = true := by decide +kernel
/-- Rows 266432 to 266439. -/
theorem rows024 : run test 266432 8 = true := by decide +kernel
/-- Rows 266440 to 266447. -/
theorem rows025 : run test 266440 8 = true := by decide +kernel
/-- Rows 266448 to 266455. -/
theorem rows026 : run test 266448 8 = true := by decide +kernel
/-- Rows 266456 to 266463. -/
theorem rows027 : run test 266456 8 = true := by decide +kernel
/-- Rows 266464 to 266471. -/
theorem rows028 : run test 266464 8 = true := by decide +kernel
/-- Rows 266472 to 266479. -/
theorem rows029 : run test 266472 8 = true := by decide +kernel
/-- Rows 266480 to 266487. -/
theorem rows030 : run test 266480 8 = true := by decide +kernel
/-- Rows 266488 to 266495. -/
theorem rows031 : run test 266488 8 = true := by decide +kernel
/-- Rows 266496 to 266503. -/
theorem rows032 : run test 266496 8 = true := by decide +kernel
/-- Rows 266504 to 266511. -/
theorem rows033 : run test 266504 8 = true := by decide +kernel
/-- Rows 266512 to 266519. -/
theorem rows034 : run test 266512 8 = true := by decide +kernel
/-- Rows 266520 to 266527. -/
theorem rows035 : run test 266520 8 = true := by decide +kernel
/-- Rows 266528 to 266535. -/
theorem rows036 : run test 266528 8 = true := by decide +kernel
/-- Rows 266536 to 266543. -/
theorem rows037 : run test 266536 8 = true := by decide +kernel
/-- Rows 266544 to 266551. -/
theorem rows038 : run test 266544 8 = true := by decide +kernel
/-- Rows 266552 to 266559. -/
theorem rows039 : run test 266552 8 = true := by decide +kernel
/-- Rows 266560 to 266567. -/
theorem rows040 : run test 266560 8 = true := by decide +kernel
/-- Rows 266568 to 266575. -/
theorem rows041 : run test 266568 8 = true := by decide +kernel
/-- Rows 266576 to 266583. -/
theorem rows042 : run test 266576 8 = true := by decide +kernel
/-- Rows 266584 to 266591. -/
theorem rows043 : run test 266584 8 = true := by decide +kernel
/-- Rows 266592 to 266599. -/
theorem rows044 : run test 266592 8 = true := by decide +kernel
/-- Rows 266600 to 266607. -/
theorem rows045 : run test 266600 8 = true := by decide +kernel
/-- Rows 266608 to 266615. -/
theorem rows046 : run test 266608 8 = true := by decide +kernel
/-- Rows 266616 to 266623. -/
theorem rows047 : run test 266616 8 = true := by decide +kernel
/-- Rows 266624 to 266631. -/
theorem rows048 : run test 266624 8 = true := by decide +kernel
/-- Rows 266632 to 266639. -/
theorem rows049 : run test 266632 8 = true := by decide +kernel
/-- Rows 266640 to 266647. -/
theorem rows050 : run test 266640 8 = true := by decide +kernel
/-- Rows 266648 to 266655. -/
theorem rows051 : run test 266648 8 = true := by decide +kernel
/-- Rows 266656 to 266663. -/
theorem rows052 : run test 266656 8 = true := by decide +kernel
/-- Rows 266664 to 266671. -/
theorem rows053 : run test 266664 8 = true := by decide +kernel
/-- Rows 266672 to 266679. -/
theorem rows054 : run test 266672 8 = true := by decide +kernel
/-- Rows 266680 to 266687. -/
theorem rows055 : run test 266680 8 = true := by decide +kernel
/-- Rows 266688 to 266695. -/
theorem rows056 : run test 266688 8 = true := by decide +kernel
/-- Rows 266696 to 266703. -/
theorem rows057 : run test 266696 8 = true := by decide +kernel
/-- Rows 266704 to 266711. -/
theorem rows058 : run test 266704 8 = true := by decide +kernel
/-- Rows 266712 to 266719. -/
theorem rows059 : run test 266712 8 = true := by decide +kernel
/-- Rows 266720 to 266727. -/
theorem rows060 : run test 266720 8 = true := by decide +kernel
/-- Rows 266728 to 266735. -/
theorem rows061 : run test 266728 8 = true := by decide +kernel
/-- Rows 266736 to 266743. -/
theorem rows062 : run test 266736 8 = true := by decide +kernel
/-- Rows 266744 to 266751. -/
theorem rows063 : run test 266744 8 = true := by decide +kernel
/-- Rows 266752 to 266759. -/
theorem rows064 : run test 266752 8 = true := by decide +kernel
/-- Rows 266760 to 266767. -/
theorem rows065 : run test 266760 8 = true := by decide +kernel
/-- Rows 266768 to 266775. -/
theorem rows066 : run test 266768 8 = true := by decide +kernel
/-- Rows 266776 to 266783. -/
theorem rows067 : run test 266776 8 = true := by decide +kernel
/-- Rows 266784 to 266791. -/
theorem rows068 : run test 266784 8 = true := by decide +kernel
/-- Rows 266792 to 266799. -/
theorem rows069 : run test 266792 8 = true := by decide +kernel
/-- Rows 266800 to 266807. -/
theorem rows070 : run test 266800 8 = true := by decide +kernel
/-- Rows 266808 to 266815. -/
theorem rows071 : run test 266808 8 = true := by decide +kernel
/-- Rows 266816 to 266823. -/
theorem rows072 : run test 266816 8 = true := by decide +kernel
/-- Rows 266824 to 266831. -/
theorem rows073 : run test 266824 8 = true := by decide +kernel
/-- Rows 266832 to 266839. -/
theorem rows074 : run test 266832 8 = true := by decide +kernel
/-- Rows 266840 to 266847. -/
theorem rows075 : run test 266840 8 = true := by decide +kernel
/-- Rows 266848 to 266855. -/
theorem rows076 : run test 266848 8 = true := by decide +kernel
/-- Rows 266856 to 266863. -/
theorem rows077 : run test 266856 8 = true := by decide +kernel
/-- Rows 266864 to 266871. -/
theorem rows078 : run test 266864 8 = true := by decide +kernel
/-- Rows 266872 to 266879. -/
theorem rows079 : run test 266872 8 = true := by decide +kernel
/-- Rows 266880 to 266887. -/
theorem rows080 : run test 266880 8 = true := by decide +kernel
/-- Rows 266888 to 266895. -/
theorem rows081 : run test 266888 8 = true := by decide +kernel
/-- Rows 266896 to 266903. -/
theorem rows082 : run test 266896 8 = true := by decide +kernel
/-- Rows 266904 to 266911. -/
theorem rows083 : run test 266904 8 = true := by decide +kernel
/-- Rows 266912 to 266919. -/
theorem rows084 : run test 266912 8 = true := by decide +kernel
/-- Rows 266920 to 266927. -/
theorem rows085 : run test 266920 8 = true := by decide +kernel
/-- Rows 266928 to 266935. -/
theorem rows086 : run test 266928 8 = true := by decide +kernel
/-- Rows 266936 to 266943. -/
theorem rows087 : run test 266936 8 = true := by decide +kernel
/-- Rows 266944 to 266951. -/
theorem rows088 : run test 266944 8 = true := by decide +kernel
/-- Rows 266952 to 266959. -/
theorem rows089 : run test 266952 8 = true := by decide +kernel
/-- Rows 266960 to 266967. -/
theorem rows090 : run test 266960 8 = true := by decide +kernel
/-- Rows 266968 to 266975. -/
theorem rows091 : run test 266968 8 = true := by decide +kernel
/-- Rows 266976 to 266983. -/
theorem rows092 : run test 266976 8 = true := by decide +kernel
/-- Rows 266984 to 266991. -/
theorem rows093 : run test 266984 8 = true := by decide +kernel
/-- Rows 266992 to 266999. -/
theorem rows094 : run test 266992 8 = true := by decide +kernel
/-- Rows 267000 to 267007. -/
theorem rows095 : run test 267000 8 = true := by decide +kernel
/-- Rows 267008 to 267015. -/
theorem rows096 : run test 267008 8 = true := by decide +kernel
/-- Rows 267016 to 267023. -/
theorem rows097 : run test 267016 8 = true := by decide +kernel
/-- Rows 267024 to 267031. -/
theorem rows098 : run test 267024 8 = true := by decide +kernel
/-- Rows 267032 to 267039. -/
theorem rows099 : run test 267032 8 = true := by decide +kernel
/-- Rows 267040 to 267047. -/
theorem rows100 : run test 267040 8 = true := by decide +kernel
/-- Rows 267048 to 267055. -/
theorem rows101 : run test 267048 8 = true := by decide +kernel
/-- Rows 267056 to 267063. -/
theorem rows102 : run test 267056 8 = true := by decide +kernel
/-- Rows 267064 to 267071. -/
theorem rows103 : run test 267064 8 = true := by decide +kernel
/-- Rows 267072 to 267079. -/
theorem rows104 : run test 267072 8 = true := by decide +kernel
/-- Rows 267080 to 267087. -/
theorem rows105 : run test 267080 8 = true := by decide +kernel
/-- Rows 267088 to 267095. -/
theorem rows106 : run test 267088 8 = true := by decide +kernel
/-- Rows 267096 to 267103. -/
theorem rows107 : run test 267096 8 = true := by decide +kernel
/-- Rows 267104 to 267111. -/
theorem rows108 : run test 267104 8 = true := by decide +kernel
/-- Rows 267112 to 267119. -/
theorem rows109 : run test 267112 8 = true := by decide +kernel
/-- Rows 267120 to 267127. -/
theorem rows110 : run test 267120 8 = true := by decide +kernel
/-- Rows 267128 to 267135. -/
theorem rows111 : run test 267128 8 = true := by decide +kernel
/-- Rows 267136 to 267143. -/
theorem rows112 : run test 267136 8 = true := by decide +kernel
/-- Rows 267144 to 267151. -/
theorem rows113 : run test 267144 8 = true := by decide +kernel
/-- Rows 267152 to 267159. -/
theorem rows114 : run test 267152 8 = true := by decide +kernel
/-- Rows 267160 to 267167. -/
theorem rows115 : run test 267160 8 = true := by decide +kernel
/-- Rows 267168 to 267175. -/
theorem rows116 : run test 267168 8 = true := by decide +kernel
/-- Rows 267176 to 267183. -/
theorem rows117 : run test 267176 8 = true := by decide +kernel
/-- Rows 267184 to 267191. -/
theorem rows118 : run test 267184 8 = true := by decide +kernel
/-- Rows 267192 to 267199. -/
theorem rows119 : run test 267192 8 = true := by decide +kernel
/-- Rows 267200 to 267207. -/
theorem rows120 : run test 267200 8 = true := by decide +kernel
/-- Rows 267208 to 267215. -/
theorem rows121 : run test 267208 8 = true := by decide +kernel
/-- Rows 267216 to 267223. -/
theorem rows122 : run test 267216 8 = true := by decide +kernel
/-- Rows 267224 to 267231. -/
theorem rows123 : run test 267224 8 = true := by decide +kernel
/-- Rows 267232 to 267239. -/
theorem rows124 : run test 267232 8 = true := by decide +kernel
/-- Rows 267240 to 267247. -/
theorem rows125 : run test 267240 8 = true := by decide +kernel
/-- Rows 267248 to 267255. -/
theorem rows126 : run test 267248 8 = true := by decide +kernel
/-- Rows 267256 to 267263. -/
theorem rows127 : run test 267256 8 = true := by decide +kernel

/-- Rows 266240 to 266367 pass. -/
theorem upto0016 : Upto test 266240 128 :=
  Upto.nil (p := test) (a := 266240) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 266240 to 266495 pass. -/
theorem upto0032 : Upto test 266240 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 266240 to 266623 pass. -/
theorem upto0048 : Upto test 266240 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 266240 to 266751 pass. -/
theorem upto0064 : Upto test 266240 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 266240 to 266879 pass. -/
theorem upto0080 : Upto test 266240 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 266240 to 267007 pass. -/
theorem upto0096 : Upto test 266240 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 266240 to 267135 pass. -/
theorem upto0112 : Upto test 266240 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 266240 to 267263 pass. -/
theorem rows : Upto test 266240 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part260

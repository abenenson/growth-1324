import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part000
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part023
import Growth1324.Upper.Data.Rows.Outputs.Part024
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part035
import Growth1324.Upper.Data.Rows.Outputs.Part036

/-! Rows 54272 to 55295 of the row test, window 53 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part053` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part053
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[3,4,56,58,62,63,64,211,212,213,214,215],[53],[0,7,8,26,27],[127,128,
    129,130,131,132,135,136,137,138,139,140,141,142,143,144,1800,1801,1802,1803,1804,1805,1806,1807,1808,1809,1810,
    1811,1812,1813,1814,1815,1816,1817,1818,1862,1863,1864,1865,1866,1867,1868,1869,1870,1871,1872,1873,1997,1998,
    1999,2000,2001,2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,2020,
    2021,2022,2023,2024,2025,2026,2027,2028,2029,2030,2031,2032,2033,2034,2035,2036,2037,2038,2039,2040,2041,2042,
    2043,2044,2045,2046,2047,2048,2049,2050,2051,2052,2053,2054,2055,2056,2057,2058,2059,2060,2061,2062,2063,2064,
    2065,2066,2067,2068,2069,2070,2071,2797,2798,2799,2800,2801,2802,2803,2804,2805,2806,2807,2808,2809,2810,2811,
    2812,2813],[0,7,8,26,27],[66,67,68,69,70,71,72,73,199,200,211,212,213,214,215,216,217,218,220],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 63 (.fork 56 (.fork 4 (.fork 3 (.one 3 Edges.chunk00003) (.one 4 Edges.chunk00004))
    (.one 56 Edges.chunk00056)) (.fork 62 (.fork 58 (.one 58 Edges.chunk00058) (.one 62 Edges.chunk00062)) (.one 63
    Edges.chunk00063))) (.fork 212 (.fork 211 (.fork 64 (.one 64 Edges.chunk00064) (.one 211 Edges.chunk00211))
    (.one 212 Edges.chunk00212)) (.fork 214 (.fork 213 (.one 213 Edges.chunk00213) (.one 214 Edges.chunk00214))
    (.one 215 Edges.chunk00215))))
  gauge := ChunkTree.get (.one 53 Gauges.chunk00053)
  start := ChunkTree.get (.fork 8 (.fork 7 (.fork 0 (.one 0 OutputStarts.chunk00000) (.one 7
    OutputStarts.chunk00007)) (.one 8 OutputStarts.chunk00008)) (.fork 26 (.one 26 OutputStarts.chunk00026) (.one 27
    OutputStarts.chunk00027)))
  out := ChunkTree.get (.fork 2019 (.fork 1818 (.fork 1801 (.fork 137 (.fork 131 (.fork 129 (.fork 128 (.fork 127
    (.one 127 Outputs.chunk00127) (.one 128 Outputs.chunk00128)) (.one 129 Outputs.chunk00129)) (.fork 130 (.one 130
    Outputs.chunk00130) (.one 131 Outputs.chunk00131))) (.fork 135 (.fork 132 (.one 132 Outputs.chunk00132) (.one 135
    Outputs.chunk00135)) (.fork 136 (.one 136 Outputs.chunk00136) (.one 137 Outputs.chunk00137)))) (.fork 142
    (.fork 140 (.fork 139 (.fork 138 (.one 138 Outputs.chunk00138) (.one 139 Outputs.chunk00139)) (.one 140
    Outputs.chunk00140)) (.fork 141 (.one 141 Outputs.chunk00141) (.one 142 Outputs.chunk00142))) (.fork 144
    (.fork 143 (.one 143 Outputs.chunk00143) (.one 144 Outputs.chunk00144)) (.fork 1800 (.one 1800
    Outputs.chunk01800) (.one 1801 Outputs.chunk01801))))) (.fork 1810 (.fork 1806 (.fork 1804 (.fork 1803
    (.fork 1802 (.one 1802 Outputs.chunk01802) (.one 1803 Outputs.chunk01803)) (.one 1804 Outputs.chunk01804))
    (.fork 1805 (.one 1805 Outputs.chunk01805) (.one 1806 Outputs.chunk01806))) (.fork 1808 (.fork 1807 (.one 1807
    Outputs.chunk01807) (.one 1808 Outputs.chunk01808)) (.fork 1809 (.one 1809 Outputs.chunk01809) (.one 1810
    Outputs.chunk01810)))) (.fork 1814 (.fork 1812 (.fork 1811 (.one 1811 Outputs.chunk01811) (.one 1812
    Outputs.chunk01812)) (.fork 1813 (.one 1813 Outputs.chunk01813) (.one 1814 Outputs.chunk01814))) (.fork 1816
    (.fork 1815 (.one 1815 Outputs.chunk01815) (.one 1816 Outputs.chunk01816)) (.fork 1817 (.one 1817
    Outputs.chunk01817) (.one 1818 Outputs.chunk01818)))))) (.fork 2002 (.fork 1870 (.fork 1866 (.fork 1864
    (.fork 1863 (.fork 1862 (.one 1862 Outputs.chunk01862) (.one 1863 Outputs.chunk01863)) (.one 1864
    Outputs.chunk01864)) (.fork 1865 (.one 1865 Outputs.chunk01865) (.one 1866 Outputs.chunk01866))) (.fork 1868
    (.fork 1867 (.one 1867 Outputs.chunk01867) (.one 1868 Outputs.chunk01868)) (.fork 1869 (.one 1869
    Outputs.chunk01869) (.one 1870 Outputs.chunk01870)))) (.fork 1998 (.fork 1873 (.fork 1872 (.fork 1871 (.one 1871
    Outputs.chunk01871) (.one 1872 Outputs.chunk01872)) (.one 1873 Outputs.chunk01873)) (.fork 1997 (.one 1997
    Outputs.chunk01997) (.one 1998 Outputs.chunk01998))) (.fork 2000 (.fork 1999 (.one 1999 Outputs.chunk01999)
    (.one 2000 Outputs.chunk02000)) (.fork 2001 (.one 2001 Outputs.chunk02001) (.one 2002 Outputs.chunk02002)))))
    (.fork 2011 (.fork 2007 (.fork 2005 (.fork 2004 (.fork 2003 (.one 2003 Outputs.chunk02003) (.one 2004
    Outputs.chunk02004)) (.one 2005 Outputs.chunk02005)) (.fork 2006 (.one 2006 Outputs.chunk02006) (.one 2007
    Outputs.chunk02007))) (.fork 2009 (.fork 2008 (.one 2008 Outputs.chunk02008) (.one 2009 Outputs.chunk02009))
    (.fork 2010 (.one 2010 Outputs.chunk02010) (.one 2011 Outputs.chunk02011)))) (.fork 2015 (.fork 2013 (.fork 2012
    (.one 2012 Outputs.chunk02012) (.one 2013 Outputs.chunk02013)) (.fork 2014 (.one 2014 Outputs.chunk02014)
    (.one 2015 Outputs.chunk02015))) (.fork 2017 (.fork 2016 (.one 2016 Outputs.chunk02016) (.one 2017
    Outputs.chunk02017)) (.fork 2018 (.one 2018 Outputs.chunk02018) (.one 2019 Outputs.chunk02019))))))) (.fork 2054
    (.fork 2037 (.fork 2028 (.fork 2024 (.fork 2022 (.fork 2021 (.fork 2020 (.one 2020 Outputs.chunk02020) (.one 2021
    Outputs.chunk02021)) (.one 2022 Outputs.chunk02022)) (.fork 2023 (.one 2023 Outputs.chunk02023) (.one 2024
    Outputs.chunk02024))) (.fork 2026 (.fork 2025 (.one 2025 Outputs.chunk02025) (.one 2026 Outputs.chunk02026))
    (.fork 2027 (.one 2027 Outputs.chunk02027) (.one 2028 Outputs.chunk02028)))) (.fork 2033 (.fork 2031 (.fork 2030
    (.fork 2029 (.one 2029 Outputs.chunk02029) (.one 2030 Outputs.chunk02030)) (.one 2031 Outputs.chunk02031))
    (.fork 2032 (.one 2032 Outputs.chunk02032) (.one 2033 Outputs.chunk02033))) (.fork 2035 (.fork 2034 (.one 2034
    Outputs.chunk02034) (.one 2035 Outputs.chunk02035)) (.fork 2036 (.one 2036 Outputs.chunk02036) (.one 2037
    Outputs.chunk02037))))) (.fork 2046 (.fork 2042 (.fork 2040 (.fork 2039 (.fork 2038 (.one 2038
    Outputs.chunk02038) (.one 2039 Outputs.chunk02039)) (.one 2040 Outputs.chunk02040)) (.fork 2041 (.one 2041
    Outputs.chunk02041) (.one 2042 Outputs.chunk02042))) (.fork 2044 (.fork 2043 (.one 2043 Outputs.chunk02043)
    (.one 2044 Outputs.chunk02044)) (.fork 2045 (.one 2045 Outputs.chunk02045) (.one 2046 Outputs.chunk02046))))
    (.fork 2050 (.fork 2048 (.fork 2047 (.one 2047 Outputs.chunk02047) (.one 2048 Outputs.chunk02048)) (.fork 2049
    (.one 2049 Outputs.chunk02049) (.one 2050 Outputs.chunk02050))) (.fork 2052 (.fork 2051 (.one 2051
    Outputs.chunk02051) (.one 2052 Outputs.chunk02052)) (.fork 2053 (.one 2053 Outputs.chunk02053) (.one 2054
    Outputs.chunk02054)))))) (.fork 2071 (.fork 2063 (.fork 2059 (.fork 2057 (.fork 2056 (.fork 2055 (.one 2055
    Outputs.chunk02055) (.one 2056 Outputs.chunk02056)) (.one 2057 Outputs.chunk02057)) (.fork 2058 (.one 2058
    Outputs.chunk02058) (.one 2059 Outputs.chunk02059))) (.fork 2061 (.fork 2060 (.one 2060 Outputs.chunk02060)
    (.one 2061 Outputs.chunk02061)) (.fork 2062 (.one 2062 Outputs.chunk02062) (.one 2063 Outputs.chunk02063))))
    (.fork 2067 (.fork 2065 (.fork 2064 (.one 2064 Outputs.chunk02064) (.one 2065 Outputs.chunk02065)) (.fork 2066
    (.one 2066 Outputs.chunk02066) (.one 2067 Outputs.chunk02067))) (.fork 2069 (.fork 2068 (.one 2068
    Outputs.chunk02068) (.one 2069 Outputs.chunk02069)) (.fork 2070 (.one 2070 Outputs.chunk02070) (.one 2071
    Outputs.chunk02071))))) (.fork 2805 (.fork 2801 (.fork 2799 (.fork 2798 (.fork 2797 (.one 2797
    Outputs.chunk02797) (.one 2798 Outputs.chunk02798)) (.one 2799 Outputs.chunk02799)) (.fork 2800 (.one 2800
    Outputs.chunk02800) (.one 2801 Outputs.chunk02801))) (.fork 2803 (.fork 2802 (.one 2802 Outputs.chunk02802)
    (.one 2803 Outputs.chunk02803)) (.fork 2804 (.one 2804 Outputs.chunk02804) (.one 2805 Outputs.chunk02805))))
    (.fork 2809 (.fork 2807 (.fork 2806 (.one 2806 Outputs.chunk02806) (.one 2807 Outputs.chunk02807)) (.fork 2808
    (.one 2808 Outputs.chunk02808) (.one 2809 Outputs.chunk02809))) (.fork 2811 (.fork 2810 (.one 2810
    Outputs.chunk02810) (.one 2811 Outputs.chunk02811)) (.fork 2812 (.one 2812 Outputs.chunk02812) (.one 2813
    Outputs.chunk02813))))))))
  cstart := ChunkTree.get (.fork 8 (.fork 7 (.fork 0 (.one 0 CopyStarts.chunk00000) (.one 7 CopyStarts.chunk00007))
    (.one 8 CopyStarts.chunk00008)) (.fork 26 (.one 26 CopyStarts.chunk00026) (.one 27 CopyStarts.chunk00027)))
  copy := ChunkTree.get (.fork 200 (.fork 70 (.fork 68 (.fork 67 (.fork 66 (.one 66 Copies.chunk00066) (.one 67
    Copies.chunk00067)) (.one 68 Copies.chunk00068)) (.fork 69 (.one 69 Copies.chunk00069) (.one 70
    Copies.chunk00070))) (.fork 73 (.fork 72 (.fork 71 (.one 71 Copies.chunk00071) (.one 72 Copies.chunk00072))
    (.one 73 Copies.chunk00073)) (.fork 199 (.one 199 Copies.chunk00199) (.one 200 Copies.chunk00200)))) (.fork 215
    (.fork 213 (.fork 212 (.fork 211 (.one 211 Copies.chunk00211) (.one 212 Copies.chunk00212)) (.one 213
    Copies.chunk00213)) (.fork 214 (.one 214 Copies.chunk00214) (.one 215 Copies.chunk00215))) (.fork 217 (.fork 216
    (.one 216 Copies.chunk00216) (.one 217 Copies.chunk00217)) (.fork 218 (.one 218 Copies.chunk00218) (.one 220
    Copies.chunk00220)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 54272 to 54279. -/
theorem rows000 : run test 54272 8 = true := by decide +kernel
/-- Rows 54280 to 54287. -/
theorem rows001 : run test 54280 8 = true := by decide +kernel
/-- Rows 54288 to 54295. -/
theorem rows002 : run test 54288 8 = true := by decide +kernel
/-- Rows 54296 to 54303. -/
theorem rows003 : run test 54296 8 = true := by decide +kernel
/-- Rows 54304 to 54311. -/
theorem rows004 : run test 54304 8 = true := by decide +kernel
/-- Rows 54312 to 54319. -/
theorem rows005 : run test 54312 8 = true := by decide +kernel
/-- Rows 54320 to 54327. -/
theorem rows006 : run test 54320 8 = true := by decide +kernel
/-- Rows 54328 to 54335. -/
theorem rows007 : run test 54328 8 = true := by decide +kernel
/-- Rows 54336 to 54343. -/
theorem rows008 : run test 54336 8 = true := by decide +kernel
/-- Rows 54344 to 54351. -/
theorem rows009 : run test 54344 8 = true := by decide +kernel
/-- Rows 54352 to 54359. -/
theorem rows010 : run test 54352 8 = true := by decide +kernel
/-- Rows 54360 to 54367. -/
theorem rows011 : run test 54360 8 = true := by decide +kernel
/-- Rows 54368 to 54375. -/
theorem rows012 : run test 54368 8 = true := by decide +kernel
/-- Rows 54376 to 54383. -/
theorem rows013 : run test 54376 8 = true := by decide +kernel
/-- Rows 54384 to 54391. -/
theorem rows014 : run test 54384 8 = true := by decide +kernel
/-- Rows 54392 to 54399. -/
theorem rows015 : run test 54392 8 = true := by decide +kernel
/-- Rows 54400 to 54407. -/
theorem rows016 : run test 54400 8 = true := by decide +kernel
/-- Rows 54408 to 54415. -/
theorem rows017 : run test 54408 8 = true := by decide +kernel
/-- Rows 54416 to 54423. -/
theorem rows018 : run test 54416 8 = true := by decide +kernel
/-- Rows 54424 to 54431. -/
theorem rows019 : run test 54424 8 = true := by decide +kernel
/-- Rows 54432 to 54439. -/
theorem rows020 : run test 54432 8 = true := by decide +kernel
/-- Rows 54440 to 54447. -/
theorem rows021 : run test 54440 8 = true := by decide +kernel
/-- Rows 54448 to 54455. -/
theorem rows022 : run test 54448 8 = true := by decide +kernel
/-- Rows 54456 to 54463. -/
theorem rows023 : run test 54456 8 = true := by decide +kernel
/-- Rows 54464 to 54471. -/
theorem rows024 : run test 54464 8 = true := by decide +kernel
/-- Rows 54472 to 54479. -/
theorem rows025 : run test 54472 8 = true := by decide +kernel
/-- Rows 54480 to 54487. -/
theorem rows026 : run test 54480 8 = true := by decide +kernel
/-- Rows 54488 to 54495. -/
theorem rows027 : run test 54488 8 = true := by decide +kernel
/-- Rows 54496 to 54503. -/
theorem rows028 : run test 54496 8 = true := by decide +kernel
/-- Rows 54504 to 54511. -/
theorem rows029 : run test 54504 8 = true := by decide +kernel
/-- Rows 54512 to 54519. -/
theorem rows030 : run test 54512 8 = true := by decide +kernel
/-- Rows 54520 to 54527. -/
theorem rows031 : run test 54520 8 = true := by decide +kernel
/-- Rows 54528 to 54535. -/
theorem rows032 : run test 54528 8 = true := by decide +kernel
/-- Rows 54536 to 54543. -/
theorem rows033 : run test 54536 8 = true := by decide +kernel
/-- Rows 54544 to 54551. -/
theorem rows034 : run test 54544 8 = true := by decide +kernel
/-- Rows 54552 to 54559. -/
theorem rows035 : run test 54552 8 = true := by decide +kernel
/-- Rows 54560 to 54567. -/
theorem rows036 : run test 54560 8 = true := by decide +kernel
/-- Rows 54568 to 54575. -/
theorem rows037 : run test 54568 8 = true := by decide +kernel
/-- Rows 54576 to 54583. -/
theorem rows038 : run test 54576 8 = true := by decide +kernel
/-- Rows 54584 to 54591. -/
theorem rows039 : run test 54584 8 = true := by decide +kernel
/-- Rows 54592 to 54599. -/
theorem rows040 : run test 54592 8 = true := by decide +kernel
/-- Rows 54600 to 54607. -/
theorem rows041 : run test 54600 8 = true := by decide +kernel
/-- Rows 54608 to 54615. -/
theorem rows042 : run test 54608 8 = true := by decide +kernel
/-- Rows 54616 to 54623. -/
theorem rows043 : run test 54616 8 = true := by decide +kernel
/-- Rows 54624 to 54631. -/
theorem rows044 : run test 54624 8 = true := by decide +kernel
/-- Rows 54632 to 54639. -/
theorem rows045 : run test 54632 8 = true := by decide +kernel
/-- Rows 54640 to 54647. -/
theorem rows046 : run test 54640 8 = true := by decide +kernel
/-- Rows 54648 to 54655. -/
theorem rows047 : run test 54648 8 = true := by decide +kernel
/-- Rows 54656 to 54663. -/
theorem rows048 : run test 54656 8 = true := by decide +kernel
/-- Rows 54664 to 54671. -/
theorem rows049 : run test 54664 8 = true := by decide +kernel
/-- Rows 54672 to 54679. -/
theorem rows050 : run test 54672 8 = true := by decide +kernel
/-- Rows 54680 to 54687. -/
theorem rows051 : run test 54680 8 = true := by decide +kernel
/-- Rows 54688 to 54695. -/
theorem rows052 : run test 54688 8 = true := by decide +kernel
/-- Rows 54696 to 54703. -/
theorem rows053 : run test 54696 8 = true := by decide +kernel
/-- Rows 54704 to 54711. -/
theorem rows054 : run test 54704 8 = true := by decide +kernel
/-- Rows 54712 to 54719. -/
theorem rows055 : run test 54712 8 = true := by decide +kernel
/-- Rows 54720 to 54727. -/
theorem rows056 : run test 54720 8 = true := by decide +kernel
/-- Rows 54728 to 54735. -/
theorem rows057 : run test 54728 8 = true := by decide +kernel
/-- Rows 54736 to 54743. -/
theorem rows058 : run test 54736 8 = true := by decide +kernel
/-- Rows 54744 to 54751. -/
theorem rows059 : run test 54744 8 = true := by decide +kernel
/-- Rows 54752 to 54759. -/
theorem rows060 : run test 54752 8 = true := by decide +kernel
/-- Rows 54760 to 54767. -/
theorem rows061 : run test 54760 8 = true := by decide +kernel
/-- Rows 54768 to 54775. -/
theorem rows062 : run test 54768 8 = true := by decide +kernel
/-- Rows 54776 to 54783. -/
theorem rows063 : run test 54776 8 = true := by decide +kernel
/-- Rows 54784 to 54791. -/
theorem rows064 : run test 54784 8 = true := by decide +kernel
/-- Rows 54792 to 54799. -/
theorem rows065 : run test 54792 8 = true := by decide +kernel
/-- Rows 54800 to 54807. -/
theorem rows066 : run test 54800 8 = true := by decide +kernel
/-- Rows 54808 to 54815. -/
theorem rows067 : run test 54808 8 = true := by decide +kernel
/-- Rows 54816 to 54823. -/
theorem rows068 : run test 54816 8 = true := by decide +kernel
/-- Rows 54824 to 54831. -/
theorem rows069 : run test 54824 8 = true := by decide +kernel
/-- Rows 54832 to 54839. -/
theorem rows070 : run test 54832 8 = true := by decide +kernel
/-- Rows 54840 to 54847. -/
theorem rows071 : run test 54840 8 = true := by decide +kernel
/-- Rows 54848 to 54855. -/
theorem rows072 : run test 54848 8 = true := by decide +kernel
/-- Rows 54856 to 54863. -/
theorem rows073 : run test 54856 8 = true := by decide +kernel
/-- Rows 54864 to 54871. -/
theorem rows074 : run test 54864 8 = true := by decide +kernel
/-- Rows 54872 to 54879. -/
theorem rows075 : run test 54872 8 = true := by decide +kernel
/-- Rows 54880 to 54887. -/
theorem rows076 : run test 54880 8 = true := by decide +kernel
/-- Rows 54888 to 54895. -/
theorem rows077 : run test 54888 8 = true := by decide +kernel
/-- Rows 54896 to 54903. -/
theorem rows078 : run test 54896 8 = true := by decide +kernel
/-- Rows 54904 to 54911. -/
theorem rows079 : run test 54904 8 = true := by decide +kernel
/-- Rows 54912 to 54919. -/
theorem rows080 : run test 54912 8 = true := by decide +kernel
/-- Rows 54920 to 54927. -/
theorem rows081 : run test 54920 8 = true := by decide +kernel
/-- Rows 54928 to 54935. -/
theorem rows082 : run test 54928 8 = true := by decide +kernel
/-- Rows 54936 to 54943. -/
theorem rows083 : run test 54936 8 = true := by decide +kernel
/-- Rows 54944 to 54951. -/
theorem rows084 : run test 54944 8 = true := by decide +kernel
/-- Rows 54952 to 54959. -/
theorem rows085 : run test 54952 8 = true := by decide +kernel
/-- Rows 54960 to 54967. -/
theorem rows086 : run test 54960 8 = true := by decide +kernel
/-- Rows 54968 to 54975. -/
theorem rows087 : run test 54968 8 = true := by decide +kernel
/-- Rows 54976 to 54983. -/
theorem rows088 : run test 54976 8 = true := by decide +kernel
/-- Rows 54984 to 54991. -/
theorem rows089 : run test 54984 8 = true := by decide +kernel
/-- Rows 54992 to 54999. -/
theorem rows090 : run test 54992 8 = true := by decide +kernel
/-- Rows 55000 to 55007. -/
theorem rows091 : run test 55000 8 = true := by decide +kernel
/-- Rows 55008 to 55015. -/
theorem rows092 : run test 55008 8 = true := by decide +kernel
/-- Rows 55016 to 55023. -/
theorem rows093 : run test 55016 8 = true := by decide +kernel
/-- Rows 55024 to 55031. -/
theorem rows094 : run test 55024 8 = true := by decide +kernel
/-- Rows 55032 to 55039. -/
theorem rows095 : run test 55032 8 = true := by decide +kernel
/-- Rows 55040 to 55047. -/
theorem rows096 : run test 55040 8 = true := by decide +kernel
/-- Rows 55048 to 55055. -/
theorem rows097 : run test 55048 8 = true := by decide +kernel
/-- Rows 55056 to 55063. -/
theorem rows098 : run test 55056 8 = true := by decide +kernel
/-- Rows 55064 to 55071. -/
theorem rows099 : run test 55064 8 = true := by decide +kernel
/-- Rows 55072 to 55079. -/
theorem rows100 : run test 55072 8 = true := by decide +kernel
/-- Rows 55080 to 55087. -/
theorem rows101 : run test 55080 8 = true := by decide +kernel
/-- Rows 55088 to 55095. -/
theorem rows102 : run test 55088 8 = true := by decide +kernel
/-- Rows 55096 to 55103. -/
theorem rows103 : run test 55096 8 = true := by decide +kernel
/-- Rows 55104 to 55111. -/
theorem rows104 : run test 55104 8 = true := by decide +kernel
/-- Rows 55112 to 55119. -/
theorem rows105 : run test 55112 8 = true := by decide +kernel
/-- Rows 55120 to 55127. -/
theorem rows106 : run test 55120 8 = true := by decide +kernel
/-- Rows 55128 to 55135. -/
theorem rows107 : run test 55128 8 = true := by decide +kernel
/-- Rows 55136 to 55143. -/
theorem rows108 : run test 55136 8 = true := by decide +kernel
/-- Rows 55144 to 55151. -/
theorem rows109 : run test 55144 8 = true := by decide +kernel
/-- Rows 55152 to 55159. -/
theorem rows110 : run test 55152 8 = true := by decide +kernel
/-- Rows 55160 to 55167. -/
theorem rows111 : run test 55160 8 = true := by decide +kernel
/-- Rows 55168 to 55175. -/
theorem rows112 : run test 55168 8 = true := by decide +kernel
/-- Rows 55176 to 55183. -/
theorem rows113 : run test 55176 8 = true := by decide +kernel
/-- Rows 55184 to 55191. -/
theorem rows114 : run test 55184 8 = true := by decide +kernel
/-- Rows 55192 to 55199. -/
theorem rows115 : run test 55192 8 = true := by decide +kernel
/-- Rows 55200 to 55207. -/
theorem rows116 : run test 55200 8 = true := by decide +kernel
/-- Rows 55208 to 55215. -/
theorem rows117 : run test 55208 8 = true := by decide +kernel
/-- Rows 55216 to 55223. -/
theorem rows118 : run test 55216 8 = true := by decide +kernel
/-- Rows 55224 to 55231. -/
theorem rows119 : run test 55224 8 = true := by decide +kernel
/-- Rows 55232 to 55239. -/
theorem rows120 : run test 55232 8 = true := by decide +kernel
/-- Rows 55240 to 55247. -/
theorem rows121 : run test 55240 8 = true := by decide +kernel
/-- Rows 55248 to 55255. -/
theorem rows122 : run test 55248 8 = true := by decide +kernel
/-- Rows 55256 to 55263. -/
theorem rows123 : run test 55256 8 = true := by decide +kernel
/-- Rows 55264 to 55271. -/
theorem rows124 : run test 55264 8 = true := by decide +kernel
/-- Rows 55272 to 55279. -/
theorem rows125 : run test 55272 8 = true := by decide +kernel
/-- Rows 55280 to 55287. -/
theorem rows126 : run test 55280 8 = true := by decide +kernel
/-- Rows 55288 to 55295. -/
theorem rows127 : run test 55288 8 = true := by decide +kernel

/-- Rows 54272 to 54399 pass. -/
theorem upto0016 : Upto test 54272 128 :=
  Upto.nil (p := test) (a := 54272) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 54272 to 54527 pass. -/
theorem upto0032 : Upto test 54272 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 54272 to 54655 pass. -/
theorem upto0048 : Upto test 54272 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 54272 to 54783 pass. -/
theorem upto0064 : Upto test 54272 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 54272 to 54911 pass. -/
theorem upto0080 : Upto test 54272 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 54272 to 55039 pass. -/
theorem upto0096 : Upto test 54272 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 54272 to 55167 pass. -/
theorem upto0112 : Upto test 54272 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 54272 to 55295 pass. -/
theorem rows : Upto test 54272 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part053

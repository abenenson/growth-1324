import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part064
import Growth1324.Upper.Data.Rows.Outputs.Part065
import Growth1324.Upper.Data.Rows.Outputs.Part066
import Growth1324.Upper.Data.Rows.Outputs.Part067
import Growth1324.Upper.Data.Rows.Outputs.Part124
import Growth1324.Upper.Data.Rows.Outputs.Part125
import Growth1324.Upper.Data.Rows.Outputs.Part126

/-! Rows 184320 to 185343 of the row test, window 180 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part180` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part180
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[367,368,369,381,382,383,708,710,715,717,719,720,721,722,723],[180],
    [45,46,47,88,89,90],[5049,5050,5051,5052,5053,5054,5055,5056,5057,5058,5059,5060,5061,5062,5063,5064,5065,5066,
    5067,5068,5069,5070,5071,5072,5073,5074,5075,5076,5077,5078,5079,5080,5081,5082,5083,5084,5085,5086,5087,5088,
    5089,5090,5091,5092,5093,5094,5095,5096,5097,5098,5099,5100,5101,5102,5103,5104,5105,5106,5107,5108,5109,5110,
    5111,5112,5113,5114,5115,5116,5117,5118,5119,5120,5188,5189,5190,5191,5192,5193,5194,5195,5196,5197,5198,5199,
    5200,5201,5202,5203,5204,5205,5206,5207,5208,5209,5210,5211,5212,5213,5214,5215,5216,5217,5218,5219,5220,5221,
    5222,5223,5224,5225,5226,5227,5228,5229,5230,5231,5232,5233,5234,5235,5236,5237,5238,5239,5240,5241,5242,5243,
    5244,9677,9678,9679,9680,9681,9682,9683,9684,9685,9686,9687,9697,9698,9699,9700,9701,9702,9703,9704,9773,9774,
    9775,9776,9777,9778,9779,9782,9783,9794,9796,9797,9798,9799,9800,9801,9822,9823,9824,9825,9826,9827,9828,9829,
    9830,9831,9832,9833,9834,9835,9836,9837,9838,9839,9840,9841,9842,9843,9844,9845],[47,88,89,90],[431,678,679,685,
    686],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 710 (.fork 381 (.fork 368 (.fork 367 (.one 367 Edges.chunk00367) (.one 368
    Edges.chunk00368)) (.fork 369 (.one 369 Edges.chunk00369) (.one 381 Edges.chunk00381))) (.fork 383 (.fork 382
    (.one 382 Edges.chunk00382) (.one 383 Edges.chunk00383)) (.fork 708 (.one 708 Edges.chunk00708) (.one 710
    Edges.chunk00710)))) (.fork 720 (.fork 717 (.fork 715 (.one 715 Edges.chunk00715) (.one 717 Edges.chunk00717))
    (.fork 719 (.one 719 Edges.chunk00719) (.one 720 Edges.chunk00720))) (.fork 722 (.fork 721 (.one 721
    Edges.chunk00721) (.one 722 Edges.chunk00722)) (.one 723 Edges.chunk00723))))
  gauge := ChunkTree.get (.one 180 Gauges.chunk00180)
  start := ChunkTree.get (.fork 47 (.fork 46 (.fork 45 (.one 45 OutputStarts.chunk00045) (.one 46
    OutputStarts.chunk00046)) (.one 47 OutputStarts.chunk00047)) (.fork 89 (.fork 88 (.one 88
    OutputStarts.chunk00088) (.one 89 OutputStarts.chunk00089)) (.one 90 OutputStarts.chunk00090)))
  out := ChunkTree.get (.fork 5209 (.fork 5095 (.fork 5072 (.fork 5060 (.fork 5054 (.fork 5051 (.fork 5050
    (.fork 5049 (.one 5049 Outputs.chunk05049) (.one 5050 Outputs.chunk05050)) (.one 5051 Outputs.chunk05051))
    (.fork 5053 (.fork 5052 (.one 5052 Outputs.chunk05052) (.one 5053 Outputs.chunk05053)) (.one 5054
    Outputs.chunk05054))) (.fork 5057 (.fork 5056 (.fork 5055 (.one 5055 Outputs.chunk05055) (.one 5056
    Outputs.chunk05056)) (.one 5057 Outputs.chunk05057)) (.fork 5059 (.fork 5058 (.one 5058 Outputs.chunk05058)
    (.one 5059 Outputs.chunk05059)) (.one 5060 Outputs.chunk05060)))) (.fork 5066 (.fork 5063 (.fork 5062 (.fork 5061
    (.one 5061 Outputs.chunk05061) (.one 5062 Outputs.chunk05062)) (.one 5063 Outputs.chunk05063)) (.fork 5065
    (.fork 5064 (.one 5064 Outputs.chunk05064) (.one 5065 Outputs.chunk05065)) (.one 5066 Outputs.chunk05066)))
    (.fork 5069 (.fork 5068 (.fork 5067 (.one 5067 Outputs.chunk05067) (.one 5068 Outputs.chunk05068)) (.one 5069
    Outputs.chunk05069)) (.fork 5071 (.fork 5070 (.one 5070 Outputs.chunk05070) (.one 5071 Outputs.chunk05071))
    (.one 5072 Outputs.chunk05072))))) (.fork 5084 (.fork 5078 (.fork 5075 (.fork 5074 (.fork 5073 (.one 5073
    Outputs.chunk05073) (.one 5074 Outputs.chunk05074)) (.one 5075 Outputs.chunk05075)) (.fork 5077 (.fork 5076
    (.one 5076 Outputs.chunk05076) (.one 5077 Outputs.chunk05077)) (.one 5078 Outputs.chunk05078))) (.fork 5081
    (.fork 5080 (.fork 5079 (.one 5079 Outputs.chunk05079) (.one 5080 Outputs.chunk05080)) (.one 5081
    Outputs.chunk05081)) (.fork 5083 (.fork 5082 (.one 5082 Outputs.chunk05082) (.one 5083 Outputs.chunk05083))
    (.one 5084 Outputs.chunk05084)))) (.fork 5090 (.fork 5087 (.fork 5086 (.fork 5085 (.one 5085 Outputs.chunk05085)
    (.one 5086 Outputs.chunk05086)) (.one 5087 Outputs.chunk05087)) (.fork 5089 (.fork 5088 (.one 5088
    Outputs.chunk05088) (.one 5089 Outputs.chunk05089)) (.one 5090 Outputs.chunk05090))) (.fork 5093 (.fork 5092
    (.fork 5091 (.one 5091 Outputs.chunk05091) (.one 5092 Outputs.chunk05092)) (.one 5093 Outputs.chunk05093))
    (.fork 5094 (.one 5094 Outputs.chunk05094) (.one 5095 Outputs.chunk05095)))))) (.fork 5119 (.fork 5107
    (.fork 5101 (.fork 5098 (.fork 5097 (.fork 5096 (.one 5096 Outputs.chunk05096) (.one 5097 Outputs.chunk05097))
    (.one 5098 Outputs.chunk05098)) (.fork 5100 (.fork 5099 (.one 5099 Outputs.chunk05099) (.one 5100
    Outputs.chunk05100)) (.one 5101 Outputs.chunk05101))) (.fork 5104 (.fork 5103 (.fork 5102 (.one 5102
    Outputs.chunk05102) (.one 5103 Outputs.chunk05103)) (.one 5104 Outputs.chunk05104)) (.fork 5106 (.fork 5105
    (.one 5105 Outputs.chunk05105) (.one 5106 Outputs.chunk05106)) (.one 5107 Outputs.chunk05107)))) (.fork 5113
    (.fork 5110 (.fork 5109 (.fork 5108 (.one 5108 Outputs.chunk05108) (.one 5109 Outputs.chunk05109)) (.one 5110
    Outputs.chunk05110)) (.fork 5112 (.fork 5111 (.one 5111 Outputs.chunk05111) (.one 5112 Outputs.chunk05112))
    (.one 5113 Outputs.chunk05113))) (.fork 5116 (.fork 5115 (.fork 5114 (.one 5114 Outputs.chunk05114) (.one 5115
    Outputs.chunk05115)) (.one 5116 Outputs.chunk05116)) (.fork 5118 (.fork 5117 (.one 5117 Outputs.chunk05117)
    (.one 5118 Outputs.chunk05118)) (.one 5119 Outputs.chunk05119))))) (.fork 5198 (.fork 5192 (.fork 5189
    (.fork 5188 (.fork 5120 (.one 5120 Outputs.chunk05120) (.one 5188 Outputs.chunk05188)) (.one 5189
    Outputs.chunk05189)) (.fork 5191 (.fork 5190 (.one 5190 Outputs.chunk05190) (.one 5191 Outputs.chunk05191))
    (.one 5192 Outputs.chunk05192))) (.fork 5195 (.fork 5194 (.fork 5193 (.one 5193 Outputs.chunk05193) (.one 5194
    Outputs.chunk05194)) (.one 5195 Outputs.chunk05195)) (.fork 5197 (.fork 5196 (.one 5196 Outputs.chunk05196)
    (.one 5197 Outputs.chunk05197)) (.one 5198 Outputs.chunk05198)))) (.fork 5204 (.fork 5201 (.fork 5200 (.fork 5199
    (.one 5199 Outputs.chunk05199) (.one 5200 Outputs.chunk05200)) (.one 5201 Outputs.chunk05201)) (.fork 5203
    (.fork 5202 (.one 5202 Outputs.chunk05202) (.one 5203 Outputs.chunk05203)) (.one 5204 Outputs.chunk05204)))
    (.fork 5207 (.fork 5206 (.fork 5205 (.one 5205 Outputs.chunk05205) (.one 5206 Outputs.chunk05206)) (.one 5207
    Outputs.chunk05207)) (.fork 5208 (.one 5208 Outputs.chunk05208) (.one 5209 Outputs.chunk05209))))))) (.fork 9697
    (.fork 5233 (.fork 5221 (.fork 5215 (.fork 5212 (.fork 5211 (.fork 5210 (.one 5210 Outputs.chunk05210) (.one 5211
    Outputs.chunk05211)) (.one 5212 Outputs.chunk05212)) (.fork 5214 (.fork 5213 (.one 5213 Outputs.chunk05213)
    (.one 5214 Outputs.chunk05214)) (.one 5215 Outputs.chunk05215))) (.fork 5218 (.fork 5217 (.fork 5216 (.one 5216
    Outputs.chunk05216) (.one 5217 Outputs.chunk05217)) (.one 5218 Outputs.chunk05218)) (.fork 5220 (.fork 5219
    (.one 5219 Outputs.chunk05219) (.one 5220 Outputs.chunk05220)) (.one 5221 Outputs.chunk05221)))) (.fork 5227
    (.fork 5224 (.fork 5223 (.fork 5222 (.one 5222 Outputs.chunk05222) (.one 5223 Outputs.chunk05223)) (.one 5224
    Outputs.chunk05224)) (.fork 5226 (.fork 5225 (.one 5225 Outputs.chunk05225) (.one 5226 Outputs.chunk05226))
    (.one 5227 Outputs.chunk05227))) (.fork 5230 (.fork 5229 (.fork 5228 (.one 5228 Outputs.chunk05228) (.one 5229
    Outputs.chunk05229)) (.one 5230 Outputs.chunk05230)) (.fork 5232 (.fork 5231 (.one 5231 Outputs.chunk05231)
    (.one 5232 Outputs.chunk05232)) (.one 5233 Outputs.chunk05233))))) (.fork 9677 (.fork 5239 (.fork 5236
    (.fork 5235 (.fork 5234 (.one 5234 Outputs.chunk05234) (.one 5235 Outputs.chunk05235)) (.one 5236
    Outputs.chunk05236)) (.fork 5238 (.fork 5237 (.one 5237 Outputs.chunk05237) (.one 5238 Outputs.chunk05238))
    (.one 5239 Outputs.chunk05239))) (.fork 5242 (.fork 5241 (.fork 5240 (.one 5240 Outputs.chunk05240) (.one 5241
    Outputs.chunk05241)) (.one 5242 Outputs.chunk05242)) (.fork 5244 (.fork 5243 (.one 5243 Outputs.chunk05243)
    (.one 5244 Outputs.chunk05244)) (.one 9677 Outputs.chunk09677)))) (.fork 9683 (.fork 9680 (.fork 9679 (.fork 9678
    (.one 9678 Outputs.chunk09678) (.one 9679 Outputs.chunk09679)) (.one 9680 Outputs.chunk09680)) (.fork 9682
    (.fork 9681 (.one 9681 Outputs.chunk09681) (.one 9682 Outputs.chunk09682)) (.one 9683 Outputs.chunk09683)))
    (.fork 9686 (.fork 9685 (.fork 9684 (.one 9684 Outputs.chunk09684) (.one 9685 Outputs.chunk09685)) (.one 9686
    Outputs.chunk09686)) (.fork 9687 (.one 9687 Outputs.chunk09687) (.one 9697 Outputs.chunk09697)))))) (.fork 9822
    (.fork 9777 (.fork 9703 (.fork 9700 (.fork 9699 (.fork 9698 (.one 9698 Outputs.chunk09698) (.one 9699
    Outputs.chunk09699)) (.one 9700 Outputs.chunk09700)) (.fork 9702 (.fork 9701 (.one 9701 Outputs.chunk09701)
    (.one 9702 Outputs.chunk09702)) (.one 9703 Outputs.chunk09703))) (.fork 9774 (.fork 9773 (.fork 9704 (.one 9704
    Outputs.chunk09704) (.one 9773 Outputs.chunk09773)) (.one 9774 Outputs.chunk09774)) (.fork 9776 (.fork 9775
    (.one 9775 Outputs.chunk09775) (.one 9776 Outputs.chunk09776)) (.one 9777 Outputs.chunk09777)))) (.fork 9796
    (.fork 9782 (.fork 9779 (.fork 9778 (.one 9778 Outputs.chunk09778) (.one 9779 Outputs.chunk09779)) (.one 9782
    Outputs.chunk09782)) (.fork 9794 (.fork 9783 (.one 9783 Outputs.chunk09783) (.one 9794 Outputs.chunk09794))
    (.one 9796 Outputs.chunk09796))) (.fork 9799 (.fork 9798 (.fork 9797 (.one 9797 Outputs.chunk09797) (.one 9798
    Outputs.chunk09798)) (.one 9799 Outputs.chunk09799)) (.fork 9801 (.fork 9800 (.one 9800 Outputs.chunk09800)
    (.one 9801 Outputs.chunk09801)) (.one 9822 Outputs.chunk09822))))) (.fork 9834 (.fork 9828 (.fork 9825
    (.fork 9824 (.fork 9823 (.one 9823 Outputs.chunk09823) (.one 9824 Outputs.chunk09824)) (.one 9825
    Outputs.chunk09825)) (.fork 9827 (.fork 9826 (.one 9826 Outputs.chunk09826) (.one 9827 Outputs.chunk09827))
    (.one 9828 Outputs.chunk09828))) (.fork 9831 (.fork 9830 (.fork 9829 (.one 9829 Outputs.chunk09829) (.one 9830
    Outputs.chunk09830)) (.one 9831 Outputs.chunk09831)) (.fork 9833 (.fork 9832 (.one 9832 Outputs.chunk09832)
    (.one 9833 Outputs.chunk09833)) (.one 9834 Outputs.chunk09834)))) (.fork 9840 (.fork 9837 (.fork 9836 (.fork 9835
    (.one 9835 Outputs.chunk09835) (.one 9836 Outputs.chunk09836)) (.one 9837 Outputs.chunk09837)) (.fork 9839
    (.fork 9838 (.one 9838 Outputs.chunk09838) (.one 9839 Outputs.chunk09839)) (.one 9840 Outputs.chunk09840)))
    (.fork 9843 (.fork 9842 (.fork 9841 (.one 9841 Outputs.chunk09841) (.one 9842 Outputs.chunk09842)) (.one 9843
    Outputs.chunk09843)) (.fork 9844 (.one 9844 Outputs.chunk09844) (.one 9845 Outputs.chunk09845))))))))
  cstart := ChunkTree.get (.fork 88 (.fork 47 (.one 47 CopyStarts.chunk00047) (.one 88 CopyStarts.chunk00088))
    (.fork 89 (.one 89 CopyStarts.chunk00089) (.one 90 CopyStarts.chunk00090)))
  copy := ChunkTree.get (.fork 679 (.fork 678 (.fork 431 (.one 431 Copies.chunk00431) (.one 678 Copies.chunk00678))
    (.one 679 Copies.chunk00679)) (.fork 685 (.one 685 Copies.chunk00685) (.one 686 Copies.chunk00686)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 184320 to 184327. -/
theorem rows000 : run test 184320 8 = true := by decide +kernel
/-- Rows 184328 to 184335. -/
theorem rows001 : run test 184328 8 = true := by decide +kernel
/-- Rows 184336 to 184343. -/
theorem rows002 : run test 184336 8 = true := by decide +kernel
/-- Rows 184344 to 184351. -/
theorem rows003 : run test 184344 8 = true := by decide +kernel
/-- Rows 184352 to 184359. -/
theorem rows004 : run test 184352 8 = true := by decide +kernel
/-- Rows 184360 to 184367. -/
theorem rows005 : run test 184360 8 = true := by decide +kernel
/-- Rows 184368 to 184375. -/
theorem rows006 : run test 184368 8 = true := by decide +kernel
/-- Rows 184376 to 184383. -/
theorem rows007 : run test 184376 8 = true := by decide +kernel
/-- Rows 184384 to 184391. -/
theorem rows008 : run test 184384 8 = true := by decide +kernel
/-- Rows 184392 to 184399. -/
theorem rows009 : run test 184392 8 = true := by decide +kernel
/-- Rows 184400 to 184407. -/
theorem rows010 : run test 184400 8 = true := by decide +kernel
/-- Rows 184408 to 184415. -/
theorem rows011 : run test 184408 8 = true := by decide +kernel
/-- Rows 184416 to 184423. -/
theorem rows012 : run test 184416 8 = true := by decide +kernel
/-- Rows 184424 to 184431. -/
theorem rows013 : run test 184424 8 = true := by decide +kernel
/-- Rows 184432 to 184439. -/
theorem rows014 : run test 184432 8 = true := by decide +kernel
/-- Rows 184440 to 184447. -/
theorem rows015 : run test 184440 8 = true := by decide +kernel
/-- Rows 184448 to 184455. -/
theorem rows016 : run test 184448 8 = true := by decide +kernel
/-- Rows 184456 to 184463. -/
theorem rows017 : run test 184456 8 = true := by decide +kernel
/-- Rows 184464 to 184471. -/
theorem rows018 : run test 184464 8 = true := by decide +kernel
/-- Rows 184472 to 184479. -/
theorem rows019 : run test 184472 8 = true := by decide +kernel
/-- Rows 184480 to 184487. -/
theorem rows020 : run test 184480 8 = true := by decide +kernel
/-- Rows 184488 to 184495. -/
theorem rows021 : run test 184488 8 = true := by decide +kernel
/-- Rows 184496 to 184503. -/
theorem rows022 : run test 184496 8 = true := by decide +kernel
/-- Rows 184504 to 184511. -/
theorem rows023 : run test 184504 8 = true := by decide +kernel
/-- Rows 184512 to 184519. -/
theorem rows024 : run test 184512 8 = true := by decide +kernel
/-- Rows 184520 to 184527. -/
theorem rows025 : run test 184520 8 = true := by decide +kernel
/-- Rows 184528 to 184535. -/
theorem rows026 : run test 184528 8 = true := by decide +kernel
/-- Rows 184536 to 184543. -/
theorem rows027 : run test 184536 8 = true := by decide +kernel
/-- Rows 184544 to 184551. -/
theorem rows028 : run test 184544 8 = true := by decide +kernel
/-- Rows 184552 to 184559. -/
theorem rows029 : run test 184552 8 = true := by decide +kernel
/-- Rows 184560 to 184567. -/
theorem rows030 : run test 184560 8 = true := by decide +kernel
/-- Rows 184568 to 184575. -/
theorem rows031 : run test 184568 8 = true := by decide +kernel
/-- Rows 184576 to 184583. -/
theorem rows032 : run test 184576 8 = true := by decide +kernel
/-- Rows 184584 to 184591. -/
theorem rows033 : run test 184584 8 = true := by decide +kernel
/-- Rows 184592 to 184599. -/
theorem rows034 : run test 184592 8 = true := by decide +kernel
/-- Rows 184600 to 184607. -/
theorem rows035 : run test 184600 8 = true := by decide +kernel
/-- Rows 184608 to 184615. -/
theorem rows036 : run test 184608 8 = true := by decide +kernel
/-- Rows 184616 to 184623. -/
theorem rows037 : run test 184616 8 = true := by decide +kernel
/-- Rows 184624 to 184631. -/
theorem rows038 : run test 184624 8 = true := by decide +kernel
/-- Rows 184632 to 184639. -/
theorem rows039 : run test 184632 8 = true := by decide +kernel
/-- Rows 184640 to 184647. -/
theorem rows040 : run test 184640 8 = true := by decide +kernel
/-- Rows 184648 to 184655. -/
theorem rows041 : run test 184648 8 = true := by decide +kernel
/-- Rows 184656 to 184663. -/
theorem rows042 : run test 184656 8 = true := by decide +kernel
/-- Rows 184664 to 184671. -/
theorem rows043 : run test 184664 8 = true := by decide +kernel
/-- Rows 184672 to 184679. -/
theorem rows044 : run test 184672 8 = true := by decide +kernel
/-- Rows 184680 to 184687. -/
theorem rows045 : run test 184680 8 = true := by decide +kernel
/-- Rows 184688 to 184695. -/
theorem rows046 : run test 184688 8 = true := by decide +kernel
/-- Rows 184696 to 184703. -/
theorem rows047 : run test 184696 8 = true := by decide +kernel
/-- Rows 184704 to 184711. -/
theorem rows048 : run test 184704 8 = true := by decide +kernel
/-- Rows 184712 to 184719. -/
theorem rows049 : run test 184712 8 = true := by decide +kernel
/-- Rows 184720 to 184727. -/
theorem rows050 : run test 184720 8 = true := by decide +kernel
/-- Rows 184728 to 184735. -/
theorem rows051 : run test 184728 8 = true := by decide +kernel
/-- Rows 184736 to 184743. -/
theorem rows052 : run test 184736 8 = true := by decide +kernel
/-- Rows 184744 to 184751. -/
theorem rows053 : run test 184744 8 = true := by decide +kernel
/-- Rows 184752 to 184759. -/
theorem rows054 : run test 184752 8 = true := by decide +kernel
/-- Rows 184760 to 184767. -/
theorem rows055 : run test 184760 8 = true := by decide +kernel
/-- Rows 184768 to 184775. -/
theorem rows056 : run test 184768 8 = true := by decide +kernel
/-- Rows 184776 to 184783. -/
theorem rows057 : run test 184776 8 = true := by decide +kernel
/-- Rows 184784 to 184791. -/
theorem rows058 : run test 184784 8 = true := by decide +kernel
/-- Rows 184792 to 184799. -/
theorem rows059 : run test 184792 8 = true := by decide +kernel
/-- Rows 184800 to 184807. -/
theorem rows060 : run test 184800 8 = true := by decide +kernel
/-- Rows 184808 to 184815. -/
theorem rows061 : run test 184808 8 = true := by decide +kernel
/-- Rows 184816 to 184823. -/
theorem rows062 : run test 184816 8 = true := by decide +kernel
/-- Rows 184824 to 184831. -/
theorem rows063 : run test 184824 8 = true := by decide +kernel
/-- Rows 184832 to 184839. -/
theorem rows064 : run test 184832 8 = true := by decide +kernel
/-- Rows 184840 to 184847. -/
theorem rows065 : run test 184840 8 = true := by decide +kernel
/-- Rows 184848 to 184855. -/
theorem rows066 : run test 184848 8 = true := by decide +kernel
/-- Rows 184856 to 184863. -/
theorem rows067 : run test 184856 8 = true := by decide +kernel
/-- Rows 184864 to 184871. -/
theorem rows068 : run test 184864 8 = true := by decide +kernel
/-- Rows 184872 to 184879. -/
theorem rows069 : run test 184872 8 = true := by decide +kernel
/-- Rows 184880 to 184887. -/
theorem rows070 : run test 184880 8 = true := by decide +kernel
/-- Rows 184888 to 184895. -/
theorem rows071 : run test 184888 8 = true := by decide +kernel
/-- Rows 184896 to 184903. -/
theorem rows072 : run test 184896 8 = true := by decide +kernel
/-- Rows 184904 to 184911. -/
theorem rows073 : run test 184904 8 = true := by decide +kernel
/-- Rows 184912 to 184919. -/
theorem rows074 : run test 184912 8 = true := by decide +kernel
/-- Rows 184920 to 184927. -/
theorem rows075 : run test 184920 8 = true := by decide +kernel
/-- Rows 184928 to 184935. -/
theorem rows076 : run test 184928 8 = true := by decide +kernel
/-- Rows 184936 to 184943. -/
theorem rows077 : run test 184936 8 = true := by decide +kernel
/-- Rows 184944 to 184951. -/
theorem rows078 : run test 184944 8 = true := by decide +kernel
/-- Rows 184952 to 184959. -/
theorem rows079 : run test 184952 8 = true := by decide +kernel
/-- Rows 184960 to 184967. -/
theorem rows080 : run test 184960 8 = true := by decide +kernel
/-- Rows 184968 to 184975. -/
theorem rows081 : run test 184968 8 = true := by decide +kernel
/-- Rows 184976 to 184983. -/
theorem rows082 : run test 184976 8 = true := by decide +kernel
/-- Rows 184984 to 184991. -/
theorem rows083 : run test 184984 8 = true := by decide +kernel
/-- Rows 184992 to 184999. -/
theorem rows084 : run test 184992 8 = true := by decide +kernel
/-- Rows 185000 to 185007. -/
theorem rows085 : run test 185000 8 = true := by decide +kernel
/-- Rows 185008 to 185015. -/
theorem rows086 : run test 185008 8 = true := by decide +kernel
/-- Rows 185016 to 185023. -/
theorem rows087 : run test 185016 8 = true := by decide +kernel
/-- Rows 185024 to 185031. -/
theorem rows088 : run test 185024 8 = true := by decide +kernel
/-- Rows 185032 to 185039. -/
theorem rows089 : run test 185032 8 = true := by decide +kernel
/-- Rows 185040 to 185047. -/
theorem rows090 : run test 185040 8 = true := by decide +kernel
/-- Rows 185048 to 185055. -/
theorem rows091 : run test 185048 8 = true := by decide +kernel
/-- Rows 185056 to 185063. -/
theorem rows092 : run test 185056 8 = true := by decide +kernel
/-- Rows 185064 to 185071. -/
theorem rows093 : run test 185064 8 = true := by decide +kernel
/-- Rows 185072 to 185079. -/
theorem rows094 : run test 185072 8 = true := by decide +kernel
/-- Rows 185080 to 185087. -/
theorem rows095 : run test 185080 8 = true := by decide +kernel
/-- Rows 185088 to 185095. -/
theorem rows096 : run test 185088 8 = true := by decide +kernel
/-- Rows 185096 to 185103. -/
theorem rows097 : run test 185096 8 = true := by decide +kernel
/-- Rows 185104 to 185111. -/
theorem rows098 : run test 185104 8 = true := by decide +kernel
/-- Rows 185112 to 185119. -/
theorem rows099 : run test 185112 8 = true := by decide +kernel
/-- Rows 185120 to 185127. -/
theorem rows100 : run test 185120 8 = true := by decide +kernel
/-- Rows 185128 to 185135. -/
theorem rows101 : run test 185128 8 = true := by decide +kernel
/-- Rows 185136 to 185143. -/
theorem rows102 : run test 185136 8 = true := by decide +kernel
/-- Rows 185144 to 185151. -/
theorem rows103 : run test 185144 8 = true := by decide +kernel
/-- Rows 185152 to 185159. -/
theorem rows104 : run test 185152 8 = true := by decide +kernel
/-- Rows 185160 to 185167. -/
theorem rows105 : run test 185160 8 = true := by decide +kernel
/-- Rows 185168 to 185175. -/
theorem rows106 : run test 185168 8 = true := by decide +kernel
/-- Rows 185176 to 185183. -/
theorem rows107 : run test 185176 8 = true := by decide +kernel
/-- Rows 185184 to 185191. -/
theorem rows108 : run test 185184 8 = true := by decide +kernel
/-- Rows 185192 to 185199. -/
theorem rows109 : run test 185192 8 = true := by decide +kernel
/-- Rows 185200 to 185207. -/
theorem rows110 : run test 185200 8 = true := by decide +kernel
/-- Rows 185208 to 185215. -/
theorem rows111 : run test 185208 8 = true := by decide +kernel
/-- Rows 185216 to 185223. -/
theorem rows112 : run test 185216 8 = true := by decide +kernel
/-- Rows 185224 to 185231. -/
theorem rows113 : run test 185224 8 = true := by decide +kernel
/-- Rows 185232 to 185239. -/
theorem rows114 : run test 185232 8 = true := by decide +kernel
/-- Rows 185240 to 185247. -/
theorem rows115 : run test 185240 8 = true := by decide +kernel
/-- Rows 185248 to 185255. -/
theorem rows116 : run test 185248 8 = true := by decide +kernel
/-- Rows 185256 to 185263. -/
theorem rows117 : run test 185256 8 = true := by decide +kernel
/-- Rows 185264 to 185271. -/
theorem rows118 : run test 185264 8 = true := by decide +kernel
/-- Rows 185272 to 185279. -/
theorem rows119 : run test 185272 8 = true := by decide +kernel
/-- Rows 185280 to 185287. -/
theorem rows120 : run test 185280 8 = true := by decide +kernel
/-- Rows 185288 to 185295. -/
theorem rows121 : run test 185288 8 = true := by decide +kernel
/-- Rows 185296 to 185303. -/
theorem rows122 : run test 185296 8 = true := by decide +kernel
/-- Rows 185304 to 185311. -/
theorem rows123 : run test 185304 8 = true := by decide +kernel
/-- Rows 185312 to 185319. -/
theorem rows124 : run test 185312 8 = true := by decide +kernel
/-- Rows 185320 to 185327. -/
theorem rows125 : run test 185320 8 = true := by decide +kernel
/-- Rows 185328 to 185335. -/
theorem rows126 : run test 185328 8 = true := by decide +kernel
/-- Rows 185336 to 185343. -/
theorem rows127 : run test 185336 8 = true := by decide +kernel

/-- Rows 184320 to 184447 pass. -/
theorem upto0016 : Upto test 184320 128 :=
  Upto.nil (p := test) (a := 184320) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 184320 to 184575 pass. -/
theorem upto0032 : Upto test 184320 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 184320 to 184703 pass. -/
theorem upto0048 : Upto test 184320 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 184320 to 184831 pass. -/
theorem upto0064 : Upto test 184320 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 184320 to 184959 pass. -/
theorem upto0080 : Upto test 184320 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 184320 to 185087 pass. -/
theorem upto0096 : Upto test 184320 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 184320 to 185215 pass. -/
theorem upto0112 : Upto test 184320 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 184320 to 185343 pass. -/
theorem rows : Upto test 184320 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part180

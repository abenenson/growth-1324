import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part112
import Growth1324.Upper.Data.Rows.Outputs.Part113
import Growth1324.Upper.Data.Rows.Outputs.Part114
import Growth1324.Upper.Data.Rows.Outputs.Part117
import Growth1324.Upper.Data.Rows.Outputs.Part118
import Growth1324.Upper.Data.Rows.Outputs.Part119

/-! Rows 173056 to 174079 of the row test, window 169 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part169` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part169
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[620,621,623,624,626,627,629,636,659,661,662,663,666,667,668,675,676,
    677,678,679],[169],[77,78,79,82,83,84,85],[8720,8721,8722,8723,8724,8725,8726,8727,8728,8729,8730,8731,8732,8733,
    8734,8735,8736,8737,8738,8739,8740,8741,8742,8743,8744,8745,8746,8747,8748,8749,8750,8751,8752,8753,8754,8755,
    8756,8757,8758,8759,8760,8767,8768,8769,8770,8771,8772,8773,8774,8775,8776,8777,8778,8779,8780,8781,8782,8783,
    8784,8785,8786,8787,8788,8789,8790,8791,8792,8793,8794,8795,8796,8797,8798,8799,8800,8801,8802,8803,8804,8805,
    8806,8807,8813,8814,8815,8816,8817,8818,8819,8820,8821,8822,8823,8824,8825,8826,8827,8828,8829,8830,8831,8832,
    8833,8834,8835,8836,8837,8838,8839,8840,8841,8842,8843,8844,8845,8852,8853,8854,8855,8856,8857,8858,8859,8860,
    8906,8907,8908,9135,9136,9137,9138,9139,9146,9147,9148,9149,9150,9151,9152,9161,9162,9163,9164,9165,9166,9183,
    9184,9185,9194,9195,9196,9197,9198,9199,9265,9266,9267,9268,9269,9270,9271,9272,9273,9274,9275,9276,9277,9278,
    9279,9280,9281,9282,9283,9284,9285,9286,9287,9288,9289,9290,9291,9292,9293],[77,78,79,82,83,84,85],[598,599,600,
    601,602,603,604,605,606,616,617,621],[20,21],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 661 (.fork 626 (.fork 623 (.fork 621 (.fork 620 (.one 620 Edges.chunk00620) (.one 621
    Edges.chunk00621)) (.one 623 Edges.chunk00623)) (.fork 624 (.one 624 Edges.chunk00624) (.one 626
    Edges.chunk00626))) (.fork 636 (.fork 629 (.fork 627 (.one 627 Edges.chunk00627) (.one 629 Edges.chunk00629))
    (.one 636 Edges.chunk00636)) (.fork 659 (.one 659 Edges.chunk00659) (.one 661 Edges.chunk00661)))) (.fork 668
    (.fork 666 (.fork 663 (.fork 662 (.one 662 Edges.chunk00662) (.one 663 Edges.chunk00663)) (.one 666
    Edges.chunk00666)) (.fork 667 (.one 667 Edges.chunk00667) (.one 668 Edges.chunk00668))) (.fork 677 (.fork 676
    (.fork 675 (.one 675 Edges.chunk00675) (.one 676 Edges.chunk00676)) (.one 677 Edges.chunk00677)) (.fork 678
    (.one 678 Edges.chunk00678) (.one 679 Edges.chunk00679)))))
  gauge := ChunkTree.get (.one 169 Gauges.chunk00169)
  start := ChunkTree.get (.fork 82 (.fork 78 (.fork 77 (.one 77 OutputStarts.chunk00077) (.one 78
    OutputStarts.chunk00078)) (.fork 79 (.one 79 OutputStarts.chunk00079) (.one 82 OutputStarts.chunk00082)))
    (.fork 84 (.fork 83 (.one 83 OutputStarts.chunk00083) (.one 84 OutputStarts.chunk00084)) (.one 85
    OutputStarts.chunk00085)))
  out := ChunkTree.get (.fork 8822 (.fork 8771 (.fork 8742 (.fork 8731 (.fork 8725 (.fork 8722 (.fork 8721
    (.fork 8720 (.one 8720 Outputs.chunk08720) (.one 8721 Outputs.chunk08721)) (.one 8722 Outputs.chunk08722))
    (.fork 8724 (.fork 8723 (.one 8723 Outputs.chunk08723) (.one 8724 Outputs.chunk08724)) (.one 8725
    Outputs.chunk08725))) (.fork 8728 (.fork 8727 (.fork 8726 (.one 8726 Outputs.chunk08726) (.one 8727
    Outputs.chunk08727)) (.one 8728 Outputs.chunk08728)) (.fork 8730 (.fork 8729 (.one 8729 Outputs.chunk08729)
    (.one 8730 Outputs.chunk08730)) (.one 8731 Outputs.chunk08731)))) (.fork 8737 (.fork 8734 (.fork 8733 (.fork 8732
    (.one 8732 Outputs.chunk08732) (.one 8733 Outputs.chunk08733)) (.one 8734 Outputs.chunk08734)) (.fork 8736
    (.fork 8735 (.one 8735 Outputs.chunk08735) (.one 8736 Outputs.chunk08736)) (.one 8737 Outputs.chunk08737)))
    (.fork 8740 (.fork 8739 (.fork 8738 (.one 8738 Outputs.chunk08738) (.one 8739 Outputs.chunk08739)) (.one 8740
    Outputs.chunk08740)) (.fork 8741 (.one 8741 Outputs.chunk08741) (.one 8742 Outputs.chunk08742))))) (.fork 8754
    (.fork 8748 (.fork 8745 (.fork 8744 (.fork 8743 (.one 8743 Outputs.chunk08743) (.one 8744 Outputs.chunk08744))
    (.one 8745 Outputs.chunk08745)) (.fork 8747 (.fork 8746 (.one 8746 Outputs.chunk08746) (.one 8747
    Outputs.chunk08747)) (.one 8748 Outputs.chunk08748))) (.fork 8751 (.fork 8750 (.fork 8749 (.one 8749
    Outputs.chunk08749) (.one 8750 Outputs.chunk08750)) (.one 8751 Outputs.chunk08751)) (.fork 8753 (.fork 8752
    (.one 8752 Outputs.chunk08752) (.one 8753 Outputs.chunk08753)) (.one 8754 Outputs.chunk08754)))) (.fork 8760
    (.fork 8757 (.fork 8756 (.fork 8755 (.one 8755 Outputs.chunk08755) (.one 8756 Outputs.chunk08756)) (.one 8757
    Outputs.chunk08757)) (.fork 8759 (.fork 8758 (.one 8758 Outputs.chunk08758) (.one 8759 Outputs.chunk08759))
    (.one 8760 Outputs.chunk08760))) (.fork 8769 (.fork 8768 (.fork 8767 (.one 8767 Outputs.chunk08767) (.one 8768
    Outputs.chunk08768)) (.one 8769 Outputs.chunk08769)) (.fork 8770 (.one 8770 Outputs.chunk08770) (.one 8771
    Outputs.chunk08771)))))) (.fork 8794 (.fork 8783 (.fork 8777 (.fork 8774 (.fork 8773 (.fork 8772 (.one 8772
    Outputs.chunk08772) (.one 8773 Outputs.chunk08773)) (.one 8774 Outputs.chunk08774)) (.fork 8776 (.fork 8775
    (.one 8775 Outputs.chunk08775) (.one 8776 Outputs.chunk08776)) (.one 8777 Outputs.chunk08777))) (.fork 8780
    (.fork 8779 (.fork 8778 (.one 8778 Outputs.chunk08778) (.one 8779 Outputs.chunk08779)) (.one 8780
    Outputs.chunk08780)) (.fork 8782 (.fork 8781 (.one 8781 Outputs.chunk08781) (.one 8782 Outputs.chunk08782))
    (.one 8783 Outputs.chunk08783)))) (.fork 8789 (.fork 8786 (.fork 8785 (.fork 8784 (.one 8784 Outputs.chunk08784)
    (.one 8785 Outputs.chunk08785)) (.one 8786 Outputs.chunk08786)) (.fork 8788 (.fork 8787 (.one 8787
    Outputs.chunk08787) (.one 8788 Outputs.chunk08788)) (.one 8789 Outputs.chunk08789))) (.fork 8792 (.fork 8791
    (.fork 8790 (.one 8790 Outputs.chunk08790) (.one 8791 Outputs.chunk08791)) (.one 8792 Outputs.chunk08792))
    (.fork 8793 (.one 8793 Outputs.chunk08793) (.one 8794 Outputs.chunk08794))))) (.fork 8806 (.fork 8800 (.fork 8797
    (.fork 8796 (.fork 8795 (.one 8795 Outputs.chunk08795) (.one 8796 Outputs.chunk08796)) (.one 8797
    Outputs.chunk08797)) (.fork 8799 (.fork 8798 (.one 8798 Outputs.chunk08798) (.one 8799 Outputs.chunk08799))
    (.one 8800 Outputs.chunk08800))) (.fork 8803 (.fork 8802 (.fork 8801 (.one 8801 Outputs.chunk08801) (.one 8802
    Outputs.chunk08802)) (.one 8803 Outputs.chunk08803)) (.fork 8805 (.fork 8804 (.one 8804 Outputs.chunk08804)
    (.one 8805 Outputs.chunk08805)) (.one 8806 Outputs.chunk08806)))) (.fork 8817 (.fork 8814 (.fork 8813 (.fork 8807
    (.one 8807 Outputs.chunk08807) (.one 8813 Outputs.chunk08813)) (.one 8814 Outputs.chunk08814)) (.fork 8816
    (.fork 8815 (.one 8815 Outputs.chunk08815) (.one 8816 Outputs.chunk08816)) (.one 8817 Outputs.chunk08817)))
    (.fork 8820 (.fork 8819 (.fork 8818 (.one 8818 Outputs.chunk08818) (.one 8819 Outputs.chunk08819)) (.one 8820
    Outputs.chunk08820)) (.fork 8821 (.one 8821 Outputs.chunk08821) (.one 8822 Outputs.chunk08822))))))) (.fork 9151
    (.fork 8845 (.fork 8834 (.fork 8828 (.fork 8825 (.fork 8824 (.fork 8823 (.one 8823 Outputs.chunk08823) (.one 8824
    Outputs.chunk08824)) (.one 8825 Outputs.chunk08825)) (.fork 8827 (.fork 8826 (.one 8826 Outputs.chunk08826)
    (.one 8827 Outputs.chunk08827)) (.one 8828 Outputs.chunk08828))) (.fork 8831 (.fork 8830 (.fork 8829 (.one 8829
    Outputs.chunk08829) (.one 8830 Outputs.chunk08830)) (.one 8831 Outputs.chunk08831)) (.fork 8833 (.fork 8832
    (.one 8832 Outputs.chunk08832) (.one 8833 Outputs.chunk08833)) (.one 8834 Outputs.chunk08834)))) (.fork 8840
    (.fork 8837 (.fork 8836 (.fork 8835 (.one 8835 Outputs.chunk08835) (.one 8836 Outputs.chunk08836)) (.one 8837
    Outputs.chunk08837)) (.fork 8839 (.fork 8838 (.one 8838 Outputs.chunk08838) (.one 8839 Outputs.chunk08839))
    (.one 8840 Outputs.chunk08840))) (.fork 8843 (.fork 8842 (.fork 8841 (.one 8841 Outputs.chunk08841) (.one 8842
    Outputs.chunk08842)) (.one 8843 Outputs.chunk08843)) (.fork 8844 (.one 8844 Outputs.chunk08844) (.one 8845
    Outputs.chunk08845))))) (.fork 8908 (.fork 8857 (.fork 8854 (.fork 8853 (.fork 8852 (.one 8852
    Outputs.chunk08852) (.one 8853 Outputs.chunk08853)) (.one 8854 Outputs.chunk08854)) (.fork 8856 (.fork 8855
    (.one 8855 Outputs.chunk08855) (.one 8856 Outputs.chunk08856)) (.one 8857 Outputs.chunk08857))) (.fork 8860
    (.fork 8859 (.fork 8858 (.one 8858 Outputs.chunk08858) (.one 8859 Outputs.chunk08859)) (.one 8860
    Outputs.chunk08860)) (.fork 8907 (.fork 8906 (.one 8906 Outputs.chunk08906) (.one 8907 Outputs.chunk08907))
    (.one 8908 Outputs.chunk08908)))) (.fork 9146 (.fork 9137 (.fork 9136 (.fork 9135 (.one 9135 Outputs.chunk09135)
    (.one 9136 Outputs.chunk09136)) (.one 9137 Outputs.chunk09137)) (.fork 9139 (.fork 9138 (.one 9138
    Outputs.chunk09138) (.one 9139 Outputs.chunk09139)) (.one 9146 Outputs.chunk09146))) (.fork 9149 (.fork 9148
    (.fork 9147 (.one 9147 Outputs.chunk09147) (.one 9148 Outputs.chunk09148)) (.one 9149 Outputs.chunk09149))
    (.fork 9150 (.one 9150 Outputs.chunk09150) (.one 9151 Outputs.chunk09151)))))) (.fork 9271 (.fork 9195
    (.fork 9165 (.fork 9162 (.fork 9161 (.fork 9152 (.one 9152 Outputs.chunk09152) (.one 9161 Outputs.chunk09161))
    (.one 9162 Outputs.chunk09162)) (.fork 9164 (.fork 9163 (.one 9163 Outputs.chunk09163) (.one 9164
    Outputs.chunk09164)) (.one 9165 Outputs.chunk09165))) (.fork 9184 (.fork 9183 (.fork 9166 (.one 9166
    Outputs.chunk09166) (.one 9183 Outputs.chunk09183)) (.one 9184 Outputs.chunk09184)) (.fork 9194 (.fork 9185
    (.one 9185 Outputs.chunk09185) (.one 9194 Outputs.chunk09194)) (.one 9195 Outputs.chunk09195)))) (.fork 9266
    (.fork 9198 (.fork 9197 (.fork 9196 (.one 9196 Outputs.chunk09196) (.one 9197 Outputs.chunk09197)) (.one 9198
    Outputs.chunk09198)) (.fork 9265 (.fork 9199 (.one 9199 Outputs.chunk09199) (.one 9265 Outputs.chunk09265))
    (.one 9266 Outputs.chunk09266))) (.fork 9269 (.fork 9268 (.fork 9267 (.one 9267 Outputs.chunk09267) (.one 9268
    Outputs.chunk09268)) (.one 9269 Outputs.chunk09269)) (.fork 9270 (.one 9270 Outputs.chunk09270) (.one 9271
    Outputs.chunk09271))))) (.fork 9282 (.fork 9277 (.fork 9274 (.fork 9273 (.fork 9272 (.one 9272
    Outputs.chunk09272) (.one 9273 Outputs.chunk09273)) (.one 9274 Outputs.chunk09274)) (.fork 9276 (.fork 9275
    (.one 9275 Outputs.chunk09275) (.one 9276 Outputs.chunk09276)) (.one 9277 Outputs.chunk09277))) (.fork 9280
    (.fork 9279 (.fork 9278 (.one 9278 Outputs.chunk09278) (.one 9279 Outputs.chunk09279)) (.one 9280
    Outputs.chunk09280)) (.fork 9281 (.one 9281 Outputs.chunk09281) (.one 9282 Outputs.chunk09282)))) (.fork 9288
    (.fork 9285 (.fork 9284 (.fork 9283 (.one 9283 Outputs.chunk09283) (.one 9284 Outputs.chunk09284)) (.one 9285
    Outputs.chunk09285)) (.fork 9287 (.fork 9286 (.one 9286 Outputs.chunk09286) (.one 9287 Outputs.chunk09287))
    (.one 9288 Outputs.chunk09288))) (.fork 9291 (.fork 9290 (.fork 9289 (.one 9289 Outputs.chunk09289) (.one 9290
    Outputs.chunk09290)) (.one 9291 Outputs.chunk09291)) (.fork 9292 (.one 9292 Outputs.chunk09292) (.one 9293
    Outputs.chunk09293))))))))
  cstart := ChunkTree.get (.fork 82 (.fork 78 (.fork 77 (.one 77 CopyStarts.chunk00077) (.one 78
    CopyStarts.chunk00078)) (.fork 79 (.one 79 CopyStarts.chunk00079) (.one 82 CopyStarts.chunk00082))) (.fork 84
    (.fork 83 (.one 83 CopyStarts.chunk00083) (.one 84 CopyStarts.chunk00084)) (.one 85 CopyStarts.chunk00085)))
  copy := ChunkTree.get (.fork 603 (.fork 600 (.fork 599 (.fork 598 (.one 598 Copies.chunk00598) (.one 599
    Copies.chunk00599)) (.one 600 Copies.chunk00600)) (.fork 602 (.fork 601 (.one 601 Copies.chunk00601) (.one 602
    Copies.chunk00602)) (.one 603 Copies.chunk00603))) (.fork 606 (.fork 605 (.fork 604 (.one 604 Copies.chunk00604)
    (.one 605 Copies.chunk00605)) (.one 606 Copies.chunk00606)) (.fork 617 (.fork 616 (.one 616 Copies.chunk00616)
    (.one 617 Copies.chunk00617)) (.one 621 Copies.chunk00621))))
  label := ChunkTree.get (.fork 20 (.one 20 Labels.chunk00020) (.one 21 Labels.chunk00021))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 173056 to 173063. -/
theorem rows000 : run test 173056 8 = true := by decide +kernel
/-- Rows 173064 to 173071. -/
theorem rows001 : run test 173064 8 = true := by decide +kernel
/-- Rows 173072 to 173079. -/
theorem rows002 : run test 173072 8 = true := by decide +kernel
/-- Rows 173080 to 173087. -/
theorem rows003 : run test 173080 8 = true := by decide +kernel
/-- Rows 173088 to 173095. -/
theorem rows004 : run test 173088 8 = true := by decide +kernel
/-- Rows 173096 to 173103. -/
theorem rows005 : run test 173096 8 = true := by decide +kernel
/-- Rows 173104 to 173111. -/
theorem rows006 : run test 173104 8 = true := by decide +kernel
/-- Rows 173112 to 173119. -/
theorem rows007 : run test 173112 8 = true := by decide +kernel
/-- Rows 173120 to 173127. -/
theorem rows008 : run test 173120 8 = true := by decide +kernel
/-- Rows 173128 to 173135. -/
theorem rows009 : run test 173128 8 = true := by decide +kernel
/-- Rows 173136 to 173143. -/
theorem rows010 : run test 173136 8 = true := by decide +kernel
/-- Rows 173144 to 173151. -/
theorem rows011 : run test 173144 8 = true := by decide +kernel
/-- Rows 173152 to 173159. -/
theorem rows012 : run test 173152 8 = true := by decide +kernel
/-- Rows 173160 to 173167. -/
theorem rows013 : run test 173160 8 = true := by decide +kernel
/-- Rows 173168 to 173175. -/
theorem rows014 : run test 173168 8 = true := by decide +kernel
/-- Rows 173176 to 173183. -/
theorem rows015 : run test 173176 8 = true := by decide +kernel
/-- Rows 173184 to 173191. -/
theorem rows016 : run test 173184 8 = true := by decide +kernel
/-- Rows 173192 to 173199. -/
theorem rows017 : run test 173192 8 = true := by decide +kernel
/-- Rows 173200 to 173207. -/
theorem rows018 : run test 173200 8 = true := by decide +kernel
/-- Rows 173208 to 173215. -/
theorem rows019 : run test 173208 8 = true := by decide +kernel
/-- Rows 173216 to 173223. -/
theorem rows020 : run test 173216 8 = true := by decide +kernel
/-- Rows 173224 to 173231. -/
theorem rows021 : run test 173224 8 = true := by decide +kernel
/-- Rows 173232 to 173239. -/
theorem rows022 : run test 173232 8 = true := by decide +kernel
/-- Rows 173240 to 173247. -/
theorem rows023 : run test 173240 8 = true := by decide +kernel
/-- Rows 173248 to 173255. -/
theorem rows024 : run test 173248 8 = true := by decide +kernel
/-- Rows 173256 to 173263. -/
theorem rows025 : run test 173256 8 = true := by decide +kernel
/-- Rows 173264 to 173271. -/
theorem rows026 : run test 173264 8 = true := by decide +kernel
/-- Rows 173272 to 173279. -/
theorem rows027 : run test 173272 8 = true := by decide +kernel
/-- Rows 173280 to 173287. -/
theorem rows028 : run test 173280 8 = true := by decide +kernel
/-- Rows 173288 to 173295. -/
theorem rows029 : run test 173288 8 = true := by decide +kernel
/-- Rows 173296 to 173303. -/
theorem rows030 : run test 173296 8 = true := by decide +kernel
/-- Rows 173304 to 173311. -/
theorem rows031 : run test 173304 8 = true := by decide +kernel
/-- Rows 173312 to 173319. -/
theorem rows032 : run test 173312 8 = true := by decide +kernel
/-- Rows 173320 to 173327. -/
theorem rows033 : run test 173320 8 = true := by decide +kernel
/-- Rows 173328 to 173335. -/
theorem rows034 : run test 173328 8 = true := by decide +kernel
/-- Rows 173336 to 173343. -/
theorem rows035 : run test 173336 8 = true := by decide +kernel
/-- Rows 173344 to 173351. -/
theorem rows036 : run test 173344 8 = true := by decide +kernel
/-- Rows 173352 to 173359. -/
theorem rows037 : run test 173352 8 = true := by decide +kernel
/-- Rows 173360 to 173367. -/
theorem rows038 : run test 173360 8 = true := by decide +kernel
/-- Rows 173368 to 173375. -/
theorem rows039 : run test 173368 8 = true := by decide +kernel
/-- Rows 173376 to 173383. -/
theorem rows040 : run test 173376 8 = true := by decide +kernel
/-- Rows 173384 to 173391. -/
theorem rows041 : run test 173384 8 = true := by decide +kernel
/-- Rows 173392 to 173399. -/
theorem rows042 : run test 173392 8 = true := by decide +kernel
/-- Rows 173400 to 173407. -/
theorem rows043 : run test 173400 8 = true := by decide +kernel
/-- Rows 173408 to 173415. -/
theorem rows044 : run test 173408 8 = true := by decide +kernel
/-- Rows 173416 to 173423. -/
theorem rows045 : run test 173416 8 = true := by decide +kernel
/-- Rows 173424 to 173431. -/
theorem rows046 : run test 173424 8 = true := by decide +kernel
/-- Rows 173432 to 173439. -/
theorem rows047 : run test 173432 8 = true := by decide +kernel
/-- Rows 173440 to 173447. -/
theorem rows048 : run test 173440 8 = true := by decide +kernel
/-- Rows 173448 to 173455. -/
theorem rows049 : run test 173448 8 = true := by decide +kernel
/-- Rows 173456 to 173463. -/
theorem rows050 : run test 173456 8 = true := by decide +kernel
/-- Rows 173464 to 173471. -/
theorem rows051 : run test 173464 8 = true := by decide +kernel
/-- Rows 173472 to 173479. -/
theorem rows052 : run test 173472 8 = true := by decide +kernel
/-- Rows 173480 to 173487. -/
theorem rows053 : run test 173480 8 = true := by decide +kernel
/-- Rows 173488 to 173495. -/
theorem rows054 : run test 173488 8 = true := by decide +kernel
/-- Rows 173496 to 173503. -/
theorem rows055 : run test 173496 8 = true := by decide +kernel
/-- Rows 173504 to 173511. -/
theorem rows056 : run test 173504 8 = true := by decide +kernel
/-- Rows 173512 to 173519. -/
theorem rows057 : run test 173512 8 = true := by decide +kernel
/-- Rows 173520 to 173527. -/
theorem rows058 : run test 173520 8 = true := by decide +kernel
/-- Rows 173528 to 173535. -/
theorem rows059 : run test 173528 8 = true := by decide +kernel
/-- Rows 173536 to 173543. -/
theorem rows060 : run test 173536 8 = true := by decide +kernel
/-- Rows 173544 to 173551. -/
theorem rows061 : run test 173544 8 = true := by decide +kernel
/-- Rows 173552 to 173559. -/
theorem rows062 : run test 173552 8 = true := by decide +kernel
/-- Rows 173560 to 173567. -/
theorem rows063 : run test 173560 8 = true := by decide +kernel
/-- Rows 173568 to 173575. -/
theorem rows064 : run test 173568 8 = true := by decide +kernel
/-- Rows 173576 to 173583. -/
theorem rows065 : run test 173576 8 = true := by decide +kernel
/-- Rows 173584 to 173591. -/
theorem rows066 : run test 173584 8 = true := by decide +kernel
/-- Rows 173592 to 173599. -/
theorem rows067 : run test 173592 8 = true := by decide +kernel
/-- Rows 173600 to 173607. -/
theorem rows068 : run test 173600 8 = true := by decide +kernel
/-- Rows 173608 to 173615. -/
theorem rows069 : run test 173608 8 = true := by decide +kernel
/-- Rows 173616 to 173623. -/
theorem rows070 : run test 173616 8 = true := by decide +kernel
/-- Rows 173624 to 173631. -/
theorem rows071 : run test 173624 8 = true := by decide +kernel
/-- Rows 173632 to 173639. -/
theorem rows072 : run test 173632 8 = true := by decide +kernel
/-- Rows 173640 to 173647. -/
theorem rows073 : run test 173640 8 = true := by decide +kernel
/-- Rows 173648 to 173655. -/
theorem rows074 : run test 173648 8 = true := by decide +kernel
/-- Rows 173656 to 173663. -/
theorem rows075 : run test 173656 8 = true := by decide +kernel
/-- Rows 173664 to 173671. -/
theorem rows076 : run test 173664 8 = true := by decide +kernel
/-- Rows 173672 to 173679. -/
theorem rows077 : run test 173672 8 = true := by decide +kernel
/-- Rows 173680 to 173687. -/
theorem rows078 : run test 173680 8 = true := by decide +kernel
/-- Rows 173688 to 173695. -/
theorem rows079 : run test 173688 8 = true := by decide +kernel
/-- Rows 173696 to 173703. -/
theorem rows080 : run test 173696 8 = true := by decide +kernel
/-- Rows 173704 to 173711. -/
theorem rows081 : run test 173704 8 = true := by decide +kernel
/-- Rows 173712 to 173719. -/
theorem rows082 : run test 173712 8 = true := by decide +kernel
/-- Rows 173720 to 173727. -/
theorem rows083 : run test 173720 8 = true := by decide +kernel
/-- Rows 173728 to 173735. -/
theorem rows084 : run test 173728 8 = true := by decide +kernel
/-- Rows 173736 to 173743. -/
theorem rows085 : run test 173736 8 = true := by decide +kernel
/-- Rows 173744 to 173751. -/
theorem rows086 : run test 173744 8 = true := by decide +kernel
/-- Rows 173752 to 173759. -/
theorem rows087 : run test 173752 8 = true := by decide +kernel
/-- Rows 173760 to 173767. -/
theorem rows088 : run test 173760 8 = true := by decide +kernel
/-- Rows 173768 to 173775. -/
theorem rows089 : run test 173768 8 = true := by decide +kernel
/-- Rows 173776 to 173783. -/
theorem rows090 : run test 173776 8 = true := by decide +kernel
/-- Rows 173784 to 173791. -/
theorem rows091 : run test 173784 8 = true := by decide +kernel
/-- Rows 173792 to 173799. -/
theorem rows092 : run test 173792 8 = true := by decide +kernel
/-- Rows 173800 to 173807. -/
theorem rows093 : run test 173800 8 = true := by decide +kernel
/-- Rows 173808 to 173815. -/
theorem rows094 : run test 173808 8 = true := by decide +kernel
/-- Rows 173816 to 173823. -/
theorem rows095 : run test 173816 8 = true := by decide +kernel
/-- Rows 173824 to 173831. -/
theorem rows096 : run test 173824 8 = true := by decide +kernel
/-- Rows 173832 to 173839. -/
theorem rows097 : run test 173832 8 = true := by decide +kernel
/-- Rows 173840 to 173847. -/
theorem rows098 : run test 173840 8 = true := by decide +kernel
/-- Rows 173848 to 173855. -/
theorem rows099 : run test 173848 8 = true := by decide +kernel
/-- Rows 173856 to 173863. -/
theorem rows100 : run test 173856 8 = true := by decide +kernel
/-- Rows 173864 to 173871. -/
theorem rows101 : run test 173864 8 = true := by decide +kernel
/-- Rows 173872 to 173879. -/
theorem rows102 : run test 173872 8 = true := by decide +kernel
/-- Rows 173880 to 173887. -/
theorem rows103 : run test 173880 8 = true := by decide +kernel
/-- Rows 173888 to 173895. -/
theorem rows104 : run test 173888 8 = true := by decide +kernel
/-- Rows 173896 to 173903. -/
theorem rows105 : run test 173896 8 = true := by decide +kernel
/-- Rows 173904 to 173911. -/
theorem rows106 : run test 173904 8 = true := by decide +kernel
/-- Rows 173912 to 173919. -/
theorem rows107 : run test 173912 8 = true := by decide +kernel
/-- Rows 173920 to 173927. -/
theorem rows108 : run test 173920 8 = true := by decide +kernel
/-- Rows 173928 to 173935. -/
theorem rows109 : run test 173928 8 = true := by decide +kernel
/-- Rows 173936 to 173943. -/
theorem rows110 : run test 173936 8 = true := by decide +kernel
/-- Rows 173944 to 173951. -/
theorem rows111 : run test 173944 8 = true := by decide +kernel
/-- Rows 173952 to 173959. -/
theorem rows112 : run test 173952 8 = true := by decide +kernel
/-- Rows 173960 to 173967. -/
theorem rows113 : run test 173960 8 = true := by decide +kernel
/-- Rows 173968 to 173975. -/
theorem rows114 : run test 173968 8 = true := by decide +kernel
/-- Rows 173976 to 173983. -/
theorem rows115 : run test 173976 8 = true := by decide +kernel
/-- Rows 173984 to 173991. -/
theorem rows116 : run test 173984 8 = true := by decide +kernel
/-- Rows 173992 to 173999. -/
theorem rows117 : run test 173992 8 = true := by decide +kernel
/-- Rows 174000 to 174007. -/
theorem rows118 : run test 174000 8 = true := by decide +kernel
/-- Rows 174008 to 174015. -/
theorem rows119 : run test 174008 8 = true := by decide +kernel
/-- Rows 174016 to 174023. -/
theorem rows120 : run test 174016 8 = true := by decide +kernel
/-- Rows 174024 to 174031. -/
theorem rows121 : run test 174024 8 = true := by decide +kernel
/-- Rows 174032 to 174039. -/
theorem rows122 : run test 174032 8 = true := by decide +kernel
/-- Rows 174040 to 174047. -/
theorem rows123 : run test 174040 8 = true := by decide +kernel
/-- Rows 174048 to 174055. -/
theorem rows124 : run test 174048 8 = true := by decide +kernel
/-- Rows 174056 to 174063. -/
theorem rows125 : run test 174056 8 = true := by decide +kernel
/-- Rows 174064 to 174071. -/
theorem rows126 : run test 174064 8 = true := by decide +kernel
/-- Rows 174072 to 174079. -/
theorem rows127 : run test 174072 8 = true := by decide +kernel

/-- Rows 173056 to 173183 pass. -/
theorem upto0016 : Upto test 173056 128 :=
  Upto.nil (p := test) (a := 173056) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 173056 to 173311 pass. -/
theorem upto0032 : Upto test 173056 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 173056 to 173439 pass. -/
theorem upto0048 : Upto test 173056 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 173056 to 173567 pass. -/
theorem upto0064 : Upto test 173056 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 173056 to 173695 pass. -/
theorem upto0080 : Upto test 173056 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 173056 to 173823 pass. -/
theorem upto0096 : Upto test 173056 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 173056 to 173951 pass. -/
theorem upto0112 : Upto test 173056 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 173056 to 174079 pass. -/
theorem rows : Upto test 173056 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part169

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part040
import Growth1324.Upper.Data.Rows.Outputs.Part041
import Growth1324.Upper.Data.Rows.Outputs.Part070
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part086

/-! Rows 120832 to 121855 of the row test, window 118 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part118` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part118
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[296,297,298,404,405,406,470,471,472,473,474,475],[118],[37,50,58,59],
    [3194,3195,3200,3205,3206,3210,3216,3221,3222,3223,3224,3225,3226,3227,3228,3251,3252,5496,5497,5500,5501,5503,
    5504,5507,5510,5511,5512,5513,5514,5515,5516,5517,5518,5529,5530,6617,6618,6619,6620,6621,6622,6623,6624,6625,
    6626,6627,6628,6629,6630,6631,6632,6633,6634,6635,6636,6637,6638,6639,6640,6641,6642,6643,6644,6645,6646,6647,
    6648,6649,6650,6651,6652,6653,6654,6655,6656,6657,6658,6659,6660,6661,6662,6663,6664,6665,6666,6667,6668,6669,
    6670,6671,6672,6673,6674,6675,6676,6677,6678,6679,6680,6681,6682,6683,6684,6685,6686,6687,6688,6689,6690,6691,
    6692,6693,6694,6695,6696,6697,6698,6699,6700,6701,6702,6703,6704,6705,6706,6707,6708,6709,6710,6711,6712,6713,
    6714,6715,6716,6717,6718,6719,6720,6721,6722,6723,6724,6725,6726,6727,6728,6729,6730,6731,6732,6733,6734,6735,
    6736,6737,6738,6739,6740,6741,6742,6743,6744,6745,6746,6747,6748,6749,6750,6751,6752,6753,6754,6755,6756,6757,
    6758,6759,6760,6761,6762,6763,6764,6765,6766,6767,6768],[37,50,58,59],[274,275,277,278,280,281,283,284,285,286,
    287,288,292,293,461,462,463,464,465,466,467,468,543,544,545,546,547,548,549],[15],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 406 (.fork 298 (.fork 297 (.fork 296 (.one 296 Edges.chunk00296) (.one 297
    Edges.chunk00297)) (.one 298 Edges.chunk00298)) (.fork 405 (.fork 404 (.one 404 Edges.chunk00404) (.one 405
    Edges.chunk00405)) (.one 406 Edges.chunk00406))) (.fork 472 (.fork 471 (.fork 470 (.one 470 Edges.chunk00470)
    (.one 471 Edges.chunk00471)) (.one 472 Edges.chunk00472)) (.fork 474 (.fork 473 (.one 473 Edges.chunk00473)
    (.one 474 Edges.chunk00474)) (.one 475 Edges.chunk00475))))
  gauge := ChunkTree.get (.one 118 Gauges.chunk00118)
  start := ChunkTree.get (.fork 50 (.fork 37 (.one 37 OutputStarts.chunk00037) (.one 50 OutputStarts.chunk00050))
    (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 59 OutputStarts.chunk00059)))
  out := ChunkTree.get (.fork 6675 (.fork 6628 (.fork 5507 (.fork 3225 (.fork 3210 (.fork 3200 (.fork 3195
    (.fork 3194 (.one 3194 Outputs.chunk03194) (.one 3195 Outputs.chunk03195)) (.one 3200 Outputs.chunk03200))
    (.fork 3206 (.fork 3205 (.one 3205 Outputs.chunk03205) (.one 3206 Outputs.chunk03206)) (.one 3210
    Outputs.chunk03210))) (.fork 3222 (.fork 3221 (.fork 3216 (.one 3216 Outputs.chunk03216) (.one 3221
    Outputs.chunk03221)) (.one 3222 Outputs.chunk03222)) (.fork 3224 (.fork 3223 (.one 3223 Outputs.chunk03223)
    (.one 3224 Outputs.chunk03224)) (.one 3225 Outputs.chunk03225)))) (.fork 5496 (.fork 3228 (.fork 3227 (.fork 3226
    (.one 3226 Outputs.chunk03226) (.one 3227 Outputs.chunk03227)) (.one 3228 Outputs.chunk03228)) (.fork 3252
    (.fork 3251 (.one 3251 Outputs.chunk03251) (.one 3252 Outputs.chunk03252)) (.one 5496 Outputs.chunk05496)))
    (.fork 5501 (.fork 5500 (.fork 5497 (.one 5497 Outputs.chunk05497) (.one 5500 Outputs.chunk05500)) (.one 5501
    Outputs.chunk05501)) (.fork 5504 (.fork 5503 (.one 5503 Outputs.chunk05503) (.one 5504 Outputs.chunk05504))
    (.one 5507 Outputs.chunk05507))))) (.fork 6617 (.fork 5515 (.fork 5512 (.fork 5511 (.fork 5510 (.one 5510
    Outputs.chunk05510) (.one 5511 Outputs.chunk05511)) (.one 5512 Outputs.chunk05512)) (.fork 5514 (.fork 5513
    (.one 5513 Outputs.chunk05513) (.one 5514 Outputs.chunk05514)) (.one 5515 Outputs.chunk05515))) (.fork 5518
    (.fork 5517 (.fork 5516 (.one 5516 Outputs.chunk05516) (.one 5517 Outputs.chunk05517)) (.one 5518
    Outputs.chunk05518)) (.fork 5530 (.fork 5529 (.one 5529 Outputs.chunk05529) (.one 5530 Outputs.chunk05530))
    (.one 6617 Outputs.chunk06617)))) (.fork 6623 (.fork 6620 (.fork 6619 (.fork 6618 (.one 6618 Outputs.chunk06618)
    (.one 6619 Outputs.chunk06619)) (.one 6620 Outputs.chunk06620)) (.fork 6622 (.fork 6621 (.one 6621
    Outputs.chunk06621) (.one 6622 Outputs.chunk06622)) (.one 6623 Outputs.chunk06623))) (.fork 6626 (.fork 6625
    (.fork 6624 (.one 6624 Outputs.chunk06624) (.one 6625 Outputs.chunk06625)) (.one 6626 Outputs.chunk06626))
    (.fork 6627 (.one 6627 Outputs.chunk06627) (.one 6628 Outputs.chunk06628)))))) (.fork 6652 (.fork 6640
    (.fork 6634 (.fork 6631 (.fork 6630 (.fork 6629 (.one 6629 Outputs.chunk06629) (.one 6630 Outputs.chunk06630))
    (.one 6631 Outputs.chunk06631)) (.fork 6633 (.fork 6632 (.one 6632 Outputs.chunk06632) (.one 6633
    Outputs.chunk06633)) (.one 6634 Outputs.chunk06634))) (.fork 6637 (.fork 6636 (.fork 6635 (.one 6635
    Outputs.chunk06635) (.one 6636 Outputs.chunk06636)) (.one 6637 Outputs.chunk06637)) (.fork 6639 (.fork 6638
    (.one 6638 Outputs.chunk06638) (.one 6639 Outputs.chunk06639)) (.one 6640 Outputs.chunk06640)))) (.fork 6646
    (.fork 6643 (.fork 6642 (.fork 6641 (.one 6641 Outputs.chunk06641) (.one 6642 Outputs.chunk06642)) (.one 6643
    Outputs.chunk06643)) (.fork 6645 (.fork 6644 (.one 6644 Outputs.chunk06644) (.one 6645 Outputs.chunk06645))
    (.one 6646 Outputs.chunk06646))) (.fork 6649 (.fork 6648 (.fork 6647 (.one 6647 Outputs.chunk06647) (.one 6648
    Outputs.chunk06648)) (.one 6649 Outputs.chunk06649)) (.fork 6651 (.fork 6650 (.one 6650 Outputs.chunk06650)
    (.one 6651 Outputs.chunk06651)) (.one 6652 Outputs.chunk06652))))) (.fork 6664 (.fork 6658 (.fork 6655
    (.fork 6654 (.fork 6653 (.one 6653 Outputs.chunk06653) (.one 6654 Outputs.chunk06654)) (.one 6655
    Outputs.chunk06655)) (.fork 6657 (.fork 6656 (.one 6656 Outputs.chunk06656) (.one 6657 Outputs.chunk06657))
    (.one 6658 Outputs.chunk06658))) (.fork 6661 (.fork 6660 (.fork 6659 (.one 6659 Outputs.chunk06659) (.one 6660
    Outputs.chunk06660)) (.one 6661 Outputs.chunk06661)) (.fork 6663 (.fork 6662 (.one 6662 Outputs.chunk06662)
    (.one 6663 Outputs.chunk06663)) (.one 6664 Outputs.chunk06664)))) (.fork 6670 (.fork 6667 (.fork 6666 (.fork 6665
    (.one 6665 Outputs.chunk06665) (.one 6666 Outputs.chunk06666)) (.one 6667 Outputs.chunk06667)) (.fork 6669
    (.fork 6668 (.one 6668 Outputs.chunk06668) (.one 6669 Outputs.chunk06669)) (.one 6670 Outputs.chunk06670)))
    (.fork 6673 (.fork 6672 (.fork 6671 (.one 6671 Outputs.chunk06671) (.one 6672 Outputs.chunk06672)) (.one 6673
    Outputs.chunk06673)) (.fork 6674 (.one 6674 Outputs.chunk06674) (.one 6675 Outputs.chunk06675))))))) (.fork 6722
    (.fork 6699 (.fork 6687 (.fork 6681 (.fork 6678 (.fork 6677 (.fork 6676 (.one 6676 Outputs.chunk06676) (.one 6677
    Outputs.chunk06677)) (.one 6678 Outputs.chunk06678)) (.fork 6680 (.fork 6679 (.one 6679 Outputs.chunk06679)
    (.one 6680 Outputs.chunk06680)) (.one 6681 Outputs.chunk06681))) (.fork 6684 (.fork 6683 (.fork 6682 (.one 6682
    Outputs.chunk06682) (.one 6683 Outputs.chunk06683)) (.one 6684 Outputs.chunk06684)) (.fork 6686 (.fork 6685
    (.one 6685 Outputs.chunk06685) (.one 6686 Outputs.chunk06686)) (.one 6687 Outputs.chunk06687)))) (.fork 6693
    (.fork 6690 (.fork 6689 (.fork 6688 (.one 6688 Outputs.chunk06688) (.one 6689 Outputs.chunk06689)) (.one 6690
    Outputs.chunk06690)) (.fork 6692 (.fork 6691 (.one 6691 Outputs.chunk06691) (.one 6692 Outputs.chunk06692))
    (.one 6693 Outputs.chunk06693))) (.fork 6696 (.fork 6695 (.fork 6694 (.one 6694 Outputs.chunk06694) (.one 6695
    Outputs.chunk06695)) (.one 6696 Outputs.chunk06696)) (.fork 6698 (.fork 6697 (.one 6697 Outputs.chunk06697)
    (.one 6698 Outputs.chunk06698)) (.one 6699 Outputs.chunk06699))))) (.fork 6711 (.fork 6705 (.fork 6702
    (.fork 6701 (.fork 6700 (.one 6700 Outputs.chunk06700) (.one 6701 Outputs.chunk06701)) (.one 6702
    Outputs.chunk06702)) (.fork 6704 (.fork 6703 (.one 6703 Outputs.chunk06703) (.one 6704 Outputs.chunk06704))
    (.one 6705 Outputs.chunk06705))) (.fork 6708 (.fork 6707 (.fork 6706 (.one 6706 Outputs.chunk06706) (.one 6707
    Outputs.chunk06707)) (.one 6708 Outputs.chunk06708)) (.fork 6710 (.fork 6709 (.one 6709 Outputs.chunk06709)
    (.one 6710 Outputs.chunk06710)) (.one 6711 Outputs.chunk06711)))) (.fork 6717 (.fork 6714 (.fork 6713 (.fork 6712
    (.one 6712 Outputs.chunk06712) (.one 6713 Outputs.chunk06713)) (.one 6714 Outputs.chunk06714)) (.fork 6716
    (.fork 6715 (.one 6715 Outputs.chunk06715) (.one 6716 Outputs.chunk06716)) (.one 6717 Outputs.chunk06717)))
    (.fork 6720 (.fork 6719 (.fork 6718 (.one 6718 Outputs.chunk06718) (.one 6719 Outputs.chunk06719)) (.one 6720
    Outputs.chunk06720)) (.fork 6721 (.one 6721 Outputs.chunk06721) (.one 6722 Outputs.chunk06722)))))) (.fork 6745
    (.fork 6734 (.fork 6728 (.fork 6725 (.fork 6724 (.fork 6723 (.one 6723 Outputs.chunk06723) (.one 6724
    Outputs.chunk06724)) (.one 6725 Outputs.chunk06725)) (.fork 6727 (.fork 6726 (.one 6726 Outputs.chunk06726)
    (.one 6727 Outputs.chunk06727)) (.one 6728 Outputs.chunk06728))) (.fork 6731 (.fork 6730 (.fork 6729 (.one 6729
    Outputs.chunk06729) (.one 6730 Outputs.chunk06730)) (.one 6731 Outputs.chunk06731)) (.fork 6733 (.fork 6732
    (.one 6732 Outputs.chunk06732) (.one 6733 Outputs.chunk06733)) (.one 6734 Outputs.chunk06734)))) (.fork 6740
    (.fork 6737 (.fork 6736 (.fork 6735 (.one 6735 Outputs.chunk06735) (.one 6736 Outputs.chunk06736)) (.one 6737
    Outputs.chunk06737)) (.fork 6739 (.fork 6738 (.one 6738 Outputs.chunk06738) (.one 6739 Outputs.chunk06739))
    (.one 6740 Outputs.chunk06740))) (.fork 6743 (.fork 6742 (.fork 6741 (.one 6741 Outputs.chunk06741) (.one 6742
    Outputs.chunk06742)) (.one 6743 Outputs.chunk06743)) (.fork 6744 (.one 6744 Outputs.chunk06744) (.one 6745
    Outputs.chunk06745))))) (.fork 6757 (.fork 6751 (.fork 6748 (.fork 6747 (.fork 6746 (.one 6746
    Outputs.chunk06746) (.one 6747 Outputs.chunk06747)) (.one 6748 Outputs.chunk06748)) (.fork 6750 (.fork 6749
    (.one 6749 Outputs.chunk06749) (.one 6750 Outputs.chunk06750)) (.one 6751 Outputs.chunk06751))) (.fork 6754
    (.fork 6753 (.fork 6752 (.one 6752 Outputs.chunk06752) (.one 6753 Outputs.chunk06753)) (.one 6754
    Outputs.chunk06754)) (.fork 6756 (.fork 6755 (.one 6755 Outputs.chunk06755) (.one 6756 Outputs.chunk06756))
    (.one 6757 Outputs.chunk06757)))) (.fork 6763 (.fork 6760 (.fork 6759 (.fork 6758 (.one 6758 Outputs.chunk06758)
    (.one 6759 Outputs.chunk06759)) (.one 6760 Outputs.chunk06760)) (.fork 6762 (.fork 6761 (.one 6761
    Outputs.chunk06761) (.one 6762 Outputs.chunk06762)) (.one 6763 Outputs.chunk06763))) (.fork 6766 (.fork 6765
    (.fork 6764 (.one 6764 Outputs.chunk06764) (.one 6765 Outputs.chunk06765)) (.one 6766 Outputs.chunk06766))
    (.fork 6767 (.one 6767 Outputs.chunk06767) (.one 6768 Outputs.chunk06768))))))))
  cstart := ChunkTree.get (.fork 50 (.fork 37 (.one 37 CopyStarts.chunk00037) (.one 50 CopyStarts.chunk00050))
    (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 59 CopyStarts.chunk00059)))
  copy := ChunkTree.get (.fork 461 (.fork 284 (.fork 278 (.fork 275 (.fork 274 (.one 274 Copies.chunk00274) (.one 275
    Copies.chunk00275)) (.fork 277 (.one 277 Copies.chunk00277) (.one 278 Copies.chunk00278))) (.fork 281 (.fork 280
    (.one 280 Copies.chunk00280) (.one 281 Copies.chunk00281)) (.fork 283 (.one 283 Copies.chunk00283) (.one 284
    Copies.chunk00284)))) (.fork 288 (.fork 286 (.fork 285 (.one 285 Copies.chunk00285) (.one 286 Copies.chunk00286))
    (.fork 287 (.one 287 Copies.chunk00287) (.one 288 Copies.chunk00288))) (.fork 293 (.fork 292 (.one 292
    Copies.chunk00292) (.one 293 Copies.chunk00293)) (.one 461 Copies.chunk00461)))) (.fork 468 (.fork 465 (.fork 463
    (.fork 462 (.one 462 Copies.chunk00462) (.one 463 Copies.chunk00463)) (.fork 464 (.one 464 Copies.chunk00464)
    (.one 465 Copies.chunk00465))) (.fork 467 (.fork 466 (.one 466 Copies.chunk00466) (.one 467 Copies.chunk00467))
    (.one 468 Copies.chunk00468))) (.fork 546 (.fork 544 (.fork 543 (.one 543 Copies.chunk00543) (.one 544
    Copies.chunk00544)) (.fork 545 (.one 545 Copies.chunk00545) (.one 546 Copies.chunk00546))) (.fork 548 (.fork 547
    (.one 547 Copies.chunk00547) (.one 548 Copies.chunk00548)) (.one 549 Copies.chunk00549)))))
  label := ChunkTree.get (.one 15 Labels.chunk00015)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 120832 to 120839. -/
theorem rows000 : run test 120832 8 = true := by decide +kernel
/-- Rows 120840 to 120847. -/
theorem rows001 : run test 120840 8 = true := by decide +kernel
/-- Rows 120848 to 120855. -/
theorem rows002 : run test 120848 8 = true := by decide +kernel
/-- Rows 120856 to 120863. -/
theorem rows003 : run test 120856 8 = true := by decide +kernel
/-- Rows 120864 to 120871. -/
theorem rows004 : run test 120864 8 = true := by decide +kernel
/-- Rows 120872 to 120879. -/
theorem rows005 : run test 120872 8 = true := by decide +kernel
/-- Rows 120880 to 120887. -/
theorem rows006 : run test 120880 8 = true := by decide +kernel
/-- Rows 120888 to 120895. -/
theorem rows007 : run test 120888 8 = true := by decide +kernel
/-- Rows 120896 to 120903. -/
theorem rows008 : run test 120896 8 = true := by decide +kernel
/-- Rows 120904 to 120911. -/
theorem rows009 : run test 120904 8 = true := by decide +kernel
/-- Rows 120912 to 120919. -/
theorem rows010 : run test 120912 8 = true := by decide +kernel
/-- Rows 120920 to 120927. -/
theorem rows011 : run test 120920 8 = true := by decide +kernel
/-- Rows 120928 to 120935. -/
theorem rows012 : run test 120928 8 = true := by decide +kernel
/-- Rows 120936 to 120943. -/
theorem rows013 : run test 120936 8 = true := by decide +kernel
/-- Rows 120944 to 120951. -/
theorem rows014 : run test 120944 8 = true := by decide +kernel
/-- Rows 120952 to 120959. -/
theorem rows015 : run test 120952 8 = true := by decide +kernel
/-- Rows 120960 to 120967. -/
theorem rows016 : run test 120960 8 = true := by decide +kernel
/-- Rows 120968 to 120975. -/
theorem rows017 : run test 120968 8 = true := by decide +kernel
/-- Rows 120976 to 120983. -/
theorem rows018 : run test 120976 8 = true := by decide +kernel
/-- Rows 120984 to 120991. -/
theorem rows019 : run test 120984 8 = true := by decide +kernel
/-- Rows 120992 to 120999. -/
theorem rows020 : run test 120992 8 = true := by decide +kernel
/-- Rows 121000 to 121007. -/
theorem rows021 : run test 121000 8 = true := by decide +kernel
/-- Rows 121008 to 121015. -/
theorem rows022 : run test 121008 8 = true := by decide +kernel
/-- Rows 121016 to 121023. -/
theorem rows023 : run test 121016 8 = true := by decide +kernel
/-- Rows 121024 to 121031. -/
theorem rows024 : run test 121024 8 = true := by decide +kernel
/-- Rows 121032 to 121039. -/
theorem rows025 : run test 121032 8 = true := by decide +kernel
/-- Rows 121040 to 121047. -/
theorem rows026 : run test 121040 8 = true := by decide +kernel
/-- Rows 121048 to 121055. -/
theorem rows027 : run test 121048 8 = true := by decide +kernel
/-- Rows 121056 to 121063. -/
theorem rows028 : run test 121056 8 = true := by decide +kernel
/-- Rows 121064 to 121071. -/
theorem rows029 : run test 121064 8 = true := by decide +kernel
/-- Rows 121072 to 121079. -/
theorem rows030 : run test 121072 8 = true := by decide +kernel
/-- Rows 121080 to 121087. -/
theorem rows031 : run test 121080 8 = true := by decide +kernel
/-- Rows 121088 to 121095. -/
theorem rows032 : run test 121088 8 = true := by decide +kernel
/-- Rows 121096 to 121103. -/
theorem rows033 : run test 121096 8 = true := by decide +kernel
/-- Rows 121104 to 121111. -/
theorem rows034 : run test 121104 8 = true := by decide +kernel
/-- Rows 121112 to 121119. -/
theorem rows035 : run test 121112 8 = true := by decide +kernel
/-- Rows 121120 to 121127. -/
theorem rows036 : run test 121120 8 = true := by decide +kernel
/-- Rows 121128 to 121135. -/
theorem rows037 : run test 121128 8 = true := by decide +kernel
/-- Rows 121136 to 121143. -/
theorem rows038 : run test 121136 8 = true := by decide +kernel
/-- Rows 121144 to 121151. -/
theorem rows039 : run test 121144 8 = true := by decide +kernel
/-- Rows 121152 to 121159. -/
theorem rows040 : run test 121152 8 = true := by decide +kernel
/-- Rows 121160 to 121167. -/
theorem rows041 : run test 121160 8 = true := by decide +kernel
/-- Rows 121168 to 121175. -/
theorem rows042 : run test 121168 8 = true := by decide +kernel
/-- Rows 121176 to 121183. -/
theorem rows043 : run test 121176 8 = true := by decide +kernel
/-- Rows 121184 to 121191. -/
theorem rows044 : run test 121184 8 = true := by decide +kernel
/-- Rows 121192 to 121199. -/
theorem rows045 : run test 121192 8 = true := by decide +kernel
/-- Rows 121200 to 121207. -/
theorem rows046 : run test 121200 8 = true := by decide +kernel
/-- Rows 121208 to 121215. -/
theorem rows047 : run test 121208 8 = true := by decide +kernel
/-- Rows 121216 to 121223. -/
theorem rows048 : run test 121216 8 = true := by decide +kernel
/-- Rows 121224 to 121231. -/
theorem rows049 : run test 121224 8 = true := by decide +kernel
/-- Rows 121232 to 121239. -/
theorem rows050 : run test 121232 8 = true := by decide +kernel
/-- Rows 121240 to 121247. -/
theorem rows051 : run test 121240 8 = true := by decide +kernel
/-- Rows 121248 to 121255. -/
theorem rows052 : run test 121248 8 = true := by decide +kernel
/-- Rows 121256 to 121263. -/
theorem rows053 : run test 121256 8 = true := by decide +kernel
/-- Rows 121264 to 121271. -/
theorem rows054 : run test 121264 8 = true := by decide +kernel
/-- Rows 121272 to 121279. -/
theorem rows055 : run test 121272 8 = true := by decide +kernel
/-- Rows 121280 to 121287. -/
theorem rows056 : run test 121280 8 = true := by decide +kernel
/-- Rows 121288 to 121295. -/
theorem rows057 : run test 121288 8 = true := by decide +kernel
/-- Rows 121296 to 121303. -/
theorem rows058 : run test 121296 8 = true := by decide +kernel
/-- Rows 121304 to 121311. -/
theorem rows059 : run test 121304 8 = true := by decide +kernel
/-- Rows 121312 to 121319. -/
theorem rows060 : run test 121312 8 = true := by decide +kernel
/-- Rows 121320 to 121327. -/
theorem rows061 : run test 121320 8 = true := by decide +kernel
/-- Rows 121328 to 121335. -/
theorem rows062 : run test 121328 8 = true := by decide +kernel
/-- Rows 121336 to 121343. -/
theorem rows063 : run test 121336 8 = true := by decide +kernel
/-- Rows 121344 to 121351. -/
theorem rows064 : run test 121344 8 = true := by decide +kernel
/-- Rows 121352 to 121359. -/
theorem rows065 : run test 121352 8 = true := by decide +kernel
/-- Rows 121360 to 121367. -/
theorem rows066 : run test 121360 8 = true := by decide +kernel
/-- Rows 121368 to 121375. -/
theorem rows067 : run test 121368 8 = true := by decide +kernel
/-- Rows 121376 to 121383. -/
theorem rows068 : run test 121376 8 = true := by decide +kernel
/-- Rows 121384 to 121391. -/
theorem rows069 : run test 121384 8 = true := by decide +kernel
/-- Rows 121392 to 121399. -/
theorem rows070 : run test 121392 8 = true := by decide +kernel
/-- Rows 121400 to 121407. -/
theorem rows071 : run test 121400 8 = true := by decide +kernel
/-- Rows 121408 to 121415. -/
theorem rows072 : run test 121408 8 = true := by decide +kernel
/-- Rows 121416 to 121423. -/
theorem rows073 : run test 121416 8 = true := by decide +kernel
/-- Rows 121424 to 121431. -/
theorem rows074 : run test 121424 8 = true := by decide +kernel
/-- Rows 121432 to 121439. -/
theorem rows075 : run test 121432 8 = true := by decide +kernel
/-- Rows 121440 to 121447. -/
theorem rows076 : run test 121440 8 = true := by decide +kernel
/-- Rows 121448 to 121455. -/
theorem rows077 : run test 121448 8 = true := by decide +kernel
/-- Rows 121456 to 121463. -/
theorem rows078 : run test 121456 8 = true := by decide +kernel
/-- Rows 121464 to 121471. -/
theorem rows079 : run test 121464 8 = true := by decide +kernel
/-- Rows 121472 to 121479. -/
theorem rows080 : run test 121472 8 = true := by decide +kernel
/-- Rows 121480 to 121487. -/
theorem rows081 : run test 121480 8 = true := by decide +kernel
/-- Rows 121488 to 121495. -/
theorem rows082 : run test 121488 8 = true := by decide +kernel
/-- Rows 121496 to 121503. -/
theorem rows083 : run test 121496 8 = true := by decide +kernel
/-- Rows 121504 to 121511. -/
theorem rows084 : run test 121504 8 = true := by decide +kernel
/-- Rows 121512 to 121519. -/
theorem rows085 : run test 121512 8 = true := by decide +kernel
/-- Rows 121520 to 121527. -/
theorem rows086 : run test 121520 8 = true := by decide +kernel
/-- Rows 121528 to 121535. -/
theorem rows087 : run test 121528 8 = true := by decide +kernel
/-- Rows 121536 to 121543. -/
theorem rows088 : run test 121536 8 = true := by decide +kernel
/-- Rows 121544 to 121551. -/
theorem rows089 : run test 121544 8 = true := by decide +kernel
/-- Rows 121552 to 121559. -/
theorem rows090 : run test 121552 8 = true := by decide +kernel
/-- Rows 121560 to 121567. -/
theorem rows091 : run test 121560 8 = true := by decide +kernel
/-- Rows 121568 to 121575. -/
theorem rows092 : run test 121568 8 = true := by decide +kernel
/-- Rows 121576 to 121583. -/
theorem rows093 : run test 121576 8 = true := by decide +kernel
/-- Rows 121584 to 121591. -/
theorem rows094 : run test 121584 8 = true := by decide +kernel
/-- Rows 121592 to 121599. -/
theorem rows095 : run test 121592 8 = true := by decide +kernel
/-- Rows 121600 to 121607. -/
theorem rows096 : run test 121600 8 = true := by decide +kernel
/-- Rows 121608 to 121615. -/
theorem rows097 : run test 121608 8 = true := by decide +kernel
/-- Rows 121616 to 121623. -/
theorem rows098 : run test 121616 8 = true := by decide +kernel
/-- Rows 121624 to 121631. -/
theorem rows099 : run test 121624 8 = true := by decide +kernel
/-- Rows 121632 to 121639. -/
theorem rows100 : run test 121632 8 = true := by decide +kernel
/-- Rows 121640 to 121647. -/
theorem rows101 : run test 121640 8 = true := by decide +kernel
/-- Rows 121648 to 121655. -/
theorem rows102 : run test 121648 8 = true := by decide +kernel
/-- Rows 121656 to 121663. -/
theorem rows103 : run test 121656 8 = true := by decide +kernel
/-- Rows 121664 to 121671. -/
theorem rows104 : run test 121664 8 = true := by decide +kernel
/-- Rows 121672 to 121679. -/
theorem rows105 : run test 121672 8 = true := by decide +kernel
/-- Rows 121680 to 121687. -/
theorem rows106 : run test 121680 8 = true := by decide +kernel
/-- Rows 121688 to 121695. -/
theorem rows107 : run test 121688 8 = true := by decide +kernel
/-- Rows 121696 to 121703. -/
theorem rows108 : run test 121696 8 = true := by decide +kernel
/-- Rows 121704 to 121711. -/
theorem rows109 : run test 121704 8 = true := by decide +kernel
/-- Rows 121712 to 121719. -/
theorem rows110 : run test 121712 8 = true := by decide +kernel
/-- Rows 121720 to 121727. -/
theorem rows111 : run test 121720 8 = true := by decide +kernel
/-- Rows 121728 to 121735. -/
theorem rows112 : run test 121728 8 = true := by decide +kernel
/-- Rows 121736 to 121743. -/
theorem rows113 : run test 121736 8 = true := by decide +kernel
/-- Rows 121744 to 121751. -/
theorem rows114 : run test 121744 8 = true := by decide +kernel
/-- Rows 121752 to 121759. -/
theorem rows115 : run test 121752 8 = true := by decide +kernel
/-- Rows 121760 to 121767. -/
theorem rows116 : run test 121760 8 = true := by decide +kernel
/-- Rows 121768 to 121775. -/
theorem rows117 : run test 121768 8 = true := by decide +kernel
/-- Rows 121776 to 121783. -/
theorem rows118 : run test 121776 8 = true := by decide +kernel
/-- Rows 121784 to 121791. -/
theorem rows119 : run test 121784 8 = true := by decide +kernel
/-- Rows 121792 to 121799. -/
theorem rows120 : run test 121792 8 = true := by decide +kernel
/-- Rows 121800 to 121807. -/
theorem rows121 : run test 121800 8 = true := by decide +kernel
/-- Rows 121808 to 121815. -/
theorem rows122 : run test 121808 8 = true := by decide +kernel
/-- Rows 121816 to 121823. -/
theorem rows123 : run test 121816 8 = true := by decide +kernel
/-- Rows 121824 to 121831. -/
theorem rows124 : run test 121824 8 = true := by decide +kernel
/-- Rows 121832 to 121839. -/
theorem rows125 : run test 121832 8 = true := by decide +kernel
/-- Rows 121840 to 121847. -/
theorem rows126 : run test 121840 8 = true := by decide +kernel
/-- Rows 121848 to 121855. -/
theorem rows127 : run test 121848 8 = true := by decide +kernel

/-- Rows 120832 to 120959 pass. -/
theorem upto0016 : Upto test 120832 128 :=
  Upto.nil (p := test) (a := 120832) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 120832 to 121087 pass. -/
theorem upto0032 : Upto test 120832 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 120832 to 121215 pass. -/
theorem upto0048 : Upto test 120832 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 120832 to 121343 pass. -/
theorem upto0064 : Upto test 120832 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 120832 to 121471 pass. -/
theorem upto0080 : Upto test 120832 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 120832 to 121599 pass. -/
theorem upto0096 : Upto test 120832 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 120832 to 121727 pass. -/
theorem upto0112 : Upto test 120832 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 120832 to 121855 pass. -/
theorem rows : Upto test 120832 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part118

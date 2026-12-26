import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part069
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part110
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part112

/-! Rows 158720 to 159743 of the row test, window 155 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part155` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part155
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[402,468,469,470,471,472,615,616,617,619,620,621,622,623],[155],[50,
    58,59,76,77,78],[5458,6561,6562,6566,6567,6568,6569,6570,6571,6572,6573,6574,6575,6576,6577,6578,6579,6580,6581,
    6582,6583,6585,6586,6587,6588,6589,6590,6591,6592,6594,6595,6596,6597,6598,6599,6600,6601,6602,6603,6604,6605,
    6606,6607,6608,6609,6610,6611,6612,6613,6614,6615,6616,6617,6618,6619,6620,6621,6622,6623,6624,6625,6626,6627,
    6628,6629,6630,6631,6632,6633,6634,6635,6636,6637,6638,6639,6640,6641,6642,6643,6644,6645,6646,6647,6648,6649,
    6650,6651,6652,6653,6654,6655,6656,6657,6658,6659,6660,6662,6663,6664,6665,6666,6667,6668,6669,6670,6672,6673,
    6674,6675,6676,8653,8654,8655,8656,8657,8660,8661,8662,8664,8666,8667,8668,8669,8710,8711,8712,8713,8714,8715,
    8716,8717,8718,8719,8720,8721,8722,8723,8724,8725,8726,8727,8728,8729,8730,8731,8732,8733,8734,8735,8736,8737,
    8738,8739,8740,8741,8742,8743,8744,8745,8746,8747,8748,8749,8750,8751,8752,8753,8754,8755,8756,8757,8758,8759,
    8760,8761,8762,8763,8764,8765,8766,8767,8768,8769,8770,8771,8772,8773,8774,8775,8776,8777,8778,8779],[50,58,59,76,
    77,78],[452,453,536,538,539,540,541,542,543,544,545,589,590,597,599,600],[18,19],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 615 (.fork 470 (.fork 468 (.fork 402 (.one 402 Edges.chunk00402) (.one 468
    Edges.chunk00468)) (.fork 469 (.one 469 Edges.chunk00469) (.one 470 Edges.chunk00470))) (.fork 472 (.fork 471
    (.one 471 Edges.chunk00471) (.one 472 Edges.chunk00472)) (.one 615 Edges.chunk00615))) (.fork 620 (.fork 617
    (.fork 616 (.one 616 Edges.chunk00616) (.one 617 Edges.chunk00617)) (.fork 619 (.one 619 Edges.chunk00619)
    (.one 620 Edges.chunk00620))) (.fork 622 (.fork 621 (.one 621 Edges.chunk00621) (.one 622 Edges.chunk00622))
    (.one 623 Edges.chunk00623))))
  gauge := ChunkTree.get (.one 155 Gauges.chunk00155)
  start := ChunkTree.get (.fork 59 (.fork 58 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 58
    OutputStarts.chunk00058)) (.one 59 OutputStarts.chunk00059)) (.fork 77 (.fork 76 (.one 76
    OutputStarts.chunk00076) (.one 77 OutputStarts.chunk00077)) (.one 78 OutputStarts.chunk00078)))
  out := ChunkTree.get (.fork 6662 (.fork 6613 (.fork 6588 (.fork 6575 (.fork 6569 (.fork 6566 (.fork 6561
    (.fork 5458 (.one 5458 Outputs.chunk05458) (.one 6561 Outputs.chunk06561)) (.fork 6562 (.one 6562
    Outputs.chunk06562) (.one 6566 Outputs.chunk06566))) (.fork 6568 (.fork 6567 (.one 6567 Outputs.chunk06567)
    (.one 6568 Outputs.chunk06568)) (.one 6569 Outputs.chunk06569))) (.fork 6572 (.fork 6571 (.fork 6570 (.one 6570
    Outputs.chunk06570) (.one 6571 Outputs.chunk06571)) (.one 6572 Outputs.chunk06572)) (.fork 6574 (.fork 6573
    (.one 6573 Outputs.chunk06573) (.one 6574 Outputs.chunk06574)) (.one 6575 Outputs.chunk06575)))) (.fork 6581
    (.fork 6578 (.fork 6577 (.fork 6576 (.one 6576 Outputs.chunk06576) (.one 6577 Outputs.chunk06577)) (.one 6578
    Outputs.chunk06578)) (.fork 6580 (.fork 6579 (.one 6579 Outputs.chunk06579) (.one 6580 Outputs.chunk06580))
    (.one 6581 Outputs.chunk06581))) (.fork 6585 (.fork 6583 (.fork 6582 (.one 6582 Outputs.chunk06582) (.one 6583
    Outputs.chunk06583)) (.one 6585 Outputs.chunk06585)) (.fork 6587 (.fork 6586 (.one 6586 Outputs.chunk06586)
    (.one 6587 Outputs.chunk06587)) (.one 6588 Outputs.chunk06588))))) (.fork 6601 (.fork 6595 (.fork 6591
    (.fork 6590 (.fork 6589 (.one 6589 Outputs.chunk06589) (.one 6590 Outputs.chunk06590)) (.one 6591
    Outputs.chunk06591)) (.fork 6594 (.fork 6592 (.one 6592 Outputs.chunk06592) (.one 6594 Outputs.chunk06594))
    (.one 6595 Outputs.chunk06595))) (.fork 6598 (.fork 6597 (.fork 6596 (.one 6596 Outputs.chunk06596) (.one 6597
    Outputs.chunk06597)) (.one 6598 Outputs.chunk06598)) (.fork 6600 (.fork 6599 (.one 6599 Outputs.chunk06599)
    (.one 6600 Outputs.chunk06600)) (.one 6601 Outputs.chunk06601)))) (.fork 6607 (.fork 6604 (.fork 6603 (.fork 6602
    (.one 6602 Outputs.chunk06602) (.one 6603 Outputs.chunk06603)) (.one 6604 Outputs.chunk06604)) (.fork 6606
    (.fork 6605 (.one 6605 Outputs.chunk06605) (.one 6606 Outputs.chunk06606)) (.one 6607 Outputs.chunk06607)))
    (.fork 6610 (.fork 6609 (.fork 6608 (.one 6608 Outputs.chunk06608) (.one 6609 Outputs.chunk06609)) (.one 6610
    Outputs.chunk06610)) (.fork 6612 (.fork 6611 (.one 6611 Outputs.chunk06611) (.one 6612 Outputs.chunk06612))
    (.one 6613 Outputs.chunk06613)))))) (.fork 6637 (.fork 6625 (.fork 6619 (.fork 6616 (.fork 6615 (.fork 6614
    (.one 6614 Outputs.chunk06614) (.one 6615 Outputs.chunk06615)) (.one 6616 Outputs.chunk06616)) (.fork 6618
    (.fork 6617 (.one 6617 Outputs.chunk06617) (.one 6618 Outputs.chunk06618)) (.one 6619 Outputs.chunk06619)))
    (.fork 6622 (.fork 6621 (.fork 6620 (.one 6620 Outputs.chunk06620) (.one 6621 Outputs.chunk06621)) (.one 6622
    Outputs.chunk06622)) (.fork 6624 (.fork 6623 (.one 6623 Outputs.chunk06623) (.one 6624 Outputs.chunk06624))
    (.one 6625 Outputs.chunk06625)))) (.fork 6631 (.fork 6628 (.fork 6627 (.fork 6626 (.one 6626 Outputs.chunk06626)
    (.one 6627 Outputs.chunk06627)) (.one 6628 Outputs.chunk06628)) (.fork 6630 (.fork 6629 (.one 6629
    Outputs.chunk06629) (.one 6630 Outputs.chunk06630)) (.one 6631 Outputs.chunk06631))) (.fork 6634 (.fork 6633
    (.fork 6632 (.one 6632 Outputs.chunk06632) (.one 6633 Outputs.chunk06633)) (.one 6634 Outputs.chunk06634))
    (.fork 6636 (.fork 6635 (.one 6635 Outputs.chunk06635) (.one 6636 Outputs.chunk06636)) (.one 6637
    Outputs.chunk06637))))) (.fork 6649 (.fork 6643 (.fork 6640 (.fork 6639 (.fork 6638 (.one 6638
    Outputs.chunk06638) (.one 6639 Outputs.chunk06639)) (.one 6640 Outputs.chunk06640)) (.fork 6642 (.fork 6641
    (.one 6641 Outputs.chunk06641) (.one 6642 Outputs.chunk06642)) (.one 6643 Outputs.chunk06643))) (.fork 6646
    (.fork 6645 (.fork 6644 (.one 6644 Outputs.chunk06644) (.one 6645 Outputs.chunk06645)) (.one 6646
    Outputs.chunk06646)) (.fork 6648 (.fork 6647 (.one 6647 Outputs.chunk06647) (.one 6648 Outputs.chunk06648))
    (.one 6649 Outputs.chunk06649)))) (.fork 6655 (.fork 6652 (.fork 6651 (.fork 6650 (.one 6650 Outputs.chunk06650)
    (.one 6651 Outputs.chunk06651)) (.one 6652 Outputs.chunk06652)) (.fork 6654 (.fork 6653 (.one 6653
    Outputs.chunk06653) (.one 6654 Outputs.chunk06654)) (.one 6655 Outputs.chunk06655))) (.fork 6658 (.fork 6657
    (.fork 6656 (.one 6656 Outputs.chunk06656) (.one 6657 Outputs.chunk06657)) (.one 6658 Outputs.chunk06658))
    (.fork 6660 (.fork 6659 (.one 6659 Outputs.chunk06659) (.one 6660 Outputs.chunk06660)) (.one 6662
    Outputs.chunk06662))))))) (.fork 8731 (.fork 8667 (.fork 6675 (.fork 6668 (.fork 6665 (.fork 6664 (.fork 6663
    (.one 6663 Outputs.chunk06663) (.one 6664 Outputs.chunk06664)) (.one 6665 Outputs.chunk06665)) (.fork 6667
    (.fork 6666 (.one 6666 Outputs.chunk06666) (.one 6667 Outputs.chunk06667)) (.one 6668 Outputs.chunk06668)))
    (.fork 6672 (.fork 6670 (.fork 6669 (.one 6669 Outputs.chunk06669) (.one 6670 Outputs.chunk06670)) (.one 6672
    Outputs.chunk06672)) (.fork 6674 (.fork 6673 (.one 6673 Outputs.chunk06673) (.one 6674 Outputs.chunk06674))
    (.one 6675 Outputs.chunk06675)))) (.fork 8657 (.fork 8654 (.fork 8653 (.fork 6676 (.one 6676 Outputs.chunk06676)
    (.one 8653 Outputs.chunk08653)) (.one 8654 Outputs.chunk08654)) (.fork 8656 (.fork 8655 (.one 8655
    Outputs.chunk08655) (.one 8656 Outputs.chunk08656)) (.one 8657 Outputs.chunk08657))) (.fork 8662 (.fork 8661
    (.fork 8660 (.one 8660 Outputs.chunk08660) (.one 8661 Outputs.chunk08661)) (.one 8662 Outputs.chunk08662))
    (.fork 8666 (.fork 8664 (.one 8664 Outputs.chunk08664) (.one 8666 Outputs.chunk08666)) (.one 8667
    Outputs.chunk08667))))) (.fork 8719 (.fork 8713 (.fork 8710 (.fork 8669 (.fork 8668 (.one 8668
    Outputs.chunk08668) (.one 8669 Outputs.chunk08669)) (.one 8710 Outputs.chunk08710)) (.fork 8712 (.fork 8711
    (.one 8711 Outputs.chunk08711) (.one 8712 Outputs.chunk08712)) (.one 8713 Outputs.chunk08713))) (.fork 8716
    (.fork 8715 (.fork 8714 (.one 8714 Outputs.chunk08714) (.one 8715 Outputs.chunk08715)) (.one 8716
    Outputs.chunk08716)) (.fork 8718 (.fork 8717 (.one 8717 Outputs.chunk08717) (.one 8718 Outputs.chunk08718))
    (.one 8719 Outputs.chunk08719)))) (.fork 8725 (.fork 8722 (.fork 8721 (.fork 8720 (.one 8720 Outputs.chunk08720)
    (.one 8721 Outputs.chunk08721)) (.one 8722 Outputs.chunk08722)) (.fork 8724 (.fork 8723 (.one 8723
    Outputs.chunk08723) (.one 8724 Outputs.chunk08724)) (.one 8725 Outputs.chunk08725))) (.fork 8728 (.fork 8727
    (.fork 8726 (.one 8726 Outputs.chunk08726) (.one 8727 Outputs.chunk08727)) (.one 8728 Outputs.chunk08728))
    (.fork 8730 (.fork 8729 (.one 8729 Outputs.chunk08729) (.one 8730 Outputs.chunk08730)) (.one 8731
    Outputs.chunk08731)))))) (.fork 8755 (.fork 8743 (.fork 8737 (.fork 8734 (.fork 8733 (.fork 8732 (.one 8732
    Outputs.chunk08732) (.one 8733 Outputs.chunk08733)) (.one 8734 Outputs.chunk08734)) (.fork 8736 (.fork 8735
    (.one 8735 Outputs.chunk08735) (.one 8736 Outputs.chunk08736)) (.one 8737 Outputs.chunk08737))) (.fork 8740
    (.fork 8739 (.fork 8738 (.one 8738 Outputs.chunk08738) (.one 8739 Outputs.chunk08739)) (.one 8740
    Outputs.chunk08740)) (.fork 8742 (.fork 8741 (.one 8741 Outputs.chunk08741) (.one 8742 Outputs.chunk08742))
    (.one 8743 Outputs.chunk08743)))) (.fork 8749 (.fork 8746 (.fork 8745 (.fork 8744 (.one 8744 Outputs.chunk08744)
    (.one 8745 Outputs.chunk08745)) (.one 8746 Outputs.chunk08746)) (.fork 8748 (.fork 8747 (.one 8747
    Outputs.chunk08747) (.one 8748 Outputs.chunk08748)) (.one 8749 Outputs.chunk08749))) (.fork 8752 (.fork 8751
    (.fork 8750 (.one 8750 Outputs.chunk08750) (.one 8751 Outputs.chunk08751)) (.one 8752 Outputs.chunk08752))
    (.fork 8754 (.fork 8753 (.one 8753 Outputs.chunk08753) (.one 8754 Outputs.chunk08754)) (.one 8755
    Outputs.chunk08755))))) (.fork 8767 (.fork 8761 (.fork 8758 (.fork 8757 (.fork 8756 (.one 8756
    Outputs.chunk08756) (.one 8757 Outputs.chunk08757)) (.one 8758 Outputs.chunk08758)) (.fork 8760 (.fork 8759
    (.one 8759 Outputs.chunk08759) (.one 8760 Outputs.chunk08760)) (.one 8761 Outputs.chunk08761))) (.fork 8764
    (.fork 8763 (.fork 8762 (.one 8762 Outputs.chunk08762) (.one 8763 Outputs.chunk08763)) (.one 8764
    Outputs.chunk08764)) (.fork 8766 (.fork 8765 (.one 8765 Outputs.chunk08765) (.one 8766 Outputs.chunk08766))
    (.one 8767 Outputs.chunk08767)))) (.fork 8773 (.fork 8770 (.fork 8769 (.fork 8768 (.one 8768 Outputs.chunk08768)
    (.one 8769 Outputs.chunk08769)) (.one 8770 Outputs.chunk08770)) (.fork 8772 (.fork 8771 (.one 8771
    Outputs.chunk08771) (.one 8772 Outputs.chunk08772)) (.one 8773 Outputs.chunk08773))) (.fork 8776 (.fork 8775
    (.fork 8774 (.one 8774 Outputs.chunk08774) (.one 8775 Outputs.chunk08775)) (.one 8776 Outputs.chunk08776))
    (.fork 8778 (.fork 8777 (.one 8777 Outputs.chunk08777) (.one 8778 Outputs.chunk08778)) (.one 8779
    Outputs.chunk08779))))))))
  cstart := ChunkTree.get (.fork 59 (.fork 58 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 58
    CopyStarts.chunk00058)) (.one 59 CopyStarts.chunk00059)) (.fork 77 (.fork 76 (.one 76 CopyStarts.chunk00076)
    (.one 77 CopyStarts.chunk00077)) (.one 78 CopyStarts.chunk00078)))
  copy := ChunkTree.get (.fork 542 (.fork 538 (.fork 453 (.fork 452 (.one 452 Copies.chunk00452) (.one 453
    Copies.chunk00453)) (.fork 536 (.one 536 Copies.chunk00536) (.one 538 Copies.chunk00538))) (.fork 540 (.fork 539
    (.one 539 Copies.chunk00539) (.one 540 Copies.chunk00540)) (.fork 541 (.one 541 Copies.chunk00541) (.one 542
    Copies.chunk00542)))) (.fork 589 (.fork 544 (.fork 543 (.one 543 Copies.chunk00543) (.one 544 Copies.chunk00544))
    (.fork 545 (.one 545 Copies.chunk00545) (.one 589 Copies.chunk00589))) (.fork 597 (.fork 590 (.one 590
    Copies.chunk00590) (.one 597 Copies.chunk00597)) (.fork 599 (.one 599 Copies.chunk00599) (.one 600
    Copies.chunk00600)))))
  label := ChunkTree.get (.fork 18 (.one 18 Labels.chunk00018) (.one 19 Labels.chunk00019))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 158720 to 158727. -/
theorem rows000 : run test 158720 8 = true := by decide +kernel
/-- Rows 158728 to 158735. -/
theorem rows001 : run test 158728 8 = true := by decide +kernel
/-- Rows 158736 to 158743. -/
theorem rows002 : run test 158736 8 = true := by decide +kernel
/-- Rows 158744 to 158751. -/
theorem rows003 : run test 158744 8 = true := by decide +kernel
/-- Rows 158752 to 158759. -/
theorem rows004 : run test 158752 8 = true := by decide +kernel
/-- Rows 158760 to 158767. -/
theorem rows005 : run test 158760 8 = true := by decide +kernel
/-- Rows 158768 to 158775. -/
theorem rows006 : run test 158768 8 = true := by decide +kernel
/-- Rows 158776 to 158783. -/
theorem rows007 : run test 158776 8 = true := by decide +kernel
/-- Rows 158784 to 158791. -/
theorem rows008 : run test 158784 8 = true := by decide +kernel
/-- Rows 158792 to 158799. -/
theorem rows009 : run test 158792 8 = true := by decide +kernel
/-- Rows 158800 to 158807. -/
theorem rows010 : run test 158800 8 = true := by decide +kernel
/-- Rows 158808 to 158815. -/
theorem rows011 : run test 158808 8 = true := by decide +kernel
/-- Rows 158816 to 158823. -/
theorem rows012 : run test 158816 8 = true := by decide +kernel
/-- Rows 158824 to 158831. -/
theorem rows013 : run test 158824 8 = true := by decide +kernel
/-- Rows 158832 to 158839. -/
theorem rows014 : run test 158832 8 = true := by decide +kernel
/-- Rows 158840 to 158847. -/
theorem rows015 : run test 158840 8 = true := by decide +kernel
/-- Rows 158848 to 158855. -/
theorem rows016 : run test 158848 8 = true := by decide +kernel
/-- Rows 158856 to 158863. -/
theorem rows017 : run test 158856 8 = true := by decide +kernel
/-- Rows 158864 to 158871. -/
theorem rows018 : run test 158864 8 = true := by decide +kernel
/-- Rows 158872 to 158879. -/
theorem rows019 : run test 158872 8 = true := by decide +kernel
/-- Rows 158880 to 158887. -/
theorem rows020 : run test 158880 8 = true := by decide +kernel
/-- Rows 158888 to 158895. -/
theorem rows021 : run test 158888 8 = true := by decide +kernel
/-- Rows 158896 to 158903. -/
theorem rows022 : run test 158896 8 = true := by decide +kernel
/-- Rows 158904 to 158911. -/
theorem rows023 : run test 158904 8 = true := by decide +kernel
/-- Rows 158912 to 158919. -/
theorem rows024 : run test 158912 8 = true := by decide +kernel
/-- Rows 158920 to 158927. -/
theorem rows025 : run test 158920 8 = true := by decide +kernel
/-- Rows 158928 to 158935. -/
theorem rows026 : run test 158928 8 = true := by decide +kernel
/-- Rows 158936 to 158943. -/
theorem rows027 : run test 158936 8 = true := by decide +kernel
/-- Rows 158944 to 158951. -/
theorem rows028 : run test 158944 8 = true := by decide +kernel
/-- Rows 158952 to 158959. -/
theorem rows029 : run test 158952 8 = true := by decide +kernel
/-- Rows 158960 to 158967. -/
theorem rows030 : run test 158960 8 = true := by decide +kernel
/-- Rows 158968 to 158975. -/
theorem rows031 : run test 158968 8 = true := by decide +kernel
/-- Rows 158976 to 158983. -/
theorem rows032 : run test 158976 8 = true := by decide +kernel
/-- Rows 158984 to 158991. -/
theorem rows033 : run test 158984 8 = true := by decide +kernel
/-- Rows 158992 to 158999. -/
theorem rows034 : run test 158992 8 = true := by decide +kernel
/-- Rows 159000 to 159007. -/
theorem rows035 : run test 159000 8 = true := by decide +kernel
/-- Rows 159008 to 159015. -/
theorem rows036 : run test 159008 8 = true := by decide +kernel
/-- Rows 159016 to 159023. -/
theorem rows037 : run test 159016 8 = true := by decide +kernel
/-- Rows 159024 to 159031. -/
theorem rows038 : run test 159024 8 = true := by decide +kernel
/-- Rows 159032 to 159039. -/
theorem rows039 : run test 159032 8 = true := by decide +kernel
/-- Rows 159040 to 159047. -/
theorem rows040 : run test 159040 8 = true := by decide +kernel
/-- Rows 159048 to 159055. -/
theorem rows041 : run test 159048 8 = true := by decide +kernel
/-- Rows 159056 to 159063. -/
theorem rows042 : run test 159056 8 = true := by decide +kernel
/-- Rows 159064 to 159071. -/
theorem rows043 : run test 159064 8 = true := by decide +kernel
/-- Rows 159072 to 159079. -/
theorem rows044 : run test 159072 8 = true := by decide +kernel
/-- Rows 159080 to 159087. -/
theorem rows045 : run test 159080 8 = true := by decide +kernel
/-- Rows 159088 to 159095. -/
theorem rows046 : run test 159088 8 = true := by decide +kernel
/-- Rows 159096 to 159103. -/
theorem rows047 : run test 159096 8 = true := by decide +kernel
/-- Rows 159104 to 159111. -/
theorem rows048 : run test 159104 8 = true := by decide +kernel
/-- Rows 159112 to 159119. -/
theorem rows049 : run test 159112 8 = true := by decide +kernel
/-- Rows 159120 to 159127. -/
theorem rows050 : run test 159120 8 = true := by decide +kernel
/-- Rows 159128 to 159135. -/
theorem rows051 : run test 159128 8 = true := by decide +kernel
/-- Rows 159136 to 159143. -/
theorem rows052 : run test 159136 8 = true := by decide +kernel
/-- Rows 159144 to 159151. -/
theorem rows053 : run test 159144 8 = true := by decide +kernel
/-- Rows 159152 to 159159. -/
theorem rows054 : run test 159152 8 = true := by decide +kernel
/-- Rows 159160 to 159167. -/
theorem rows055 : run test 159160 8 = true := by decide +kernel
/-- Rows 159168 to 159175. -/
theorem rows056 : run test 159168 8 = true := by decide +kernel
/-- Rows 159176 to 159183. -/
theorem rows057 : run test 159176 8 = true := by decide +kernel
/-- Rows 159184 to 159191. -/
theorem rows058 : run test 159184 8 = true := by decide +kernel
/-- Rows 159192 to 159199. -/
theorem rows059 : run test 159192 8 = true := by decide +kernel
/-- Rows 159200 to 159207. -/
theorem rows060 : run test 159200 8 = true := by decide +kernel
/-- Rows 159208 to 159215. -/
theorem rows061 : run test 159208 8 = true := by decide +kernel
/-- Rows 159216 to 159223. -/
theorem rows062 : run test 159216 8 = true := by decide +kernel
/-- Rows 159224 to 159231. -/
theorem rows063 : run test 159224 8 = true := by decide +kernel
/-- Rows 159232 to 159239. -/
theorem rows064 : run test 159232 8 = true := by decide +kernel
/-- Rows 159240 to 159247. -/
theorem rows065 : run test 159240 8 = true := by decide +kernel
/-- Rows 159248 to 159255. -/
theorem rows066 : run test 159248 8 = true := by decide +kernel
/-- Rows 159256 to 159263. -/
theorem rows067 : run test 159256 8 = true := by decide +kernel
/-- Rows 159264 to 159271. -/
theorem rows068 : run test 159264 8 = true := by decide +kernel
/-- Rows 159272 to 159279. -/
theorem rows069 : run test 159272 8 = true := by decide +kernel
/-- Rows 159280 to 159287. -/
theorem rows070 : run test 159280 8 = true := by decide +kernel
/-- Rows 159288 to 159295. -/
theorem rows071 : run test 159288 8 = true := by decide +kernel
/-- Rows 159296 to 159303. -/
theorem rows072 : run test 159296 8 = true := by decide +kernel
/-- Rows 159304 to 159311. -/
theorem rows073 : run test 159304 8 = true := by decide +kernel
/-- Rows 159312 to 159319. -/
theorem rows074 : run test 159312 8 = true := by decide +kernel
/-- Rows 159320 to 159327. -/
theorem rows075 : run test 159320 8 = true := by decide +kernel
/-- Rows 159328 to 159335. -/
theorem rows076 : run test 159328 8 = true := by decide +kernel
/-- Rows 159336 to 159343. -/
theorem rows077 : run test 159336 8 = true := by decide +kernel
/-- Rows 159344 to 159351. -/
theorem rows078 : run test 159344 8 = true := by decide +kernel
/-- Rows 159352 to 159359. -/
theorem rows079 : run test 159352 8 = true := by decide +kernel
/-- Rows 159360 to 159367. -/
theorem rows080 : run test 159360 8 = true := by decide +kernel
/-- Rows 159368 to 159375. -/
theorem rows081 : run test 159368 8 = true := by decide +kernel
/-- Rows 159376 to 159383. -/
theorem rows082 : run test 159376 8 = true := by decide +kernel
/-- Rows 159384 to 159391. -/
theorem rows083 : run test 159384 8 = true := by decide +kernel
/-- Rows 159392 to 159399. -/
theorem rows084 : run test 159392 8 = true := by decide +kernel
/-- Rows 159400 to 159407. -/
theorem rows085 : run test 159400 8 = true := by decide +kernel
/-- Rows 159408 to 159415. -/
theorem rows086 : run test 159408 8 = true := by decide +kernel
/-- Rows 159416 to 159423. -/
theorem rows087 : run test 159416 8 = true := by decide +kernel
/-- Rows 159424 to 159431. -/
theorem rows088 : run test 159424 8 = true := by decide +kernel
/-- Rows 159432 to 159439. -/
theorem rows089 : run test 159432 8 = true := by decide +kernel
/-- Rows 159440 to 159447. -/
theorem rows090 : run test 159440 8 = true := by decide +kernel
/-- Rows 159448 to 159455. -/
theorem rows091 : run test 159448 8 = true := by decide +kernel
/-- Rows 159456 to 159463. -/
theorem rows092 : run test 159456 8 = true := by decide +kernel
/-- Rows 159464 to 159471. -/
theorem rows093 : run test 159464 8 = true := by decide +kernel
/-- Rows 159472 to 159479. -/
theorem rows094 : run test 159472 8 = true := by decide +kernel
/-- Rows 159480 to 159487. -/
theorem rows095 : run test 159480 8 = true := by decide +kernel
/-- Rows 159488 to 159495. -/
theorem rows096 : run test 159488 8 = true := by decide +kernel
/-- Rows 159496 to 159503. -/
theorem rows097 : run test 159496 8 = true := by decide +kernel
/-- Rows 159504 to 159511. -/
theorem rows098 : run test 159504 8 = true := by decide +kernel
/-- Rows 159512 to 159519. -/
theorem rows099 : run test 159512 8 = true := by decide +kernel
/-- Rows 159520 to 159527. -/
theorem rows100 : run test 159520 8 = true := by decide +kernel
/-- Rows 159528 to 159535. -/
theorem rows101 : run test 159528 8 = true := by decide +kernel
/-- Rows 159536 to 159543. -/
theorem rows102 : run test 159536 8 = true := by decide +kernel
/-- Rows 159544 to 159551. -/
theorem rows103 : run test 159544 8 = true := by decide +kernel
/-- Rows 159552 to 159559. -/
theorem rows104 : run test 159552 8 = true := by decide +kernel
/-- Rows 159560 to 159567. -/
theorem rows105 : run test 159560 8 = true := by decide +kernel
/-- Rows 159568 to 159575. -/
theorem rows106 : run test 159568 8 = true := by decide +kernel
/-- Rows 159576 to 159583. -/
theorem rows107 : run test 159576 8 = true := by decide +kernel
/-- Rows 159584 to 159591. -/
theorem rows108 : run test 159584 8 = true := by decide +kernel
/-- Rows 159592 to 159599. -/
theorem rows109 : run test 159592 8 = true := by decide +kernel
/-- Rows 159600 to 159607. -/
theorem rows110 : run test 159600 8 = true := by decide +kernel
/-- Rows 159608 to 159615. -/
theorem rows111 : run test 159608 8 = true := by decide +kernel
/-- Rows 159616 to 159623. -/
theorem rows112 : run test 159616 8 = true := by decide +kernel
/-- Rows 159624 to 159631. -/
theorem rows113 : run test 159624 8 = true := by decide +kernel
/-- Rows 159632 to 159639. -/
theorem rows114 : run test 159632 8 = true := by decide +kernel
/-- Rows 159640 to 159647. -/
theorem rows115 : run test 159640 8 = true := by decide +kernel
/-- Rows 159648 to 159655. -/
theorem rows116 : run test 159648 8 = true := by decide +kernel
/-- Rows 159656 to 159663. -/
theorem rows117 : run test 159656 8 = true := by decide +kernel
/-- Rows 159664 to 159671. -/
theorem rows118 : run test 159664 8 = true := by decide +kernel
/-- Rows 159672 to 159679. -/
theorem rows119 : run test 159672 8 = true := by decide +kernel
/-- Rows 159680 to 159687. -/
theorem rows120 : run test 159680 8 = true := by decide +kernel
/-- Rows 159688 to 159695. -/
theorem rows121 : run test 159688 8 = true := by decide +kernel
/-- Rows 159696 to 159703. -/
theorem rows122 : run test 159696 8 = true := by decide +kernel
/-- Rows 159704 to 159711. -/
theorem rows123 : run test 159704 8 = true := by decide +kernel
/-- Rows 159712 to 159719. -/
theorem rows124 : run test 159712 8 = true := by decide +kernel
/-- Rows 159720 to 159727. -/
theorem rows125 : run test 159720 8 = true := by decide +kernel
/-- Rows 159728 to 159735. -/
theorem rows126 : run test 159728 8 = true := by decide +kernel
/-- Rows 159736 to 159743. -/
theorem rows127 : run test 159736 8 = true := by decide +kernel

/-- Rows 158720 to 158847 pass. -/
theorem upto0016 : Upto test 158720 128 :=
  Upto.nil (p := test) (a := 158720) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 158720 to 158975 pass. -/
theorem upto0032 : Upto test 158720 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 158720 to 159103 pass. -/
theorem upto0048 : Upto test 158720 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 158720 to 159231 pass. -/
theorem upto0064 : Upto test 158720 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 158720 to 159359 pass. -/
theorem upto0080 : Upto test 158720 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 158720 to 159487 pass. -/
theorem upto0096 : Upto test 158720 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 158720 to 159615 pass. -/
theorem upto0112 : Upto test 158720 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 158720 to 159743 pass. -/
theorem rows : Upto test 158720 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part155

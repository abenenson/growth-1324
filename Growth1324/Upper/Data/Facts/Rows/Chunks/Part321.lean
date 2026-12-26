import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part013
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part093
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part098
import Growth1324.Upper.Data.Rows.Outputs.Part099
import Growth1324.Upper.Data.Rows.Outputs.Part101
import Growth1324.Upper.Data.Rows.Outputs.Part109
import Growth1324.Upper.Data.Rows.Outputs.Part111
import Growth1324.Upper.Data.Rows.Outputs.Part174
import Growth1324.Upper.Data.Rows.Outputs.Part187
import Growth1324.Upper.Data.Rows.Outputs.Part188

/-! Rows 328704 to 329727 of the row test, window 321 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part321` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part321
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[503,505,507,521,524,525,527,528,529,543,611,613,618,619,620,1129,
    1130,1131,1132,1133,1134,1135,1282,1283,1284,1285,1286,1287],[321],[62,63,65,66,67,76,77,141,160,161],[7267,7268,
    7327,7328,7329,7336,7337,7338,7394,7544,7545,7604,7608,7609,7610,7611,7613,7617,7618,7619,7620,7626,7627,7628,
    7629,7683,7684,7685,7686,7741,7742,7743,7892,7893,7894,7895,8541,8542,8543,8673,8677,8678,8679,8680,8683,8687,
    8688,8689,8690,8692,8696,8697,8698,8699,8701,8705,8706,8707,8708,8711,8715,8716,8717,8718,13600,13602,13603,13604,
    13605,13606,13607,13608,13610,13611,13612,13613,13615,13617,13619,13628,13634,13635,13636,13637,13638,13639,13640,
    14661,14663,14665,14667,14670,14672,14674,14675,14676,14677,14678,14679,14680,14681,14682,14683,14684,14685,14686,
    14687,14688,14689,14690,14691,14692,14693,14694,14695,14696],[62,63,65,66,67,76,77,141,160,161],[568,569,570,571,
    572,573,574,576,577,578,579,580,581,587,588,591,592,593,594,595,596,597,932,933,934,935,936,937,938],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 619 (.fork 527 (.fork 521 (.fork 505 (.fork 503 (.one 503 Edges.chunk00503) (.one 505
    Edges.chunk00505)) (.fork 507 (.one 507 Edges.chunk00507) (.one 521 Edges.chunk00521))) (.fork 525 (.fork 524
    (.one 524 Edges.chunk00524) (.one 525 Edges.chunk00525)) (.one 527 Edges.chunk00527))) (.fork 611 (.fork 529
    (.fork 528 (.one 528 Edges.chunk00528) (.one 529 Edges.chunk00529)) (.fork 543 (.one 543 Edges.chunk00543)
    (.one 611 Edges.chunk00611))) (.fork 618 (.fork 613 (.one 613 Edges.chunk00613) (.one 618 Edges.chunk00618))
    (.one 619 Edges.chunk00619)))) (.fork 1134 (.fork 1131 (.fork 1129 (.fork 620 (.one 620 Edges.chunk00620)
    (.one 1129 Edges.chunk01129)) (.fork 1130 (.one 1130 Edges.chunk01130) (.one 1131 Edges.chunk01131))) (.fork 1133
    (.fork 1132 (.one 1132 Edges.chunk01132) (.one 1133 Edges.chunk01133)) (.one 1134 Edges.chunk01134))) (.fork 1284
    (.fork 1282 (.fork 1135 (.one 1135 Edges.chunk01135) (.one 1282 Edges.chunk01282)) (.fork 1283 (.one 1283
    Edges.chunk01283) (.one 1284 Edges.chunk01284))) (.fork 1286 (.fork 1285 (.one 1285 Edges.chunk01285) (.one 1286
    Edges.chunk01286)) (.one 1287 Edges.chunk01287)))))
  gauge := ChunkTree.get (.one 321 Gauges.chunk00321)
  start := ChunkTree.get (.fork 67 (.fork 65 (.fork 63 (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 63
    OutputStarts.chunk00063)) (.one 65 OutputStarts.chunk00065)) (.fork 66 (.one 66 OutputStarts.chunk00066) (.one 67
    OutputStarts.chunk00067))) (.fork 141 (.fork 77 (.fork 76 (.one 76 OutputStarts.chunk00076) (.one 77
    OutputStarts.chunk00077)) (.one 141 OutputStarts.chunk00141)) (.fork 160 (.one 160 OutputStarts.chunk00160)
    (.one 161 OutputStarts.chunk00161))))
  out := ChunkTree.get (.fork 8707 (.fork 7686 (.fork 7610 (.fork 7338 (.fork 7328 (.fork 7268 (.fork 7267 (.one 7267
    Outputs.chunk07267) (.one 7268 Outputs.chunk07268)) (.fork 7327 (.one 7327 Outputs.chunk07327) (.one 7328
    Outputs.chunk07328))) (.fork 7336 (.fork 7329 (.one 7329 Outputs.chunk07329) (.one 7336 Outputs.chunk07336))
    (.fork 7337 (.one 7337 Outputs.chunk07337) (.one 7338 Outputs.chunk07338)))) (.fork 7604 (.fork 7544 (.fork 7394
    (.one 7394 Outputs.chunk07394) (.one 7544 Outputs.chunk07544)) (.fork 7545 (.one 7545 Outputs.chunk07545)
    (.one 7604 Outputs.chunk07604))) (.fork 7609 (.fork 7608 (.one 7608 Outputs.chunk07608) (.one 7609
    Outputs.chunk07609)) (.one 7610 Outputs.chunk07610)))) (.fork 7626 (.fork 7618 (.fork 7613 (.fork 7611 (.one 7611
    Outputs.chunk07611) (.one 7613 Outputs.chunk07613)) (.fork 7617 (.one 7617 Outputs.chunk07617) (.one 7618
    Outputs.chunk07618))) (.fork 7620 (.fork 7619 (.one 7619 Outputs.chunk07619) (.one 7620 Outputs.chunk07620))
    (.one 7626 Outputs.chunk07626))) (.fork 7683 (.fork 7628 (.fork 7627 (.one 7627 Outputs.chunk07627) (.one 7628
    Outputs.chunk07628)) (.fork 7629 (.one 7629 Outputs.chunk07629) (.one 7683 Outputs.chunk07683))) (.fork 7685
    (.fork 7684 (.one 7684 Outputs.chunk07684) (.one 7685 Outputs.chunk07685)) (.one 7686 Outputs.chunk07686)))))
    (.fork 8680 (.fork 8541 (.fork 7892 (.fork 7742 (.fork 7741 (.one 7741 Outputs.chunk07741) (.one 7742
    Outputs.chunk07742)) (.fork 7743 (.one 7743 Outputs.chunk07743) (.one 7892 Outputs.chunk07892))) (.fork 7894
    (.fork 7893 (.one 7893 Outputs.chunk07893) (.one 7894 Outputs.chunk07894)) (.fork 7895 (.one 7895
    Outputs.chunk07895) (.one 8541 Outputs.chunk08541)))) (.fork 8677 (.fork 8543 (.fork 8542 (.one 8542
    Outputs.chunk08542) (.one 8543 Outputs.chunk08543)) (.fork 8673 (.one 8673 Outputs.chunk08673) (.one 8677
    Outputs.chunk08677))) (.fork 8679 (.fork 8678 (.one 8678 Outputs.chunk08678) (.one 8679 Outputs.chunk08679))
    (.one 8680 Outputs.chunk08680)))) (.fork 8696 (.fork 8689 (.fork 8687 (.fork 8683 (.one 8683 Outputs.chunk08683)
    (.one 8687 Outputs.chunk08687)) (.fork 8688 (.one 8688 Outputs.chunk08688) (.one 8689 Outputs.chunk08689)))
    (.fork 8692 (.fork 8690 (.one 8690 Outputs.chunk08690) (.one 8692 Outputs.chunk08692)) (.one 8696
    Outputs.chunk08696))) (.fork 8701 (.fork 8698 (.fork 8697 (.one 8697 Outputs.chunk08697) (.one 8698
    Outputs.chunk08698)) (.fork 8699 (.one 8699 Outputs.chunk08699) (.one 8701 Outputs.chunk08701))) (.fork 8706
    (.fork 8705 (.one 8705 Outputs.chunk08705) (.one 8706 Outputs.chunk08706)) (.one 8707 Outputs.chunk08707))))))
    (.fork 13640 (.fork 13610 (.fork 13602 (.fork 8716 (.fork 8711 (.fork 8708 (.one 8708 Outputs.chunk08708)
    (.one 8711 Outputs.chunk08711)) (.fork 8715 (.one 8715 Outputs.chunk08715) (.one 8716 Outputs.chunk08716)))
    (.fork 8718 (.fork 8717 (.one 8717 Outputs.chunk08717) (.one 8718 Outputs.chunk08718)) (.fork 13600 (.one 13600
    Outputs.chunk13600) (.one 13602 Outputs.chunk13602)))) (.fork 13606 (.fork 13604 (.fork 13603 (.one 13603
    Outputs.chunk13603) (.one 13604 Outputs.chunk13604)) (.fork 13605 (.one 13605 Outputs.chunk13605) (.one 13606
    Outputs.chunk13606))) (.fork 13608 (.fork 13607 (.one 13607 Outputs.chunk13607) (.one 13608 Outputs.chunk13608))
    (.one 13610 Outputs.chunk13610)))) (.fork 13628 (.fork 13615 (.fork 13612 (.fork 13611 (.one 13611
    Outputs.chunk13611) (.one 13612 Outputs.chunk13612)) (.fork 13613 (.one 13613 Outputs.chunk13613) (.one 13615
    Outputs.chunk13615))) (.fork 13619 (.fork 13617 (.one 13617 Outputs.chunk13617) (.one 13619 Outputs.chunk13619))
    (.one 13628 Outputs.chunk13628))) (.fork 13637 (.fork 13635 (.fork 13634 (.one 13634 Outputs.chunk13634)
    (.one 13635 Outputs.chunk13635)) (.fork 13636 (.one 13636 Outputs.chunk13636) (.one 13637 Outputs.chunk13637)))
    (.fork 13639 (.fork 13638 (.one 13638 Outputs.chunk13638) (.one 13639 Outputs.chunk13639)) (.one 13640
    Outputs.chunk13640))))) (.fork 14682 (.fork 14675 (.fork 14667 (.fork 14663 (.fork 14661 (.one 14661
    Outputs.chunk14661) (.one 14663 Outputs.chunk14663)) (.fork 14665 (.one 14665 Outputs.chunk14665) (.one 14667
    Outputs.chunk14667))) (.fork 14672 (.fork 14670 (.one 14670 Outputs.chunk14670) (.one 14672 Outputs.chunk14672))
    (.fork 14674 (.one 14674 Outputs.chunk14674) (.one 14675 Outputs.chunk14675)))) (.fork 14679 (.fork 14677
    (.fork 14676 (.one 14676 Outputs.chunk14676) (.one 14677 Outputs.chunk14677)) (.fork 14678 (.one 14678
    Outputs.chunk14678) (.one 14679 Outputs.chunk14679))) (.fork 14681 (.fork 14680 (.one 14680 Outputs.chunk14680)
    (.one 14681 Outputs.chunk14681)) (.one 14682 Outputs.chunk14682)))) (.fork 14689 (.fork 14686 (.fork 14684
    (.fork 14683 (.one 14683 Outputs.chunk14683) (.one 14684 Outputs.chunk14684)) (.fork 14685 (.one 14685
    Outputs.chunk14685) (.one 14686 Outputs.chunk14686))) (.fork 14688 (.fork 14687 (.one 14687 Outputs.chunk14687)
    (.one 14688 Outputs.chunk14688)) (.one 14689 Outputs.chunk14689))) (.fork 14693 (.fork 14691 (.fork 14690
    (.one 14690 Outputs.chunk14690) (.one 14691 Outputs.chunk14691)) (.fork 14692 (.one 14692 Outputs.chunk14692)
    (.one 14693 Outputs.chunk14693))) (.fork 14695 (.fork 14694 (.one 14694 Outputs.chunk14694) (.one 14695
    Outputs.chunk14695)) (.one 14696 Outputs.chunk14696)))))))
  cstart := ChunkTree.get (.fork 67 (.fork 65 (.fork 63 (.fork 62 (.one 62 CopyStarts.chunk00062) (.one 63
    CopyStarts.chunk00063)) (.one 65 CopyStarts.chunk00065)) (.fork 66 (.one 66 CopyStarts.chunk00066) (.one 67
    CopyStarts.chunk00067))) (.fork 141 (.fork 77 (.fork 76 (.one 76 CopyStarts.chunk00076) (.one 77
    CopyStarts.chunk00077)) (.one 141 CopyStarts.chunk00141)) (.fork 160 (.one 160 CopyStarts.chunk00160) (.one 161
    CopyStarts.chunk00161))))
  copy := ChunkTree.get (.fork 588 (.fork 576 (.fork 571 (.fork 569 (.fork 568 (.one 568 Copies.chunk00568) (.one 569
    Copies.chunk00569)) (.fork 570 (.one 570 Copies.chunk00570) (.one 571 Copies.chunk00571))) (.fork 573 (.fork 572
    (.one 572 Copies.chunk00572) (.one 573 Copies.chunk00573)) (.fork 574 (.one 574 Copies.chunk00574) (.one 576
    Copies.chunk00576)))) (.fork 580 (.fork 578 (.fork 577 (.one 577 Copies.chunk00577) (.one 578 Copies.chunk00578))
    (.fork 579 (.one 579 Copies.chunk00579) (.one 580 Copies.chunk00580))) (.fork 587 (.fork 581 (.one 581
    Copies.chunk00581) (.one 587 Copies.chunk00587)) (.one 588 Copies.chunk00588)))) (.fork 597 (.fork 594 (.fork 592
    (.fork 591 (.one 591 Copies.chunk00591) (.one 592 Copies.chunk00592)) (.fork 593 (.one 593 Copies.chunk00593)
    (.one 594 Copies.chunk00594))) (.fork 596 (.fork 595 (.one 595 Copies.chunk00595) (.one 596 Copies.chunk00596))
    (.one 597 Copies.chunk00597))) (.fork 935 (.fork 933 (.fork 932 (.one 932 Copies.chunk00932) (.one 933
    Copies.chunk00933)) (.fork 934 (.one 934 Copies.chunk00934) (.one 935 Copies.chunk00935))) (.fork 937 (.fork 936
    (.one 936 Copies.chunk00936) (.one 937 Copies.chunk00937)) (.one 938 Copies.chunk00938)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 328704 to 328711. -/
theorem rows000 : run test 328704 8 = true := by decide +kernel
/-- Rows 328712 to 328719. -/
theorem rows001 : run test 328712 8 = true := by decide +kernel
/-- Rows 328720 to 328727. -/
theorem rows002 : run test 328720 8 = true := by decide +kernel
/-- Rows 328728 to 328735. -/
theorem rows003 : run test 328728 8 = true := by decide +kernel
/-- Rows 328736 to 328743. -/
theorem rows004 : run test 328736 8 = true := by decide +kernel
/-- Rows 328744 to 328751. -/
theorem rows005 : run test 328744 8 = true := by decide +kernel
/-- Rows 328752 to 328759. -/
theorem rows006 : run test 328752 8 = true := by decide +kernel
/-- Rows 328760 to 328767. -/
theorem rows007 : run test 328760 8 = true := by decide +kernel
/-- Rows 328768 to 328775. -/
theorem rows008 : run test 328768 8 = true := by decide +kernel
/-- Rows 328776 to 328783. -/
theorem rows009 : run test 328776 8 = true := by decide +kernel
/-- Rows 328784 to 328791. -/
theorem rows010 : run test 328784 8 = true := by decide +kernel
/-- Rows 328792 to 328799. -/
theorem rows011 : run test 328792 8 = true := by decide +kernel
/-- Rows 328800 to 328807. -/
theorem rows012 : run test 328800 8 = true := by decide +kernel
/-- Rows 328808 to 328815. -/
theorem rows013 : run test 328808 8 = true := by decide +kernel
/-- Rows 328816 to 328823. -/
theorem rows014 : run test 328816 8 = true := by decide +kernel
/-- Rows 328824 to 328831. -/
theorem rows015 : run test 328824 8 = true := by decide +kernel
/-- Rows 328832 to 328839. -/
theorem rows016 : run test 328832 8 = true := by decide +kernel
/-- Rows 328840 to 328847. -/
theorem rows017 : run test 328840 8 = true := by decide +kernel
/-- Rows 328848 to 328855. -/
theorem rows018 : run test 328848 8 = true := by decide +kernel
/-- Rows 328856 to 328863. -/
theorem rows019 : run test 328856 8 = true := by decide +kernel
/-- Rows 328864 to 328871. -/
theorem rows020 : run test 328864 8 = true := by decide +kernel
/-- Rows 328872 to 328879. -/
theorem rows021 : run test 328872 8 = true := by decide +kernel
/-- Rows 328880 to 328887. -/
theorem rows022 : run test 328880 8 = true := by decide +kernel
/-- Rows 328888 to 328895. -/
theorem rows023 : run test 328888 8 = true := by decide +kernel
/-- Rows 328896 to 328903. -/
theorem rows024 : run test 328896 8 = true := by decide +kernel
/-- Rows 328904 to 328911. -/
theorem rows025 : run test 328904 8 = true := by decide +kernel
/-- Rows 328912 to 328919. -/
theorem rows026 : run test 328912 8 = true := by decide +kernel
/-- Rows 328920 to 328927. -/
theorem rows027 : run test 328920 8 = true := by decide +kernel
/-- Rows 328928 to 328935. -/
theorem rows028 : run test 328928 8 = true := by decide +kernel
/-- Rows 328936 to 328943. -/
theorem rows029 : run test 328936 8 = true := by decide +kernel
/-- Rows 328944 to 328951. -/
theorem rows030 : run test 328944 8 = true := by decide +kernel
/-- Rows 328952 to 328959. -/
theorem rows031 : run test 328952 8 = true := by decide +kernel
/-- Rows 328960 to 328967. -/
theorem rows032 : run test 328960 8 = true := by decide +kernel
/-- Rows 328968 to 328975. -/
theorem rows033 : run test 328968 8 = true := by decide +kernel
/-- Rows 328976 to 328983. -/
theorem rows034 : run test 328976 8 = true := by decide +kernel
/-- Rows 328984 to 328991. -/
theorem rows035 : run test 328984 8 = true := by decide +kernel
/-- Rows 328992 to 328999. -/
theorem rows036 : run test 328992 8 = true := by decide +kernel
/-- Rows 329000 to 329007. -/
theorem rows037 : run test 329000 8 = true := by decide +kernel
/-- Rows 329008 to 329015. -/
theorem rows038 : run test 329008 8 = true := by decide +kernel
/-- Rows 329016 to 329023. -/
theorem rows039 : run test 329016 8 = true := by decide +kernel
/-- Rows 329024 to 329031. -/
theorem rows040 : run test 329024 8 = true := by decide +kernel
/-- Rows 329032 to 329039. -/
theorem rows041 : run test 329032 8 = true := by decide +kernel
/-- Rows 329040 to 329047. -/
theorem rows042 : run test 329040 8 = true := by decide +kernel
/-- Rows 329048 to 329055. -/
theorem rows043 : run test 329048 8 = true := by decide +kernel
/-- Rows 329056 to 329063. -/
theorem rows044 : run test 329056 8 = true := by decide +kernel
/-- Rows 329064 to 329071. -/
theorem rows045 : run test 329064 8 = true := by decide +kernel
/-- Rows 329072 to 329079. -/
theorem rows046 : run test 329072 8 = true := by decide +kernel
/-- Rows 329080 to 329087. -/
theorem rows047 : run test 329080 8 = true := by decide +kernel
/-- Rows 329088 to 329095. -/
theorem rows048 : run test 329088 8 = true := by decide +kernel
/-- Rows 329096 to 329103. -/
theorem rows049 : run test 329096 8 = true := by decide +kernel
/-- Rows 329104 to 329111. -/
theorem rows050 : run test 329104 8 = true := by decide +kernel
/-- Rows 329112 to 329119. -/
theorem rows051 : run test 329112 8 = true := by decide +kernel
/-- Rows 329120 to 329127. -/
theorem rows052 : run test 329120 8 = true := by decide +kernel
/-- Rows 329128 to 329135. -/
theorem rows053 : run test 329128 8 = true := by decide +kernel
/-- Rows 329136 to 329143. -/
theorem rows054 : run test 329136 8 = true := by decide +kernel
/-- Rows 329144 to 329151. -/
theorem rows055 : run test 329144 8 = true := by decide +kernel
/-- Rows 329152 to 329159. -/
theorem rows056 : run test 329152 8 = true := by decide +kernel
/-- Rows 329160 to 329167. -/
theorem rows057 : run test 329160 8 = true := by decide +kernel
/-- Rows 329168 to 329175. -/
theorem rows058 : run test 329168 8 = true := by decide +kernel
/-- Rows 329176 to 329183. -/
theorem rows059 : run test 329176 8 = true := by decide +kernel
/-- Rows 329184 to 329191. -/
theorem rows060 : run test 329184 8 = true := by decide +kernel
/-- Rows 329192 to 329199. -/
theorem rows061 : run test 329192 8 = true := by decide +kernel
/-- Rows 329200 to 329207. -/
theorem rows062 : run test 329200 8 = true := by decide +kernel
/-- Rows 329208 to 329215. -/
theorem rows063 : run test 329208 8 = true := by decide +kernel
/-- Rows 329216 to 329223. -/
theorem rows064 : run test 329216 8 = true := by decide +kernel
/-- Rows 329224 to 329231. -/
theorem rows065 : run test 329224 8 = true := by decide +kernel
/-- Rows 329232 to 329239. -/
theorem rows066 : run test 329232 8 = true := by decide +kernel
/-- Rows 329240 to 329247. -/
theorem rows067 : run test 329240 8 = true := by decide +kernel
/-- Rows 329248 to 329255. -/
theorem rows068 : run test 329248 8 = true := by decide +kernel
/-- Rows 329256 to 329263. -/
theorem rows069 : run test 329256 8 = true := by decide +kernel
/-- Rows 329264 to 329271. -/
theorem rows070 : run test 329264 8 = true := by decide +kernel
/-- Rows 329272 to 329279. -/
theorem rows071 : run test 329272 8 = true := by decide +kernel
/-- Rows 329280 to 329287. -/
theorem rows072 : run test 329280 8 = true := by decide +kernel
/-- Rows 329288 to 329295. -/
theorem rows073 : run test 329288 8 = true := by decide +kernel
/-- Rows 329296 to 329303. -/
theorem rows074 : run test 329296 8 = true := by decide +kernel
/-- Rows 329304 to 329311. -/
theorem rows075 : run test 329304 8 = true := by decide +kernel
/-- Rows 329312 to 329319. -/
theorem rows076 : run test 329312 8 = true := by decide +kernel
/-- Rows 329320 to 329327. -/
theorem rows077 : run test 329320 8 = true := by decide +kernel
/-- Rows 329328 to 329335. -/
theorem rows078 : run test 329328 8 = true := by decide +kernel
/-- Rows 329336 to 329343. -/
theorem rows079 : run test 329336 8 = true := by decide +kernel
/-- Rows 329344 to 329351. -/
theorem rows080 : run test 329344 8 = true := by decide +kernel
/-- Rows 329352 to 329359. -/
theorem rows081 : run test 329352 8 = true := by decide +kernel
/-- Rows 329360 to 329367. -/
theorem rows082 : run test 329360 8 = true := by decide +kernel
/-- Rows 329368 to 329375. -/
theorem rows083 : run test 329368 8 = true := by decide +kernel
/-- Rows 329376 to 329383. -/
theorem rows084 : run test 329376 8 = true := by decide +kernel
/-- Rows 329384 to 329391. -/
theorem rows085 : run test 329384 8 = true := by decide +kernel
/-- Rows 329392 to 329399. -/
theorem rows086 : run test 329392 8 = true := by decide +kernel
/-- Rows 329400 to 329407. -/
theorem rows087 : run test 329400 8 = true := by decide +kernel
/-- Rows 329408 to 329415. -/
theorem rows088 : run test 329408 8 = true := by decide +kernel
/-- Rows 329416 to 329423. -/
theorem rows089 : run test 329416 8 = true := by decide +kernel
/-- Rows 329424 to 329431. -/
theorem rows090 : run test 329424 8 = true := by decide +kernel
/-- Rows 329432 to 329439. -/
theorem rows091 : run test 329432 8 = true := by decide +kernel
/-- Rows 329440 to 329447. -/
theorem rows092 : run test 329440 8 = true := by decide +kernel
/-- Rows 329448 to 329455. -/
theorem rows093 : run test 329448 8 = true := by decide +kernel
/-- Rows 329456 to 329463. -/
theorem rows094 : run test 329456 8 = true := by decide +kernel
/-- Rows 329464 to 329471. -/
theorem rows095 : run test 329464 8 = true := by decide +kernel
/-- Rows 329472 to 329479. -/
theorem rows096 : run test 329472 8 = true := by decide +kernel
/-- Rows 329480 to 329487. -/
theorem rows097 : run test 329480 8 = true := by decide +kernel
/-- Rows 329488 to 329495. -/
theorem rows098 : run test 329488 8 = true := by decide +kernel
/-- Rows 329496 to 329503. -/
theorem rows099 : run test 329496 8 = true := by decide +kernel
/-- Rows 329504 to 329511. -/
theorem rows100 : run test 329504 8 = true := by decide +kernel
/-- Rows 329512 to 329519. -/
theorem rows101 : run test 329512 8 = true := by decide +kernel
/-- Rows 329520 to 329527. -/
theorem rows102 : run test 329520 8 = true := by decide +kernel
/-- Rows 329528 to 329535. -/
theorem rows103 : run test 329528 8 = true := by decide +kernel
/-- Rows 329536 to 329543. -/
theorem rows104 : run test 329536 8 = true := by decide +kernel
/-- Rows 329544 to 329551. -/
theorem rows105 : run test 329544 8 = true := by decide +kernel
/-- Rows 329552 to 329559. -/
theorem rows106 : run test 329552 8 = true := by decide +kernel
/-- Rows 329560 to 329567. -/
theorem rows107 : run test 329560 8 = true := by decide +kernel
/-- Rows 329568 to 329575. -/
theorem rows108 : run test 329568 8 = true := by decide +kernel
/-- Rows 329576 to 329583. -/
theorem rows109 : run test 329576 8 = true := by decide +kernel
/-- Rows 329584 to 329591. -/
theorem rows110 : run test 329584 8 = true := by decide +kernel
/-- Rows 329592 to 329599. -/
theorem rows111 : run test 329592 8 = true := by decide +kernel
/-- Rows 329600 to 329607. -/
theorem rows112 : run test 329600 8 = true := by decide +kernel
/-- Rows 329608 to 329615. -/
theorem rows113 : run test 329608 8 = true := by decide +kernel
/-- Rows 329616 to 329623. -/
theorem rows114 : run test 329616 8 = true := by decide +kernel
/-- Rows 329624 to 329631. -/
theorem rows115 : run test 329624 8 = true := by decide +kernel
/-- Rows 329632 to 329639. -/
theorem rows116 : run test 329632 8 = true := by decide +kernel
/-- Rows 329640 to 329647. -/
theorem rows117 : run test 329640 8 = true := by decide +kernel
/-- Rows 329648 to 329655. -/
theorem rows118 : run test 329648 8 = true := by decide +kernel
/-- Rows 329656 to 329663. -/
theorem rows119 : run test 329656 8 = true := by decide +kernel
/-- Rows 329664 to 329671. -/
theorem rows120 : run test 329664 8 = true := by decide +kernel
/-- Rows 329672 to 329679. -/
theorem rows121 : run test 329672 8 = true := by decide +kernel
/-- Rows 329680 to 329687. -/
theorem rows122 : run test 329680 8 = true := by decide +kernel
/-- Rows 329688 to 329695. -/
theorem rows123 : run test 329688 8 = true := by decide +kernel
/-- Rows 329696 to 329703. -/
theorem rows124 : run test 329696 8 = true := by decide +kernel
/-- Rows 329704 to 329711. -/
theorem rows125 : run test 329704 8 = true := by decide +kernel
/-- Rows 329712 to 329719. -/
theorem rows126 : run test 329712 8 = true := by decide +kernel
/-- Rows 329720 to 329727. -/
theorem rows127 : run test 329720 8 = true := by decide +kernel

/-- Rows 328704 to 328831 pass. -/
theorem upto0016 : Upto test 328704 128 :=
  Upto.nil (p := test) (a := 328704) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 328704 to 328959 pass. -/
theorem upto0032 : Upto test 328704 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 328704 to 329087 pass. -/
theorem upto0048 : Upto test 328704 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 328704 to 329215 pass. -/
theorem upto0064 : Upto test 328704 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 328704 to 329343 pass. -/
theorem upto0080 : Upto test 328704 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 328704 to 329471 pass. -/
theorem upto0096 : Upto test 328704 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 328704 to 329599 pass. -/
theorem upto0112 : Upto test 328704 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 328704 to 329727 pass. -/
theorem rows : Upto test 328704 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part321

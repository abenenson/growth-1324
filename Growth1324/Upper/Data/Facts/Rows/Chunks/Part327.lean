import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part008
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part012
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Copies.Starts.Part001
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part012
import Growth1324.Upper.Data.Rows.Blocks.Part014
import Growth1324.Upper.Data.Rows.Gauges.Part002
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part001
import Growth1324.Upper.Data.Rows.Outputs.Part122
import Growth1324.Upper.Data.Rows.Outputs.Part123
import Growth1324.Upper.Data.Rows.Outputs.Part176
import Growth1324.Upper.Data.Rows.Outputs.Part177
import Growth1324.Upper.Data.Rows.Outputs.Part189
import Growth1324.Upper.Data.Rows.Outputs.Part190

/-! Rows 334848 to 335871 of the row test, window 327 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part327` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part327
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[700,701,702,704,705,706,707,1153,1154,1155,1156,1307,1308,1309,1310,
    1311],[327],[87,88,144,163,164],[9551,9561,9563,9564,9565,9566,9568,9578,9579,9580,9581,9589,9610,9611,9625,9626,
    9627,9628,9630,9631,9632,9633,9635,9636,9637,9638,9647,9648,9649,9650,9652,13788,13790,13791,13792,13793,13794,
    13795,13796,13797,13798,13799,13800,13801,13803,13804,13805,13806,13807,13808,13809,13810,13811,13812,13813,13814,
    13815,14811,14813,14814,14815,14816,14817,14818,14819,14820,14821,14822,14823,14824,14825,14826,14827,14828,14829,
    14830,14831,14832,14833,14834,14835,14836,14837,14838,14839],[87,88,144,163,164],[665,666,667,668,669,670,671,672,
    673,674,675,952,953,954,955],[74],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 1153 (.fork 704 (.fork 701 (.fork 700 (.one 700 Edges.chunk00700) (.one 701
    Edges.chunk00701)) (.fork 702 (.one 702 Edges.chunk00702) (.one 704 Edges.chunk00704))) (.fork 706 (.fork 705
    (.one 705 Edges.chunk00705) (.one 706 Edges.chunk00706)) (.fork 707 (.one 707 Edges.chunk00707) (.one 1153
    Edges.chunk01153)))) (.fork 1307 (.fork 1155 (.fork 1154 (.one 1154 Edges.chunk01154) (.one 1155
    Edges.chunk01155)) (.fork 1156 (.one 1156 Edges.chunk01156) (.one 1307 Edges.chunk01307))) (.fork 1309
    (.fork 1308 (.one 1308 Edges.chunk01308) (.one 1309 Edges.chunk01309)) (.fork 1310 (.one 1310 Edges.chunk01310)
    (.one 1311 Edges.chunk01311)))))
  gauge := ChunkTree.get (.one 327 Gauges.chunk00327)
  start := ChunkTree.get (.fork 144 (.fork 88 (.fork 87 (.one 87 OutputStarts.chunk00087) (.one 88
    OutputStarts.chunk00088)) (.one 144 OutputStarts.chunk00144)) (.fork 163 (.one 163 OutputStarts.chunk00163)
    (.one 164 OutputStarts.chunk00164)))
  out := ChunkTree.get (.fork 13800 (.fork 9633 (.fork 9581 (.fork 9566 (.fork 9563 (.fork 9561 (.fork 9551
    (.one 9551 Outputs.chunk09551) (.one 9561 Outputs.chunk09561)) (.one 9563 Outputs.chunk09563)) (.fork 9565
    (.fork 9564 (.one 9564 Outputs.chunk09564) (.one 9565 Outputs.chunk09565)) (.one 9566 Outputs.chunk09566)))
    (.fork 9579 (.fork 9578 (.fork 9568 (.one 9568 Outputs.chunk09568) (.one 9578 Outputs.chunk09578)) (.one 9579
    Outputs.chunk09579)) (.fork 9580 (.one 9580 Outputs.chunk09580) (.one 9581 Outputs.chunk09581)))) (.fork 9627
    (.fork 9611 (.fork 9610 (.fork 9589 (.one 9589 Outputs.chunk09589) (.one 9610 Outputs.chunk09610)) (.one 9611
    Outputs.chunk09611)) (.fork 9626 (.fork 9625 (.one 9625 Outputs.chunk09625) (.one 9626 Outputs.chunk09626))
    (.one 9627 Outputs.chunk09627))) (.fork 9631 (.fork 9630 (.fork 9628 (.one 9628 Outputs.chunk09628) (.one 9630
    Outputs.chunk09630)) (.one 9631 Outputs.chunk09631)) (.fork 9632 (.one 9632 Outputs.chunk09632) (.one 9633
    Outputs.chunk09633))))) (.fork 13790 (.fork 9648 (.fork 9637 (.fork 9636 (.fork 9635 (.one 9635
    Outputs.chunk09635) (.one 9636 Outputs.chunk09636)) (.one 9637 Outputs.chunk09637)) (.fork 9647 (.fork 9638
    (.one 9638 Outputs.chunk09638) (.one 9647 Outputs.chunk09647)) (.one 9648 Outputs.chunk09648))) (.fork 9652
    (.fork 9650 (.fork 9649 (.one 9649 Outputs.chunk09649) (.one 9650 Outputs.chunk09650)) (.one 9652
    Outputs.chunk09652)) (.fork 13788 (.one 13788 Outputs.chunk13788) (.one 13790 Outputs.chunk13790)))) (.fork 13795
    (.fork 13793 (.fork 13792 (.fork 13791 (.one 13791 Outputs.chunk13791) (.one 13792 Outputs.chunk13792))
    (.one 13793 Outputs.chunk13793)) (.fork 13794 (.one 13794 Outputs.chunk13794) (.one 13795 Outputs.chunk13795)))
    (.fork 13798 (.fork 13797 (.fork 13796 (.one 13796 Outputs.chunk13796) (.one 13797 Outputs.chunk13797))
    (.one 13798 Outputs.chunk13798)) (.fork 13799 (.one 13799 Outputs.chunk13799) (.one 13800
    Outputs.chunk13800)))))) (.fork 14818 (.fork 13812 (.fork 13807 (.fork 13804 (.fork 13803 (.fork 13801
    (.one 13801 Outputs.chunk13801) (.one 13803 Outputs.chunk13803)) (.one 13804 Outputs.chunk13804)) (.fork 13806
    (.fork 13805 (.one 13805 Outputs.chunk13805) (.one 13806 Outputs.chunk13806)) (.one 13807 Outputs.chunk13807)))
    (.fork 13810 (.fork 13809 (.fork 13808 (.one 13808 Outputs.chunk13808) (.one 13809 Outputs.chunk13809))
    (.one 13810 Outputs.chunk13810)) (.fork 13811 (.one 13811 Outputs.chunk13811) (.one 13812 Outputs.chunk13812))))
    (.fork 14813 (.fork 13815 (.fork 13814 (.fork 13813 (.one 13813 Outputs.chunk13813) (.one 13814
    Outputs.chunk13814)) (.one 13815 Outputs.chunk13815)) (.fork 14811 (.one 14811 Outputs.chunk14811) (.one 14813
    Outputs.chunk14813))) (.fork 14816 (.fork 14815 (.fork 14814 (.one 14814 Outputs.chunk14814) (.one 14815
    Outputs.chunk14815)) (.one 14816 Outputs.chunk14816)) (.fork 14817 (.one 14817 Outputs.chunk14817) (.one 14818
    Outputs.chunk14818))))) (.fork 14829 (.fork 14824 (.fork 14821 (.fork 14820 (.fork 14819 (.one 14819
    Outputs.chunk14819) (.one 14820 Outputs.chunk14820)) (.one 14821 Outputs.chunk14821)) (.fork 14823 (.fork 14822
    (.one 14822 Outputs.chunk14822) (.one 14823 Outputs.chunk14823)) (.one 14824 Outputs.chunk14824))) (.fork 14827
    (.fork 14826 (.fork 14825 (.one 14825 Outputs.chunk14825) (.one 14826 Outputs.chunk14826)) (.one 14827
    Outputs.chunk14827)) (.fork 14828 (.one 14828 Outputs.chunk14828) (.one 14829 Outputs.chunk14829)))) (.fork 14834
    (.fork 14832 (.fork 14831 (.fork 14830 (.one 14830 Outputs.chunk14830) (.one 14831 Outputs.chunk14831))
    (.one 14832 Outputs.chunk14832)) (.fork 14833 (.one 14833 Outputs.chunk14833) (.one 14834 Outputs.chunk14834)))
    (.fork 14837 (.fork 14836 (.fork 14835 (.one 14835 Outputs.chunk14835) (.one 14836 Outputs.chunk14836))
    (.one 14837 Outputs.chunk14837)) (.fork 14838 (.one 14838 Outputs.chunk14838) (.one 14839
    Outputs.chunk14839)))))))
  cstart := ChunkTree.get (.fork 144 (.fork 88 (.fork 87 (.one 87 CopyStarts.chunk00087) (.one 88
    CopyStarts.chunk00088)) (.one 144 CopyStarts.chunk00144)) (.fork 163 (.one 163 CopyStarts.chunk00163) (.one 164
    CopyStarts.chunk00164)))
  copy := ChunkTree.get (.fork 672 (.fork 668 (.fork 666 (.fork 665 (.one 665 Copies.chunk00665) (.one 666
    Copies.chunk00666)) (.fork 667 (.one 667 Copies.chunk00667) (.one 668 Copies.chunk00668))) (.fork 670 (.fork 669
    (.one 669 Copies.chunk00669) (.one 670 Copies.chunk00670)) (.fork 671 (.one 671 Copies.chunk00671) (.one 672
    Copies.chunk00672)))) (.fork 952 (.fork 674 (.fork 673 (.one 673 Copies.chunk00673) (.one 674 Copies.chunk00674))
    (.fork 675 (.one 675 Copies.chunk00675) (.one 952 Copies.chunk00952))) (.fork 954 (.fork 953 (.one 953
    Copies.chunk00953) (.one 954 Copies.chunk00954)) (.one 955 Copies.chunk00955))))
  label := ChunkTree.get (.one 74 Labels.chunk00074)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 334848 to 334855. -/
theorem rows000 : run test 334848 8 = true := by decide +kernel
/-- Rows 334856 to 334863. -/
theorem rows001 : run test 334856 8 = true := by decide +kernel
/-- Rows 334864 to 334871. -/
theorem rows002 : run test 334864 8 = true := by decide +kernel
/-- Rows 334872 to 334879. -/
theorem rows003 : run test 334872 8 = true := by decide +kernel
/-- Rows 334880 to 334887. -/
theorem rows004 : run test 334880 8 = true := by decide +kernel
/-- Rows 334888 to 334895. -/
theorem rows005 : run test 334888 8 = true := by decide +kernel
/-- Rows 334896 to 334903. -/
theorem rows006 : run test 334896 8 = true := by decide +kernel
/-- Rows 334904 to 334911. -/
theorem rows007 : run test 334904 8 = true := by decide +kernel
/-- Rows 334912 to 334919. -/
theorem rows008 : run test 334912 8 = true := by decide +kernel
/-- Rows 334920 to 334927. -/
theorem rows009 : run test 334920 8 = true := by decide +kernel
/-- Rows 334928 to 334935. -/
theorem rows010 : run test 334928 8 = true := by decide +kernel
/-- Rows 334936 to 334943. -/
theorem rows011 : run test 334936 8 = true := by decide +kernel
/-- Rows 334944 to 334951. -/
theorem rows012 : run test 334944 8 = true := by decide +kernel
/-- Rows 334952 to 334959. -/
theorem rows013 : run test 334952 8 = true := by decide +kernel
/-- Rows 334960 to 334967. -/
theorem rows014 : run test 334960 8 = true := by decide +kernel
/-- Rows 334968 to 334975. -/
theorem rows015 : run test 334968 8 = true := by decide +kernel
/-- Rows 334976 to 334983. -/
theorem rows016 : run test 334976 8 = true := by decide +kernel
/-- Rows 334984 to 334991. -/
theorem rows017 : run test 334984 8 = true := by decide +kernel
/-- Rows 334992 to 334999. -/
theorem rows018 : run test 334992 8 = true := by decide +kernel
/-- Rows 335000 to 335007. -/
theorem rows019 : run test 335000 8 = true := by decide +kernel
/-- Rows 335008 to 335015. -/
theorem rows020 : run test 335008 8 = true := by decide +kernel
/-- Rows 335016 to 335023. -/
theorem rows021 : run test 335016 8 = true := by decide +kernel
/-- Rows 335024 to 335031. -/
theorem rows022 : run test 335024 8 = true := by decide +kernel
/-- Rows 335032 to 335039. -/
theorem rows023 : run test 335032 8 = true := by decide +kernel
/-- Rows 335040 to 335047. -/
theorem rows024 : run test 335040 8 = true := by decide +kernel
/-- Rows 335048 to 335055. -/
theorem rows025 : run test 335048 8 = true := by decide +kernel
/-- Rows 335056 to 335063. -/
theorem rows026 : run test 335056 8 = true := by decide +kernel
/-- Rows 335064 to 335071. -/
theorem rows027 : run test 335064 8 = true := by decide +kernel
/-- Rows 335072 to 335079. -/
theorem rows028 : run test 335072 8 = true := by decide +kernel
/-- Rows 335080 to 335087. -/
theorem rows029 : run test 335080 8 = true := by decide +kernel
/-- Rows 335088 to 335095. -/
theorem rows030 : run test 335088 8 = true := by decide +kernel
/-- Rows 335096 to 335103. -/
theorem rows031 : run test 335096 8 = true := by decide +kernel
/-- Rows 335104 to 335111. -/
theorem rows032 : run test 335104 8 = true := by decide +kernel
/-- Rows 335112 to 335119. -/
theorem rows033 : run test 335112 8 = true := by decide +kernel
/-- Rows 335120 to 335127. -/
theorem rows034 : run test 335120 8 = true := by decide +kernel
/-- Rows 335128 to 335135. -/
theorem rows035 : run test 335128 8 = true := by decide +kernel
/-- Rows 335136 to 335143. -/
theorem rows036 : run test 335136 8 = true := by decide +kernel
/-- Rows 335144 to 335151. -/
theorem rows037 : run test 335144 8 = true := by decide +kernel
/-- Rows 335152 to 335159. -/
theorem rows038 : run test 335152 8 = true := by decide +kernel
/-- Rows 335160 to 335167. -/
theorem rows039 : run test 335160 8 = true := by decide +kernel
/-- Rows 335168 to 335175. -/
theorem rows040 : run test 335168 8 = true := by decide +kernel
/-- Rows 335176 to 335183. -/
theorem rows041 : run test 335176 8 = true := by decide +kernel
/-- Rows 335184 to 335191. -/
theorem rows042 : run test 335184 8 = true := by decide +kernel
/-- Rows 335192 to 335199. -/
theorem rows043 : run test 335192 8 = true := by decide +kernel
/-- Rows 335200 to 335207. -/
theorem rows044 : run test 335200 8 = true := by decide +kernel
/-- Rows 335208 to 335215. -/
theorem rows045 : run test 335208 8 = true := by decide +kernel
/-- Rows 335216 to 335223. -/
theorem rows046 : run test 335216 8 = true := by decide +kernel
/-- Rows 335224 to 335231. -/
theorem rows047 : run test 335224 8 = true := by decide +kernel
/-- Rows 335232 to 335239. -/
theorem rows048 : run test 335232 8 = true := by decide +kernel
/-- Rows 335240 to 335247. -/
theorem rows049 : run test 335240 8 = true := by decide +kernel
/-- Rows 335248 to 335255. -/
theorem rows050 : run test 335248 8 = true := by decide +kernel
/-- Rows 335256 to 335263. -/
theorem rows051 : run test 335256 8 = true := by decide +kernel
/-- Rows 335264 to 335271. -/
theorem rows052 : run test 335264 8 = true := by decide +kernel
/-- Rows 335272 to 335279. -/
theorem rows053 : run test 335272 8 = true := by decide +kernel
/-- Rows 335280 to 335287. -/
theorem rows054 : run test 335280 8 = true := by decide +kernel
/-- Rows 335288 to 335295. -/
theorem rows055 : run test 335288 8 = true := by decide +kernel
/-- Rows 335296 to 335303. -/
theorem rows056 : run test 335296 8 = true := by decide +kernel
/-- Rows 335304 to 335311. -/
theorem rows057 : run test 335304 8 = true := by decide +kernel
/-- Rows 335312 to 335319. -/
theorem rows058 : run test 335312 8 = true := by decide +kernel
/-- Rows 335320 to 335327. -/
theorem rows059 : run test 335320 8 = true := by decide +kernel
/-- Rows 335328 to 335335. -/
theorem rows060 : run test 335328 8 = true := by decide +kernel
/-- Rows 335336 to 335343. -/
theorem rows061 : run test 335336 8 = true := by decide +kernel
/-- Rows 335344 to 335351. -/
theorem rows062 : run test 335344 8 = true := by decide +kernel
/-- Rows 335352 to 335359. -/
theorem rows063 : run test 335352 8 = true := by decide +kernel
/-- Rows 335360 to 335367. -/
theorem rows064 : run test 335360 8 = true := by decide +kernel
/-- Rows 335368 to 335375. -/
theorem rows065 : run test 335368 8 = true := by decide +kernel
/-- Rows 335376 to 335383. -/
theorem rows066 : run test 335376 8 = true := by decide +kernel
/-- Rows 335384 to 335391. -/
theorem rows067 : run test 335384 8 = true := by decide +kernel
/-- Rows 335392 to 335399. -/
theorem rows068 : run test 335392 8 = true := by decide +kernel
/-- Rows 335400 to 335407. -/
theorem rows069 : run test 335400 8 = true := by decide +kernel
/-- Rows 335408 to 335415. -/
theorem rows070 : run test 335408 8 = true := by decide +kernel
/-- Rows 335416 to 335423. -/
theorem rows071 : run test 335416 8 = true := by decide +kernel
/-- Rows 335424 to 335431. -/
theorem rows072 : run test 335424 8 = true := by decide +kernel
/-- Rows 335432 to 335439. -/
theorem rows073 : run test 335432 8 = true := by decide +kernel
/-- Rows 335440 to 335447. -/
theorem rows074 : run test 335440 8 = true := by decide +kernel
/-- Rows 335448 to 335455. -/
theorem rows075 : run test 335448 8 = true := by decide +kernel
/-- Rows 335456 to 335463. -/
theorem rows076 : run test 335456 8 = true := by decide +kernel
/-- Rows 335464 to 335471. -/
theorem rows077 : run test 335464 8 = true := by decide +kernel
/-- Rows 335472 to 335479. -/
theorem rows078 : run test 335472 8 = true := by decide +kernel
/-- Rows 335480 to 335487. -/
theorem rows079 : run test 335480 8 = true := by decide +kernel
/-- Rows 335488 to 335495. -/
theorem rows080 : run test 335488 8 = true := by decide +kernel
/-- Rows 335496 to 335503. -/
theorem rows081 : run test 335496 8 = true := by decide +kernel
/-- Rows 335504 to 335511. -/
theorem rows082 : run test 335504 8 = true := by decide +kernel
/-- Rows 335512 to 335519. -/
theorem rows083 : run test 335512 8 = true := by decide +kernel
/-- Rows 335520 to 335527. -/
theorem rows084 : run test 335520 8 = true := by decide +kernel
/-- Rows 335528 to 335535. -/
theorem rows085 : run test 335528 8 = true := by decide +kernel
/-- Rows 335536 to 335543. -/
theorem rows086 : run test 335536 8 = true := by decide +kernel
/-- Rows 335544 to 335551. -/
theorem rows087 : run test 335544 8 = true := by decide +kernel
/-- Rows 335552 to 335559. -/
theorem rows088 : run test 335552 8 = true := by decide +kernel
/-- Rows 335560 to 335567. -/
theorem rows089 : run test 335560 8 = true := by decide +kernel
/-- Rows 335568 to 335575. -/
theorem rows090 : run test 335568 8 = true := by decide +kernel
/-- Rows 335576 to 335583. -/
theorem rows091 : run test 335576 8 = true := by decide +kernel
/-- Rows 335584 to 335591. -/
theorem rows092 : run test 335584 8 = true := by decide +kernel
/-- Rows 335592 to 335599. -/
theorem rows093 : run test 335592 8 = true := by decide +kernel
/-- Rows 335600 to 335607. -/
theorem rows094 : run test 335600 8 = true := by decide +kernel
/-- Rows 335608 to 335615. -/
theorem rows095 : run test 335608 8 = true := by decide +kernel
/-- Rows 335616 to 335623. -/
theorem rows096 : run test 335616 8 = true := by decide +kernel
/-- Rows 335624 to 335631. -/
theorem rows097 : run test 335624 8 = true := by decide +kernel
/-- Rows 335632 to 335639. -/
theorem rows098 : run test 335632 8 = true := by decide +kernel
/-- Rows 335640 to 335647. -/
theorem rows099 : run test 335640 8 = true := by decide +kernel
/-- Rows 335648 to 335655. -/
theorem rows100 : run test 335648 8 = true := by decide +kernel
/-- Rows 335656 to 335663. -/
theorem rows101 : run test 335656 8 = true := by decide +kernel
/-- Rows 335664 to 335671. -/
theorem rows102 : run test 335664 8 = true := by decide +kernel
/-- Rows 335672 to 335679. -/
theorem rows103 : run test 335672 8 = true := by decide +kernel
/-- Rows 335680 to 335687. -/
theorem rows104 : run test 335680 8 = true := by decide +kernel
/-- Rows 335688 to 335695. -/
theorem rows105 : run test 335688 8 = true := by decide +kernel
/-- Rows 335696 to 335703. -/
theorem rows106 : run test 335696 8 = true := by decide +kernel
/-- Rows 335704 to 335711. -/
theorem rows107 : run test 335704 8 = true := by decide +kernel
/-- Rows 335712 to 335719. -/
theorem rows108 : run test 335712 8 = true := by decide +kernel
/-- Rows 335720 to 335727. -/
theorem rows109 : run test 335720 8 = true := by decide +kernel
/-- Rows 335728 to 335735. -/
theorem rows110 : run test 335728 8 = true := by decide +kernel
/-- Rows 335736 to 335743. -/
theorem rows111 : run test 335736 8 = true := by decide +kernel
/-- Rows 335744 to 335751. -/
theorem rows112 : run test 335744 8 = true := by decide +kernel
/-- Rows 335752 to 335759. -/
theorem rows113 : run test 335752 8 = true := by decide +kernel
/-- Rows 335760 to 335767. -/
theorem rows114 : run test 335760 8 = true := by decide +kernel
/-- Rows 335768 to 335775. -/
theorem rows115 : run test 335768 8 = true := by decide +kernel
/-- Rows 335776 to 335783. -/
theorem rows116 : run test 335776 8 = true := by decide +kernel
/-- Rows 335784 to 335791. -/
theorem rows117 : run test 335784 8 = true := by decide +kernel
/-- Rows 335792 to 335799. -/
theorem rows118 : run test 335792 8 = true := by decide +kernel
/-- Rows 335800 to 335807. -/
theorem rows119 : run test 335800 8 = true := by decide +kernel
/-- Rows 335808 to 335815. -/
theorem rows120 : run test 335808 8 = true := by decide +kernel
/-- Rows 335816 to 335823. -/
theorem rows121 : run test 335816 8 = true := by decide +kernel
/-- Rows 335824 to 335831. -/
theorem rows122 : run test 335824 8 = true := by decide +kernel
/-- Rows 335832 to 335839. -/
theorem rows123 : run test 335832 8 = true := by decide +kernel
/-- Rows 335840 to 335847. -/
theorem rows124 : run test 335840 8 = true := by decide +kernel
/-- Rows 335848 to 335855. -/
theorem rows125 : run test 335848 8 = true := by decide +kernel
/-- Rows 335856 to 335863. -/
theorem rows126 : run test 335856 8 = true := by decide +kernel
/-- Rows 335864 to 335871. -/
theorem rows127 : run test 335864 8 = true := by decide +kernel

/-- Rows 334848 to 334975 pass. -/
theorem upto0016 : Upto test 334848 128 :=
  Upto.nil (p := test) (a := 334848) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 334848 to 335103 pass. -/
theorem upto0032 : Upto test 334848 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 334848 to 335231 pass. -/
theorem upto0048 : Upto test 334848 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 334848 to 335359 pass. -/
theorem upto0064 : Upto test 334848 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 334848 to 335487 pass. -/
theorem upto0080 : Upto test 334848 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 334848 to 335615 pass. -/
theorem upto0096 : Upto test 334848 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 334848 to 335743 pass. -/
theorem upto0112 : Upto test 334848 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 334848 to 335871 pass. -/
theorem rows : Upto test 334848 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part327

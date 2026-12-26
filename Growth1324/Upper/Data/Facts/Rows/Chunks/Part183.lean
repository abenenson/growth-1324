import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part128

/-! Rows 187392 to 188415 of the row test, window 183 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part183` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part183
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[406,407,408,409,410,731,732,733,734,735],[183],[50,51,91,92],[5539,
    5540,5541,5542,5543,5544,5545,5546,5547,5559,5560,5562,5563,5564,5565,5566,5567,5568,5569,5570,5572,5573,5574,
    5575,5576,5577,5578,5579,5580,5581,5582,5583,5584,5585,5586,5587,5588,5589,5590,5591,5592,5593,5594,5595,5596,
    5597,5598,5599,5600,5601,5602,5603,5604,5605,5606,5607,5608,5609,5610,5611,5612,5613,5614,5615,5616,5617,5618,
    5619,5620,5621,5622,5623,5624,5625,5626,5627,5628,5629,5630,5631,5632,5633,5634,5635,5636,5637,5638,5640,5641,
    5642,5643,5644,5645,5646,5647,5648,9941,9943,9944,9945,9946,9947,9948,9949,9950,9951,9952,9953,9954,9955,9956,
    9957,9958,9959,9960,9961,9962,9963,9964,9965,9966,9967,9968,9969,9970,9971,9972,9973,9974,9975,9976,9977,9978,
    9979,9980,9981,9982,9983,9984,9985,9986,9987,9988,9989,9990,9991,9992,9993,9994,9995,9996,9997,9998,9999,10000],
    [50,51,91,92],[470,471,473,474,475,476,477,699,700,701,702,703],[28,29],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 410 (.fork 408 (.fork 407 (.fork 406 (.one 406 Edges.chunk00406) (.one 407
    Edges.chunk00407)) (.one 408 Edges.chunk00408)) (.fork 409 (.one 409 Edges.chunk00409) (.one 410
    Edges.chunk00410))) (.fork 733 (.fork 732 (.fork 731 (.one 731 Edges.chunk00731) (.one 732 Edges.chunk00732))
    (.one 733 Edges.chunk00733)) (.fork 734 (.one 734 Edges.chunk00734) (.one 735 Edges.chunk00735))))
  gauge := ChunkTree.get (.one 183 Gauges.chunk00183)
  start := ChunkTree.get (.fork 51 (.fork 50 (.one 50 OutputStarts.chunk00050) (.one 51 OutputStarts.chunk00051))
    (.fork 91 (.one 91 OutputStarts.chunk00091) (.one 92 OutputStarts.chunk00092)))
  out := ChunkTree.get (.fork 5629 (.fork 5590 (.fork 5570 (.fork 5559 (.fork 5543 (.fork 5541 (.fork 5540
    (.fork 5539 (.one 5539 Outputs.chunk05539) (.one 5540 Outputs.chunk05540)) (.one 5541 Outputs.chunk05541))
    (.fork 5542 (.one 5542 Outputs.chunk05542) (.one 5543 Outputs.chunk05543))) (.fork 5546 (.fork 5545 (.fork 5544
    (.one 5544 Outputs.chunk05544) (.one 5545 Outputs.chunk05545)) (.one 5546 Outputs.chunk05546)) (.fork 5547
    (.one 5547 Outputs.chunk05547) (.one 5559 Outputs.chunk05559)))) (.fork 5565 (.fork 5563 (.fork 5562 (.fork 5560
    (.one 5560 Outputs.chunk05560) (.one 5562 Outputs.chunk05562)) (.one 5563 Outputs.chunk05563)) (.fork 5564
    (.one 5564 Outputs.chunk05564) (.one 5565 Outputs.chunk05565))) (.fork 5568 (.fork 5567 (.fork 5566 (.one 5566
    Outputs.chunk05566) (.one 5567 Outputs.chunk05567)) (.one 5568 Outputs.chunk05568)) (.fork 5569 (.one 5569
    Outputs.chunk05569) (.one 5570 Outputs.chunk05570))))) (.fork 5581 (.fork 5576 (.fork 5574 (.fork 5573
    (.fork 5572 (.one 5572 Outputs.chunk05572) (.one 5573 Outputs.chunk05573)) (.one 5574 Outputs.chunk05574))
    (.fork 5575 (.one 5575 Outputs.chunk05575) (.one 5576 Outputs.chunk05576))) (.fork 5579 (.fork 5578 (.fork 5577
    (.one 5577 Outputs.chunk05577) (.one 5578 Outputs.chunk05578)) (.one 5579 Outputs.chunk05579)) (.fork 5580
    (.one 5580 Outputs.chunk05580) (.one 5581 Outputs.chunk05581)))) (.fork 5586 (.fork 5584 (.fork 5583 (.fork 5582
    (.one 5582 Outputs.chunk05582) (.one 5583 Outputs.chunk05583)) (.one 5584 Outputs.chunk05584)) (.fork 5585
    (.one 5585 Outputs.chunk05585) (.one 5586 Outputs.chunk05586))) (.fork 5588 (.fork 5587 (.one 5587
    Outputs.chunk05587) (.one 5588 Outputs.chunk05588)) (.fork 5589 (.one 5589 Outputs.chunk05589) (.one 5590
    Outputs.chunk05590)))))) (.fork 5610 (.fork 5600 (.fork 5595 (.fork 5593 (.fork 5592 (.fork 5591 (.one 5591
    Outputs.chunk05591) (.one 5592 Outputs.chunk05592)) (.one 5593 Outputs.chunk05593)) (.fork 5594 (.one 5594
    Outputs.chunk05594) (.one 5595 Outputs.chunk05595))) (.fork 5598 (.fork 5597 (.fork 5596 (.one 5596
    Outputs.chunk05596) (.one 5597 Outputs.chunk05597)) (.one 5598 Outputs.chunk05598)) (.fork 5599 (.one 5599
    Outputs.chunk05599) (.one 5600 Outputs.chunk05600)))) (.fork 5605 (.fork 5603 (.fork 5602 (.fork 5601 (.one 5601
    Outputs.chunk05601) (.one 5602 Outputs.chunk05602)) (.one 5603 Outputs.chunk05603)) (.fork 5604 (.one 5604
    Outputs.chunk05604) (.one 5605 Outputs.chunk05605))) (.fork 5608 (.fork 5607 (.fork 5606 (.one 5606
    Outputs.chunk05606) (.one 5607 Outputs.chunk05607)) (.one 5608 Outputs.chunk05608)) (.fork 5609 (.one 5609
    Outputs.chunk05609) (.one 5610 Outputs.chunk05610))))) (.fork 5620 (.fork 5615 (.fork 5613 (.fork 5612
    (.fork 5611 (.one 5611 Outputs.chunk05611) (.one 5612 Outputs.chunk05612)) (.one 5613 Outputs.chunk05613))
    (.fork 5614 (.one 5614 Outputs.chunk05614) (.one 5615 Outputs.chunk05615))) (.fork 5618 (.fork 5617 (.fork 5616
    (.one 5616 Outputs.chunk05616) (.one 5617 Outputs.chunk05617)) (.one 5618 Outputs.chunk05618)) (.fork 5619
    (.one 5619 Outputs.chunk05619) (.one 5620 Outputs.chunk05620)))) (.fork 5625 (.fork 5623 (.fork 5622 (.fork 5621
    (.one 5621 Outputs.chunk05621) (.one 5622 Outputs.chunk05622)) (.one 5623 Outputs.chunk05623)) (.fork 5624
    (.one 5624 Outputs.chunk05624) (.one 5625 Outputs.chunk05625))) (.fork 5627 (.fork 5626 (.one 5626
    Outputs.chunk05626) (.one 5627 Outputs.chunk05627)) (.fork 5628 (.one 5628 Outputs.chunk05628) (.one 5629
    Outputs.chunk05629))))))) (.fork 9962 (.fork 9943 (.fork 5640 (.fork 5634 (.fork 5632 (.fork 5631 (.fork 5630
    (.one 5630 Outputs.chunk05630) (.one 5631 Outputs.chunk05631)) (.one 5632 Outputs.chunk05632)) (.fork 5633
    (.one 5633 Outputs.chunk05633) (.one 5634 Outputs.chunk05634))) (.fork 5637 (.fork 5636 (.fork 5635 (.one 5635
    Outputs.chunk05635) (.one 5636 Outputs.chunk05636)) (.one 5637 Outputs.chunk05637)) (.fork 5638 (.one 5638
    Outputs.chunk05638) (.one 5640 Outputs.chunk05640)))) (.fork 5645 (.fork 5643 (.fork 5642 (.fork 5641 (.one 5641
    Outputs.chunk05641) (.one 5642 Outputs.chunk05642)) (.one 5643 Outputs.chunk05643)) (.fork 5644 (.one 5644
    Outputs.chunk05644) (.one 5645 Outputs.chunk05645))) (.fork 5648 (.fork 5647 (.fork 5646 (.one 5646
    Outputs.chunk05646) (.one 5647 Outputs.chunk05647)) (.one 5648 Outputs.chunk05648)) (.fork 9941 (.one 9941
    Outputs.chunk09941) (.one 9943 Outputs.chunk09943))))) (.fork 9953 (.fork 9948 (.fork 9946 (.fork 9945
    (.fork 9944 (.one 9944 Outputs.chunk09944) (.one 9945 Outputs.chunk09945)) (.one 9946 Outputs.chunk09946))
    (.fork 9947 (.one 9947 Outputs.chunk09947) (.one 9948 Outputs.chunk09948))) (.fork 9951 (.fork 9950 (.fork 9949
    (.one 9949 Outputs.chunk09949) (.one 9950 Outputs.chunk09950)) (.one 9951 Outputs.chunk09951)) (.fork 9952
    (.one 9952 Outputs.chunk09952) (.one 9953 Outputs.chunk09953)))) (.fork 9958 (.fork 9956 (.fork 9955 (.fork 9954
    (.one 9954 Outputs.chunk09954) (.one 9955 Outputs.chunk09955)) (.one 9956 Outputs.chunk09956)) (.fork 9957
    (.one 9957 Outputs.chunk09957) (.one 9958 Outputs.chunk09958))) (.fork 9960 (.fork 9959 (.one 9959
    Outputs.chunk09959) (.one 9960 Outputs.chunk09960)) (.fork 9961 (.one 9961 Outputs.chunk09961) (.one 9962
    Outputs.chunk09962)))))) (.fork 9981 (.fork 9972 (.fork 9967 (.fork 9965 (.fork 9964 (.fork 9963 (.one 9963
    Outputs.chunk09963) (.one 9964 Outputs.chunk09964)) (.one 9965 Outputs.chunk09965)) (.fork 9966 (.one 9966
    Outputs.chunk09966) (.one 9967 Outputs.chunk09967))) (.fork 9970 (.fork 9969 (.fork 9968 (.one 9968
    Outputs.chunk09968) (.one 9969 Outputs.chunk09969)) (.one 9970 Outputs.chunk09970)) (.fork 9971 (.one 9971
    Outputs.chunk09971) (.one 9972 Outputs.chunk09972)))) (.fork 9977 (.fork 9975 (.fork 9974 (.fork 9973 (.one 9973
    Outputs.chunk09973) (.one 9974 Outputs.chunk09974)) (.one 9975 Outputs.chunk09975)) (.fork 9976 (.one 9976
    Outputs.chunk09976) (.one 9977 Outputs.chunk09977))) (.fork 9979 (.fork 9978 (.one 9978 Outputs.chunk09978)
    (.one 9979 Outputs.chunk09979)) (.fork 9980 (.one 9980 Outputs.chunk09980) (.one 9981 Outputs.chunk09981)))))
    (.fork 9991 (.fork 9986 (.fork 9984 (.fork 9983 (.fork 9982 (.one 9982 Outputs.chunk09982) (.one 9983
    Outputs.chunk09983)) (.one 9984 Outputs.chunk09984)) (.fork 9985 (.one 9985 Outputs.chunk09985) (.one 9986
    Outputs.chunk09986))) (.fork 9989 (.fork 9988 (.fork 9987 (.one 9987 Outputs.chunk09987) (.one 9988
    Outputs.chunk09988)) (.one 9989 Outputs.chunk09989)) (.fork 9990 (.one 9990 Outputs.chunk09990) (.one 9991
    Outputs.chunk09991)))) (.fork 9996 (.fork 9994 (.fork 9993 (.fork 9992 (.one 9992 Outputs.chunk09992) (.one 9993
    Outputs.chunk09993)) (.one 9994 Outputs.chunk09994)) (.fork 9995 (.one 9995 Outputs.chunk09995) (.one 9996
    Outputs.chunk09996))) (.fork 9998 (.fork 9997 (.one 9997 Outputs.chunk09997) (.one 9998 Outputs.chunk09998))
    (.fork 9999 (.one 9999 Outputs.chunk09999) (.one 10000 Outputs.chunk10000))))))))
  cstart := ChunkTree.get (.fork 51 (.fork 50 (.one 50 CopyStarts.chunk00050) (.one 51 CopyStarts.chunk00051))
    (.fork 91 (.one 91 CopyStarts.chunk00091) (.one 92 CopyStarts.chunk00092)))
  copy := ChunkTree.get (.fork 476 (.fork 473 (.fork 471 (.fork 470 (.one 470 Copies.chunk00470) (.one 471
    Copies.chunk00471)) (.one 473 Copies.chunk00473)) (.fork 475 (.fork 474 (.one 474 Copies.chunk00474) (.one 475
    Copies.chunk00475)) (.one 476 Copies.chunk00476))) (.fork 700 (.fork 699 (.fork 477 (.one 477 Copies.chunk00477)
    (.one 699 Copies.chunk00699)) (.one 700 Copies.chunk00700)) (.fork 702 (.fork 701 (.one 701 Copies.chunk00701)
    (.one 702 Copies.chunk00702)) (.one 703 Copies.chunk00703))))
  label := ChunkTree.get (.fork 28 (.one 28 Labels.chunk00028) (.one 29 Labels.chunk00029))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 187392 to 187399. -/
theorem rows000 : run test 187392 8 = true := by decide +kernel
/-- Rows 187400 to 187407. -/
theorem rows001 : run test 187400 8 = true := by decide +kernel
/-- Rows 187408 to 187415. -/
theorem rows002 : run test 187408 8 = true := by decide +kernel
/-- Rows 187416 to 187423. -/
theorem rows003 : run test 187416 8 = true := by decide +kernel
/-- Rows 187424 to 187431. -/
theorem rows004 : run test 187424 8 = true := by decide +kernel
/-- Rows 187432 to 187439. -/
theorem rows005 : run test 187432 8 = true := by decide +kernel
/-- Rows 187440 to 187447. -/
theorem rows006 : run test 187440 8 = true := by decide +kernel
/-- Rows 187448 to 187455. -/
theorem rows007 : run test 187448 8 = true := by decide +kernel
/-- Rows 187456 to 187463. -/
theorem rows008 : run test 187456 8 = true := by decide +kernel
/-- Rows 187464 to 187471. -/
theorem rows009 : run test 187464 8 = true := by decide +kernel
/-- Rows 187472 to 187479. -/
theorem rows010 : run test 187472 8 = true := by decide +kernel
/-- Rows 187480 to 187487. -/
theorem rows011 : run test 187480 8 = true := by decide +kernel
/-- Rows 187488 to 187495. -/
theorem rows012 : run test 187488 8 = true := by decide +kernel
/-- Rows 187496 to 187503. -/
theorem rows013 : run test 187496 8 = true := by decide +kernel
/-- Rows 187504 to 187511. -/
theorem rows014 : run test 187504 8 = true := by decide +kernel
/-- Rows 187512 to 187519. -/
theorem rows015 : run test 187512 8 = true := by decide +kernel
/-- Rows 187520 to 187527. -/
theorem rows016 : run test 187520 8 = true := by decide +kernel
/-- Rows 187528 to 187535. -/
theorem rows017 : run test 187528 8 = true := by decide +kernel
/-- Rows 187536 to 187543. -/
theorem rows018 : run test 187536 8 = true := by decide +kernel
/-- Rows 187544 to 187551. -/
theorem rows019 : run test 187544 8 = true := by decide +kernel
/-- Rows 187552 to 187559. -/
theorem rows020 : run test 187552 8 = true := by decide +kernel
/-- Rows 187560 to 187567. -/
theorem rows021 : run test 187560 8 = true := by decide +kernel
/-- Rows 187568 to 187575. -/
theorem rows022 : run test 187568 8 = true := by decide +kernel
/-- Rows 187576 to 187583. -/
theorem rows023 : run test 187576 8 = true := by decide +kernel
/-- Rows 187584 to 187591. -/
theorem rows024 : run test 187584 8 = true := by decide +kernel
/-- Rows 187592 to 187599. -/
theorem rows025 : run test 187592 8 = true := by decide +kernel
/-- Rows 187600 to 187607. -/
theorem rows026 : run test 187600 8 = true := by decide +kernel
/-- Rows 187608 to 187615. -/
theorem rows027 : run test 187608 8 = true := by decide +kernel
/-- Rows 187616 to 187623. -/
theorem rows028 : run test 187616 8 = true := by decide +kernel
/-- Rows 187624 to 187631. -/
theorem rows029 : run test 187624 8 = true := by decide +kernel
/-- Rows 187632 to 187639. -/
theorem rows030 : run test 187632 8 = true := by decide +kernel
/-- Rows 187640 to 187647. -/
theorem rows031 : run test 187640 8 = true := by decide +kernel
/-- Rows 187648 to 187655. -/
theorem rows032 : run test 187648 8 = true := by decide +kernel
/-- Rows 187656 to 187663. -/
theorem rows033 : run test 187656 8 = true := by decide +kernel
/-- Rows 187664 to 187671. -/
theorem rows034 : run test 187664 8 = true := by decide +kernel
/-- Rows 187672 to 187679. -/
theorem rows035 : run test 187672 8 = true := by decide +kernel
/-- Rows 187680 to 187687. -/
theorem rows036 : run test 187680 8 = true := by decide +kernel
/-- Rows 187688 to 187695. -/
theorem rows037 : run test 187688 8 = true := by decide +kernel
/-- Rows 187696 to 187703. -/
theorem rows038 : run test 187696 8 = true := by decide +kernel
/-- Rows 187704 to 187711. -/
theorem rows039 : run test 187704 8 = true := by decide +kernel
/-- Rows 187712 to 187719. -/
theorem rows040 : run test 187712 8 = true := by decide +kernel
/-- Rows 187720 to 187727. -/
theorem rows041 : run test 187720 8 = true := by decide +kernel
/-- Rows 187728 to 187735. -/
theorem rows042 : run test 187728 8 = true := by decide +kernel
/-- Rows 187736 to 187743. -/
theorem rows043 : run test 187736 8 = true := by decide +kernel
/-- Rows 187744 to 187751. -/
theorem rows044 : run test 187744 8 = true := by decide +kernel
/-- Rows 187752 to 187759. -/
theorem rows045 : run test 187752 8 = true := by decide +kernel
/-- Rows 187760 to 187767. -/
theorem rows046 : run test 187760 8 = true := by decide +kernel
/-- Rows 187768 to 187775. -/
theorem rows047 : run test 187768 8 = true := by decide +kernel
/-- Rows 187776 to 187783. -/
theorem rows048 : run test 187776 8 = true := by decide +kernel
/-- Rows 187784 to 187791. -/
theorem rows049 : run test 187784 8 = true := by decide +kernel
/-- Rows 187792 to 187799. -/
theorem rows050 : run test 187792 8 = true := by decide +kernel
/-- Rows 187800 to 187807. -/
theorem rows051 : run test 187800 8 = true := by decide +kernel
/-- Rows 187808 to 187815. -/
theorem rows052 : run test 187808 8 = true := by decide +kernel
/-- Rows 187816 to 187823. -/
theorem rows053 : run test 187816 8 = true := by decide +kernel
/-- Rows 187824 to 187831. -/
theorem rows054 : run test 187824 8 = true := by decide +kernel
/-- Rows 187832 to 187839. -/
theorem rows055 : run test 187832 8 = true := by decide +kernel
/-- Rows 187840 to 187847. -/
theorem rows056 : run test 187840 8 = true := by decide +kernel
/-- Rows 187848 to 187855. -/
theorem rows057 : run test 187848 8 = true := by decide +kernel
/-- Rows 187856 to 187863. -/
theorem rows058 : run test 187856 8 = true := by decide +kernel
/-- Rows 187864 to 187871. -/
theorem rows059 : run test 187864 8 = true := by decide +kernel
/-- Rows 187872 to 187879. -/
theorem rows060 : run test 187872 8 = true := by decide +kernel
/-- Rows 187880 to 187887. -/
theorem rows061 : run test 187880 8 = true := by decide +kernel
/-- Rows 187888 to 187895. -/
theorem rows062 : run test 187888 8 = true := by decide +kernel
/-- Rows 187896 to 187903. -/
theorem rows063 : run test 187896 8 = true := by decide +kernel
/-- Rows 187904 to 187911. -/
theorem rows064 : run test 187904 8 = true := by decide +kernel
/-- Rows 187912 to 187919. -/
theorem rows065 : run test 187912 8 = true := by decide +kernel
/-- Rows 187920 to 187927. -/
theorem rows066 : run test 187920 8 = true := by decide +kernel
/-- Rows 187928 to 187935. -/
theorem rows067 : run test 187928 8 = true := by decide +kernel
/-- Rows 187936 to 187943. -/
theorem rows068 : run test 187936 8 = true := by decide +kernel
/-- Rows 187944 to 187951. -/
theorem rows069 : run test 187944 8 = true := by decide +kernel
/-- Rows 187952 to 187959. -/
theorem rows070 : run test 187952 8 = true := by decide +kernel
/-- Rows 187960 to 187967. -/
theorem rows071 : run test 187960 8 = true := by decide +kernel
/-- Rows 187968 to 187975. -/
theorem rows072 : run test 187968 8 = true := by decide +kernel
/-- Rows 187976 to 187983. -/
theorem rows073 : run test 187976 8 = true := by decide +kernel
/-- Rows 187984 to 187991. -/
theorem rows074 : run test 187984 8 = true := by decide +kernel
/-- Rows 187992 to 187999. -/
theorem rows075 : run test 187992 8 = true := by decide +kernel
/-- Rows 188000 to 188007. -/
theorem rows076 : run test 188000 8 = true := by decide +kernel
/-- Rows 188008 to 188015. -/
theorem rows077 : run test 188008 8 = true := by decide +kernel
/-- Rows 188016 to 188023. -/
theorem rows078 : run test 188016 8 = true := by decide +kernel
/-- Rows 188024 to 188031. -/
theorem rows079 : run test 188024 8 = true := by decide +kernel
/-- Rows 188032 to 188039. -/
theorem rows080 : run test 188032 8 = true := by decide +kernel
/-- Rows 188040 to 188047. -/
theorem rows081 : run test 188040 8 = true := by decide +kernel
/-- Rows 188048 to 188055. -/
theorem rows082 : run test 188048 8 = true := by decide +kernel
/-- Rows 188056 to 188063. -/
theorem rows083 : run test 188056 8 = true := by decide +kernel
/-- Rows 188064 to 188071. -/
theorem rows084 : run test 188064 8 = true := by decide +kernel
/-- Rows 188072 to 188079. -/
theorem rows085 : run test 188072 8 = true := by decide +kernel
/-- Rows 188080 to 188087. -/
theorem rows086 : run test 188080 8 = true := by decide +kernel
/-- Rows 188088 to 188095. -/
theorem rows087 : run test 188088 8 = true := by decide +kernel
/-- Rows 188096 to 188103. -/
theorem rows088 : run test 188096 8 = true := by decide +kernel
/-- Rows 188104 to 188111. -/
theorem rows089 : run test 188104 8 = true := by decide +kernel
/-- Rows 188112 to 188119. -/
theorem rows090 : run test 188112 8 = true := by decide +kernel
/-- Rows 188120 to 188127. -/
theorem rows091 : run test 188120 8 = true := by decide +kernel
/-- Rows 188128 to 188135. -/
theorem rows092 : run test 188128 8 = true := by decide +kernel
/-- Rows 188136 to 188143. -/
theorem rows093 : run test 188136 8 = true := by decide +kernel
/-- Rows 188144 to 188151. -/
theorem rows094 : run test 188144 8 = true := by decide +kernel
/-- Rows 188152 to 188159. -/
theorem rows095 : run test 188152 8 = true := by decide +kernel
/-- Rows 188160 to 188167. -/
theorem rows096 : run test 188160 8 = true := by decide +kernel
/-- Rows 188168 to 188175. -/
theorem rows097 : run test 188168 8 = true := by decide +kernel
/-- Rows 188176 to 188183. -/
theorem rows098 : run test 188176 8 = true := by decide +kernel
/-- Rows 188184 to 188191. -/
theorem rows099 : run test 188184 8 = true := by decide +kernel
/-- Rows 188192 to 188199. -/
theorem rows100 : run test 188192 8 = true := by decide +kernel
/-- Rows 188200 to 188207. -/
theorem rows101 : run test 188200 8 = true := by decide +kernel
/-- Rows 188208 to 188215. -/
theorem rows102 : run test 188208 8 = true := by decide +kernel
/-- Rows 188216 to 188223. -/
theorem rows103 : run test 188216 8 = true := by decide +kernel
/-- Rows 188224 to 188231. -/
theorem rows104 : run test 188224 8 = true := by decide +kernel
/-- Rows 188232 to 188239. -/
theorem rows105 : run test 188232 8 = true := by decide +kernel
/-- Rows 188240 to 188247. -/
theorem rows106 : run test 188240 8 = true := by decide +kernel
/-- Rows 188248 to 188255. -/
theorem rows107 : run test 188248 8 = true := by decide +kernel
/-- Rows 188256 to 188263. -/
theorem rows108 : run test 188256 8 = true := by decide +kernel
/-- Rows 188264 to 188271. -/
theorem rows109 : run test 188264 8 = true := by decide +kernel
/-- Rows 188272 to 188279. -/
theorem rows110 : run test 188272 8 = true := by decide +kernel
/-- Rows 188280 to 188287. -/
theorem rows111 : run test 188280 8 = true := by decide +kernel
/-- Rows 188288 to 188295. -/
theorem rows112 : run test 188288 8 = true := by decide +kernel
/-- Rows 188296 to 188303. -/
theorem rows113 : run test 188296 8 = true := by decide +kernel
/-- Rows 188304 to 188311. -/
theorem rows114 : run test 188304 8 = true := by decide +kernel
/-- Rows 188312 to 188319. -/
theorem rows115 : run test 188312 8 = true := by decide +kernel
/-- Rows 188320 to 188327. -/
theorem rows116 : run test 188320 8 = true := by decide +kernel
/-- Rows 188328 to 188335. -/
theorem rows117 : run test 188328 8 = true := by decide +kernel
/-- Rows 188336 to 188343. -/
theorem rows118 : run test 188336 8 = true := by decide +kernel
/-- Rows 188344 to 188351. -/
theorem rows119 : run test 188344 8 = true := by decide +kernel
/-- Rows 188352 to 188359. -/
theorem rows120 : run test 188352 8 = true := by decide +kernel
/-- Rows 188360 to 188367. -/
theorem rows121 : run test 188360 8 = true := by decide +kernel
/-- Rows 188368 to 188375. -/
theorem rows122 : run test 188368 8 = true := by decide +kernel
/-- Rows 188376 to 188383. -/
theorem rows123 : run test 188376 8 = true := by decide +kernel
/-- Rows 188384 to 188391. -/
theorem rows124 : run test 188384 8 = true := by decide +kernel
/-- Rows 188392 to 188399. -/
theorem rows125 : run test 188392 8 = true := by decide +kernel
/-- Rows 188400 to 188407. -/
theorem rows126 : run test 188400 8 = true := by decide +kernel
/-- Rows 188408 to 188415. -/
theorem rows127 : run test 188408 8 = true := by decide +kernel

/-- Rows 187392 to 187519 pass. -/
theorem upto0016 : Upto test 187392 128 :=
  Upto.nil (p := test) (a := 187392) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 187392 to 187647 pass. -/
theorem upto0032 : Upto test 187392 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 187392 to 187775 pass. -/
theorem upto0048 : Upto test 187392 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 187392 to 187903 pass. -/
theorem upto0064 : Upto test 187392 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 187392 to 188031 pass. -/
theorem upto0080 : Upto test 187392 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 187392 to 188159 pass. -/
theorem upto0096 : Upto test 187392 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 187392 to 188287 pass. -/
theorem upto0112 : Upto test 187392 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 187392 to 188415 pass. -/
theorem rows : Upto test 187392 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part183

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part094
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part096
import Growth1324.Upper.Data.Rows.Outputs.Part097
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part135

/-! Rows 200704 to 201727 of the row test, window 196 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part196` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part196
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[506,507,508,509,521,522,523,738,739,741,780,782,783,784,785,786,787],
    [196],[63,65,92,97,98],[7375,7376,7377,7378,7379,7380,7381,7382,7383,7384,7385,7386,7387,7388,7389,7390,7391,7392,
    7393,7394,7395,7396,7397,7398,7399,7400,7401,7402,7403,7404,7405,7406,7407,7408,7409,7410,7411,7412,7413,7414,
    7415,7416,7417,7418,7419,7420,7421,7422,7423,7424,7425,7426,7427,7428,7429,7430,7431,7432,7433,7434,7435,7436,
    7437,7438,7439,7440,7441,7442,7443,7444,7445,7539,7540,7541,7542,7543,7544,7545,7546,7547,7548,7549,7550,7551,
    7552,7553,7554,7555,7556,7557,7558,7559,7560,7561,7562,7563,7564,7565,7566,7567,7568,7569,7570,7571,7572,7573,
    7574,7575,7576,7577,7578,7579,7580,7581,7582,7583,7584,7585,7586,7587,7588,7589,7590,7591,7592,7593,7594,7595,
    7596,10051,10052,10053,10054,10055,10056,10057,10058,10059,10060,10061,10075,10076,10077,10078,10079,10080,10081,
    10082,10534,10535,10536,10538,10539,10540,10541,10542,10543,10558,10561,10562,10563,10564,10565,10573,10574,10575,
    10576,10577,10578,10579,10580,10581,10582,10583,10584,10585,10586,10587,10588,10589,10590,10591,10592,10593,10594,
    10595,10596,10597,10598,10599,10600,10601,10602,10603,10604,10605,10606],[63,65,92,97,98],[572,573,574,712,713,
    714,744,746],[32],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 739 (.fork 521 (.fork 508 (.fork 507 (.fork 506 (.one 506 Edges.chunk00506) (.one 507
    Edges.chunk00507)) (.one 508 Edges.chunk00508)) (.fork 509 (.one 509 Edges.chunk00509) (.one 521
    Edges.chunk00521))) (.fork 523 (.fork 522 (.one 522 Edges.chunk00522) (.one 523 Edges.chunk00523)) (.fork 738
    (.one 738 Edges.chunk00738) (.one 739 Edges.chunk00739)))) (.fork 783 (.fork 780 (.fork 741 (.one 741
    Edges.chunk00741) (.one 780 Edges.chunk00780)) (.fork 782 (.one 782 Edges.chunk00782) (.one 783
    Edges.chunk00783))) (.fork 785 (.fork 784 (.one 784 Edges.chunk00784) (.one 785 Edges.chunk00785)) (.fork 786
    (.one 786 Edges.chunk00786) (.one 787 Edges.chunk00787)))))
  gauge := ChunkTree.get (.one 196 Gauges.chunk00196)
  start := ChunkTree.get (.fork 92 (.fork 65 (.fork 63 (.one 63 OutputStarts.chunk00063) (.one 65
    OutputStarts.chunk00065)) (.one 92 OutputStarts.chunk00092)) (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 98
    OutputStarts.chunk00098)))
  out := ChunkTree.get (.fork 7566 (.fork 7424 (.fork 7399 (.fork 7387 (.fork 7381 (.fork 7378 (.fork 7376
    (.fork 7375 (.one 7375 Outputs.chunk07375) (.one 7376 Outputs.chunk07376)) (.fork 7377 (.one 7377
    Outputs.chunk07377) (.one 7378 Outputs.chunk07378))) (.fork 7380 (.fork 7379 (.one 7379 Outputs.chunk07379)
    (.one 7380 Outputs.chunk07380)) (.one 7381 Outputs.chunk07381))) (.fork 7384 (.fork 7383 (.fork 7382 (.one 7382
    Outputs.chunk07382) (.one 7383 Outputs.chunk07383)) (.one 7384 Outputs.chunk07384)) (.fork 7386 (.fork 7385
    (.one 7385 Outputs.chunk07385) (.one 7386 Outputs.chunk07386)) (.one 7387 Outputs.chunk07387)))) (.fork 7393
    (.fork 7390 (.fork 7389 (.fork 7388 (.one 7388 Outputs.chunk07388) (.one 7389 Outputs.chunk07389)) (.one 7390
    Outputs.chunk07390)) (.fork 7392 (.fork 7391 (.one 7391 Outputs.chunk07391) (.one 7392 Outputs.chunk07392))
    (.one 7393 Outputs.chunk07393))) (.fork 7396 (.fork 7395 (.fork 7394 (.one 7394 Outputs.chunk07394) (.one 7395
    Outputs.chunk07395)) (.one 7396 Outputs.chunk07396)) (.fork 7398 (.fork 7397 (.one 7397 Outputs.chunk07397)
    (.one 7398 Outputs.chunk07398)) (.one 7399 Outputs.chunk07399))))) (.fork 7412 (.fork 7406 (.fork 7403
    (.fork 7401 (.fork 7400 (.one 7400 Outputs.chunk07400) (.one 7401 Outputs.chunk07401)) (.fork 7402 (.one 7402
    Outputs.chunk07402) (.one 7403 Outputs.chunk07403))) (.fork 7405 (.fork 7404 (.one 7404 Outputs.chunk07404)
    (.one 7405 Outputs.chunk07405)) (.one 7406 Outputs.chunk07406))) (.fork 7409 (.fork 7408 (.fork 7407 (.one 7407
    Outputs.chunk07407) (.one 7408 Outputs.chunk07408)) (.one 7409 Outputs.chunk07409)) (.fork 7411 (.fork 7410
    (.one 7410 Outputs.chunk07410) (.one 7411 Outputs.chunk07411)) (.one 7412 Outputs.chunk07412)))) (.fork 7418
    (.fork 7415 (.fork 7414 (.fork 7413 (.one 7413 Outputs.chunk07413) (.one 7414 Outputs.chunk07414)) (.one 7415
    Outputs.chunk07415)) (.fork 7417 (.fork 7416 (.one 7416 Outputs.chunk07416) (.one 7417 Outputs.chunk07417))
    (.one 7418 Outputs.chunk07418))) (.fork 7421 (.fork 7420 (.fork 7419 (.one 7419 Outputs.chunk07419) (.one 7420
    Outputs.chunk07420)) (.one 7421 Outputs.chunk07421)) (.fork 7423 (.fork 7422 (.one 7422 Outputs.chunk07422)
    (.one 7423 Outputs.chunk07423)) (.one 7424 Outputs.chunk07424)))))) (.fork 7542 (.fork 7437 (.fork 7431
    (.fork 7428 (.fork 7426 (.fork 7425 (.one 7425 Outputs.chunk07425) (.one 7426 Outputs.chunk07426)) (.fork 7427
    (.one 7427 Outputs.chunk07427) (.one 7428 Outputs.chunk07428))) (.fork 7430 (.fork 7429 (.one 7429
    Outputs.chunk07429) (.one 7430 Outputs.chunk07430)) (.one 7431 Outputs.chunk07431))) (.fork 7434 (.fork 7433
    (.fork 7432 (.one 7432 Outputs.chunk07432) (.one 7433 Outputs.chunk07433)) (.one 7434 Outputs.chunk07434))
    (.fork 7436 (.fork 7435 (.one 7435 Outputs.chunk07435) (.one 7436 Outputs.chunk07436)) (.one 7437
    Outputs.chunk07437)))) (.fork 7443 (.fork 7440 (.fork 7439 (.fork 7438 (.one 7438 Outputs.chunk07438) (.one 7439
    Outputs.chunk07439)) (.one 7440 Outputs.chunk07440)) (.fork 7442 (.fork 7441 (.one 7441 Outputs.chunk07441)
    (.one 7442 Outputs.chunk07442)) (.one 7443 Outputs.chunk07443))) (.fork 7539 (.fork 7445 (.fork 7444 (.one 7444
    Outputs.chunk07444) (.one 7445 Outputs.chunk07445)) (.one 7539 Outputs.chunk07539)) (.fork 7541 (.fork 7540
    (.one 7540 Outputs.chunk07540) (.one 7541 Outputs.chunk07541)) (.one 7542 Outputs.chunk07542))))) (.fork 7554
    (.fork 7548 (.fork 7545 (.fork 7544 (.fork 7543 (.one 7543 Outputs.chunk07543) (.one 7544 Outputs.chunk07544))
    (.one 7545 Outputs.chunk07545)) (.fork 7547 (.fork 7546 (.one 7546 Outputs.chunk07546) (.one 7547
    Outputs.chunk07547)) (.one 7548 Outputs.chunk07548))) (.fork 7551 (.fork 7550 (.fork 7549 (.one 7549
    Outputs.chunk07549) (.one 7550 Outputs.chunk07550)) (.one 7551 Outputs.chunk07551)) (.fork 7553 (.fork 7552
    (.one 7552 Outputs.chunk07552) (.one 7553 Outputs.chunk07553)) (.one 7554 Outputs.chunk07554)))) (.fork 7560
    (.fork 7557 (.fork 7556 (.fork 7555 (.one 7555 Outputs.chunk07555) (.one 7556 Outputs.chunk07556)) (.one 7557
    Outputs.chunk07557)) (.fork 7559 (.fork 7558 (.one 7558 Outputs.chunk07558) (.one 7559 Outputs.chunk07559))
    (.one 7560 Outputs.chunk07560))) (.fork 7563 (.fork 7562 (.fork 7561 (.one 7561 Outputs.chunk07561) (.one 7562
    Outputs.chunk07562)) (.one 7563 Outputs.chunk07563)) (.fork 7565 (.fork 7564 (.one 7564 Outputs.chunk07564)
    (.one 7565 Outputs.chunk07565)) (.one 7566 Outputs.chunk07566))))))) (.fork 10082 (.fork 7591 (.fork 7579
    (.fork 7573 (.fork 7570 (.fork 7568 (.fork 7567 (.one 7567 Outputs.chunk07567) (.one 7568 Outputs.chunk07568))
    (.fork 7569 (.one 7569 Outputs.chunk07569) (.one 7570 Outputs.chunk07570))) (.fork 7572 (.fork 7571 (.one 7571
    Outputs.chunk07571) (.one 7572 Outputs.chunk07572)) (.one 7573 Outputs.chunk07573))) (.fork 7576 (.fork 7575
    (.fork 7574 (.one 7574 Outputs.chunk07574) (.one 7575 Outputs.chunk07575)) (.one 7576 Outputs.chunk07576))
    (.fork 7578 (.fork 7577 (.one 7577 Outputs.chunk07577) (.one 7578 Outputs.chunk07578)) (.one 7579
    Outputs.chunk07579)))) (.fork 7585 (.fork 7582 (.fork 7581 (.fork 7580 (.one 7580 Outputs.chunk07580) (.one 7581
    Outputs.chunk07581)) (.one 7582 Outputs.chunk07582)) (.fork 7584 (.fork 7583 (.one 7583 Outputs.chunk07583)
    (.one 7584 Outputs.chunk07584)) (.one 7585 Outputs.chunk07585))) (.fork 7588 (.fork 7587 (.fork 7586 (.one 7586
    Outputs.chunk07586) (.one 7587 Outputs.chunk07587)) (.one 7588 Outputs.chunk07588)) (.fork 7590 (.fork 7589
    (.one 7589 Outputs.chunk07589) (.one 7590 Outputs.chunk07590)) (.one 7591 Outputs.chunk07591))))) (.fork 10057
    (.fork 10051 (.fork 7594 (.fork 7593 (.fork 7592 (.one 7592 Outputs.chunk07592) (.one 7593 Outputs.chunk07593))
    (.one 7594 Outputs.chunk07594)) (.fork 7596 (.fork 7595 (.one 7595 Outputs.chunk07595) (.one 7596
    Outputs.chunk07596)) (.one 10051 Outputs.chunk10051))) (.fork 10054 (.fork 10053 (.fork 10052 (.one 10052
    Outputs.chunk10052) (.one 10053 Outputs.chunk10053)) (.one 10054 Outputs.chunk10054)) (.fork 10056 (.fork 10055
    (.one 10055 Outputs.chunk10055) (.one 10056 Outputs.chunk10056)) (.one 10057 Outputs.chunk10057)))) (.fork 10076
    (.fork 10060 (.fork 10059 (.fork 10058 (.one 10058 Outputs.chunk10058) (.one 10059 Outputs.chunk10059))
    (.one 10060 Outputs.chunk10060)) (.fork 10075 (.fork 10061 (.one 10061 Outputs.chunk10061) (.one 10075
    Outputs.chunk10075)) (.one 10076 Outputs.chunk10076))) (.fork 10079 (.fork 10078 (.fork 10077 (.one 10077
    Outputs.chunk10077) (.one 10078 Outputs.chunk10078)) (.one 10079 Outputs.chunk10079)) (.fork 10081 (.fork 10080
    (.one 10080 Outputs.chunk10080) (.one 10081 Outputs.chunk10081)) (.one 10082 Outputs.chunk10082))))))
    (.fork 10582 (.fork 10563 (.fork 10541 (.fork 10538 (.fork 10535 (.fork 10534 (.one 10534 Outputs.chunk10534)
    (.one 10535 Outputs.chunk10535)) (.fork 10536 (.one 10536 Outputs.chunk10536) (.one 10538 Outputs.chunk10538)))
    (.fork 10540 (.fork 10539 (.one 10539 Outputs.chunk10539) (.one 10540 Outputs.chunk10540)) (.one 10541
    Outputs.chunk10541))) (.fork 10558 (.fork 10543 (.fork 10542 (.one 10542 Outputs.chunk10542) (.one 10543
    Outputs.chunk10543)) (.one 10558 Outputs.chunk10558)) (.fork 10562 (.fork 10561 (.one 10561 Outputs.chunk10561)
    (.one 10562 Outputs.chunk10562)) (.one 10563 Outputs.chunk10563)))) (.fork 10576 (.fork 10573 (.fork 10565
    (.fork 10564 (.one 10564 Outputs.chunk10564) (.one 10565 Outputs.chunk10565)) (.one 10573 Outputs.chunk10573))
    (.fork 10575 (.fork 10574 (.one 10574 Outputs.chunk10574) (.one 10575 Outputs.chunk10575)) (.one 10576
    Outputs.chunk10576))) (.fork 10579 (.fork 10578 (.fork 10577 (.one 10577 Outputs.chunk10577) (.one 10578
    Outputs.chunk10578)) (.one 10579 Outputs.chunk10579)) (.fork 10581 (.fork 10580 (.one 10580 Outputs.chunk10580)
    (.one 10581 Outputs.chunk10581)) (.one 10582 Outputs.chunk10582))))) (.fork 10594 (.fork 10588 (.fork 10585
    (.fork 10584 (.fork 10583 (.one 10583 Outputs.chunk10583) (.one 10584 Outputs.chunk10584)) (.one 10585
    Outputs.chunk10585)) (.fork 10587 (.fork 10586 (.one 10586 Outputs.chunk10586) (.one 10587 Outputs.chunk10587))
    (.one 10588 Outputs.chunk10588))) (.fork 10591 (.fork 10590 (.fork 10589 (.one 10589 Outputs.chunk10589)
    (.one 10590 Outputs.chunk10590)) (.one 10591 Outputs.chunk10591)) (.fork 10593 (.fork 10592 (.one 10592
    Outputs.chunk10592) (.one 10593 Outputs.chunk10593)) (.one 10594 Outputs.chunk10594)))) (.fork 10600 (.fork 10597
    (.fork 10596 (.fork 10595 (.one 10595 Outputs.chunk10595) (.one 10596 Outputs.chunk10596)) (.one 10597
    Outputs.chunk10597)) (.fork 10599 (.fork 10598 (.one 10598 Outputs.chunk10598) (.one 10599 Outputs.chunk10599))
    (.one 10600 Outputs.chunk10600))) (.fork 10603 (.fork 10602 (.fork 10601 (.one 10601 Outputs.chunk10601)
    (.one 10602 Outputs.chunk10602)) (.one 10603 Outputs.chunk10603)) (.fork 10605 (.fork 10604 (.one 10604
    Outputs.chunk10604) (.one 10605 Outputs.chunk10605)) (.one 10606 Outputs.chunk10606))))))))
  cstart := ChunkTree.get (.fork 92 (.fork 65 (.fork 63 (.one 63 CopyStarts.chunk00063) (.one 65
    CopyStarts.chunk00065)) (.one 92 CopyStarts.chunk00092)) (.fork 97 (.one 97 CopyStarts.chunk00097) (.one 98
    CopyStarts.chunk00098)))
  copy := ChunkTree.get (.fork 712 (.fork 573 (.fork 572 (.one 572 Copies.chunk00572) (.one 573 Copies.chunk00573))
    (.fork 574 (.one 574 Copies.chunk00574) (.one 712 Copies.chunk00712))) (.fork 714 (.fork 713 (.one 713
    Copies.chunk00713) (.one 714 Copies.chunk00714)) (.fork 744 (.one 744 Copies.chunk00744) (.one 746
    Copies.chunk00746))))
  label := ChunkTree.get (.one 32 Labels.chunk00032)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 200704 to 200711. -/
theorem rows000 : run test 200704 8 = true := by decide +kernel
/-- Rows 200712 to 200719. -/
theorem rows001 : run test 200712 8 = true := by decide +kernel
/-- Rows 200720 to 200727. -/
theorem rows002 : run test 200720 8 = true := by decide +kernel
/-- Rows 200728 to 200735. -/
theorem rows003 : run test 200728 8 = true := by decide +kernel
/-- Rows 200736 to 200743. -/
theorem rows004 : run test 200736 8 = true := by decide +kernel
/-- Rows 200744 to 200751. -/
theorem rows005 : run test 200744 8 = true := by decide +kernel
/-- Rows 200752 to 200759. -/
theorem rows006 : run test 200752 8 = true := by decide +kernel
/-- Rows 200760 to 200767. -/
theorem rows007 : run test 200760 8 = true := by decide +kernel
/-- Rows 200768 to 200775. -/
theorem rows008 : run test 200768 8 = true := by decide +kernel
/-- Rows 200776 to 200783. -/
theorem rows009 : run test 200776 8 = true := by decide +kernel
/-- Rows 200784 to 200791. -/
theorem rows010 : run test 200784 8 = true := by decide +kernel
/-- Rows 200792 to 200799. -/
theorem rows011 : run test 200792 8 = true := by decide +kernel
/-- Rows 200800 to 200807. -/
theorem rows012 : run test 200800 8 = true := by decide +kernel
/-- Rows 200808 to 200815. -/
theorem rows013 : run test 200808 8 = true := by decide +kernel
/-- Rows 200816 to 200823. -/
theorem rows014 : run test 200816 8 = true := by decide +kernel
/-- Rows 200824 to 200831. -/
theorem rows015 : run test 200824 8 = true := by decide +kernel
/-- Rows 200832 to 200839. -/
theorem rows016 : run test 200832 8 = true := by decide +kernel
/-- Rows 200840 to 200847. -/
theorem rows017 : run test 200840 8 = true := by decide +kernel
/-- Rows 200848 to 200855. -/
theorem rows018 : run test 200848 8 = true := by decide +kernel
/-- Rows 200856 to 200863. -/
theorem rows019 : run test 200856 8 = true := by decide +kernel
/-- Rows 200864 to 200871. -/
theorem rows020 : run test 200864 8 = true := by decide +kernel
/-- Rows 200872 to 200879. -/
theorem rows021 : run test 200872 8 = true := by decide +kernel
/-- Rows 200880 to 200887. -/
theorem rows022 : run test 200880 8 = true := by decide +kernel
/-- Rows 200888 to 200895. -/
theorem rows023 : run test 200888 8 = true := by decide +kernel
/-- Rows 200896 to 200903. -/
theorem rows024 : run test 200896 8 = true := by decide +kernel
/-- Rows 200904 to 200911. -/
theorem rows025 : run test 200904 8 = true := by decide +kernel
/-- Rows 200912 to 200919. -/
theorem rows026 : run test 200912 8 = true := by decide +kernel
/-- Rows 200920 to 200927. -/
theorem rows027 : run test 200920 8 = true := by decide +kernel
/-- Rows 200928 to 200935. -/
theorem rows028 : run test 200928 8 = true := by decide +kernel
/-- Rows 200936 to 200943. -/
theorem rows029 : run test 200936 8 = true := by decide +kernel
/-- Rows 200944 to 200951. -/
theorem rows030 : run test 200944 8 = true := by decide +kernel
/-- Rows 200952 to 200959. -/
theorem rows031 : run test 200952 8 = true := by decide +kernel
/-- Rows 200960 to 200967. -/
theorem rows032 : run test 200960 8 = true := by decide +kernel
/-- Rows 200968 to 200975. -/
theorem rows033 : run test 200968 8 = true := by decide +kernel
/-- Rows 200976 to 200983. -/
theorem rows034 : run test 200976 8 = true := by decide +kernel
/-- Rows 200984 to 200991. -/
theorem rows035 : run test 200984 8 = true := by decide +kernel
/-- Rows 200992 to 200999. -/
theorem rows036 : run test 200992 8 = true := by decide +kernel
/-- Rows 201000 to 201007. -/
theorem rows037 : run test 201000 8 = true := by decide +kernel
/-- Rows 201008 to 201015. -/
theorem rows038 : run test 201008 8 = true := by decide +kernel
/-- Rows 201016 to 201023. -/
theorem rows039 : run test 201016 8 = true := by decide +kernel
/-- Rows 201024 to 201031. -/
theorem rows040 : run test 201024 8 = true := by decide +kernel
/-- Rows 201032 to 201039. -/
theorem rows041 : run test 201032 8 = true := by decide +kernel
/-- Rows 201040 to 201047. -/
theorem rows042 : run test 201040 8 = true := by decide +kernel
/-- Rows 201048 to 201055. -/
theorem rows043 : run test 201048 8 = true := by decide +kernel
/-- Rows 201056 to 201063. -/
theorem rows044 : run test 201056 8 = true := by decide +kernel
/-- Rows 201064 to 201071. -/
theorem rows045 : run test 201064 8 = true := by decide +kernel
/-- Rows 201072 to 201079. -/
theorem rows046 : run test 201072 8 = true := by decide +kernel
/-- Rows 201080 to 201087. -/
theorem rows047 : run test 201080 8 = true := by decide +kernel
/-- Rows 201088 to 201095. -/
theorem rows048 : run test 201088 8 = true := by decide +kernel
/-- Rows 201096 to 201103. -/
theorem rows049 : run test 201096 8 = true := by decide +kernel
/-- Rows 201104 to 201111. -/
theorem rows050 : run test 201104 8 = true := by decide +kernel
/-- Rows 201112 to 201119. -/
theorem rows051 : run test 201112 8 = true := by decide +kernel
/-- Rows 201120 to 201127. -/
theorem rows052 : run test 201120 8 = true := by decide +kernel
/-- Rows 201128 to 201135. -/
theorem rows053 : run test 201128 8 = true := by decide +kernel
/-- Rows 201136 to 201143. -/
theorem rows054 : run test 201136 8 = true := by decide +kernel
/-- Rows 201144 to 201151. -/
theorem rows055 : run test 201144 8 = true := by decide +kernel
/-- Rows 201152 to 201159. -/
theorem rows056 : run test 201152 8 = true := by decide +kernel
/-- Rows 201160 to 201167. -/
theorem rows057 : run test 201160 8 = true := by decide +kernel
/-- Rows 201168 to 201175. -/
theorem rows058 : run test 201168 8 = true := by decide +kernel
/-- Rows 201176 to 201183. -/
theorem rows059 : run test 201176 8 = true := by decide +kernel
/-- Rows 201184 to 201191. -/
theorem rows060 : run test 201184 8 = true := by decide +kernel
/-- Rows 201192 to 201199. -/
theorem rows061 : run test 201192 8 = true := by decide +kernel
/-- Rows 201200 to 201207. -/
theorem rows062 : run test 201200 8 = true := by decide +kernel
/-- Rows 201208 to 201215. -/
theorem rows063 : run test 201208 8 = true := by decide +kernel
/-- Rows 201216 to 201223. -/
theorem rows064 : run test 201216 8 = true := by decide +kernel
/-- Rows 201224 to 201231. -/
theorem rows065 : run test 201224 8 = true := by decide +kernel
/-- Rows 201232 to 201239. -/
theorem rows066 : run test 201232 8 = true := by decide +kernel
/-- Rows 201240 to 201247. -/
theorem rows067 : run test 201240 8 = true := by decide +kernel
/-- Rows 201248 to 201255. -/
theorem rows068 : run test 201248 8 = true := by decide +kernel
/-- Rows 201256 to 201263. -/
theorem rows069 : run test 201256 8 = true := by decide +kernel
/-- Rows 201264 to 201271. -/
theorem rows070 : run test 201264 8 = true := by decide +kernel
/-- Rows 201272 to 201279. -/
theorem rows071 : run test 201272 8 = true := by decide +kernel
/-- Rows 201280 to 201287. -/
theorem rows072 : run test 201280 8 = true := by decide +kernel
/-- Rows 201288 to 201295. -/
theorem rows073 : run test 201288 8 = true := by decide +kernel
/-- Rows 201296 to 201303. -/
theorem rows074 : run test 201296 8 = true := by decide +kernel
/-- Rows 201304 to 201311. -/
theorem rows075 : run test 201304 8 = true := by decide +kernel
/-- Rows 201312 to 201319. -/
theorem rows076 : run test 201312 8 = true := by decide +kernel
/-- Rows 201320 to 201327. -/
theorem rows077 : run test 201320 8 = true := by decide +kernel
/-- Rows 201328 to 201335. -/
theorem rows078 : run test 201328 8 = true := by decide +kernel
/-- Rows 201336 to 201343. -/
theorem rows079 : run test 201336 8 = true := by decide +kernel
/-- Rows 201344 to 201351. -/
theorem rows080 : run test 201344 8 = true := by decide +kernel
/-- Rows 201352 to 201359. -/
theorem rows081 : run test 201352 8 = true := by decide +kernel
/-- Rows 201360 to 201367. -/
theorem rows082 : run test 201360 8 = true := by decide +kernel
/-- Rows 201368 to 201375. -/
theorem rows083 : run test 201368 8 = true := by decide +kernel
/-- Rows 201376 to 201383. -/
theorem rows084 : run test 201376 8 = true := by decide +kernel
/-- Rows 201384 to 201391. -/
theorem rows085 : run test 201384 8 = true := by decide +kernel
/-- Rows 201392 to 201399. -/
theorem rows086 : run test 201392 8 = true := by decide +kernel
/-- Rows 201400 to 201407. -/
theorem rows087 : run test 201400 8 = true := by decide +kernel
/-- Rows 201408 to 201415. -/
theorem rows088 : run test 201408 8 = true := by decide +kernel
/-- Rows 201416 to 201423. -/
theorem rows089 : run test 201416 8 = true := by decide +kernel
/-- Rows 201424 to 201431. -/
theorem rows090 : run test 201424 8 = true := by decide +kernel
/-- Rows 201432 to 201439. -/
theorem rows091 : run test 201432 8 = true := by decide +kernel
/-- Rows 201440 to 201447. -/
theorem rows092 : run test 201440 8 = true := by decide +kernel
/-- Rows 201448 to 201455. -/
theorem rows093 : run test 201448 8 = true := by decide +kernel
/-- Rows 201456 to 201463. -/
theorem rows094 : run test 201456 8 = true := by decide +kernel
/-- Rows 201464 to 201471. -/
theorem rows095 : run test 201464 8 = true := by decide +kernel
/-- Rows 201472 to 201479. -/
theorem rows096 : run test 201472 8 = true := by decide +kernel
/-- Rows 201480 to 201487. -/
theorem rows097 : run test 201480 8 = true := by decide +kernel
/-- Rows 201488 to 201495. -/
theorem rows098 : run test 201488 8 = true := by decide +kernel
/-- Rows 201496 to 201503. -/
theorem rows099 : run test 201496 8 = true := by decide +kernel
/-- Rows 201504 to 201511. -/
theorem rows100 : run test 201504 8 = true := by decide +kernel
/-- Rows 201512 to 201519. -/
theorem rows101 : run test 201512 8 = true := by decide +kernel
/-- Rows 201520 to 201527. -/
theorem rows102 : run test 201520 8 = true := by decide +kernel
/-- Rows 201528 to 201535. -/
theorem rows103 : run test 201528 8 = true := by decide +kernel
/-- Rows 201536 to 201543. -/
theorem rows104 : run test 201536 8 = true := by decide +kernel
/-- Rows 201544 to 201551. -/
theorem rows105 : run test 201544 8 = true := by decide +kernel
/-- Rows 201552 to 201559. -/
theorem rows106 : run test 201552 8 = true := by decide +kernel
/-- Rows 201560 to 201567. -/
theorem rows107 : run test 201560 8 = true := by decide +kernel
/-- Rows 201568 to 201575. -/
theorem rows108 : run test 201568 8 = true := by decide +kernel
/-- Rows 201576 to 201583. -/
theorem rows109 : run test 201576 8 = true := by decide +kernel
/-- Rows 201584 to 201591. -/
theorem rows110 : run test 201584 8 = true := by decide +kernel
/-- Rows 201592 to 201599. -/
theorem rows111 : run test 201592 8 = true := by decide +kernel
/-- Rows 201600 to 201607. -/
theorem rows112 : run test 201600 8 = true := by decide +kernel
/-- Rows 201608 to 201615. -/
theorem rows113 : run test 201608 8 = true := by decide +kernel
/-- Rows 201616 to 201623. -/
theorem rows114 : run test 201616 8 = true := by decide +kernel
/-- Rows 201624 to 201631. -/
theorem rows115 : run test 201624 8 = true := by decide +kernel
/-- Rows 201632 to 201639. -/
theorem rows116 : run test 201632 8 = true := by decide +kernel
/-- Rows 201640 to 201647. -/
theorem rows117 : run test 201640 8 = true := by decide +kernel
/-- Rows 201648 to 201655. -/
theorem rows118 : run test 201648 8 = true := by decide +kernel
/-- Rows 201656 to 201663. -/
theorem rows119 : run test 201656 8 = true := by decide +kernel
/-- Rows 201664 to 201671. -/
theorem rows120 : run test 201664 8 = true := by decide +kernel
/-- Rows 201672 to 201679. -/
theorem rows121 : run test 201672 8 = true := by decide +kernel
/-- Rows 201680 to 201687. -/
theorem rows122 : run test 201680 8 = true := by decide +kernel
/-- Rows 201688 to 201695. -/
theorem rows123 : run test 201688 8 = true := by decide +kernel
/-- Rows 201696 to 201703. -/
theorem rows124 : run test 201696 8 = true := by decide +kernel
/-- Rows 201704 to 201711. -/
theorem rows125 : run test 201704 8 = true := by decide +kernel
/-- Rows 201712 to 201719. -/
theorem rows126 : run test 201712 8 = true := by decide +kernel
/-- Rows 201720 to 201727. -/
theorem rows127 : run test 201720 8 = true := by decide +kernel

/-- Rows 200704 to 200831 pass. -/
theorem upto0016 : Upto test 200704 128 :=
  Upto.nil (p := test) (a := 200704) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 200704 to 200959 pass. -/
theorem upto0032 : Upto test 200704 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 200704 to 201087 pass. -/
theorem upto0048 : Upto test 200704 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 200704 to 201215 pass. -/
theorem upto0064 : Upto test 200704 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 200704 to 201343 pass. -/
theorem upto0080 : Upto test 200704 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 200704 to 201471 pass. -/
theorem upto0096 : Upto test 200704 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 200704 to 201599 pass. -/
theorem upto0112 : Upto test 200704 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 200704 to 201727 pass. -/
theorem rows : Upto test 200704 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part196

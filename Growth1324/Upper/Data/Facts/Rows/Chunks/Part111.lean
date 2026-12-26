import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part005
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part058
import Growth1324.Upper.Data.Rows.Outputs.Part059
import Growth1324.Upper.Data.Rows.Outputs.Part060
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part077
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part080

/-! Rows 113664 to 114687 of the row test, window 111 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part111` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part111
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[348,349,350,351,352,419,420,430,431,434,436,438,439,441,442,443,444,
    445,446,447],[111],[43,44,52,53,54,55,56],[4558,4559,4560,4561,4562,4563,4564,4565,4566,4567,4568,4569,4570,4571,
    4572,4573,4574,4575,4576,4577,4578,4579,4580,4581,4582,4583,4584,4585,4586,4587,4588,4589,4590,4591,4592,4593,
    4594,4595,4596,4597,4598,4599,4600,4601,4602,4603,4604,4605,4606,4607,4608,4609,4610,4611,4612,4613,4614,4615,
    4616,4617,4618,4619,4620,4621,4622,4623,4624,4625,4626,4627,4628,4629,4630,4631,4632,4633,4634,4635,4636,4637,
    4638,4639,4640,4641,4642,4643,4644,4645,4646,4647,4648,4649,4650,4651,4652,4653,4654,4655,4656,4657,4658,4659,
    4660,4661,4662,4663,4664,4665,4666,4667,4668,4671,4672,4673,4674,4675,4676,4677,4678,4679,4680,4681,4682,4683,
    4684,4685,4686,4687,4688,5824,5825,5826,5827,5828,5829,5830,5831,5832,5833,5834,5835,5836,5837,5838,5839,5842,
    5843,5844,6060,6061,6062,6063,6064,6065,6066,6067,6068,6069,6070,6071,6072,6073,6074,6075,6078,6079,6187,6194,
    6201,6251,6258,6264,6270,6277,6278,6279,6280,6281,6282,6283,6284,6285,6286,6287,6288,6289,6290,6291,6292,6293,
    6294,6295,6296,6297,6298,6299,6300,6301,6302,6303,6304,6305,6306,6307,6308,6309,6310,6311,6312],[44,52,55,56],
    [409,410,411,499],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 434 (.fork 352 (.fork 350 (.fork 349 (.fork 348 (.one 348 Edges.chunk00348) (.one 349
    Edges.chunk00349)) (.one 350 Edges.chunk00350)) (.fork 351 (.one 351 Edges.chunk00351) (.one 352
    Edges.chunk00352))) (.fork 430 (.fork 420 (.fork 419 (.one 419 Edges.chunk00419) (.one 420 Edges.chunk00420))
    (.one 430 Edges.chunk00430)) (.fork 431 (.one 431 Edges.chunk00431) (.one 434 Edges.chunk00434)))) (.fork 442
    (.fork 439 (.fork 438 (.fork 436 (.one 436 Edges.chunk00436) (.one 438 Edges.chunk00438)) (.one 439
    Edges.chunk00439)) (.fork 441 (.one 441 Edges.chunk00441) (.one 442 Edges.chunk00442))) (.fork 445 (.fork 444
    (.fork 443 (.one 443 Edges.chunk00443) (.one 444 Edges.chunk00444)) (.one 445 Edges.chunk00445)) (.fork 446
    (.one 446 Edges.chunk00446) (.one 447 Edges.chunk00447)))))
  gauge := ChunkTree.get (.one 111 Gauges.chunk00111)
  start := ChunkTree.get (.fork 53 (.fork 44 (.fork 43 (.one 43 OutputStarts.chunk00043) (.one 44
    OutputStarts.chunk00044)) (.fork 52 (.one 52 OutputStarts.chunk00052) (.one 53 OutputStarts.chunk00053)))
    (.fork 55 (.fork 54 (.one 54 OutputStarts.chunk00054) (.one 55 OutputStarts.chunk00055)) (.one 56
    OutputStarts.chunk00056)))
  out := ChunkTree.get (.fork 4662 (.fork 4610 (.fork 4584 (.fork 4571 (.fork 4564 (.fork 4561 (.fork 4559
    (.fork 4558 (.one 4558 Outputs.chunk04558) (.one 4559 Outputs.chunk04559)) (.fork 4560 (.one 4560
    Outputs.chunk04560) (.one 4561 Outputs.chunk04561))) (.fork 4563 (.fork 4562 (.one 4562 Outputs.chunk04562)
    (.one 4563 Outputs.chunk04563)) (.one 4564 Outputs.chunk04564))) (.fork 4568 (.fork 4566 (.fork 4565 (.one 4565
    Outputs.chunk04565) (.one 4566 Outputs.chunk04566)) (.fork 4567 (.one 4567 Outputs.chunk04567) (.one 4568
    Outputs.chunk04568))) (.fork 4570 (.fork 4569 (.one 4569 Outputs.chunk04569) (.one 4570 Outputs.chunk04570))
    (.one 4571 Outputs.chunk04571)))) (.fork 4578 (.fork 4575 (.fork 4573 (.fork 4572 (.one 4572 Outputs.chunk04572)
    (.one 4573 Outputs.chunk04573)) (.fork 4574 (.one 4574 Outputs.chunk04574) (.one 4575 Outputs.chunk04575)))
    (.fork 4577 (.fork 4576 (.one 4576 Outputs.chunk04576) (.one 4577 Outputs.chunk04577)) (.one 4578
    Outputs.chunk04578))) (.fork 4581 (.fork 4580 (.fork 4579 (.one 4579 Outputs.chunk04579) (.one 4580
    Outputs.chunk04580)) (.one 4581 Outputs.chunk04581)) (.fork 4583 (.fork 4582 (.one 4582 Outputs.chunk04582)
    (.one 4583 Outputs.chunk04583)) (.one 4584 Outputs.chunk04584))))) (.fork 4597 (.fork 4591 (.fork 4588
    (.fork 4586 (.fork 4585 (.one 4585 Outputs.chunk04585) (.one 4586 Outputs.chunk04586)) (.fork 4587 (.one 4587
    Outputs.chunk04587) (.one 4588 Outputs.chunk04588))) (.fork 4590 (.fork 4589 (.one 4589 Outputs.chunk04589)
    (.one 4590 Outputs.chunk04590)) (.one 4591 Outputs.chunk04591))) (.fork 4594 (.fork 4593 (.fork 4592 (.one 4592
    Outputs.chunk04592) (.one 4593 Outputs.chunk04593)) (.one 4594 Outputs.chunk04594)) (.fork 4596 (.fork 4595
    (.one 4595 Outputs.chunk04595) (.one 4596 Outputs.chunk04596)) (.one 4597 Outputs.chunk04597)))) (.fork 4604
    (.fork 4601 (.fork 4599 (.fork 4598 (.one 4598 Outputs.chunk04598) (.one 4599 Outputs.chunk04599)) (.fork 4600
    (.one 4600 Outputs.chunk04600) (.one 4601 Outputs.chunk04601))) (.fork 4603 (.fork 4602 (.one 4602
    Outputs.chunk04602) (.one 4603 Outputs.chunk04603)) (.one 4604 Outputs.chunk04604))) (.fork 4607 (.fork 4606
    (.fork 4605 (.one 4605 Outputs.chunk04605) (.one 4606 Outputs.chunk04606)) (.one 4607 Outputs.chunk04607))
    (.fork 4609 (.fork 4608 (.one 4608 Outputs.chunk04608) (.one 4609 Outputs.chunk04609)) (.one 4610
    Outputs.chunk04610)))))) (.fork 4636 (.fork 4623 (.fork 4617 (.fork 4614 (.fork 4612 (.fork 4611 (.one 4611
    Outputs.chunk04611) (.one 4612 Outputs.chunk04612)) (.fork 4613 (.one 4613 Outputs.chunk04613) (.one 4614
    Outputs.chunk04614))) (.fork 4616 (.fork 4615 (.one 4615 Outputs.chunk04615) (.one 4616 Outputs.chunk04616))
    (.one 4617 Outputs.chunk04617))) (.fork 4620 (.fork 4619 (.fork 4618 (.one 4618 Outputs.chunk04618) (.one 4619
    Outputs.chunk04619)) (.one 4620 Outputs.chunk04620)) (.fork 4622 (.fork 4621 (.one 4621 Outputs.chunk04621)
    (.one 4622 Outputs.chunk04622)) (.one 4623 Outputs.chunk04623)))) (.fork 4630 (.fork 4627 (.fork 4625 (.fork 4624
    (.one 4624 Outputs.chunk04624) (.one 4625 Outputs.chunk04625)) (.fork 4626 (.one 4626 Outputs.chunk04626)
    (.one 4627 Outputs.chunk04627))) (.fork 4629 (.fork 4628 (.one 4628 Outputs.chunk04628) (.one 4629
    Outputs.chunk04629)) (.one 4630 Outputs.chunk04630))) (.fork 4633 (.fork 4632 (.fork 4631 (.one 4631
    Outputs.chunk04631) (.one 4632 Outputs.chunk04632)) (.one 4633 Outputs.chunk04633)) (.fork 4635 (.fork 4634
    (.one 4634 Outputs.chunk04634) (.one 4635 Outputs.chunk04635)) (.one 4636 Outputs.chunk04636))))) (.fork 4649
    (.fork 4643 (.fork 4640 (.fork 4638 (.fork 4637 (.one 4637 Outputs.chunk04637) (.one 4638 Outputs.chunk04638))
    (.fork 4639 (.one 4639 Outputs.chunk04639) (.one 4640 Outputs.chunk04640))) (.fork 4642 (.fork 4641 (.one 4641
    Outputs.chunk04641) (.one 4642 Outputs.chunk04642)) (.one 4643 Outputs.chunk04643))) (.fork 4646 (.fork 4645
    (.fork 4644 (.one 4644 Outputs.chunk04644) (.one 4645 Outputs.chunk04645)) (.one 4646 Outputs.chunk04646))
    (.fork 4648 (.fork 4647 (.one 4647 Outputs.chunk04647) (.one 4648 Outputs.chunk04648)) (.one 4649
    Outputs.chunk04649)))) (.fork 4656 (.fork 4653 (.fork 4651 (.fork 4650 (.one 4650 Outputs.chunk04650) (.one 4651
    Outputs.chunk04651)) (.fork 4652 (.one 4652 Outputs.chunk04652) (.one 4653 Outputs.chunk04653))) (.fork 4655
    (.fork 4654 (.one 4654 Outputs.chunk04654) (.one 4655 Outputs.chunk04655)) (.one 4656 Outputs.chunk04656)))
    (.fork 4659 (.fork 4658 (.fork 4657 (.one 4657 Outputs.chunk04657) (.one 4658 Outputs.chunk04658)) (.one 4659
    Outputs.chunk04659)) (.fork 4661 (.fork 4660 (.one 4660 Outputs.chunk04660) (.one 4661 Outputs.chunk04661))
    (.one 4662 Outputs.chunk04662))))))) (.fork 6068 (.fork 5825 (.fork 4677 (.fork 4671 (.fork 4666 (.fork 4664
    (.fork 4663 (.one 4663 Outputs.chunk04663) (.one 4664 Outputs.chunk04664)) (.fork 4665 (.one 4665
    Outputs.chunk04665) (.one 4666 Outputs.chunk04666))) (.fork 4668 (.fork 4667 (.one 4667 Outputs.chunk04667)
    (.one 4668 Outputs.chunk04668)) (.one 4671 Outputs.chunk04671))) (.fork 4674 (.fork 4673 (.fork 4672 (.one 4672
    Outputs.chunk04672) (.one 4673 Outputs.chunk04673)) (.one 4674 Outputs.chunk04674)) (.fork 4676 (.fork 4675
    (.one 4675 Outputs.chunk04675) (.one 4676 Outputs.chunk04676)) (.one 4677 Outputs.chunk04677)))) (.fork 4684
    (.fork 4681 (.fork 4679 (.fork 4678 (.one 4678 Outputs.chunk04678) (.one 4679 Outputs.chunk04679)) (.fork 4680
    (.one 4680 Outputs.chunk04680) (.one 4681 Outputs.chunk04681))) (.fork 4683 (.fork 4682 (.one 4682
    Outputs.chunk04682) (.one 4683 Outputs.chunk04683)) (.one 4684 Outputs.chunk04684))) (.fork 4687 (.fork 4686
    (.fork 4685 (.one 4685 Outputs.chunk04685) (.one 4686 Outputs.chunk04686)) (.one 4687 Outputs.chunk04687))
    (.fork 5824 (.fork 4688 (.one 4688 Outputs.chunk04688) (.one 5824 Outputs.chunk05824)) (.one 5825
    Outputs.chunk05825))))) (.fork 5838 (.fork 5832 (.fork 5829 (.fork 5827 (.fork 5826 (.one 5826
    Outputs.chunk05826) (.one 5827 Outputs.chunk05827)) (.fork 5828 (.one 5828 Outputs.chunk05828) (.one 5829
    Outputs.chunk05829))) (.fork 5831 (.fork 5830 (.one 5830 Outputs.chunk05830) (.one 5831 Outputs.chunk05831))
    (.one 5832 Outputs.chunk05832))) (.fork 5835 (.fork 5834 (.fork 5833 (.one 5833 Outputs.chunk05833) (.one 5834
    Outputs.chunk05834)) (.one 5835 Outputs.chunk05835)) (.fork 5837 (.fork 5836 (.one 5836 Outputs.chunk05836)
    (.one 5837 Outputs.chunk05837)) (.one 5838 Outputs.chunk05838)))) (.fork 6062 (.fork 5844 (.fork 5842 (.fork 5839
    (.one 5839 Outputs.chunk05839) (.one 5842 Outputs.chunk05842)) (.fork 5843 (.one 5843 Outputs.chunk05843)
    (.one 5844 Outputs.chunk05844))) (.fork 6061 (.fork 6060 (.one 6060 Outputs.chunk06060) (.one 6061
    Outputs.chunk06061)) (.one 6062 Outputs.chunk06062))) (.fork 6065 (.fork 6064 (.fork 6063 (.one 6063
    Outputs.chunk06063) (.one 6064 Outputs.chunk06064)) (.one 6065 Outputs.chunk06065)) (.fork 6067 (.fork 6066
    (.one 6066 Outputs.chunk06066) (.one 6067 Outputs.chunk06067)) (.one 6068 Outputs.chunk06068)))))) (.fork 6286
    (.fork 6251 (.fork 6075 (.fork 6072 (.fork 6070 (.fork 6069 (.one 6069 Outputs.chunk06069) (.one 6070
    Outputs.chunk06070)) (.fork 6071 (.one 6071 Outputs.chunk06071) (.one 6072 Outputs.chunk06072))) (.fork 6074
    (.fork 6073 (.one 6073 Outputs.chunk06073) (.one 6074 Outputs.chunk06074)) (.one 6075 Outputs.chunk06075)))
    (.fork 6187 (.fork 6079 (.fork 6078 (.one 6078 Outputs.chunk06078) (.one 6079 Outputs.chunk06079)) (.one 6187
    Outputs.chunk06187)) (.fork 6201 (.fork 6194 (.one 6194 Outputs.chunk06194) (.one 6201 Outputs.chunk06201))
    (.one 6251 Outputs.chunk06251)))) (.fork 6280 (.fork 6277 (.fork 6264 (.fork 6258 (.one 6258 Outputs.chunk06258)
    (.one 6264 Outputs.chunk06264)) (.fork 6270 (.one 6270 Outputs.chunk06270) (.one 6277 Outputs.chunk06277)))
    (.fork 6279 (.fork 6278 (.one 6278 Outputs.chunk06278) (.one 6279 Outputs.chunk06279)) (.one 6280
    Outputs.chunk06280))) (.fork 6283 (.fork 6282 (.fork 6281 (.one 6281 Outputs.chunk06281) (.one 6282
    Outputs.chunk06282)) (.one 6283 Outputs.chunk06283)) (.fork 6285 (.fork 6284 (.one 6284 Outputs.chunk06284)
    (.one 6285 Outputs.chunk06285)) (.one 6286 Outputs.chunk06286))))) (.fork 6299 (.fork 6293 (.fork 6290
    (.fork 6288 (.fork 6287 (.one 6287 Outputs.chunk06287) (.one 6288 Outputs.chunk06288)) (.fork 6289 (.one 6289
    Outputs.chunk06289) (.one 6290 Outputs.chunk06290))) (.fork 6292 (.fork 6291 (.one 6291 Outputs.chunk06291)
    (.one 6292 Outputs.chunk06292)) (.one 6293 Outputs.chunk06293))) (.fork 6296 (.fork 6295 (.fork 6294 (.one 6294
    Outputs.chunk06294) (.one 6295 Outputs.chunk06295)) (.one 6296 Outputs.chunk06296)) (.fork 6298 (.fork 6297
    (.one 6297 Outputs.chunk06297) (.one 6298 Outputs.chunk06298)) (.one 6299 Outputs.chunk06299)))) (.fork 6306
    (.fork 6303 (.fork 6301 (.fork 6300 (.one 6300 Outputs.chunk06300) (.one 6301 Outputs.chunk06301)) (.fork 6302
    (.one 6302 Outputs.chunk06302) (.one 6303 Outputs.chunk06303))) (.fork 6305 (.fork 6304 (.one 6304
    Outputs.chunk06304) (.one 6305 Outputs.chunk06305)) (.one 6306 Outputs.chunk06306))) (.fork 6309 (.fork 6308
    (.fork 6307 (.one 6307 Outputs.chunk06307) (.one 6308 Outputs.chunk06308)) (.one 6309 Outputs.chunk06309))
    (.fork 6311 (.fork 6310 (.one 6310 Outputs.chunk06310) (.one 6311 Outputs.chunk06311)) (.one 6312
    Outputs.chunk06312))))))))
  cstart := ChunkTree.get (.fork 52 (.fork 44 (.one 44 CopyStarts.chunk00044) (.one 52 CopyStarts.chunk00052))
    (.fork 55 (.one 55 CopyStarts.chunk00055) (.one 56 CopyStarts.chunk00056)))
  copy := ChunkTree.get (.fork 410 (.fork 409 (.one 409 Copies.chunk00409) (.one 410 Copies.chunk00410)) (.fork 411
    (.one 411 Copies.chunk00411) (.one 499 Copies.chunk00499)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 113664 to 113671. -/
theorem rows000 : run test 113664 8 = true := by decide +kernel
/-- Rows 113672 to 113679. -/
theorem rows001 : run test 113672 8 = true := by decide +kernel
/-- Rows 113680 to 113687. -/
theorem rows002 : run test 113680 8 = true := by decide +kernel
/-- Rows 113688 to 113695. -/
theorem rows003 : run test 113688 8 = true := by decide +kernel
/-- Rows 113696 to 113703. -/
theorem rows004 : run test 113696 8 = true := by decide +kernel
/-- Rows 113704 to 113711. -/
theorem rows005 : run test 113704 8 = true := by decide +kernel
/-- Rows 113712 to 113719. -/
theorem rows006 : run test 113712 8 = true := by decide +kernel
/-- Rows 113720 to 113727. -/
theorem rows007 : run test 113720 8 = true := by decide +kernel
/-- Rows 113728 to 113735. -/
theorem rows008 : run test 113728 8 = true := by decide +kernel
/-- Rows 113736 to 113743. -/
theorem rows009 : run test 113736 8 = true := by decide +kernel
/-- Rows 113744 to 113751. -/
theorem rows010 : run test 113744 8 = true := by decide +kernel
/-- Rows 113752 to 113759. -/
theorem rows011 : run test 113752 8 = true := by decide +kernel
/-- Rows 113760 to 113767. -/
theorem rows012 : run test 113760 8 = true := by decide +kernel
/-- Rows 113768 to 113775. -/
theorem rows013 : run test 113768 8 = true := by decide +kernel
/-- Rows 113776 to 113783. -/
theorem rows014 : run test 113776 8 = true := by decide +kernel
/-- Rows 113784 to 113791. -/
theorem rows015 : run test 113784 8 = true := by decide +kernel
/-- Rows 113792 to 113799. -/
theorem rows016 : run test 113792 8 = true := by decide +kernel
/-- Rows 113800 to 113807. -/
theorem rows017 : run test 113800 8 = true := by decide +kernel
/-- Rows 113808 to 113815. -/
theorem rows018 : run test 113808 8 = true := by decide +kernel
/-- Rows 113816 to 113823. -/
theorem rows019 : run test 113816 8 = true := by decide +kernel
/-- Rows 113824 to 113831. -/
theorem rows020 : run test 113824 8 = true := by decide +kernel
/-- Rows 113832 to 113839. -/
theorem rows021 : run test 113832 8 = true := by decide +kernel
/-- Rows 113840 to 113847. -/
theorem rows022 : run test 113840 8 = true := by decide +kernel
/-- Rows 113848 to 113855. -/
theorem rows023 : run test 113848 8 = true := by decide +kernel
/-- Rows 113856 to 113863. -/
theorem rows024 : run test 113856 8 = true := by decide +kernel
/-- Rows 113864 to 113871. -/
theorem rows025 : run test 113864 8 = true := by decide +kernel
/-- Rows 113872 to 113879. -/
theorem rows026 : run test 113872 8 = true := by decide +kernel
/-- Rows 113880 to 113887. -/
theorem rows027 : run test 113880 8 = true := by decide +kernel
/-- Rows 113888 to 113895. -/
theorem rows028 : run test 113888 8 = true := by decide +kernel
/-- Rows 113896 to 113903. -/
theorem rows029 : run test 113896 8 = true := by decide +kernel
/-- Rows 113904 to 113911. -/
theorem rows030 : run test 113904 8 = true := by decide +kernel
/-- Rows 113912 to 113919. -/
theorem rows031 : run test 113912 8 = true := by decide +kernel
/-- Rows 113920 to 113927. -/
theorem rows032 : run test 113920 8 = true := by decide +kernel
/-- Rows 113928 to 113935. -/
theorem rows033 : run test 113928 8 = true := by decide +kernel
/-- Rows 113936 to 113943. -/
theorem rows034 : run test 113936 8 = true := by decide +kernel
/-- Rows 113944 to 113951. -/
theorem rows035 : run test 113944 8 = true := by decide +kernel
/-- Rows 113952 to 113959. -/
theorem rows036 : run test 113952 8 = true := by decide +kernel
/-- Rows 113960 to 113967. -/
theorem rows037 : run test 113960 8 = true := by decide +kernel
/-- Rows 113968 to 113975. -/
theorem rows038 : run test 113968 8 = true := by decide +kernel
/-- Rows 113976 to 113983. -/
theorem rows039 : run test 113976 8 = true := by decide +kernel
/-- Rows 113984 to 113991. -/
theorem rows040 : run test 113984 8 = true := by decide +kernel
/-- Rows 113992 to 113999. -/
theorem rows041 : run test 113992 8 = true := by decide +kernel
/-- Rows 114000 to 114007. -/
theorem rows042 : run test 114000 8 = true := by decide +kernel
/-- Rows 114008 to 114015. -/
theorem rows043 : run test 114008 8 = true := by decide +kernel
/-- Rows 114016 to 114023. -/
theorem rows044 : run test 114016 8 = true := by decide +kernel
/-- Rows 114024 to 114031. -/
theorem rows045 : run test 114024 8 = true := by decide +kernel
/-- Rows 114032 to 114039. -/
theorem rows046 : run test 114032 8 = true := by decide +kernel
/-- Rows 114040 to 114047. -/
theorem rows047 : run test 114040 8 = true := by decide +kernel
/-- Rows 114048 to 114055. -/
theorem rows048 : run test 114048 8 = true := by decide +kernel
/-- Rows 114056 to 114063. -/
theorem rows049 : run test 114056 8 = true := by decide +kernel
/-- Rows 114064 to 114071. -/
theorem rows050 : run test 114064 8 = true := by decide +kernel
/-- Rows 114072 to 114079. -/
theorem rows051 : run test 114072 8 = true := by decide +kernel
/-- Rows 114080 to 114087. -/
theorem rows052 : run test 114080 8 = true := by decide +kernel
/-- Rows 114088 to 114095. -/
theorem rows053 : run test 114088 8 = true := by decide +kernel
/-- Rows 114096 to 114103. -/
theorem rows054 : run test 114096 8 = true := by decide +kernel
/-- Rows 114104 to 114111. -/
theorem rows055 : run test 114104 8 = true := by decide +kernel
/-- Rows 114112 to 114119. -/
theorem rows056 : run test 114112 8 = true := by decide +kernel
/-- Rows 114120 to 114127. -/
theorem rows057 : run test 114120 8 = true := by decide +kernel
/-- Rows 114128 to 114135. -/
theorem rows058 : run test 114128 8 = true := by decide +kernel
/-- Rows 114136 to 114143. -/
theorem rows059 : run test 114136 8 = true := by decide +kernel
/-- Rows 114144 to 114151. -/
theorem rows060 : run test 114144 8 = true := by decide +kernel
/-- Rows 114152 to 114159. -/
theorem rows061 : run test 114152 8 = true := by decide +kernel
/-- Rows 114160 to 114167. -/
theorem rows062 : run test 114160 8 = true := by decide +kernel
/-- Rows 114168 to 114175. -/
theorem rows063 : run test 114168 8 = true := by decide +kernel
/-- Rows 114176 to 114183. -/
theorem rows064 : run test 114176 8 = true := by decide +kernel
/-- Rows 114184 to 114191. -/
theorem rows065 : run test 114184 8 = true := by decide +kernel
/-- Rows 114192 to 114199. -/
theorem rows066 : run test 114192 8 = true := by decide +kernel
/-- Rows 114200 to 114207. -/
theorem rows067 : run test 114200 8 = true := by decide +kernel
/-- Rows 114208 to 114215. -/
theorem rows068 : run test 114208 8 = true := by decide +kernel
/-- Rows 114216 to 114223. -/
theorem rows069 : run test 114216 8 = true := by decide +kernel
/-- Rows 114224 to 114231. -/
theorem rows070 : run test 114224 8 = true := by decide +kernel
/-- Rows 114232 to 114239. -/
theorem rows071 : run test 114232 8 = true := by decide +kernel
/-- Rows 114240 to 114247. -/
theorem rows072 : run test 114240 8 = true := by decide +kernel
/-- Rows 114248 to 114255. -/
theorem rows073 : run test 114248 8 = true := by decide +kernel
/-- Rows 114256 to 114263. -/
theorem rows074 : run test 114256 8 = true := by decide +kernel
/-- Rows 114264 to 114271. -/
theorem rows075 : run test 114264 8 = true := by decide +kernel
/-- Rows 114272 to 114279. -/
theorem rows076 : run test 114272 8 = true := by decide +kernel
/-- Rows 114280 to 114287. -/
theorem rows077 : run test 114280 8 = true := by decide +kernel
/-- Rows 114288 to 114295. -/
theorem rows078 : run test 114288 8 = true := by decide +kernel
/-- Rows 114296 to 114303. -/
theorem rows079 : run test 114296 8 = true := by decide +kernel
/-- Rows 114304 to 114311. -/
theorem rows080 : run test 114304 8 = true := by decide +kernel
/-- Rows 114312 to 114319. -/
theorem rows081 : run test 114312 8 = true := by decide +kernel
/-- Rows 114320 to 114327. -/
theorem rows082 : run test 114320 8 = true := by decide +kernel
/-- Rows 114328 to 114335. -/
theorem rows083 : run test 114328 8 = true := by decide +kernel
/-- Rows 114336 to 114343. -/
theorem rows084 : run test 114336 8 = true := by decide +kernel
/-- Rows 114344 to 114351. -/
theorem rows085 : run test 114344 8 = true := by decide +kernel
/-- Rows 114352 to 114359. -/
theorem rows086 : run test 114352 8 = true := by decide +kernel
/-- Rows 114360 to 114367. -/
theorem rows087 : run test 114360 8 = true := by decide +kernel
/-- Rows 114368 to 114375. -/
theorem rows088 : run test 114368 8 = true := by decide +kernel
/-- Rows 114376 to 114383. -/
theorem rows089 : run test 114376 8 = true := by decide +kernel
/-- Rows 114384 to 114391. -/
theorem rows090 : run test 114384 8 = true := by decide +kernel
/-- Rows 114392 to 114399. -/
theorem rows091 : run test 114392 8 = true := by decide +kernel
/-- Rows 114400 to 114407. -/
theorem rows092 : run test 114400 8 = true := by decide +kernel
/-- Rows 114408 to 114415. -/
theorem rows093 : run test 114408 8 = true := by decide +kernel
/-- Rows 114416 to 114423. -/
theorem rows094 : run test 114416 8 = true := by decide +kernel
/-- Rows 114424 to 114431. -/
theorem rows095 : run test 114424 8 = true := by decide +kernel
/-- Rows 114432 to 114439. -/
theorem rows096 : run test 114432 8 = true := by decide +kernel
/-- Rows 114440 to 114447. -/
theorem rows097 : run test 114440 8 = true := by decide +kernel
/-- Rows 114448 to 114455. -/
theorem rows098 : run test 114448 8 = true := by decide +kernel
/-- Rows 114456 to 114463. -/
theorem rows099 : run test 114456 8 = true := by decide +kernel
/-- Rows 114464 to 114471. -/
theorem rows100 : run test 114464 8 = true := by decide +kernel
/-- Rows 114472 to 114479. -/
theorem rows101 : run test 114472 8 = true := by decide +kernel
/-- Rows 114480 to 114487. -/
theorem rows102 : run test 114480 8 = true := by decide +kernel
/-- Rows 114488 to 114495. -/
theorem rows103 : run test 114488 8 = true := by decide +kernel
/-- Rows 114496 to 114503. -/
theorem rows104 : run test 114496 8 = true := by decide +kernel
/-- Rows 114504 to 114511. -/
theorem rows105 : run test 114504 8 = true := by decide +kernel
/-- Rows 114512 to 114519. -/
theorem rows106 : run test 114512 8 = true := by decide +kernel
/-- Rows 114520 to 114527. -/
theorem rows107 : run test 114520 8 = true := by decide +kernel
/-- Rows 114528 to 114535. -/
theorem rows108 : run test 114528 8 = true := by decide +kernel
/-- Rows 114536 to 114543. -/
theorem rows109 : run test 114536 8 = true := by decide +kernel
/-- Rows 114544 to 114551. -/
theorem rows110 : run test 114544 8 = true := by decide +kernel
/-- Rows 114552 to 114559. -/
theorem rows111 : run test 114552 8 = true := by decide +kernel
/-- Rows 114560 to 114567. -/
theorem rows112 : run test 114560 8 = true := by decide +kernel
/-- Rows 114568 to 114575. -/
theorem rows113 : run test 114568 8 = true := by decide +kernel
/-- Rows 114576 to 114583. -/
theorem rows114 : run test 114576 8 = true := by decide +kernel
/-- Rows 114584 to 114591. -/
theorem rows115 : run test 114584 8 = true := by decide +kernel
/-- Rows 114592 to 114599. -/
theorem rows116 : run test 114592 8 = true := by decide +kernel
/-- Rows 114600 to 114607. -/
theorem rows117 : run test 114600 8 = true := by decide +kernel
/-- Rows 114608 to 114615. -/
theorem rows118 : run test 114608 8 = true := by decide +kernel
/-- Rows 114616 to 114623. -/
theorem rows119 : run test 114616 8 = true := by decide +kernel
/-- Rows 114624 to 114631. -/
theorem rows120 : run test 114624 8 = true := by decide +kernel
/-- Rows 114632 to 114639. -/
theorem rows121 : run test 114632 8 = true := by decide +kernel
/-- Rows 114640 to 114647. -/
theorem rows122 : run test 114640 8 = true := by decide +kernel
/-- Rows 114648 to 114655. -/
theorem rows123 : run test 114648 8 = true := by decide +kernel
/-- Rows 114656 to 114663. -/
theorem rows124 : run test 114656 8 = true := by decide +kernel
/-- Rows 114664 to 114671. -/
theorem rows125 : run test 114664 8 = true := by decide +kernel
/-- Rows 114672 to 114679. -/
theorem rows126 : run test 114672 8 = true := by decide +kernel
/-- Rows 114680 to 114687. -/
theorem rows127 : run test 114680 8 = true := by decide +kernel

/-- Rows 113664 to 113791 pass. -/
theorem upto0016 : Upto test 113664 128 :=
  Upto.nil (p := test) (a := 113664) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 113664 to 113919 pass. -/
theorem upto0032 : Upto test 113664 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 113664 to 114047 pass. -/
theorem upto0048 : Upto test 113664 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 113664 to 114175 pass. -/
theorem upto0064 : Upto test 113664 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 113664 to 114303 pass. -/
theorem upto0080 : Upto test 113664 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 113664 to 114431 pass. -/
theorem upto0096 : Upto test 113664 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 113664 to 114559 pass. -/
theorem upto0112 : Upto test 113664 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 113664 to 114687 pass. -/
theorem rows : Upto test 113664 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part111

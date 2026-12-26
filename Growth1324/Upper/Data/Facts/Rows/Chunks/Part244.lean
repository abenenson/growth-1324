import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part085
import Growth1324.Upper.Data.Rows.Outputs.Part086
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part151
import Growth1324.Upper.Data.Rows.Outputs.Part158
import Growth1324.Upper.Data.Rows.Outputs.Part159

/-! Rows 249856 to 250879 of the row test, window 244 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part244` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part244
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[473,475,764,766,909,910,911,975,976,977,978,979],[244],[59,95,113,
    121,122],[6693,6694,6695,6696,6697,6698,6700,6701,6702,6703,6704,6760,6761,6762,6763,6764,6765,6766,6767,10351,
    10352,10353,10354,10355,10356,10357,10358,10359,10360,10361,10370,10371,10372,10373,10374,10375,10376,10377,10378,
    11817,11818,11819,11820,11821,11822,11824,11825,11826,11837,11839,11840,11841,11842,11843,11844,12396,12397,12398,
    12399,12400,12401,12402,12403,12404,12405,12406,12407,12408,12409,12410,12411,12412,12413,12414,12415,12416,12417,
    12418,12419,12420],[59,95,113,122],[547,548,549,735,810,811],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 910 (.fork 764 (.fork 475 (.fork 473 (.one 473 Edges.chunk00473) (.one 475
    Edges.chunk00475)) (.one 764 Edges.chunk00764)) (.fork 909 (.fork 766 (.one 766 Edges.chunk00766) (.one 909
    Edges.chunk00909)) (.one 910 Edges.chunk00910))) (.fork 976 (.fork 975 (.fork 911 (.one 911 Edges.chunk00911)
    (.one 975 Edges.chunk00975)) (.one 976 Edges.chunk00976)) (.fork 978 (.fork 977 (.one 977 Edges.chunk00977)
    (.one 978 Edges.chunk00978)) (.one 979 Edges.chunk00979))))
  gauge := ChunkTree.get (.one 244 Gauges.chunk00244)
  start := ChunkTree.get (.fork 113 (.fork 95 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 95
    OutputStarts.chunk00095)) (.one 113 OutputStarts.chunk00113)) (.fork 121 (.one 121 OutputStarts.chunk00121)
    (.one 122 OutputStarts.chunk00122)))
  out := ChunkTree.get (.fork 11817 (.fork 10351 (.fork 6703 (.fork 6697 (.fork 6695 (.fork 6694 (.fork 6693
    (.one 6693 Outputs.chunk06693) (.one 6694 Outputs.chunk06694)) (.one 6695 Outputs.chunk06695)) (.fork 6696
    (.one 6696 Outputs.chunk06696) (.one 6697 Outputs.chunk06697))) (.fork 6701 (.fork 6700 (.fork 6698 (.one 6698
    Outputs.chunk06698) (.one 6700 Outputs.chunk06700)) (.one 6701 Outputs.chunk06701)) (.fork 6702 (.one 6702
    Outputs.chunk06702) (.one 6703 Outputs.chunk06703)))) (.fork 6763 (.fork 6761 (.fork 6760 (.fork 6704 (.one 6704
    Outputs.chunk06704) (.one 6760 Outputs.chunk06760)) (.one 6761 Outputs.chunk06761)) (.fork 6762 (.one 6762
    Outputs.chunk06762) (.one 6763 Outputs.chunk06763))) (.fork 6766 (.fork 6765 (.fork 6764 (.one 6764
    Outputs.chunk06764) (.one 6765 Outputs.chunk06765)) (.one 6766 Outputs.chunk06766)) (.fork 6767 (.one 6767
    Outputs.chunk06767) (.one 10351 Outputs.chunk10351))))) (.fork 10361 (.fork 10356 (.fork 10354 (.fork 10353
    (.fork 10352 (.one 10352 Outputs.chunk10352) (.one 10353 Outputs.chunk10353)) (.one 10354 Outputs.chunk10354))
    (.fork 10355 (.one 10355 Outputs.chunk10355) (.one 10356 Outputs.chunk10356))) (.fork 10359 (.fork 10358
    (.fork 10357 (.one 10357 Outputs.chunk10357) (.one 10358 Outputs.chunk10358)) (.one 10359 Outputs.chunk10359))
    (.fork 10360 (.one 10360 Outputs.chunk10360) (.one 10361 Outputs.chunk10361)))) (.fork 10374 (.fork 10372
    (.fork 10371 (.fork 10370 (.one 10370 Outputs.chunk10370) (.one 10371 Outputs.chunk10371)) (.one 10372
    Outputs.chunk10372)) (.fork 10373 (.one 10373 Outputs.chunk10373) (.one 10374 Outputs.chunk10374))) (.fork 10377
    (.fork 10376 (.fork 10375 (.one 10375 Outputs.chunk10375) (.one 10376 Outputs.chunk10376)) (.one 10377
    Outputs.chunk10377)) (.fork 10378 (.one 10378 Outputs.chunk10378) (.one 11817 Outputs.chunk11817))))))
    (.fork 12400 (.fork 11839 (.fork 11822 (.fork 11820 (.fork 11819 (.fork 11818 (.one 11818 Outputs.chunk11818)
    (.one 11819 Outputs.chunk11819)) (.one 11820 Outputs.chunk11820)) (.fork 11821 (.one 11821 Outputs.chunk11821)
    (.one 11822 Outputs.chunk11822))) (.fork 11826 (.fork 11825 (.fork 11824 (.one 11824 Outputs.chunk11824)
    (.one 11825 Outputs.chunk11825)) (.one 11826 Outputs.chunk11826)) (.fork 11837 (.one 11837 Outputs.chunk11837)
    (.one 11839 Outputs.chunk11839)))) (.fork 11844 (.fork 11842 (.fork 11841 (.fork 11840 (.one 11840
    Outputs.chunk11840) (.one 11841 Outputs.chunk11841)) (.one 11842 Outputs.chunk11842)) (.fork 11843 (.one 11843
    Outputs.chunk11843) (.one 11844 Outputs.chunk11844))) (.fork 12398 (.fork 12397 (.fork 12396 (.one 12396
    Outputs.chunk12396) (.one 12397 Outputs.chunk12397)) (.one 12398 Outputs.chunk12398)) (.fork 12399 (.one 12399
    Outputs.chunk12399) (.one 12400 Outputs.chunk12400))))) (.fork 12410 (.fork 12405 (.fork 12403 (.fork 12402
    (.fork 12401 (.one 12401 Outputs.chunk12401) (.one 12402 Outputs.chunk12402)) (.one 12403 Outputs.chunk12403))
    (.fork 12404 (.one 12404 Outputs.chunk12404) (.one 12405 Outputs.chunk12405))) (.fork 12408 (.fork 12407
    (.fork 12406 (.one 12406 Outputs.chunk12406) (.one 12407 Outputs.chunk12407)) (.one 12408 Outputs.chunk12408))
    (.fork 12409 (.one 12409 Outputs.chunk12409) (.one 12410 Outputs.chunk12410)))) (.fork 12415 (.fork 12413
    (.fork 12412 (.fork 12411 (.one 12411 Outputs.chunk12411) (.one 12412 Outputs.chunk12412)) (.one 12413
    Outputs.chunk12413)) (.fork 12414 (.one 12414 Outputs.chunk12414) (.one 12415 Outputs.chunk12415))) (.fork 12418
    (.fork 12417 (.fork 12416 (.one 12416 Outputs.chunk12416) (.one 12417 Outputs.chunk12417)) (.one 12418
    Outputs.chunk12418)) (.fork 12419 (.one 12419 Outputs.chunk12419) (.one 12420 Outputs.chunk12420)))))))
  cstart := ChunkTree.get (.fork 95 (.fork 59 (.one 59 CopyStarts.chunk00059) (.one 95 CopyStarts.chunk00095))
    (.fork 113 (.one 113 CopyStarts.chunk00113) (.one 122 CopyStarts.chunk00122)))
  copy := ChunkTree.get (.fork 549 (.fork 548 (.fork 547 (.one 547 Copies.chunk00547) (.one 548 Copies.chunk00548))
    (.one 549 Copies.chunk00549)) (.fork 810 (.fork 735 (.one 735 Copies.chunk00735) (.one 810 Copies.chunk00810))
    (.one 811 Copies.chunk00811)))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 249856 to 249863. -/
theorem rows000 : run test 249856 8 = true := by decide +kernel
/-- Rows 249864 to 249871. -/
theorem rows001 : run test 249864 8 = true := by decide +kernel
/-- Rows 249872 to 249879. -/
theorem rows002 : run test 249872 8 = true := by decide +kernel
/-- Rows 249880 to 249887. -/
theorem rows003 : run test 249880 8 = true := by decide +kernel
/-- Rows 249888 to 249895. -/
theorem rows004 : run test 249888 8 = true := by decide +kernel
/-- Rows 249896 to 249903. -/
theorem rows005 : run test 249896 8 = true := by decide +kernel
/-- Rows 249904 to 249911. -/
theorem rows006 : run test 249904 8 = true := by decide +kernel
/-- Rows 249912 to 249919. -/
theorem rows007 : run test 249912 8 = true := by decide +kernel
/-- Rows 249920 to 249927. -/
theorem rows008 : run test 249920 8 = true := by decide +kernel
/-- Rows 249928 to 249935. -/
theorem rows009 : run test 249928 8 = true := by decide +kernel
/-- Rows 249936 to 249943. -/
theorem rows010 : run test 249936 8 = true := by decide +kernel
/-- Rows 249944 to 249951. -/
theorem rows011 : run test 249944 8 = true := by decide +kernel
/-- Rows 249952 to 249959. -/
theorem rows012 : run test 249952 8 = true := by decide +kernel
/-- Rows 249960 to 249967. -/
theorem rows013 : run test 249960 8 = true := by decide +kernel
/-- Rows 249968 to 249975. -/
theorem rows014 : run test 249968 8 = true := by decide +kernel
/-- Rows 249976 to 249983. -/
theorem rows015 : run test 249976 8 = true := by decide +kernel
/-- Rows 249984 to 249991. -/
theorem rows016 : run test 249984 8 = true := by decide +kernel
/-- Rows 249992 to 249999. -/
theorem rows017 : run test 249992 8 = true := by decide +kernel
/-- Rows 250000 to 250007. -/
theorem rows018 : run test 250000 8 = true := by decide +kernel
/-- Rows 250008 to 250015. -/
theorem rows019 : run test 250008 8 = true := by decide +kernel
/-- Rows 250016 to 250023. -/
theorem rows020 : run test 250016 8 = true := by decide +kernel
/-- Rows 250024 to 250031. -/
theorem rows021 : run test 250024 8 = true := by decide +kernel
/-- Rows 250032 to 250039. -/
theorem rows022 : run test 250032 8 = true := by decide +kernel
/-- Rows 250040 to 250047. -/
theorem rows023 : run test 250040 8 = true := by decide +kernel
/-- Rows 250048 to 250055. -/
theorem rows024 : run test 250048 8 = true := by decide +kernel
/-- Rows 250056 to 250063. -/
theorem rows025 : run test 250056 8 = true := by decide +kernel
/-- Rows 250064 to 250071. -/
theorem rows026 : run test 250064 8 = true := by decide +kernel
/-- Rows 250072 to 250079. -/
theorem rows027 : run test 250072 8 = true := by decide +kernel
/-- Rows 250080 to 250087. -/
theorem rows028 : run test 250080 8 = true := by decide +kernel
/-- Rows 250088 to 250095. -/
theorem rows029 : run test 250088 8 = true := by decide +kernel
/-- Rows 250096 to 250103. -/
theorem rows030 : run test 250096 8 = true := by decide +kernel
/-- Rows 250104 to 250111. -/
theorem rows031 : run test 250104 8 = true := by decide +kernel
/-- Rows 250112 to 250119. -/
theorem rows032 : run test 250112 8 = true := by decide +kernel
/-- Rows 250120 to 250127. -/
theorem rows033 : run test 250120 8 = true := by decide +kernel
/-- Rows 250128 to 250135. -/
theorem rows034 : run test 250128 8 = true := by decide +kernel
/-- Rows 250136 to 250143. -/
theorem rows035 : run test 250136 8 = true := by decide +kernel
/-- Rows 250144 to 250151. -/
theorem rows036 : run test 250144 8 = true := by decide +kernel
/-- Rows 250152 to 250159. -/
theorem rows037 : run test 250152 8 = true := by decide +kernel
/-- Rows 250160 to 250167. -/
theorem rows038 : run test 250160 8 = true := by decide +kernel
/-- Rows 250168 to 250175. -/
theorem rows039 : run test 250168 8 = true := by decide +kernel
/-- Rows 250176 to 250183. -/
theorem rows040 : run test 250176 8 = true := by decide +kernel
/-- Rows 250184 to 250191. -/
theorem rows041 : run test 250184 8 = true := by decide +kernel
/-- Rows 250192 to 250199. -/
theorem rows042 : run test 250192 8 = true := by decide +kernel
/-- Rows 250200 to 250207. -/
theorem rows043 : run test 250200 8 = true := by decide +kernel
/-- Rows 250208 to 250215. -/
theorem rows044 : run test 250208 8 = true := by decide +kernel
/-- Rows 250216 to 250223. -/
theorem rows045 : run test 250216 8 = true := by decide +kernel
/-- Rows 250224 to 250231. -/
theorem rows046 : run test 250224 8 = true := by decide +kernel
/-- Rows 250232 to 250239. -/
theorem rows047 : run test 250232 8 = true := by decide +kernel
/-- Rows 250240 to 250247. -/
theorem rows048 : run test 250240 8 = true := by decide +kernel
/-- Rows 250248 to 250255. -/
theorem rows049 : run test 250248 8 = true := by decide +kernel
/-- Rows 250256 to 250263. -/
theorem rows050 : run test 250256 8 = true := by decide +kernel
/-- Rows 250264 to 250271. -/
theorem rows051 : run test 250264 8 = true := by decide +kernel
/-- Rows 250272 to 250279. -/
theorem rows052 : run test 250272 8 = true := by decide +kernel
/-- Rows 250280 to 250287. -/
theorem rows053 : run test 250280 8 = true := by decide +kernel
/-- Rows 250288 to 250295. -/
theorem rows054 : run test 250288 8 = true := by decide +kernel
/-- Rows 250296 to 250303. -/
theorem rows055 : run test 250296 8 = true := by decide +kernel
/-- Rows 250304 to 250311. -/
theorem rows056 : run test 250304 8 = true := by decide +kernel
/-- Rows 250312 to 250319. -/
theorem rows057 : run test 250312 8 = true := by decide +kernel
/-- Rows 250320 to 250327. -/
theorem rows058 : run test 250320 8 = true := by decide +kernel
/-- Rows 250328 to 250335. -/
theorem rows059 : run test 250328 8 = true := by decide +kernel
/-- Rows 250336 to 250343. -/
theorem rows060 : run test 250336 8 = true := by decide +kernel
/-- Rows 250344 to 250351. -/
theorem rows061 : run test 250344 8 = true := by decide +kernel
/-- Rows 250352 to 250359. -/
theorem rows062 : run test 250352 8 = true := by decide +kernel
/-- Rows 250360 to 250367. -/
theorem rows063 : run test 250360 8 = true := by decide +kernel
/-- Rows 250368 to 250375. -/
theorem rows064 : run test 250368 8 = true := by decide +kernel
/-- Rows 250376 to 250383. -/
theorem rows065 : run test 250376 8 = true := by decide +kernel
/-- Rows 250384 to 250391. -/
theorem rows066 : run test 250384 8 = true := by decide +kernel
/-- Rows 250392 to 250399. -/
theorem rows067 : run test 250392 8 = true := by decide +kernel
/-- Rows 250400 to 250407. -/
theorem rows068 : run test 250400 8 = true := by decide +kernel
/-- Rows 250408 to 250415. -/
theorem rows069 : run test 250408 8 = true := by decide +kernel
/-- Rows 250416 to 250423. -/
theorem rows070 : run test 250416 8 = true := by decide +kernel
/-- Rows 250424 to 250431. -/
theorem rows071 : run test 250424 8 = true := by decide +kernel
/-- Rows 250432 to 250439. -/
theorem rows072 : run test 250432 8 = true := by decide +kernel
/-- Rows 250440 to 250447. -/
theorem rows073 : run test 250440 8 = true := by decide +kernel
/-- Rows 250448 to 250455. -/
theorem rows074 : run test 250448 8 = true := by decide +kernel
/-- Rows 250456 to 250463. -/
theorem rows075 : run test 250456 8 = true := by decide +kernel
/-- Rows 250464 to 250471. -/
theorem rows076 : run test 250464 8 = true := by decide +kernel
/-- Rows 250472 to 250479. -/
theorem rows077 : run test 250472 8 = true := by decide +kernel
/-- Rows 250480 to 250487. -/
theorem rows078 : run test 250480 8 = true := by decide +kernel
/-- Rows 250488 to 250495. -/
theorem rows079 : run test 250488 8 = true := by decide +kernel
/-- Rows 250496 to 250503. -/
theorem rows080 : run test 250496 8 = true := by decide +kernel
/-- Rows 250504 to 250511. -/
theorem rows081 : run test 250504 8 = true := by decide +kernel
/-- Rows 250512 to 250519. -/
theorem rows082 : run test 250512 8 = true := by decide +kernel
/-- Rows 250520 to 250527. -/
theorem rows083 : run test 250520 8 = true := by decide +kernel
/-- Rows 250528 to 250535. -/
theorem rows084 : run test 250528 8 = true := by decide +kernel
/-- Rows 250536 to 250543. -/
theorem rows085 : run test 250536 8 = true := by decide +kernel
/-- Rows 250544 to 250551. -/
theorem rows086 : run test 250544 8 = true := by decide +kernel
/-- Rows 250552 to 250559. -/
theorem rows087 : run test 250552 8 = true := by decide +kernel
/-- Rows 250560 to 250567. -/
theorem rows088 : run test 250560 8 = true := by decide +kernel
/-- Rows 250568 to 250575. -/
theorem rows089 : run test 250568 8 = true := by decide +kernel
/-- Rows 250576 to 250583. -/
theorem rows090 : run test 250576 8 = true := by decide +kernel
/-- Rows 250584 to 250591. -/
theorem rows091 : run test 250584 8 = true := by decide +kernel
/-- Rows 250592 to 250599. -/
theorem rows092 : run test 250592 8 = true := by decide +kernel
/-- Rows 250600 to 250607. -/
theorem rows093 : run test 250600 8 = true := by decide +kernel
/-- Rows 250608 to 250615. -/
theorem rows094 : run test 250608 8 = true := by decide +kernel
/-- Rows 250616 to 250623. -/
theorem rows095 : run test 250616 8 = true := by decide +kernel
/-- Rows 250624 to 250631. -/
theorem rows096 : run test 250624 8 = true := by decide +kernel
/-- Rows 250632 to 250639. -/
theorem rows097 : run test 250632 8 = true := by decide +kernel
/-- Rows 250640 to 250647. -/
theorem rows098 : run test 250640 8 = true := by decide +kernel
/-- Rows 250648 to 250655. -/
theorem rows099 : run test 250648 8 = true := by decide +kernel
/-- Rows 250656 to 250663. -/
theorem rows100 : run test 250656 8 = true := by decide +kernel
/-- Rows 250664 to 250671. -/
theorem rows101 : run test 250664 8 = true := by decide +kernel
/-- Rows 250672 to 250679. -/
theorem rows102 : run test 250672 8 = true := by decide +kernel
/-- Rows 250680 to 250687. -/
theorem rows103 : run test 250680 8 = true := by decide +kernel
/-- Rows 250688 to 250695. -/
theorem rows104 : run test 250688 8 = true := by decide +kernel
/-- Rows 250696 to 250703. -/
theorem rows105 : run test 250696 8 = true := by decide +kernel
/-- Rows 250704 to 250711. -/
theorem rows106 : run test 250704 8 = true := by decide +kernel
/-- Rows 250712 to 250719. -/
theorem rows107 : run test 250712 8 = true := by decide +kernel
/-- Rows 250720 to 250727. -/
theorem rows108 : run test 250720 8 = true := by decide +kernel
/-- Rows 250728 to 250735. -/
theorem rows109 : run test 250728 8 = true := by decide +kernel
/-- Rows 250736 to 250743. -/
theorem rows110 : run test 250736 8 = true := by decide +kernel
/-- Rows 250744 to 250751. -/
theorem rows111 : run test 250744 8 = true := by decide +kernel
/-- Rows 250752 to 250759. -/
theorem rows112 : run test 250752 8 = true := by decide +kernel
/-- Rows 250760 to 250767. -/
theorem rows113 : run test 250760 8 = true := by decide +kernel
/-- Rows 250768 to 250775. -/
theorem rows114 : run test 250768 8 = true := by decide +kernel
/-- Rows 250776 to 250783. -/
theorem rows115 : run test 250776 8 = true := by decide +kernel
/-- Rows 250784 to 250791. -/
theorem rows116 : run test 250784 8 = true := by decide +kernel
/-- Rows 250792 to 250799. -/
theorem rows117 : run test 250792 8 = true := by decide +kernel
/-- Rows 250800 to 250807. -/
theorem rows118 : run test 250800 8 = true := by decide +kernel
/-- Rows 250808 to 250815. -/
theorem rows119 : run test 250808 8 = true := by decide +kernel
/-- Rows 250816 to 250823. -/
theorem rows120 : run test 250816 8 = true := by decide +kernel
/-- Rows 250824 to 250831. -/
theorem rows121 : run test 250824 8 = true := by decide +kernel
/-- Rows 250832 to 250839. -/
theorem rows122 : run test 250832 8 = true := by decide +kernel
/-- Rows 250840 to 250847. -/
theorem rows123 : run test 250840 8 = true := by decide +kernel
/-- Rows 250848 to 250855. -/
theorem rows124 : run test 250848 8 = true := by decide +kernel
/-- Rows 250856 to 250863. -/
theorem rows125 : run test 250856 8 = true := by decide +kernel
/-- Rows 250864 to 250871. -/
theorem rows126 : run test 250864 8 = true := by decide +kernel
/-- Rows 250872 to 250879. -/
theorem rows127 : run test 250872 8 = true := by decide +kernel

/-- Rows 249856 to 249983 pass. -/
theorem upto0016 : Upto test 249856 128 :=
  Upto.nil (p := test) (a := 249856) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 249856 to 250111 pass. -/
theorem upto0032 : Upto test 249856 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 249856 to 250239 pass. -/
theorem upto0048 : Upto test 249856 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 249856 to 250367 pass. -/
theorem upto0064 : Upto test 249856 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 249856 to 250495 pass. -/
theorem upto0080 : Upto test 249856 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 249856 to 250623 pass. -/
theorem upto0096 : Upto test 249856 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 249856 to 250751 pass. -/
theorem upto0112 : Upto test 249856 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 249856 to 250879 pass. -/
theorem rows : Upto test 249856 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part244

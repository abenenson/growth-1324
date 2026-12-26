import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part007
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part008
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part084
import Growth1324.Upper.Data.Rows.Outputs.Part131
import Growth1324.Upper.Data.Rows.Outputs.Part132
import Growth1324.Upper.Data.Rows.Outputs.Part150
import Growth1324.Upper.Data.Rows.Outputs.Part157
import Growth1324.Upper.Data.Rows.Outputs.Part158

/-! Rows 246784 to 247807 of the row test, window 241 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part241` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part241
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[469,760,761,906,963,964,965,966,967],[241],[58,95,113,120,121],[6579,
    6580,6581,6582,6583,6585,6586,6587,6588,6589,6590,6591,6592,6594,6595,6596,6597,6598,6599,6600,10289,10290,10291,
    10292,10293,10294,10295,10296,10297,10298,10299,10300,10301,10302,10303,10304,10305,10306,10307,11755,11756,11757,
    11758,11759,11760,11761,11762,11763,11764,11765,11766,11767,11768,11769,11770,11771,11772,12309,12310,12311,12312,
    12313,12314,12315,12316,12317,12318,12319,12320,12321,12322,12323,12324,12325,12326,12327,12328,12329,12330,12331,
    12332,12333,12334,12335,12336,12337,12338,12339,12340],[58,95,120,121],[540,541,542,731,732],[40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 963 (.fork 761 (.fork 760 (.fork 469 (.one 469 Edges.chunk00469) (.one 760
    Edges.chunk00760)) (.one 761 Edges.chunk00761)) (.fork 906 (.one 906 Edges.chunk00906) (.one 963
    Edges.chunk00963))) (.fork 965 (.fork 964 (.one 964 Edges.chunk00964) (.one 965 Edges.chunk00965)) (.fork 966
    (.one 966 Edges.chunk00966) (.one 967 Edges.chunk00967))))
  gauge := ChunkTree.get (.one 241 Gauges.chunk00241)
  start := ChunkTree.get (.fork 113 (.fork 95 (.fork 58 (.one 58 OutputStarts.chunk00058) (.one 95
    OutputStarts.chunk00095)) (.one 113 OutputStarts.chunk00113)) (.fork 120 (.one 120 OutputStarts.chunk00120)
    (.one 121 OutputStarts.chunk00121)))
  out := ChunkTree.get (.fork 11760 (.fork 10291 (.fork 6591 (.fork 6585 (.fork 6581 (.fork 6580 (.fork 6579
    (.one 6579 Outputs.chunk06579) (.one 6580 Outputs.chunk06580)) (.one 6581 Outputs.chunk06581)) (.fork 6583
    (.fork 6582 (.one 6582 Outputs.chunk06582) (.one 6583 Outputs.chunk06583)) (.one 6585 Outputs.chunk06585)))
    (.fork 6588 (.fork 6587 (.fork 6586 (.one 6586 Outputs.chunk06586) (.one 6587 Outputs.chunk06587)) (.one 6588
    Outputs.chunk06588)) (.fork 6590 (.fork 6589 (.one 6589 Outputs.chunk06589) (.one 6590 Outputs.chunk06590))
    (.one 6591 Outputs.chunk06591)))) (.fork 6598 (.fork 6595 (.fork 6594 (.fork 6592 (.one 6592 Outputs.chunk06592)
    (.one 6594 Outputs.chunk06594)) (.one 6595 Outputs.chunk06595)) (.fork 6597 (.fork 6596 (.one 6596
    Outputs.chunk06596) (.one 6597 Outputs.chunk06597)) (.one 6598 Outputs.chunk06598))) (.fork 10289 (.fork 6600
    (.fork 6599 (.one 6599 Outputs.chunk06599) (.one 6600 Outputs.chunk06600)) (.one 10289 Outputs.chunk10289))
    (.fork 10290 (.one 10290 Outputs.chunk10290) (.one 10291 Outputs.chunk10291))))) (.fork 10302 (.fork 10297
    (.fork 10294 (.fork 10293 (.fork 10292 (.one 10292 Outputs.chunk10292) (.one 10293 Outputs.chunk10293))
    (.one 10294 Outputs.chunk10294)) (.fork 10296 (.fork 10295 (.one 10295 Outputs.chunk10295) (.one 10296
    Outputs.chunk10296)) (.one 10297 Outputs.chunk10297))) (.fork 10300 (.fork 10299 (.fork 10298 (.one 10298
    Outputs.chunk10298) (.one 10299 Outputs.chunk10299)) (.one 10300 Outputs.chunk10300)) (.fork 10301 (.one 10301
    Outputs.chunk10301) (.one 10302 Outputs.chunk10302)))) (.fork 11755 (.fork 10305 (.fork 10304 (.fork 10303
    (.one 10303 Outputs.chunk10303) (.one 10304 Outputs.chunk10304)) (.one 10305 Outputs.chunk10305)) (.fork 10307
    (.fork 10306 (.one 10306 Outputs.chunk10306) (.one 10307 Outputs.chunk10307)) (.one 11755 Outputs.chunk11755)))
    (.fork 11758 (.fork 11757 (.fork 11756 (.one 11756 Outputs.chunk11756) (.one 11757 Outputs.chunk11757))
    (.one 11758 Outputs.chunk11758)) (.fork 11759 (.one 11759 Outputs.chunk11759) (.one 11760
    Outputs.chunk11760)))))) (.fork 12318 (.fork 11771 (.fork 11766 (.fork 11763 (.fork 11762 (.fork 11761
    (.one 11761 Outputs.chunk11761) (.one 11762 Outputs.chunk11762)) (.one 11763 Outputs.chunk11763)) (.fork 11765
    (.fork 11764 (.one 11764 Outputs.chunk11764) (.one 11765 Outputs.chunk11765)) (.one 11766 Outputs.chunk11766)))
    (.fork 11769 (.fork 11768 (.fork 11767 (.one 11767 Outputs.chunk11767) (.one 11768 Outputs.chunk11768))
    (.one 11769 Outputs.chunk11769)) (.fork 11770 (.one 11770 Outputs.chunk11770) (.one 11771 Outputs.chunk11771))))
    (.fork 12313 (.fork 12310 (.fork 12309 (.fork 11772 (.one 11772 Outputs.chunk11772) (.one 12309
    Outputs.chunk12309)) (.one 12310 Outputs.chunk12310)) (.fork 12312 (.fork 12311 (.one 12311 Outputs.chunk12311)
    (.one 12312 Outputs.chunk12312)) (.one 12313 Outputs.chunk12313))) (.fork 12316 (.fork 12315 (.fork 12314
    (.one 12314 Outputs.chunk12314) (.one 12315 Outputs.chunk12315)) (.one 12316 Outputs.chunk12316)) (.fork 12317
    (.one 12317 Outputs.chunk12317) (.one 12318 Outputs.chunk12318))))) (.fork 12329 (.fork 12324 (.fork 12321
    (.fork 12320 (.fork 12319 (.one 12319 Outputs.chunk12319) (.one 12320 Outputs.chunk12320)) (.one 12321
    Outputs.chunk12321)) (.fork 12323 (.fork 12322 (.one 12322 Outputs.chunk12322) (.one 12323 Outputs.chunk12323))
    (.one 12324 Outputs.chunk12324))) (.fork 12327 (.fork 12326 (.fork 12325 (.one 12325 Outputs.chunk12325)
    (.one 12326 Outputs.chunk12326)) (.one 12327 Outputs.chunk12327)) (.fork 12328 (.one 12328 Outputs.chunk12328)
    (.one 12329 Outputs.chunk12329)))) (.fork 12335 (.fork 12332 (.fork 12331 (.fork 12330 (.one 12330
    Outputs.chunk12330) (.one 12331 Outputs.chunk12331)) (.one 12332 Outputs.chunk12332)) (.fork 12334 (.fork 12333
    (.one 12333 Outputs.chunk12333) (.one 12334 Outputs.chunk12334)) (.one 12335 Outputs.chunk12335))) (.fork 12338
    (.fork 12337 (.fork 12336 (.one 12336 Outputs.chunk12336) (.one 12337 Outputs.chunk12337)) (.one 12338
    Outputs.chunk12338)) (.fork 12339 (.one 12339 Outputs.chunk12339) (.one 12340 Outputs.chunk12340)))))))
  cstart := ChunkTree.get (.fork 95 (.fork 58 (.one 58 CopyStarts.chunk00058) (.one 95 CopyStarts.chunk00095))
    (.fork 120 (.one 120 CopyStarts.chunk00120) (.one 121 CopyStarts.chunk00121)))
  copy := ChunkTree.get (.fork 542 (.fork 541 (.fork 540 (.one 540 Copies.chunk00540) (.one 541 Copies.chunk00541))
    (.one 542 Copies.chunk00542)) (.fork 731 (.one 731 Copies.chunk00731) (.one 732 Copies.chunk00732)))
  label := ChunkTree.get (.one 40 Labels.chunk00040)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 246784 to 246791. -/
theorem rows000 : run test 246784 8 = true := by decide +kernel
/-- Rows 246792 to 246799. -/
theorem rows001 : run test 246792 8 = true := by decide +kernel
/-- Rows 246800 to 246807. -/
theorem rows002 : run test 246800 8 = true := by decide +kernel
/-- Rows 246808 to 246815. -/
theorem rows003 : run test 246808 8 = true := by decide +kernel
/-- Rows 246816 to 246823. -/
theorem rows004 : run test 246816 8 = true := by decide +kernel
/-- Rows 246824 to 246831. -/
theorem rows005 : run test 246824 8 = true := by decide +kernel
/-- Rows 246832 to 246839. -/
theorem rows006 : run test 246832 8 = true := by decide +kernel
/-- Rows 246840 to 246847. -/
theorem rows007 : run test 246840 8 = true := by decide +kernel
/-- Rows 246848 to 246855. -/
theorem rows008 : run test 246848 8 = true := by decide +kernel
/-- Rows 246856 to 246863. -/
theorem rows009 : run test 246856 8 = true := by decide +kernel
/-- Rows 246864 to 246871. -/
theorem rows010 : run test 246864 8 = true := by decide +kernel
/-- Rows 246872 to 246879. -/
theorem rows011 : run test 246872 8 = true := by decide +kernel
/-- Rows 246880 to 246887. -/
theorem rows012 : run test 246880 8 = true := by decide +kernel
/-- Rows 246888 to 246895. -/
theorem rows013 : run test 246888 8 = true := by decide +kernel
/-- Rows 246896 to 246903. -/
theorem rows014 : run test 246896 8 = true := by decide +kernel
/-- Rows 246904 to 246911. -/
theorem rows015 : run test 246904 8 = true := by decide +kernel
/-- Rows 246912 to 246919. -/
theorem rows016 : run test 246912 8 = true := by decide +kernel
/-- Rows 246920 to 246927. -/
theorem rows017 : run test 246920 8 = true := by decide +kernel
/-- Rows 246928 to 246935. -/
theorem rows018 : run test 246928 8 = true := by decide +kernel
/-- Rows 246936 to 246943. -/
theorem rows019 : run test 246936 8 = true := by decide +kernel
/-- Rows 246944 to 246951. -/
theorem rows020 : run test 246944 8 = true := by decide +kernel
/-- Rows 246952 to 246959. -/
theorem rows021 : run test 246952 8 = true := by decide +kernel
/-- Rows 246960 to 246967. -/
theorem rows022 : run test 246960 8 = true := by decide +kernel
/-- Rows 246968 to 246975. -/
theorem rows023 : run test 246968 8 = true := by decide +kernel
/-- Rows 246976 to 246983. -/
theorem rows024 : run test 246976 8 = true := by decide +kernel
/-- Rows 246984 to 246991. -/
theorem rows025 : run test 246984 8 = true := by decide +kernel
/-- Rows 246992 to 246999. -/
theorem rows026 : run test 246992 8 = true := by decide +kernel
/-- Rows 247000 to 247007. -/
theorem rows027 : run test 247000 8 = true := by decide +kernel
/-- Rows 247008 to 247015. -/
theorem rows028 : run test 247008 8 = true := by decide +kernel
/-- Rows 247016 to 247023. -/
theorem rows029 : run test 247016 8 = true := by decide +kernel
/-- Rows 247024 to 247031. -/
theorem rows030 : run test 247024 8 = true := by decide +kernel
/-- Rows 247032 to 247039. -/
theorem rows031 : run test 247032 8 = true := by decide +kernel
/-- Rows 247040 to 247047. -/
theorem rows032 : run test 247040 8 = true := by decide +kernel
/-- Rows 247048 to 247055. -/
theorem rows033 : run test 247048 8 = true := by decide +kernel
/-- Rows 247056 to 247063. -/
theorem rows034 : run test 247056 8 = true := by decide +kernel
/-- Rows 247064 to 247071. -/
theorem rows035 : run test 247064 8 = true := by decide +kernel
/-- Rows 247072 to 247079. -/
theorem rows036 : run test 247072 8 = true := by decide +kernel
/-- Rows 247080 to 247087. -/
theorem rows037 : run test 247080 8 = true := by decide +kernel
/-- Rows 247088 to 247095. -/
theorem rows038 : run test 247088 8 = true := by decide +kernel
/-- Rows 247096 to 247103. -/
theorem rows039 : run test 247096 8 = true := by decide +kernel
/-- Rows 247104 to 247111. -/
theorem rows040 : run test 247104 8 = true := by decide +kernel
/-- Rows 247112 to 247119. -/
theorem rows041 : run test 247112 8 = true := by decide +kernel
/-- Rows 247120 to 247127. -/
theorem rows042 : run test 247120 8 = true := by decide +kernel
/-- Rows 247128 to 247135. -/
theorem rows043 : run test 247128 8 = true := by decide +kernel
/-- Rows 247136 to 247143. -/
theorem rows044 : run test 247136 8 = true := by decide +kernel
/-- Rows 247144 to 247151. -/
theorem rows045 : run test 247144 8 = true := by decide +kernel
/-- Rows 247152 to 247159. -/
theorem rows046 : run test 247152 8 = true := by decide +kernel
/-- Rows 247160 to 247167. -/
theorem rows047 : run test 247160 8 = true := by decide +kernel
/-- Rows 247168 to 247175. -/
theorem rows048 : run test 247168 8 = true := by decide +kernel
/-- Rows 247176 to 247183. -/
theorem rows049 : run test 247176 8 = true := by decide +kernel
/-- Rows 247184 to 247191. -/
theorem rows050 : run test 247184 8 = true := by decide +kernel
/-- Rows 247192 to 247199. -/
theorem rows051 : run test 247192 8 = true := by decide +kernel
/-- Rows 247200 to 247207. -/
theorem rows052 : run test 247200 8 = true := by decide +kernel
/-- Rows 247208 to 247215. -/
theorem rows053 : run test 247208 8 = true := by decide +kernel
/-- Rows 247216 to 247223. -/
theorem rows054 : run test 247216 8 = true := by decide +kernel
/-- Rows 247224 to 247231. -/
theorem rows055 : run test 247224 8 = true := by decide +kernel
/-- Rows 247232 to 247239. -/
theorem rows056 : run test 247232 8 = true := by decide +kernel
/-- Rows 247240 to 247247. -/
theorem rows057 : run test 247240 8 = true := by decide +kernel
/-- Rows 247248 to 247255. -/
theorem rows058 : run test 247248 8 = true := by decide +kernel
/-- Rows 247256 to 247263. -/
theorem rows059 : run test 247256 8 = true := by decide +kernel
/-- Rows 247264 to 247271. -/
theorem rows060 : run test 247264 8 = true := by decide +kernel
/-- Rows 247272 to 247279. -/
theorem rows061 : run test 247272 8 = true := by decide +kernel
/-- Rows 247280 to 247287. -/
theorem rows062 : run test 247280 8 = true := by decide +kernel
/-- Rows 247288 to 247295. -/
theorem rows063 : run test 247288 8 = true := by decide +kernel
/-- Rows 247296 to 247303. -/
theorem rows064 : run test 247296 8 = true := by decide +kernel
/-- Rows 247304 to 247311. -/
theorem rows065 : run test 247304 8 = true := by decide +kernel
/-- Rows 247312 to 247319. -/
theorem rows066 : run test 247312 8 = true := by decide +kernel
/-- Rows 247320 to 247327. -/
theorem rows067 : run test 247320 8 = true := by decide +kernel
/-- Rows 247328 to 247335. -/
theorem rows068 : run test 247328 8 = true := by decide +kernel
/-- Rows 247336 to 247343. -/
theorem rows069 : run test 247336 8 = true := by decide +kernel
/-- Rows 247344 to 247351. -/
theorem rows070 : run test 247344 8 = true := by decide +kernel
/-- Rows 247352 to 247359. -/
theorem rows071 : run test 247352 8 = true := by decide +kernel
/-- Rows 247360 to 247367. -/
theorem rows072 : run test 247360 8 = true := by decide +kernel
/-- Rows 247368 to 247375. -/
theorem rows073 : run test 247368 8 = true := by decide +kernel
/-- Rows 247376 to 247383. -/
theorem rows074 : run test 247376 8 = true := by decide +kernel
/-- Rows 247384 to 247391. -/
theorem rows075 : run test 247384 8 = true := by decide +kernel
/-- Rows 247392 to 247399. -/
theorem rows076 : run test 247392 8 = true := by decide +kernel
/-- Rows 247400 to 247407. -/
theorem rows077 : run test 247400 8 = true := by decide +kernel
/-- Rows 247408 to 247415. -/
theorem rows078 : run test 247408 8 = true := by decide +kernel
/-- Rows 247416 to 247423. -/
theorem rows079 : run test 247416 8 = true := by decide +kernel
/-- Rows 247424 to 247431. -/
theorem rows080 : run test 247424 8 = true := by decide +kernel
/-- Rows 247432 to 247439. -/
theorem rows081 : run test 247432 8 = true := by decide +kernel
/-- Rows 247440 to 247447. -/
theorem rows082 : run test 247440 8 = true := by decide +kernel
/-- Rows 247448 to 247455. -/
theorem rows083 : run test 247448 8 = true := by decide +kernel
/-- Rows 247456 to 247463. -/
theorem rows084 : run test 247456 8 = true := by decide +kernel
/-- Rows 247464 to 247471. -/
theorem rows085 : run test 247464 8 = true := by decide +kernel
/-- Rows 247472 to 247479. -/
theorem rows086 : run test 247472 8 = true := by decide +kernel
/-- Rows 247480 to 247487. -/
theorem rows087 : run test 247480 8 = true := by decide +kernel
/-- Rows 247488 to 247495. -/
theorem rows088 : run test 247488 8 = true := by decide +kernel
/-- Rows 247496 to 247503. -/
theorem rows089 : run test 247496 8 = true := by decide +kernel
/-- Rows 247504 to 247511. -/
theorem rows090 : run test 247504 8 = true := by decide +kernel
/-- Rows 247512 to 247519. -/
theorem rows091 : run test 247512 8 = true := by decide +kernel
/-- Rows 247520 to 247527. -/
theorem rows092 : run test 247520 8 = true := by decide +kernel
/-- Rows 247528 to 247535. -/
theorem rows093 : run test 247528 8 = true := by decide +kernel
/-- Rows 247536 to 247543. -/
theorem rows094 : run test 247536 8 = true := by decide +kernel
/-- Rows 247544 to 247551. -/
theorem rows095 : run test 247544 8 = true := by decide +kernel
/-- Rows 247552 to 247559. -/
theorem rows096 : run test 247552 8 = true := by decide +kernel
/-- Rows 247560 to 247567. -/
theorem rows097 : run test 247560 8 = true := by decide +kernel
/-- Rows 247568 to 247575. -/
theorem rows098 : run test 247568 8 = true := by decide +kernel
/-- Rows 247576 to 247583. -/
theorem rows099 : run test 247576 8 = true := by decide +kernel
/-- Rows 247584 to 247591. -/
theorem rows100 : run test 247584 8 = true := by decide +kernel
/-- Rows 247592 to 247599. -/
theorem rows101 : run test 247592 8 = true := by decide +kernel
/-- Rows 247600 to 247607. -/
theorem rows102 : run test 247600 8 = true := by decide +kernel
/-- Rows 247608 to 247615. -/
theorem rows103 : run test 247608 8 = true := by decide +kernel
/-- Rows 247616 to 247623. -/
theorem rows104 : run test 247616 8 = true := by decide +kernel
/-- Rows 247624 to 247631. -/
theorem rows105 : run test 247624 8 = true := by decide +kernel
/-- Rows 247632 to 247639. -/
theorem rows106 : run test 247632 8 = true := by decide +kernel
/-- Rows 247640 to 247647. -/
theorem rows107 : run test 247640 8 = true := by decide +kernel
/-- Rows 247648 to 247655. -/
theorem rows108 : run test 247648 8 = true := by decide +kernel
/-- Rows 247656 to 247663. -/
theorem rows109 : run test 247656 8 = true := by decide +kernel
/-- Rows 247664 to 247671. -/
theorem rows110 : run test 247664 8 = true := by decide +kernel
/-- Rows 247672 to 247679. -/
theorem rows111 : run test 247672 8 = true := by decide +kernel
/-- Rows 247680 to 247687. -/
theorem rows112 : run test 247680 8 = true := by decide +kernel
/-- Rows 247688 to 247695. -/
theorem rows113 : run test 247688 8 = true := by decide +kernel
/-- Rows 247696 to 247703. -/
theorem rows114 : run test 247696 8 = true := by decide +kernel
/-- Rows 247704 to 247711. -/
theorem rows115 : run test 247704 8 = true := by decide +kernel
/-- Rows 247712 to 247719. -/
theorem rows116 : run test 247712 8 = true := by decide +kernel
/-- Rows 247720 to 247727. -/
theorem rows117 : run test 247720 8 = true := by decide +kernel
/-- Rows 247728 to 247735. -/
theorem rows118 : run test 247728 8 = true := by decide +kernel
/-- Rows 247736 to 247743. -/
theorem rows119 : run test 247736 8 = true := by decide +kernel
/-- Rows 247744 to 247751. -/
theorem rows120 : run test 247744 8 = true := by decide +kernel
/-- Rows 247752 to 247759. -/
theorem rows121 : run test 247752 8 = true := by decide +kernel
/-- Rows 247760 to 247767. -/
theorem rows122 : run test 247760 8 = true := by decide +kernel
/-- Rows 247768 to 247775. -/
theorem rows123 : run test 247768 8 = true := by decide +kernel
/-- Rows 247776 to 247783. -/
theorem rows124 : run test 247776 8 = true := by decide +kernel
/-- Rows 247784 to 247791. -/
theorem rows125 : run test 247784 8 = true := by decide +kernel
/-- Rows 247792 to 247799. -/
theorem rows126 : run test 247792 8 = true := by decide +kernel
/-- Rows 247800 to 247807. -/
theorem rows127 : run test 247800 8 = true := by decide +kernel

/-- Rows 246784 to 246911 pass. -/
theorem upto0016 : Upto test 246784 128 :=
  Upto.nil (p := test) (a := 246784) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 246784 to 247039 pass. -/
theorem upto0032 : Upto test 246784 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 246784 to 247167 pass. -/
theorem upto0048 : Upto test 246784 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 246784 to 247295 pass. -/
theorem upto0064 : Upto test 246784 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 246784 to 247423 pass. -/
theorem upto0080 : Upto test 246784 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 246784 to 247551 pass. -/
theorem upto0096 : Upto test 246784 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 246784 to 247679 pass. -/
theorem upto0112 : Upto test 246784 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 246784 to 247807 pass. -/
theorem rows : Upto test 246784 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part241

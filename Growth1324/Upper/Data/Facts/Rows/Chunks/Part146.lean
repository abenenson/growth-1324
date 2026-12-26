import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part003
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part005
import Growth1324.Upper.Data.Rows.Blocks.Part006
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part054
import Growth1324.Upper.Data.Rows.Outputs.Part079
import Growth1324.Upper.Data.Rows.Outputs.Part095
import Growth1324.Upper.Data.Rows.Outputs.Part103
import Growth1324.Upper.Data.Rows.Outputs.Part107

/-! Rows 149504 to 150527 of the row test, window 146 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part146` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part146
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[339,434,508,548,583,584,585,586,587],[146],[42,54,63,68,72,73],[4249,
    4250,4251,4252,4253,4254,4255,4256,4257,4258,4259,4260,4261,4262,4263,4264,4265,4266,4267,6183,6184,6185,6186,
    6187,6188,6189,6190,6191,6192,6193,6194,6195,6196,6197,6198,6199,6200,6201,7426,7427,7428,7429,7430,7432,7433,
    7434,7435,7436,7437,7438,7439,7440,7441,7442,7443,7444,8045,8052,8381,8382,8383,8384,8385,8386,8387,8388,8389,
    8390,8391,8392,8393,8394,8395,8396,8397,8398],[73],[],[],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 583 (.fork 508 (.fork 434 (.fork 339 (.one 339 Edges.chunk00339) (.one 434
    Edges.chunk00434)) (.one 508 Edges.chunk00508)) (.fork 548 (.one 548 Edges.chunk00548) (.one 583
    Edges.chunk00583))) (.fork 585 (.fork 584 (.one 584 Edges.chunk00584) (.one 585 Edges.chunk00585)) (.fork 586
    (.one 586 Edges.chunk00586) (.one 587 Edges.chunk00587))))
  gauge := ChunkTree.get (.one 146 Gauges.chunk00146)
  start := ChunkTree.get (.fork 63 (.fork 54 (.fork 42 (.one 42 OutputStarts.chunk00042) (.one 54
    OutputStarts.chunk00054)) (.one 63 OutputStarts.chunk00063)) (.fork 72 (.fork 68 (.one 68
    OutputStarts.chunk00068) (.one 72 OutputStarts.chunk00072)) (.one 73 OutputStarts.chunk00073)))
  out := ChunkTree.get (.fork 6201 (.fork 4267 (.fork 4258 (.fork 4253 (.fork 4251 (.fork 4250 (.fork 4249 (.one 4249
    Outputs.chunk04249) (.one 4250 Outputs.chunk04250)) (.one 4251 Outputs.chunk04251)) (.fork 4252 (.one 4252
    Outputs.chunk04252) (.one 4253 Outputs.chunk04253))) (.fork 4256 (.fork 4255 (.fork 4254 (.one 4254
    Outputs.chunk04254) (.one 4255 Outputs.chunk04255)) (.one 4256 Outputs.chunk04256)) (.fork 4257 (.one 4257
    Outputs.chunk04257) (.one 4258 Outputs.chunk04258)))) (.fork 4263 (.fork 4261 (.fork 4260 (.fork 4259 (.one 4259
    Outputs.chunk04259) (.one 4260 Outputs.chunk04260)) (.one 4261 Outputs.chunk04261)) (.fork 4262 (.one 4262
    Outputs.chunk04262) (.one 4263 Outputs.chunk04263))) (.fork 4265 (.fork 4264 (.one 4264 Outputs.chunk04264)
    (.one 4265 Outputs.chunk04265)) (.fork 4266 (.one 4266 Outputs.chunk04266) (.one 4267 Outputs.chunk04267)))))
    (.fork 6192 (.fork 6187 (.fork 6185 (.fork 6184 (.fork 6183 (.one 6183 Outputs.chunk06183) (.one 6184
    Outputs.chunk06184)) (.one 6185 Outputs.chunk06185)) (.fork 6186 (.one 6186 Outputs.chunk06186) (.one 6187
    Outputs.chunk06187))) (.fork 6190 (.fork 6189 (.fork 6188 (.one 6188 Outputs.chunk06188) (.one 6189
    Outputs.chunk06189)) (.one 6190 Outputs.chunk06190)) (.fork 6191 (.one 6191 Outputs.chunk06191) (.one 6192
    Outputs.chunk06192)))) (.fork 6197 (.fork 6195 (.fork 6194 (.fork 6193 (.one 6193 Outputs.chunk06193) (.one 6194
    Outputs.chunk06194)) (.one 6195 Outputs.chunk06195)) (.fork 6196 (.one 6196 Outputs.chunk06196) (.one 6197
    Outputs.chunk06197))) (.fork 6199 (.fork 6198 (.one 6198 Outputs.chunk06198) (.one 6199 Outputs.chunk06199))
    (.fork 6200 (.one 6200 Outputs.chunk06200) (.one 6201 Outputs.chunk06201)))))) (.fork 8045 (.fork 7436
    (.fork 7430 (.fork 7428 (.fork 7427 (.fork 7426 (.one 7426 Outputs.chunk07426) (.one 7427 Outputs.chunk07427))
    (.one 7428 Outputs.chunk07428)) (.fork 7429 (.one 7429 Outputs.chunk07429) (.one 7430 Outputs.chunk07430)))
    (.fork 7434 (.fork 7433 (.fork 7432 (.one 7432 Outputs.chunk07432) (.one 7433 Outputs.chunk07433)) (.one 7434
    Outputs.chunk07434)) (.fork 7435 (.one 7435 Outputs.chunk07435) (.one 7436 Outputs.chunk07436)))) (.fork 7441
    (.fork 7439 (.fork 7438 (.fork 7437 (.one 7437 Outputs.chunk07437) (.one 7438 Outputs.chunk07438)) (.one 7439
    Outputs.chunk07439)) (.fork 7440 (.one 7440 Outputs.chunk07440) (.one 7441 Outputs.chunk07441))) (.fork 7443
    (.fork 7442 (.one 7442 Outputs.chunk07442) (.one 7443 Outputs.chunk07443)) (.fork 7444 (.one 7444
    Outputs.chunk07444) (.one 8045 Outputs.chunk08045))))) (.fork 8389 (.fork 8384 (.fork 8382 (.fork 8381
    (.fork 8052 (.one 8052 Outputs.chunk08052) (.one 8381 Outputs.chunk08381)) (.one 8382 Outputs.chunk08382))
    (.fork 8383 (.one 8383 Outputs.chunk08383) (.one 8384 Outputs.chunk08384))) (.fork 8387 (.fork 8386 (.fork 8385
    (.one 8385 Outputs.chunk08385) (.one 8386 Outputs.chunk08386)) (.one 8387 Outputs.chunk08387)) (.fork 8388
    (.one 8388 Outputs.chunk08388) (.one 8389 Outputs.chunk08389)))) (.fork 8394 (.fork 8392 (.fork 8391 (.fork 8390
    (.one 8390 Outputs.chunk08390) (.one 8391 Outputs.chunk08391)) (.one 8392 Outputs.chunk08392)) (.fork 8393
    (.one 8393 Outputs.chunk08393) (.one 8394 Outputs.chunk08394))) (.fork 8396 (.fork 8395 (.one 8395
    Outputs.chunk08395) (.one 8396 Outputs.chunk08396)) (.fork 8397 (.one 8397 Outputs.chunk08397) (.one 8398
    Outputs.chunk08398)))))))
  cstart := ChunkTree.get (.one 73 CopyStarts.chunk00073)
  copy := ChunkTree.get .none
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 149504 to 149511. -/
theorem rows000 : run test 149504 8 = true := by decide +kernel
/-- Rows 149512 to 149519. -/
theorem rows001 : run test 149512 8 = true := by decide +kernel
/-- Rows 149520 to 149527. -/
theorem rows002 : run test 149520 8 = true := by decide +kernel
/-- Rows 149528 to 149535. -/
theorem rows003 : run test 149528 8 = true := by decide +kernel
/-- Rows 149536 to 149543. -/
theorem rows004 : run test 149536 8 = true := by decide +kernel
/-- Rows 149544 to 149551. -/
theorem rows005 : run test 149544 8 = true := by decide +kernel
/-- Rows 149552 to 149559. -/
theorem rows006 : run test 149552 8 = true := by decide +kernel
/-- Rows 149560 to 149567. -/
theorem rows007 : run test 149560 8 = true := by decide +kernel
/-- Rows 149568 to 149575. -/
theorem rows008 : run test 149568 8 = true := by decide +kernel
/-- Rows 149576 to 149583. -/
theorem rows009 : run test 149576 8 = true := by decide +kernel
/-- Rows 149584 to 149591. -/
theorem rows010 : run test 149584 8 = true := by decide +kernel
/-- Rows 149592 to 149599. -/
theorem rows011 : run test 149592 8 = true := by decide +kernel
/-- Rows 149600 to 149607. -/
theorem rows012 : run test 149600 8 = true := by decide +kernel
/-- Rows 149608 to 149615. -/
theorem rows013 : run test 149608 8 = true := by decide +kernel
/-- Rows 149616 to 149623. -/
theorem rows014 : run test 149616 8 = true := by decide +kernel
/-- Rows 149624 to 149631. -/
theorem rows015 : run test 149624 8 = true := by decide +kernel
/-- Rows 149632 to 149639. -/
theorem rows016 : run test 149632 8 = true := by decide +kernel
/-- Rows 149640 to 149647. -/
theorem rows017 : run test 149640 8 = true := by decide +kernel
/-- Rows 149648 to 149655. -/
theorem rows018 : run test 149648 8 = true := by decide +kernel
/-- Rows 149656 to 149663. -/
theorem rows019 : run test 149656 8 = true := by decide +kernel
/-- Rows 149664 to 149671. -/
theorem rows020 : run test 149664 8 = true := by decide +kernel
/-- Rows 149672 to 149679. -/
theorem rows021 : run test 149672 8 = true := by decide +kernel
/-- Rows 149680 to 149687. -/
theorem rows022 : run test 149680 8 = true := by decide +kernel
/-- Rows 149688 to 149695. -/
theorem rows023 : run test 149688 8 = true := by decide +kernel
/-- Rows 149696 to 149703. -/
theorem rows024 : run test 149696 8 = true := by decide +kernel
/-- Rows 149704 to 149711. -/
theorem rows025 : run test 149704 8 = true := by decide +kernel
/-- Rows 149712 to 149719. -/
theorem rows026 : run test 149712 8 = true := by decide +kernel
/-- Rows 149720 to 149727. -/
theorem rows027 : run test 149720 8 = true := by decide +kernel
/-- Rows 149728 to 149735. -/
theorem rows028 : run test 149728 8 = true := by decide +kernel
/-- Rows 149736 to 149743. -/
theorem rows029 : run test 149736 8 = true := by decide +kernel
/-- Rows 149744 to 149751. -/
theorem rows030 : run test 149744 8 = true := by decide +kernel
/-- Rows 149752 to 149759. -/
theorem rows031 : run test 149752 8 = true := by decide +kernel
/-- Rows 149760 to 149767. -/
theorem rows032 : run test 149760 8 = true := by decide +kernel
/-- Rows 149768 to 149775. -/
theorem rows033 : run test 149768 8 = true := by decide +kernel
/-- Rows 149776 to 149783. -/
theorem rows034 : run test 149776 8 = true := by decide +kernel
/-- Rows 149784 to 149791. -/
theorem rows035 : run test 149784 8 = true := by decide +kernel
/-- Rows 149792 to 149799. -/
theorem rows036 : run test 149792 8 = true := by decide +kernel
/-- Rows 149800 to 149807. -/
theorem rows037 : run test 149800 8 = true := by decide +kernel
/-- Rows 149808 to 149815. -/
theorem rows038 : run test 149808 8 = true := by decide +kernel
/-- Rows 149816 to 149823. -/
theorem rows039 : run test 149816 8 = true := by decide +kernel
/-- Rows 149824 to 149831. -/
theorem rows040 : run test 149824 8 = true := by decide +kernel
/-- Rows 149832 to 149839. -/
theorem rows041 : run test 149832 8 = true := by decide +kernel
/-- Rows 149840 to 149847. -/
theorem rows042 : run test 149840 8 = true := by decide +kernel
/-- Rows 149848 to 149855. -/
theorem rows043 : run test 149848 8 = true := by decide +kernel
/-- Rows 149856 to 149863. -/
theorem rows044 : run test 149856 8 = true := by decide +kernel
/-- Rows 149864 to 149871. -/
theorem rows045 : run test 149864 8 = true := by decide +kernel
/-- Rows 149872 to 149879. -/
theorem rows046 : run test 149872 8 = true := by decide +kernel
/-- Rows 149880 to 149887. -/
theorem rows047 : run test 149880 8 = true := by decide +kernel
/-- Rows 149888 to 149895. -/
theorem rows048 : run test 149888 8 = true := by decide +kernel
/-- Rows 149896 to 149903. -/
theorem rows049 : run test 149896 8 = true := by decide +kernel
/-- Rows 149904 to 149911. -/
theorem rows050 : run test 149904 8 = true := by decide +kernel
/-- Rows 149912 to 149919. -/
theorem rows051 : run test 149912 8 = true := by decide +kernel
/-- Rows 149920 to 149927. -/
theorem rows052 : run test 149920 8 = true := by decide +kernel
/-- Rows 149928 to 149935. -/
theorem rows053 : run test 149928 8 = true := by decide +kernel
/-- Rows 149936 to 149943. -/
theorem rows054 : run test 149936 8 = true := by decide +kernel
/-- Rows 149944 to 149951. -/
theorem rows055 : run test 149944 8 = true := by decide +kernel
/-- Rows 149952 to 149959. -/
theorem rows056 : run test 149952 8 = true := by decide +kernel
/-- Rows 149960 to 149967. -/
theorem rows057 : run test 149960 8 = true := by decide +kernel
/-- Rows 149968 to 149975. -/
theorem rows058 : run test 149968 8 = true := by decide +kernel
/-- Rows 149976 to 149983. -/
theorem rows059 : run test 149976 8 = true := by decide +kernel
/-- Rows 149984 to 149991. -/
theorem rows060 : run test 149984 8 = true := by decide +kernel
/-- Rows 149992 to 149999. -/
theorem rows061 : run test 149992 8 = true := by decide +kernel
/-- Rows 150000 to 150007. -/
theorem rows062 : run test 150000 8 = true := by decide +kernel
/-- Rows 150008 to 150015. -/
theorem rows063 : run test 150008 8 = true := by decide +kernel
/-- Rows 150016 to 150023. -/
theorem rows064 : run test 150016 8 = true := by decide +kernel
/-- Rows 150024 to 150031. -/
theorem rows065 : run test 150024 8 = true := by decide +kernel
/-- Rows 150032 to 150039. -/
theorem rows066 : run test 150032 8 = true := by decide +kernel
/-- Rows 150040 to 150047. -/
theorem rows067 : run test 150040 8 = true := by decide +kernel
/-- Rows 150048 to 150055. -/
theorem rows068 : run test 150048 8 = true := by decide +kernel
/-- Rows 150056 to 150063. -/
theorem rows069 : run test 150056 8 = true := by decide +kernel
/-- Rows 150064 to 150071. -/
theorem rows070 : run test 150064 8 = true := by decide +kernel
/-- Rows 150072 to 150079. -/
theorem rows071 : run test 150072 8 = true := by decide +kernel
/-- Rows 150080 to 150087. -/
theorem rows072 : run test 150080 8 = true := by decide +kernel
/-- Rows 150088 to 150095. -/
theorem rows073 : run test 150088 8 = true := by decide +kernel
/-- Rows 150096 to 150103. -/
theorem rows074 : run test 150096 8 = true := by decide +kernel
/-- Rows 150104 to 150111. -/
theorem rows075 : run test 150104 8 = true := by decide +kernel
/-- Rows 150112 to 150119. -/
theorem rows076 : run test 150112 8 = true := by decide +kernel
/-- Rows 150120 to 150127. -/
theorem rows077 : run test 150120 8 = true := by decide +kernel
/-- Rows 150128 to 150135. -/
theorem rows078 : run test 150128 8 = true := by decide +kernel
/-- Rows 150136 to 150143. -/
theorem rows079 : run test 150136 8 = true := by decide +kernel
/-- Rows 150144 to 150151. -/
theorem rows080 : run test 150144 8 = true := by decide +kernel
/-- Rows 150152 to 150159. -/
theorem rows081 : run test 150152 8 = true := by decide +kernel
/-- Rows 150160 to 150167. -/
theorem rows082 : run test 150160 8 = true := by decide +kernel
/-- Rows 150168 to 150175. -/
theorem rows083 : run test 150168 8 = true := by decide +kernel
/-- Rows 150176 to 150183. -/
theorem rows084 : run test 150176 8 = true := by decide +kernel
/-- Rows 150184 to 150191. -/
theorem rows085 : run test 150184 8 = true := by decide +kernel
/-- Rows 150192 to 150199. -/
theorem rows086 : run test 150192 8 = true := by decide +kernel
/-- Rows 150200 to 150207. -/
theorem rows087 : run test 150200 8 = true := by decide +kernel
/-- Rows 150208 to 150215. -/
theorem rows088 : run test 150208 8 = true := by decide +kernel
/-- Rows 150216 to 150223. -/
theorem rows089 : run test 150216 8 = true := by decide +kernel
/-- Rows 150224 to 150231. -/
theorem rows090 : run test 150224 8 = true := by decide +kernel
/-- Rows 150232 to 150239. -/
theorem rows091 : run test 150232 8 = true := by decide +kernel
/-- Rows 150240 to 150247. -/
theorem rows092 : run test 150240 8 = true := by decide +kernel
/-- Rows 150248 to 150255. -/
theorem rows093 : run test 150248 8 = true := by decide +kernel
/-- Rows 150256 to 150263. -/
theorem rows094 : run test 150256 8 = true := by decide +kernel
/-- Rows 150264 to 150271. -/
theorem rows095 : run test 150264 8 = true := by decide +kernel
/-- Rows 150272 to 150279. -/
theorem rows096 : run test 150272 8 = true := by decide +kernel
/-- Rows 150280 to 150287. -/
theorem rows097 : run test 150280 8 = true := by decide +kernel
/-- Rows 150288 to 150295. -/
theorem rows098 : run test 150288 8 = true := by decide +kernel
/-- Rows 150296 to 150303. -/
theorem rows099 : run test 150296 8 = true := by decide +kernel
/-- Rows 150304 to 150311. -/
theorem rows100 : run test 150304 8 = true := by decide +kernel
/-- Rows 150312 to 150319. -/
theorem rows101 : run test 150312 8 = true := by decide +kernel
/-- Rows 150320 to 150327. -/
theorem rows102 : run test 150320 8 = true := by decide +kernel
/-- Rows 150328 to 150335. -/
theorem rows103 : run test 150328 8 = true := by decide +kernel
/-- Rows 150336 to 150343. -/
theorem rows104 : run test 150336 8 = true := by decide +kernel
/-- Rows 150344 to 150351. -/
theorem rows105 : run test 150344 8 = true := by decide +kernel
/-- Rows 150352 to 150359. -/
theorem rows106 : run test 150352 8 = true := by decide +kernel
/-- Rows 150360 to 150367. -/
theorem rows107 : run test 150360 8 = true := by decide +kernel
/-- Rows 150368 to 150375. -/
theorem rows108 : run test 150368 8 = true := by decide +kernel
/-- Rows 150376 to 150383. -/
theorem rows109 : run test 150376 8 = true := by decide +kernel
/-- Rows 150384 to 150391. -/
theorem rows110 : run test 150384 8 = true := by decide +kernel
/-- Rows 150392 to 150399. -/
theorem rows111 : run test 150392 8 = true := by decide +kernel
/-- Rows 150400 to 150407. -/
theorem rows112 : run test 150400 8 = true := by decide +kernel
/-- Rows 150408 to 150415. -/
theorem rows113 : run test 150408 8 = true := by decide +kernel
/-- Rows 150416 to 150423. -/
theorem rows114 : run test 150416 8 = true := by decide +kernel
/-- Rows 150424 to 150431. -/
theorem rows115 : run test 150424 8 = true := by decide +kernel
/-- Rows 150432 to 150439. -/
theorem rows116 : run test 150432 8 = true := by decide +kernel
/-- Rows 150440 to 150447. -/
theorem rows117 : run test 150440 8 = true := by decide +kernel
/-- Rows 150448 to 150455. -/
theorem rows118 : run test 150448 8 = true := by decide +kernel
/-- Rows 150456 to 150463. -/
theorem rows119 : run test 150456 8 = true := by decide +kernel
/-- Rows 150464 to 150471. -/
theorem rows120 : run test 150464 8 = true := by decide +kernel
/-- Rows 150472 to 150479. -/
theorem rows121 : run test 150472 8 = true := by decide +kernel
/-- Rows 150480 to 150487. -/
theorem rows122 : run test 150480 8 = true := by decide +kernel
/-- Rows 150488 to 150495. -/
theorem rows123 : run test 150488 8 = true := by decide +kernel
/-- Rows 150496 to 150503. -/
theorem rows124 : run test 150496 8 = true := by decide +kernel
/-- Rows 150504 to 150511. -/
theorem rows125 : run test 150504 8 = true := by decide +kernel
/-- Rows 150512 to 150519. -/
theorem rows126 : run test 150512 8 = true := by decide +kernel
/-- Rows 150520 to 150527. -/
theorem rows127 : run test 150520 8 = true := by decide +kernel

/-- Rows 149504 to 149631 pass. -/
theorem upto0016 : Upto test 149504 128 :=
  Upto.nil (p := test) (a := 149504) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 149504 to 149759 pass. -/
theorem upto0032 : Upto test 149504 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 149504 to 149887 pass. -/
theorem upto0048 : Upto test 149504 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 149504 to 150015 pass. -/
theorem upto0064 : Upto test 149504 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 149504 to 150143 pass. -/
theorem upto0080 : Upto test 149504 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 149504 to 150271 pass. -/
theorem upto0096 : Upto test 149504 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 149504 to 150399 pass. -/
theorem upto0112 : Upto test 149504 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 149504 to 150527 pass. -/
theorem rows : Upto test 149504 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part146

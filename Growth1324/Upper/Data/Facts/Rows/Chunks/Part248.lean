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
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part087
import Growth1324.Upper.Data.Rows.Outputs.Part088
import Growth1324.Upper.Data.Rows.Outputs.Part090
import Growth1324.Upper.Data.Rows.Outputs.Part091
import Growth1324.Upper.Data.Rows.Outputs.Part133
import Growth1324.Upper.Data.Rows.Outputs.Part134
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part159
import Growth1324.Upper.Data.Rows.Outputs.Part160

/-! Rows 253952 to 254975 of the row test, window 248 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part248` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part248
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[479,480,481,495,498,769,771,772,773,776,914,916,918,980,982,984,991,
    992,993,994,995],[248],[59,60,61,62,96,97,114,122,123,124],[6860,6861,6862,6913,6914,6915,6916,6917,6918,6919,
    6920,7064,7065,7066,7067,7068,7069,7070,7071,7148,10421,10422,10423,10424,10431,10432,10433,10434,10435,10436,
    10437,10444,10445,10446,10447,10448,10449,10450,10451,10480,10481,11888,11889,11890,11900,11901,11902,11903,11912,
    11913,11914,11915,11916,12429,12442,12456,12496,12497,12498,12499,12500,12501,12502,12503,12504,12505,12506,12507,
    12508,12509,12510,12511,12512,12513,12514,12515,12516,12517,12518,12519,12520],[60,61,62,97,114,124],[554,555,556,
    560,740,814,815],[40],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 914 (.fork 769 (.fork 481 (.fork 480 (.fork 479 (.one 479 Edges.chunk00479) (.one 480
    Edges.chunk00480)) (.one 481 Edges.chunk00481)) (.fork 498 (.fork 495 (.one 495 Edges.chunk00495) (.one 498
    Edges.chunk00498)) (.one 769 Edges.chunk00769))) (.fork 773 (.fork 772 (.fork 771 (.one 771 Edges.chunk00771)
    (.one 772 Edges.chunk00772)) (.one 773 Edges.chunk00773)) (.fork 776 (.one 776 Edges.chunk00776) (.one 914
    Edges.chunk00914)))) (.fork 984 (.fork 980 (.fork 918 (.fork 916 (.one 916 Edges.chunk00916) (.one 918
    Edges.chunk00918)) (.one 980 Edges.chunk00980)) (.fork 982 (.one 982 Edges.chunk00982) (.one 984
    Edges.chunk00984))) (.fork 993 (.fork 992 (.fork 991 (.one 991 Edges.chunk00991) (.one 992 Edges.chunk00992))
    (.one 993 Edges.chunk00993)) (.fork 994 (.one 994 Edges.chunk00994) (.one 995 Edges.chunk00995)))))
  gauge := ChunkTree.get (.one 248 Gauges.chunk00248)
  start := ChunkTree.get (.fork 96 (.fork 61 (.fork 60 (.fork 59 (.one 59 OutputStarts.chunk00059) (.one 60
    OutputStarts.chunk00060)) (.one 61 OutputStarts.chunk00061)) (.fork 62 (.one 62 OutputStarts.chunk00062) (.one 96
    OutputStarts.chunk00096))) (.fork 122 (.fork 114 (.fork 97 (.one 97 OutputStarts.chunk00097) (.one 114
    OutputStarts.chunk00114)) (.one 122 OutputStarts.chunk00122)) (.fork 123 (.one 123 OutputStarts.chunk00123)
    (.one 124 OutputStarts.chunk00124))))
  out := ChunkTree.get (.fork 10481 (.fork 10421 (.fork 6920 (.fork 6915 (.fork 6862 (.fork 6861 (.fork 6860
    (.one 6860 Outputs.chunk06860) (.one 6861 Outputs.chunk06861)) (.one 6862 Outputs.chunk06862)) (.fork 6914
    (.fork 6913 (.one 6913 Outputs.chunk06913) (.one 6914 Outputs.chunk06914)) (.one 6915 Outputs.chunk06915)))
    (.fork 6918 (.fork 6917 (.fork 6916 (.one 6916 Outputs.chunk06916) (.one 6917 Outputs.chunk06917)) (.one 6918
    Outputs.chunk06918)) (.fork 6919 (.one 6919 Outputs.chunk06919) (.one 6920 Outputs.chunk06920)))) (.fork 7068
    (.fork 7066 (.fork 7065 (.fork 7064 (.one 7064 Outputs.chunk07064) (.one 7065 Outputs.chunk07065)) (.one 7066
    Outputs.chunk07066)) (.fork 7067 (.one 7067 Outputs.chunk07067) (.one 7068 Outputs.chunk07068))) (.fork 7071
    (.fork 7070 (.fork 7069 (.one 7069 Outputs.chunk07069) (.one 7070 Outputs.chunk07070)) (.one 7071
    Outputs.chunk07071)) (.fork 7148 (.one 7148 Outputs.chunk07148) (.one 10421 Outputs.chunk10421))))) (.fork 10437
    (.fork 10432 (.fork 10424 (.fork 10423 (.fork 10422 (.one 10422 Outputs.chunk10422) (.one 10423
    Outputs.chunk10423)) (.one 10424 Outputs.chunk10424)) (.fork 10431 (.one 10431 Outputs.chunk10431) (.one 10432
    Outputs.chunk10432))) (.fork 10435 (.fork 10434 (.fork 10433 (.one 10433 Outputs.chunk10433) (.one 10434
    Outputs.chunk10434)) (.one 10435 Outputs.chunk10435)) (.fork 10436 (.one 10436 Outputs.chunk10436) (.one 10437
    Outputs.chunk10437)))) (.fork 10448 (.fork 10446 (.fork 10445 (.fork 10444 (.one 10444 Outputs.chunk10444)
    (.one 10445 Outputs.chunk10445)) (.one 10446 Outputs.chunk10446)) (.fork 10447 (.one 10447 Outputs.chunk10447)
    (.one 10448 Outputs.chunk10448))) (.fork 10451 (.fork 10450 (.fork 10449 (.one 10449 Outputs.chunk10449)
    (.one 10450 Outputs.chunk10450)) (.one 10451 Outputs.chunk10451)) (.fork 10480 (.one 10480 Outputs.chunk10480)
    (.one 10481 Outputs.chunk10481)))))) (.fork 12500 (.fork 11914 (.fork 11901 (.fork 11890 (.fork 11889
    (.fork 11888 (.one 11888 Outputs.chunk11888) (.one 11889 Outputs.chunk11889)) (.one 11890 Outputs.chunk11890))
    (.fork 11900 (.one 11900 Outputs.chunk11900) (.one 11901 Outputs.chunk11901))) (.fork 11912 (.fork 11903
    (.fork 11902 (.one 11902 Outputs.chunk11902) (.one 11903 Outputs.chunk11903)) (.one 11912 Outputs.chunk11912))
    (.fork 11913 (.one 11913 Outputs.chunk11913) (.one 11914 Outputs.chunk11914)))) (.fork 12456 (.fork 12429
    (.fork 11916 (.fork 11915 (.one 11915 Outputs.chunk11915) (.one 11916 Outputs.chunk11916)) (.one 12429
    Outputs.chunk12429)) (.fork 12442 (.one 12442 Outputs.chunk12442) (.one 12456 Outputs.chunk12456))) (.fork 12498
    (.fork 12497 (.fork 12496 (.one 12496 Outputs.chunk12496) (.one 12497 Outputs.chunk12497)) (.one 12498
    Outputs.chunk12498)) (.fork 12499 (.one 12499 Outputs.chunk12499) (.one 12500 Outputs.chunk12500)))))
    (.fork 12510 (.fork 12505 (.fork 12503 (.fork 12502 (.fork 12501 (.one 12501 Outputs.chunk12501) (.one 12502
    Outputs.chunk12502)) (.one 12503 Outputs.chunk12503)) (.fork 12504 (.one 12504 Outputs.chunk12504) (.one 12505
    Outputs.chunk12505))) (.fork 12508 (.fork 12507 (.fork 12506 (.one 12506 Outputs.chunk12506) (.one 12507
    Outputs.chunk12507)) (.one 12508 Outputs.chunk12508)) (.fork 12509 (.one 12509 Outputs.chunk12509) (.one 12510
    Outputs.chunk12510)))) (.fork 12515 (.fork 12513 (.fork 12512 (.fork 12511 (.one 12511 Outputs.chunk12511)
    (.one 12512 Outputs.chunk12512)) (.one 12513 Outputs.chunk12513)) (.fork 12514 (.one 12514 Outputs.chunk12514)
    (.one 12515 Outputs.chunk12515))) (.fork 12518 (.fork 12517 (.fork 12516 (.one 12516 Outputs.chunk12516)
    (.one 12517 Outputs.chunk12517)) (.one 12518 Outputs.chunk12518)) (.fork 12519 (.one 12519 Outputs.chunk12519)
    (.one 12520 Outputs.chunk12520)))))))
  cstart := ChunkTree.get (.fork 62 (.fork 61 (.fork 60 (.one 60 CopyStarts.chunk00060) (.one 61
    CopyStarts.chunk00061)) (.one 62 CopyStarts.chunk00062)) (.fork 114 (.fork 97 (.one 97 CopyStarts.chunk00097)
    (.one 114 CopyStarts.chunk00114)) (.one 124 CopyStarts.chunk00124)))
  copy := ChunkTree.get (.fork 560 (.fork 555 (.fork 554 (.one 554 Copies.chunk00554) (.one 555 Copies.chunk00555))
    (.fork 556 (.one 556 Copies.chunk00556) (.one 560 Copies.chunk00560))) (.fork 814 (.fork 740 (.one 740
    Copies.chunk00740) (.one 814 Copies.chunk00814)) (.one 815 Copies.chunk00815)))
  label := ChunkTree.get (.one 40 Labels.chunk00040)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 253952 to 253959. -/
theorem rows000 : run test 253952 8 = true := by decide +kernel
/-- Rows 253960 to 253967. -/
theorem rows001 : run test 253960 8 = true := by decide +kernel
/-- Rows 253968 to 253975. -/
theorem rows002 : run test 253968 8 = true := by decide +kernel
/-- Rows 253976 to 253983. -/
theorem rows003 : run test 253976 8 = true := by decide +kernel
/-- Rows 253984 to 253991. -/
theorem rows004 : run test 253984 8 = true := by decide +kernel
/-- Rows 253992 to 253999. -/
theorem rows005 : run test 253992 8 = true := by decide +kernel
/-- Rows 254000 to 254007. -/
theorem rows006 : run test 254000 8 = true := by decide +kernel
/-- Rows 254008 to 254015. -/
theorem rows007 : run test 254008 8 = true := by decide +kernel
/-- Rows 254016 to 254023. -/
theorem rows008 : run test 254016 8 = true := by decide +kernel
/-- Rows 254024 to 254031. -/
theorem rows009 : run test 254024 8 = true := by decide +kernel
/-- Rows 254032 to 254039. -/
theorem rows010 : run test 254032 8 = true := by decide +kernel
/-- Rows 254040 to 254047. -/
theorem rows011 : run test 254040 8 = true := by decide +kernel
/-- Rows 254048 to 254055. -/
theorem rows012 : run test 254048 8 = true := by decide +kernel
/-- Rows 254056 to 254063. -/
theorem rows013 : run test 254056 8 = true := by decide +kernel
/-- Rows 254064 to 254071. -/
theorem rows014 : run test 254064 8 = true := by decide +kernel
/-- Rows 254072 to 254079. -/
theorem rows015 : run test 254072 8 = true := by decide +kernel
/-- Rows 254080 to 254087. -/
theorem rows016 : run test 254080 8 = true := by decide +kernel
/-- Rows 254088 to 254095. -/
theorem rows017 : run test 254088 8 = true := by decide +kernel
/-- Rows 254096 to 254103. -/
theorem rows018 : run test 254096 8 = true := by decide +kernel
/-- Rows 254104 to 254111. -/
theorem rows019 : run test 254104 8 = true := by decide +kernel
/-- Rows 254112 to 254119. -/
theorem rows020 : run test 254112 8 = true := by decide +kernel
/-- Rows 254120 to 254127. -/
theorem rows021 : run test 254120 8 = true := by decide +kernel
/-- Rows 254128 to 254135. -/
theorem rows022 : run test 254128 8 = true := by decide +kernel
/-- Rows 254136 to 254143. -/
theorem rows023 : run test 254136 8 = true := by decide +kernel
/-- Rows 254144 to 254151. -/
theorem rows024 : run test 254144 8 = true := by decide +kernel
/-- Rows 254152 to 254159. -/
theorem rows025 : run test 254152 8 = true := by decide +kernel
/-- Rows 254160 to 254167. -/
theorem rows026 : run test 254160 8 = true := by decide +kernel
/-- Rows 254168 to 254175. -/
theorem rows027 : run test 254168 8 = true := by decide +kernel
/-- Rows 254176 to 254183. -/
theorem rows028 : run test 254176 8 = true := by decide +kernel
/-- Rows 254184 to 254191. -/
theorem rows029 : run test 254184 8 = true := by decide +kernel
/-- Rows 254192 to 254199. -/
theorem rows030 : run test 254192 8 = true := by decide +kernel
/-- Rows 254200 to 254207. -/
theorem rows031 : run test 254200 8 = true := by decide +kernel
/-- Rows 254208 to 254215. -/
theorem rows032 : run test 254208 8 = true := by decide +kernel
/-- Rows 254216 to 254223. -/
theorem rows033 : run test 254216 8 = true := by decide +kernel
/-- Rows 254224 to 254231. -/
theorem rows034 : run test 254224 8 = true := by decide +kernel
/-- Rows 254232 to 254239. -/
theorem rows035 : run test 254232 8 = true := by decide +kernel
/-- Rows 254240 to 254247. -/
theorem rows036 : run test 254240 8 = true := by decide +kernel
/-- Rows 254248 to 254255. -/
theorem rows037 : run test 254248 8 = true := by decide +kernel
/-- Rows 254256 to 254263. -/
theorem rows038 : run test 254256 8 = true := by decide +kernel
/-- Rows 254264 to 254271. -/
theorem rows039 : run test 254264 8 = true := by decide +kernel
/-- Rows 254272 to 254279. -/
theorem rows040 : run test 254272 8 = true := by decide +kernel
/-- Rows 254280 to 254287. -/
theorem rows041 : run test 254280 8 = true := by decide +kernel
/-- Rows 254288 to 254295. -/
theorem rows042 : run test 254288 8 = true := by decide +kernel
/-- Rows 254296 to 254303. -/
theorem rows043 : run test 254296 8 = true := by decide +kernel
/-- Rows 254304 to 254311. -/
theorem rows044 : run test 254304 8 = true := by decide +kernel
/-- Rows 254312 to 254319. -/
theorem rows045 : run test 254312 8 = true := by decide +kernel
/-- Rows 254320 to 254327. -/
theorem rows046 : run test 254320 8 = true := by decide +kernel
/-- Rows 254328 to 254335. -/
theorem rows047 : run test 254328 8 = true := by decide +kernel
/-- Rows 254336 to 254343. -/
theorem rows048 : run test 254336 8 = true := by decide +kernel
/-- Rows 254344 to 254351. -/
theorem rows049 : run test 254344 8 = true := by decide +kernel
/-- Rows 254352 to 254359. -/
theorem rows050 : run test 254352 8 = true := by decide +kernel
/-- Rows 254360 to 254367. -/
theorem rows051 : run test 254360 8 = true := by decide +kernel
/-- Rows 254368 to 254375. -/
theorem rows052 : run test 254368 8 = true := by decide +kernel
/-- Rows 254376 to 254383. -/
theorem rows053 : run test 254376 8 = true := by decide +kernel
/-- Rows 254384 to 254391. -/
theorem rows054 : run test 254384 8 = true := by decide +kernel
/-- Rows 254392 to 254399. -/
theorem rows055 : run test 254392 8 = true := by decide +kernel
/-- Rows 254400 to 254407. -/
theorem rows056 : run test 254400 8 = true := by decide +kernel
/-- Rows 254408 to 254415. -/
theorem rows057 : run test 254408 8 = true := by decide +kernel
/-- Rows 254416 to 254423. -/
theorem rows058 : run test 254416 8 = true := by decide +kernel
/-- Rows 254424 to 254431. -/
theorem rows059 : run test 254424 8 = true := by decide +kernel
/-- Rows 254432 to 254439. -/
theorem rows060 : run test 254432 8 = true := by decide +kernel
/-- Rows 254440 to 254447. -/
theorem rows061 : run test 254440 8 = true := by decide +kernel
/-- Rows 254448 to 254455. -/
theorem rows062 : run test 254448 8 = true := by decide +kernel
/-- Rows 254456 to 254463. -/
theorem rows063 : run test 254456 8 = true := by decide +kernel
/-- Rows 254464 to 254471. -/
theorem rows064 : run test 254464 8 = true := by decide +kernel
/-- Rows 254472 to 254479. -/
theorem rows065 : run test 254472 8 = true := by decide +kernel
/-- Rows 254480 to 254487. -/
theorem rows066 : run test 254480 8 = true := by decide +kernel
/-- Rows 254488 to 254495. -/
theorem rows067 : run test 254488 8 = true := by decide +kernel
/-- Rows 254496 to 254503. -/
theorem rows068 : run test 254496 8 = true := by decide +kernel
/-- Rows 254504 to 254511. -/
theorem rows069 : run test 254504 8 = true := by decide +kernel
/-- Rows 254512 to 254519. -/
theorem rows070 : run test 254512 8 = true := by decide +kernel
/-- Rows 254520 to 254527. -/
theorem rows071 : run test 254520 8 = true := by decide +kernel
/-- Rows 254528 to 254535. -/
theorem rows072 : run test 254528 8 = true := by decide +kernel
/-- Rows 254536 to 254543. -/
theorem rows073 : run test 254536 8 = true := by decide +kernel
/-- Rows 254544 to 254551. -/
theorem rows074 : run test 254544 8 = true := by decide +kernel
/-- Rows 254552 to 254559. -/
theorem rows075 : run test 254552 8 = true := by decide +kernel
/-- Rows 254560 to 254567. -/
theorem rows076 : run test 254560 8 = true := by decide +kernel
/-- Rows 254568 to 254575. -/
theorem rows077 : run test 254568 8 = true := by decide +kernel
/-- Rows 254576 to 254583. -/
theorem rows078 : run test 254576 8 = true := by decide +kernel
/-- Rows 254584 to 254591. -/
theorem rows079 : run test 254584 8 = true := by decide +kernel
/-- Rows 254592 to 254599. -/
theorem rows080 : run test 254592 8 = true := by decide +kernel
/-- Rows 254600 to 254607. -/
theorem rows081 : run test 254600 8 = true := by decide +kernel
/-- Rows 254608 to 254615. -/
theorem rows082 : run test 254608 8 = true := by decide +kernel
/-- Rows 254616 to 254623. -/
theorem rows083 : run test 254616 8 = true := by decide +kernel
/-- Rows 254624 to 254631. -/
theorem rows084 : run test 254624 8 = true := by decide +kernel
/-- Rows 254632 to 254639. -/
theorem rows085 : run test 254632 8 = true := by decide +kernel
/-- Rows 254640 to 254647. -/
theorem rows086 : run test 254640 8 = true := by decide +kernel
/-- Rows 254648 to 254655. -/
theorem rows087 : run test 254648 8 = true := by decide +kernel
/-- Rows 254656 to 254663. -/
theorem rows088 : run test 254656 8 = true := by decide +kernel
/-- Rows 254664 to 254671. -/
theorem rows089 : run test 254664 8 = true := by decide +kernel
/-- Rows 254672 to 254679. -/
theorem rows090 : run test 254672 8 = true := by decide +kernel
/-- Rows 254680 to 254687. -/
theorem rows091 : run test 254680 8 = true := by decide +kernel
/-- Rows 254688 to 254695. -/
theorem rows092 : run test 254688 8 = true := by decide +kernel
/-- Rows 254696 to 254703. -/
theorem rows093 : run test 254696 8 = true := by decide +kernel
/-- Rows 254704 to 254711. -/
theorem rows094 : run test 254704 8 = true := by decide +kernel
/-- Rows 254712 to 254719. -/
theorem rows095 : run test 254712 8 = true := by decide +kernel
/-- Rows 254720 to 254727. -/
theorem rows096 : run test 254720 8 = true := by decide +kernel
/-- Rows 254728 to 254735. -/
theorem rows097 : run test 254728 8 = true := by decide +kernel
/-- Rows 254736 to 254743. -/
theorem rows098 : run test 254736 8 = true := by decide +kernel
/-- Rows 254744 to 254751. -/
theorem rows099 : run test 254744 8 = true := by decide +kernel
/-- Rows 254752 to 254759. -/
theorem rows100 : run test 254752 8 = true := by decide +kernel
/-- Rows 254760 to 254767. -/
theorem rows101 : run test 254760 8 = true := by decide +kernel
/-- Rows 254768 to 254775. -/
theorem rows102 : run test 254768 8 = true := by decide +kernel
/-- Rows 254776 to 254783. -/
theorem rows103 : run test 254776 8 = true := by decide +kernel
/-- Rows 254784 to 254791. -/
theorem rows104 : run test 254784 8 = true := by decide +kernel
/-- Rows 254792 to 254799. -/
theorem rows105 : run test 254792 8 = true := by decide +kernel
/-- Rows 254800 to 254807. -/
theorem rows106 : run test 254800 8 = true := by decide +kernel
/-- Rows 254808 to 254815. -/
theorem rows107 : run test 254808 8 = true := by decide +kernel
/-- Rows 254816 to 254823. -/
theorem rows108 : run test 254816 8 = true := by decide +kernel
/-- Rows 254824 to 254831. -/
theorem rows109 : run test 254824 8 = true := by decide +kernel
/-- Rows 254832 to 254839. -/
theorem rows110 : run test 254832 8 = true := by decide +kernel
/-- Rows 254840 to 254847. -/
theorem rows111 : run test 254840 8 = true := by decide +kernel
/-- Rows 254848 to 254855. -/
theorem rows112 : run test 254848 8 = true := by decide +kernel
/-- Rows 254856 to 254863. -/
theorem rows113 : run test 254856 8 = true := by decide +kernel
/-- Rows 254864 to 254871. -/
theorem rows114 : run test 254864 8 = true := by decide +kernel
/-- Rows 254872 to 254879. -/
theorem rows115 : run test 254872 8 = true := by decide +kernel
/-- Rows 254880 to 254887. -/
theorem rows116 : run test 254880 8 = true := by decide +kernel
/-- Rows 254888 to 254895. -/
theorem rows117 : run test 254888 8 = true := by decide +kernel
/-- Rows 254896 to 254903. -/
theorem rows118 : run test 254896 8 = true := by decide +kernel
/-- Rows 254904 to 254911. -/
theorem rows119 : run test 254904 8 = true := by decide +kernel
/-- Rows 254912 to 254919. -/
theorem rows120 : run test 254912 8 = true := by decide +kernel
/-- Rows 254920 to 254927. -/
theorem rows121 : run test 254920 8 = true := by decide +kernel
/-- Rows 254928 to 254935. -/
theorem rows122 : run test 254928 8 = true := by decide +kernel
/-- Rows 254936 to 254943. -/
theorem rows123 : run test 254936 8 = true := by decide +kernel
/-- Rows 254944 to 254951. -/
theorem rows124 : run test 254944 8 = true := by decide +kernel
/-- Rows 254952 to 254959. -/
theorem rows125 : run test 254952 8 = true := by decide +kernel
/-- Rows 254960 to 254967. -/
theorem rows126 : run test 254960 8 = true := by decide +kernel
/-- Rows 254968 to 254975. -/
theorem rows127 : run test 254968 8 = true := by decide +kernel

/-- Rows 253952 to 254079 pass. -/
theorem upto0016 : Upto test 253952 128 :=
  Upto.nil (p := test) (a := 253952) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 253952 to 254207 pass. -/
theorem upto0032 : Upto test 253952 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 253952 to 254335 pass. -/
theorem upto0048 : Upto test 253952 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 253952 to 254463 pass. -/
theorem upto0064 : Upto test 253952 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 253952 to 254591 pass. -/
theorem upto0080 : Upto test 253952 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 253952 to 254719 pass. -/
theorem upto0096 : Upto test 253952 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 253952 to 254847 pass. -/
theorem upto0112 : Upto test 253952 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 253952 to 254975 pass. -/
theorem rows : Upto test 253952 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part248

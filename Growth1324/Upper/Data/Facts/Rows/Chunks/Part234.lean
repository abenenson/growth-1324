import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Blocks.Part010
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part075
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part155

/-! Rows 239616 to 240639 of the row test, window 234 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part234` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part234
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[424,425,742,743,922,923,935,936,937,938,939],[234],[53,92,115,116,
    117],[5905,5906,5907,5908,5909,5910,5911,5913,5914,5915,5916,5917,5918,5919,5920,5923,5924,5925,10096,10097,10098,
    10099,10100,10101,10102,10103,10104,10105,10106,10107,10108,10109,10110,10111,10112,10113,10114,11948,11949,11950,
    11951,11952,11953,11954,11955,11956,11957,11958,11959,11960,11961,11962,11964,11966,12102,12103,12104,12105,12106,
    12107,12108,12109,12110,12111,12112,12113,12114,12115,12116,12117,12118,12119,12120,12121,12122,12123,12124,12125,
    12126,12127,12128,12129,12130,12131],[53,92,115,117],[506,507,508,717,718,819],[39],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 923 (.fork 742 (.fork 425 (.fork 424 (.one 424 Edges.chunk00424) (.one 425
    Edges.chunk00425)) (.one 742 Edges.chunk00742)) (.fork 922 (.fork 743 (.one 743 Edges.chunk00743) (.one 922
    Edges.chunk00922)) (.one 923 Edges.chunk00923))) (.fork 937 (.fork 936 (.fork 935 (.one 935 Edges.chunk00935)
    (.one 936 Edges.chunk00936)) (.one 937 Edges.chunk00937)) (.fork 938 (.one 938 Edges.chunk00938) (.one 939
    Edges.chunk00939))))
  gauge := ChunkTree.get (.one 234 Gauges.chunk00234)
  start := ChunkTree.get (.fork 115 (.fork 92 (.fork 53 (.one 53 OutputStarts.chunk00053) (.one 92
    OutputStarts.chunk00092)) (.one 115 OutputStarts.chunk00115)) (.fork 116 (.one 116 OutputStarts.chunk00116)
    (.one 117 OutputStarts.chunk00117)))
  out := ChunkTree.get (.fork 11952 (.fork 10098 (.fork 5916 (.fork 5910 (.fork 5907 (.fork 5906 (.fork 5905
    (.one 5905 Outputs.chunk05905) (.one 5906 Outputs.chunk05906)) (.one 5907 Outputs.chunk05907)) (.fork 5909
    (.fork 5908 (.one 5908 Outputs.chunk05908) (.one 5909 Outputs.chunk05909)) (.one 5910 Outputs.chunk05910)))
    (.fork 5914 (.fork 5913 (.fork 5911 (.one 5911 Outputs.chunk05911) (.one 5913 Outputs.chunk05913)) (.one 5914
    Outputs.chunk05914)) (.fork 5915 (.one 5915 Outputs.chunk05915) (.one 5916 Outputs.chunk05916)))) (.fork 5923
    (.fork 5919 (.fork 5918 (.fork 5917 (.one 5917 Outputs.chunk05917) (.one 5918 Outputs.chunk05918)) (.one 5919
    Outputs.chunk05919)) (.fork 5920 (.one 5920 Outputs.chunk05920) (.one 5923 Outputs.chunk05923))) (.fork 10096
    (.fork 5925 (.fork 5924 (.one 5924 Outputs.chunk05924) (.one 5925 Outputs.chunk05925)) (.one 10096
    Outputs.chunk10096)) (.fork 10097 (.one 10097 Outputs.chunk10097) (.one 10098 Outputs.chunk10098)))))
    (.fork 10109 (.fork 10104 (.fork 10101 (.fork 10100 (.fork 10099 (.one 10099 Outputs.chunk10099) (.one 10100
    Outputs.chunk10100)) (.one 10101 Outputs.chunk10101)) (.fork 10103 (.fork 10102 (.one 10102 Outputs.chunk10102)
    (.one 10103 Outputs.chunk10103)) (.one 10104 Outputs.chunk10104))) (.fork 10107 (.fork 10106 (.fork 10105
    (.one 10105 Outputs.chunk10105) (.one 10106 Outputs.chunk10106)) (.one 10107 Outputs.chunk10107)) (.fork 10108
    (.one 10108 Outputs.chunk10108) (.one 10109 Outputs.chunk10109)))) (.fork 10114 (.fork 10112 (.fork 10111
    (.fork 10110 (.one 10110 Outputs.chunk10110) (.one 10111 Outputs.chunk10111)) (.one 10112 Outputs.chunk10112))
    (.fork 10113 (.one 10113 Outputs.chunk10113) (.one 10114 Outputs.chunk10114))) (.fork 11950 (.fork 11949
    (.fork 11948 (.one 11948 Outputs.chunk11948) (.one 11949 Outputs.chunk11949)) (.one 11950 Outputs.chunk11950))
    (.fork 11951 (.one 11951 Outputs.chunk11951) (.one 11952 Outputs.chunk11952)))))) (.fork 12110 (.fork 11964
    (.fork 11958 (.fork 11955 (.fork 11954 (.fork 11953 (.one 11953 Outputs.chunk11953) (.one 11954
    Outputs.chunk11954)) (.one 11955 Outputs.chunk11955)) (.fork 11957 (.fork 11956 (.one 11956 Outputs.chunk11956)
    (.one 11957 Outputs.chunk11957)) (.one 11958 Outputs.chunk11958))) (.fork 11961 (.fork 11960 (.fork 11959
    (.one 11959 Outputs.chunk11959) (.one 11960 Outputs.chunk11960)) (.one 11961 Outputs.chunk11961)) (.fork 11962
    (.one 11962 Outputs.chunk11962) (.one 11964 Outputs.chunk11964)))) (.fork 12105 (.fork 12103 (.fork 12102
    (.fork 11966 (.one 11966 Outputs.chunk11966) (.one 12102 Outputs.chunk12102)) (.one 12103 Outputs.chunk12103))
    (.fork 12104 (.one 12104 Outputs.chunk12104) (.one 12105 Outputs.chunk12105))) (.fork 12108 (.fork 12107
    (.fork 12106 (.one 12106 Outputs.chunk12106) (.one 12107 Outputs.chunk12107)) (.one 12108 Outputs.chunk12108))
    (.fork 12109 (.one 12109 Outputs.chunk12109) (.one 12110 Outputs.chunk12110))))) (.fork 12121 (.fork 12116
    (.fork 12113 (.fork 12112 (.fork 12111 (.one 12111 Outputs.chunk12111) (.one 12112 Outputs.chunk12112))
    (.one 12113 Outputs.chunk12113)) (.fork 12115 (.fork 12114 (.one 12114 Outputs.chunk12114) (.one 12115
    Outputs.chunk12115)) (.one 12116 Outputs.chunk12116))) (.fork 12119 (.fork 12118 (.fork 12117 (.one 12117
    Outputs.chunk12117) (.one 12118 Outputs.chunk12118)) (.one 12119 Outputs.chunk12119)) (.fork 12120 (.one 12120
    Outputs.chunk12120) (.one 12121 Outputs.chunk12121)))) (.fork 12126 (.fork 12124 (.fork 12123 (.fork 12122
    (.one 12122 Outputs.chunk12122) (.one 12123 Outputs.chunk12123)) (.one 12124 Outputs.chunk12124)) (.fork 12125
    (.one 12125 Outputs.chunk12125) (.one 12126 Outputs.chunk12126))) (.fork 12129 (.fork 12128 (.fork 12127
    (.one 12127 Outputs.chunk12127) (.one 12128 Outputs.chunk12128)) (.one 12129 Outputs.chunk12129)) (.fork 12130
    (.one 12130 Outputs.chunk12130) (.one 12131 Outputs.chunk12131)))))))
  cstart := ChunkTree.get (.fork 92 (.fork 53 (.one 53 CopyStarts.chunk00053) (.one 92 CopyStarts.chunk00092))
    (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 117 CopyStarts.chunk00117)))
  copy := ChunkTree.get (.fork 508 (.fork 507 (.fork 506 (.one 506 Copies.chunk00506) (.one 507 Copies.chunk00507))
    (.one 508 Copies.chunk00508)) (.fork 718 (.fork 717 (.one 717 Copies.chunk00717) (.one 718 Copies.chunk00718))
    (.one 819 Copies.chunk00819)))
  label := ChunkTree.get (.one 39 Labels.chunk00039)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 239616 to 239623. -/
theorem rows000 : run test 239616 8 = true := by decide +kernel
/-- Rows 239624 to 239631. -/
theorem rows001 : run test 239624 8 = true := by decide +kernel
/-- Rows 239632 to 239639. -/
theorem rows002 : run test 239632 8 = true := by decide +kernel
/-- Rows 239640 to 239647. -/
theorem rows003 : run test 239640 8 = true := by decide +kernel
/-- Rows 239648 to 239655. -/
theorem rows004 : run test 239648 8 = true := by decide +kernel
/-- Rows 239656 to 239663. -/
theorem rows005 : run test 239656 8 = true := by decide +kernel
/-- Rows 239664 to 239671. -/
theorem rows006 : run test 239664 8 = true := by decide +kernel
/-- Rows 239672 to 239679. -/
theorem rows007 : run test 239672 8 = true := by decide +kernel
/-- Rows 239680 to 239687. -/
theorem rows008 : run test 239680 8 = true := by decide +kernel
/-- Rows 239688 to 239695. -/
theorem rows009 : run test 239688 8 = true := by decide +kernel
/-- Rows 239696 to 239703. -/
theorem rows010 : run test 239696 8 = true := by decide +kernel
/-- Rows 239704 to 239711. -/
theorem rows011 : run test 239704 8 = true := by decide +kernel
/-- Rows 239712 to 239719. -/
theorem rows012 : run test 239712 8 = true := by decide +kernel
/-- Rows 239720 to 239727. -/
theorem rows013 : run test 239720 8 = true := by decide +kernel
/-- Rows 239728 to 239735. -/
theorem rows014 : run test 239728 8 = true := by decide +kernel
/-- Rows 239736 to 239743. -/
theorem rows015 : run test 239736 8 = true := by decide +kernel
/-- Rows 239744 to 239751. -/
theorem rows016 : run test 239744 8 = true := by decide +kernel
/-- Rows 239752 to 239759. -/
theorem rows017 : run test 239752 8 = true := by decide +kernel
/-- Rows 239760 to 239767. -/
theorem rows018 : run test 239760 8 = true := by decide +kernel
/-- Rows 239768 to 239775. -/
theorem rows019 : run test 239768 8 = true := by decide +kernel
/-- Rows 239776 to 239783. -/
theorem rows020 : run test 239776 8 = true := by decide +kernel
/-- Rows 239784 to 239791. -/
theorem rows021 : run test 239784 8 = true := by decide +kernel
/-- Rows 239792 to 239799. -/
theorem rows022 : run test 239792 8 = true := by decide +kernel
/-- Rows 239800 to 239807. -/
theorem rows023 : run test 239800 8 = true := by decide +kernel
/-- Rows 239808 to 239815. -/
theorem rows024 : run test 239808 8 = true := by decide +kernel
/-- Rows 239816 to 239823. -/
theorem rows025 : run test 239816 8 = true := by decide +kernel
/-- Rows 239824 to 239831. -/
theorem rows026 : run test 239824 8 = true := by decide +kernel
/-- Rows 239832 to 239839. -/
theorem rows027 : run test 239832 8 = true := by decide +kernel
/-- Rows 239840 to 239847. -/
theorem rows028 : run test 239840 8 = true := by decide +kernel
/-- Rows 239848 to 239855. -/
theorem rows029 : run test 239848 8 = true := by decide +kernel
/-- Rows 239856 to 239863. -/
theorem rows030 : run test 239856 8 = true := by decide +kernel
/-- Rows 239864 to 239871. -/
theorem rows031 : run test 239864 8 = true := by decide +kernel
/-- Rows 239872 to 239879. -/
theorem rows032 : run test 239872 8 = true := by decide +kernel
/-- Rows 239880 to 239887. -/
theorem rows033 : run test 239880 8 = true := by decide +kernel
/-- Rows 239888 to 239895. -/
theorem rows034 : run test 239888 8 = true := by decide +kernel
/-- Rows 239896 to 239903. -/
theorem rows035 : run test 239896 8 = true := by decide +kernel
/-- Rows 239904 to 239911. -/
theorem rows036 : run test 239904 8 = true := by decide +kernel
/-- Rows 239912 to 239919. -/
theorem rows037 : run test 239912 8 = true := by decide +kernel
/-- Rows 239920 to 239927. -/
theorem rows038 : run test 239920 8 = true := by decide +kernel
/-- Rows 239928 to 239935. -/
theorem rows039 : run test 239928 8 = true := by decide +kernel
/-- Rows 239936 to 239943. -/
theorem rows040 : run test 239936 8 = true := by decide +kernel
/-- Rows 239944 to 239951. -/
theorem rows041 : run test 239944 8 = true := by decide +kernel
/-- Rows 239952 to 239959. -/
theorem rows042 : run test 239952 8 = true := by decide +kernel
/-- Rows 239960 to 239967. -/
theorem rows043 : run test 239960 8 = true := by decide +kernel
/-- Rows 239968 to 239975. -/
theorem rows044 : run test 239968 8 = true := by decide +kernel
/-- Rows 239976 to 239983. -/
theorem rows045 : run test 239976 8 = true := by decide +kernel
/-- Rows 239984 to 239991. -/
theorem rows046 : run test 239984 8 = true := by decide +kernel
/-- Rows 239992 to 239999. -/
theorem rows047 : run test 239992 8 = true := by decide +kernel
/-- Rows 240000 to 240007. -/
theorem rows048 : run test 240000 8 = true := by decide +kernel
/-- Rows 240008 to 240015. -/
theorem rows049 : run test 240008 8 = true := by decide +kernel
/-- Rows 240016 to 240023. -/
theorem rows050 : run test 240016 8 = true := by decide +kernel
/-- Rows 240024 to 240031. -/
theorem rows051 : run test 240024 8 = true := by decide +kernel
/-- Rows 240032 to 240039. -/
theorem rows052 : run test 240032 8 = true := by decide +kernel
/-- Rows 240040 to 240047. -/
theorem rows053 : run test 240040 8 = true := by decide +kernel
/-- Rows 240048 to 240055. -/
theorem rows054 : run test 240048 8 = true := by decide +kernel
/-- Rows 240056 to 240063. -/
theorem rows055 : run test 240056 8 = true := by decide +kernel
/-- Rows 240064 to 240071. -/
theorem rows056 : run test 240064 8 = true := by decide +kernel
/-- Rows 240072 to 240079. -/
theorem rows057 : run test 240072 8 = true := by decide +kernel
/-- Rows 240080 to 240087. -/
theorem rows058 : run test 240080 8 = true := by decide +kernel
/-- Rows 240088 to 240095. -/
theorem rows059 : run test 240088 8 = true := by decide +kernel
/-- Rows 240096 to 240103. -/
theorem rows060 : run test 240096 8 = true := by decide +kernel
/-- Rows 240104 to 240111. -/
theorem rows061 : run test 240104 8 = true := by decide +kernel
/-- Rows 240112 to 240119. -/
theorem rows062 : run test 240112 8 = true := by decide +kernel
/-- Rows 240120 to 240127. -/
theorem rows063 : run test 240120 8 = true := by decide +kernel
/-- Rows 240128 to 240135. -/
theorem rows064 : run test 240128 8 = true := by decide +kernel
/-- Rows 240136 to 240143. -/
theorem rows065 : run test 240136 8 = true := by decide +kernel
/-- Rows 240144 to 240151. -/
theorem rows066 : run test 240144 8 = true := by decide +kernel
/-- Rows 240152 to 240159. -/
theorem rows067 : run test 240152 8 = true := by decide +kernel
/-- Rows 240160 to 240167. -/
theorem rows068 : run test 240160 8 = true := by decide +kernel
/-- Rows 240168 to 240175. -/
theorem rows069 : run test 240168 8 = true := by decide +kernel
/-- Rows 240176 to 240183. -/
theorem rows070 : run test 240176 8 = true := by decide +kernel
/-- Rows 240184 to 240191. -/
theorem rows071 : run test 240184 8 = true := by decide +kernel
/-- Rows 240192 to 240199. -/
theorem rows072 : run test 240192 8 = true := by decide +kernel
/-- Rows 240200 to 240207. -/
theorem rows073 : run test 240200 8 = true := by decide +kernel
/-- Rows 240208 to 240215. -/
theorem rows074 : run test 240208 8 = true := by decide +kernel
/-- Rows 240216 to 240223. -/
theorem rows075 : run test 240216 8 = true := by decide +kernel
/-- Rows 240224 to 240231. -/
theorem rows076 : run test 240224 8 = true := by decide +kernel
/-- Rows 240232 to 240239. -/
theorem rows077 : run test 240232 8 = true := by decide +kernel
/-- Rows 240240 to 240247. -/
theorem rows078 : run test 240240 8 = true := by decide +kernel
/-- Rows 240248 to 240255. -/
theorem rows079 : run test 240248 8 = true := by decide +kernel
/-- Rows 240256 to 240263. -/
theorem rows080 : run test 240256 8 = true := by decide +kernel
/-- Rows 240264 to 240271. -/
theorem rows081 : run test 240264 8 = true := by decide +kernel
/-- Rows 240272 to 240279. -/
theorem rows082 : run test 240272 8 = true := by decide +kernel
/-- Rows 240280 to 240287. -/
theorem rows083 : run test 240280 8 = true := by decide +kernel
/-- Rows 240288 to 240295. -/
theorem rows084 : run test 240288 8 = true := by decide +kernel
/-- Rows 240296 to 240303. -/
theorem rows085 : run test 240296 8 = true := by decide +kernel
/-- Rows 240304 to 240311. -/
theorem rows086 : run test 240304 8 = true := by decide +kernel
/-- Rows 240312 to 240319. -/
theorem rows087 : run test 240312 8 = true := by decide +kernel
/-- Rows 240320 to 240327. -/
theorem rows088 : run test 240320 8 = true := by decide +kernel
/-- Rows 240328 to 240335. -/
theorem rows089 : run test 240328 8 = true := by decide +kernel
/-- Rows 240336 to 240343. -/
theorem rows090 : run test 240336 8 = true := by decide +kernel
/-- Rows 240344 to 240351. -/
theorem rows091 : run test 240344 8 = true := by decide +kernel
/-- Rows 240352 to 240359. -/
theorem rows092 : run test 240352 8 = true := by decide +kernel
/-- Rows 240360 to 240367. -/
theorem rows093 : run test 240360 8 = true := by decide +kernel
/-- Rows 240368 to 240375. -/
theorem rows094 : run test 240368 8 = true := by decide +kernel
/-- Rows 240376 to 240383. -/
theorem rows095 : run test 240376 8 = true := by decide +kernel
/-- Rows 240384 to 240391. -/
theorem rows096 : run test 240384 8 = true := by decide +kernel
/-- Rows 240392 to 240399. -/
theorem rows097 : run test 240392 8 = true := by decide +kernel
/-- Rows 240400 to 240407. -/
theorem rows098 : run test 240400 8 = true := by decide +kernel
/-- Rows 240408 to 240415. -/
theorem rows099 : run test 240408 8 = true := by decide +kernel
/-- Rows 240416 to 240423. -/
theorem rows100 : run test 240416 8 = true := by decide +kernel
/-- Rows 240424 to 240431. -/
theorem rows101 : run test 240424 8 = true := by decide +kernel
/-- Rows 240432 to 240439. -/
theorem rows102 : run test 240432 8 = true := by decide +kernel
/-- Rows 240440 to 240447. -/
theorem rows103 : run test 240440 8 = true := by decide +kernel
/-- Rows 240448 to 240455. -/
theorem rows104 : run test 240448 8 = true := by decide +kernel
/-- Rows 240456 to 240463. -/
theorem rows105 : run test 240456 8 = true := by decide +kernel
/-- Rows 240464 to 240471. -/
theorem rows106 : run test 240464 8 = true := by decide +kernel
/-- Rows 240472 to 240479. -/
theorem rows107 : run test 240472 8 = true := by decide +kernel
/-- Rows 240480 to 240487. -/
theorem rows108 : run test 240480 8 = true := by decide +kernel
/-- Rows 240488 to 240495. -/
theorem rows109 : run test 240488 8 = true := by decide +kernel
/-- Rows 240496 to 240503. -/
theorem rows110 : run test 240496 8 = true := by decide +kernel
/-- Rows 240504 to 240511. -/
theorem rows111 : run test 240504 8 = true := by decide +kernel
/-- Rows 240512 to 240519. -/
theorem rows112 : run test 240512 8 = true := by decide +kernel
/-- Rows 240520 to 240527. -/
theorem rows113 : run test 240520 8 = true := by decide +kernel
/-- Rows 240528 to 240535. -/
theorem rows114 : run test 240528 8 = true := by decide +kernel
/-- Rows 240536 to 240543. -/
theorem rows115 : run test 240536 8 = true := by decide +kernel
/-- Rows 240544 to 240551. -/
theorem rows116 : run test 240544 8 = true := by decide +kernel
/-- Rows 240552 to 240559. -/
theorem rows117 : run test 240552 8 = true := by decide +kernel
/-- Rows 240560 to 240567. -/
theorem rows118 : run test 240560 8 = true := by decide +kernel
/-- Rows 240568 to 240575. -/
theorem rows119 : run test 240568 8 = true := by decide +kernel
/-- Rows 240576 to 240583. -/
theorem rows120 : run test 240576 8 = true := by decide +kernel
/-- Rows 240584 to 240591. -/
theorem rows121 : run test 240584 8 = true := by decide +kernel
/-- Rows 240592 to 240599. -/
theorem rows122 : run test 240592 8 = true := by decide +kernel
/-- Rows 240600 to 240607. -/
theorem rows123 : run test 240600 8 = true := by decide +kernel
/-- Rows 240608 to 240615. -/
theorem rows124 : run test 240608 8 = true := by decide +kernel
/-- Rows 240616 to 240623. -/
theorem rows125 : run test 240616 8 = true := by decide +kernel
/-- Rows 240624 to 240631. -/
theorem rows126 : run test 240624 8 = true := by decide +kernel
/-- Rows 240632 to 240639. -/
theorem rows127 : run test 240632 8 = true := by decide +kernel

/-- Rows 239616 to 239743 pass. -/
theorem upto0016 : Upto test 239616 128 :=
  Upto.nil (p := test) (a := 239616) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 239616 to 239871 pass. -/
theorem upto0032 : Upto test 239616 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 239616 to 239999 pass. -/
theorem upto0048 : Upto test 239616 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 239616 to 240127 pass. -/
theorem upto0064 : Upto test 239616 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 239616 to 240255 pass. -/
theorem upto0080 : Upto test 239616 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 239616 to 240383 pass. -/
theorem upto0096 : Upto test 239616 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 239616 to 240511 pass. -/
theorem upto0112 : Upto test 239616 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 239616 to 240639 pass. -/
theorem rows : Upto test 239616 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part234

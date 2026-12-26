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
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part074
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part129
import Growth1324.Upper.Data.Rows.Outputs.Part153
import Growth1324.Upper.Data.Rows.Outputs.Part154

/-! Rows 237568 to 238591 of the row test, window 232 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part232` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part232
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[417,418,420,738,739,741,925,926,927,928,929,930,931],[232],[52,92,
    115,116],[5765,5766,5767,5768,5769,5770,5771,5772,5773,5774,5775,5776,5777,5778,5779,5780,5781,5842,5843,10045,
    10046,10047,10048,10049,10050,10051,10052,10053,10054,10055,10056,10057,10058,10059,10060,10061,10075,10076,11994,
    11996,11997,11998,11999,12000,12001,12002,12004,12005,12006,12007,12008,12009,12013,12014,12015,12016,12024,12027,
    12028,12029,12030,12031,12032,12033,12034,12035,12036,12037,12038,12039,12040,12041,12042,12043,12044,12045,12046,
    12047,12048,12049,12050,12051,12052,12053,12054,12055,12056,12057,12058,12059,12060,12061,12062,12063,12064,12065,
    12066],[52,92,115,116],[495,496,497,498,499,711,712,713,714,821,822,823],[39],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 925 (.fork 738 (.fork 418 (.fork 417 (.one 417 Edges.chunk00417) (.one 418
    Edges.chunk00418)) (.fork 420 (.one 420 Edges.chunk00420) (.one 738 Edges.chunk00738))) (.fork 741 (.fork 739
    (.one 739 Edges.chunk00739) (.one 741 Edges.chunk00741)) (.one 925 Edges.chunk00925))) (.fork 928 (.fork 927
    (.fork 926 (.one 926 Edges.chunk00926) (.one 927 Edges.chunk00927)) (.one 928 Edges.chunk00928)) (.fork 930
    (.fork 929 (.one 929 Edges.chunk00929) (.one 930 Edges.chunk00930)) (.one 931 Edges.chunk00931))))
  gauge := ChunkTree.get (.one 232 Gauges.chunk00232)
  start := ChunkTree.get (.fork 92 (.fork 52 (.one 52 OutputStarts.chunk00052) (.one 92 OutputStarts.chunk00092))
    (.fork 115 (.one 115 OutputStarts.chunk00115) (.one 116 OutputStarts.chunk00116)))
  out := ChunkTree.get (.fork 12006 (.fork 10050 (.fork 5777 (.fork 5771 (.fork 5768 (.fork 5766 (.fork 5765
    (.one 5765 Outputs.chunk05765) (.one 5766 Outputs.chunk05766)) (.fork 5767 (.one 5767 Outputs.chunk05767)
    (.one 5768 Outputs.chunk05768))) (.fork 5770 (.fork 5769 (.one 5769 Outputs.chunk05769) (.one 5770
    Outputs.chunk05770)) (.one 5771 Outputs.chunk05771))) (.fork 5774 (.fork 5773 (.fork 5772 (.one 5772
    Outputs.chunk05772) (.one 5773 Outputs.chunk05773)) (.one 5774 Outputs.chunk05774)) (.fork 5776 (.fork 5775
    (.one 5775 Outputs.chunk05775) (.one 5776 Outputs.chunk05776)) (.one 5777 Outputs.chunk05777)))) (.fork 5843
    (.fork 5780 (.fork 5779 (.fork 5778 (.one 5778 Outputs.chunk05778) (.one 5779 Outputs.chunk05779)) (.one 5780
    Outputs.chunk05780)) (.fork 5842 (.fork 5781 (.one 5781 Outputs.chunk05781) (.one 5842 Outputs.chunk05842))
    (.one 5843 Outputs.chunk05843))) (.fork 10047 (.fork 10046 (.fork 10045 (.one 10045 Outputs.chunk10045)
    (.one 10046 Outputs.chunk10046)) (.one 10047 Outputs.chunk10047)) (.fork 10049 (.fork 10048 (.one 10048
    Outputs.chunk10048) (.one 10049 Outputs.chunk10049)) (.one 10050 Outputs.chunk10050))))) (.fork 10075
    (.fork 10056 (.fork 10053 (.fork 10052 (.fork 10051 (.one 10051 Outputs.chunk10051) (.one 10052
    Outputs.chunk10052)) (.one 10053 Outputs.chunk10053)) (.fork 10055 (.fork 10054 (.one 10054 Outputs.chunk10054)
    (.one 10055 Outputs.chunk10055)) (.one 10056 Outputs.chunk10056))) (.fork 10059 (.fork 10058 (.fork 10057
    (.one 10057 Outputs.chunk10057) (.one 10058 Outputs.chunk10058)) (.one 10059 Outputs.chunk10059)) (.fork 10061
    (.fork 10060 (.one 10060 Outputs.chunk10060) (.one 10061 Outputs.chunk10061)) (.one 10075 Outputs.chunk10075))))
    (.fork 11999 (.fork 11996 (.fork 11994 (.fork 10076 (.one 10076 Outputs.chunk10076) (.one 11994
    Outputs.chunk11994)) (.one 11996 Outputs.chunk11996)) (.fork 11998 (.fork 11997 (.one 11997 Outputs.chunk11997)
    (.one 11998 Outputs.chunk11998)) (.one 11999 Outputs.chunk11999))) (.fork 12002 (.fork 12001 (.fork 12000
    (.one 12000 Outputs.chunk12000) (.one 12001 Outputs.chunk12001)) (.one 12002 Outputs.chunk12002)) (.fork 12005
    (.fork 12004 (.one 12004 Outputs.chunk12004) (.one 12005 Outputs.chunk12005)) (.one 12006
    Outputs.chunk12006)))))) (.fork 12042 (.fork 12030 (.fork 12015 (.fork 12009 (.fork 12008 (.fork 12007
    (.one 12007 Outputs.chunk12007) (.one 12008 Outputs.chunk12008)) (.one 12009 Outputs.chunk12009)) (.fork 12014
    (.fork 12013 (.one 12013 Outputs.chunk12013) (.one 12014 Outputs.chunk12014)) (.one 12015 Outputs.chunk12015)))
    (.fork 12027 (.fork 12024 (.fork 12016 (.one 12016 Outputs.chunk12016) (.one 12024 Outputs.chunk12024))
    (.one 12027 Outputs.chunk12027)) (.fork 12029 (.fork 12028 (.one 12028 Outputs.chunk12028) (.one 12029
    Outputs.chunk12029)) (.one 12030 Outputs.chunk12030)))) (.fork 12036 (.fork 12033 (.fork 12032 (.fork 12031
    (.one 12031 Outputs.chunk12031) (.one 12032 Outputs.chunk12032)) (.one 12033 Outputs.chunk12033)) (.fork 12035
    (.fork 12034 (.one 12034 Outputs.chunk12034) (.one 12035 Outputs.chunk12035)) (.one 12036 Outputs.chunk12036)))
    (.fork 12039 (.fork 12038 (.fork 12037 (.one 12037 Outputs.chunk12037) (.one 12038 Outputs.chunk12038))
    (.one 12039 Outputs.chunk12039)) (.fork 12041 (.fork 12040 (.one 12040 Outputs.chunk12040) (.one 12041
    Outputs.chunk12041)) (.one 12042 Outputs.chunk12042))))) (.fork 12054 (.fork 12048 (.fork 12045 (.fork 12044
    (.fork 12043 (.one 12043 Outputs.chunk12043) (.one 12044 Outputs.chunk12044)) (.one 12045 Outputs.chunk12045))
    (.fork 12047 (.fork 12046 (.one 12046 Outputs.chunk12046) (.one 12047 Outputs.chunk12047)) (.one 12048
    Outputs.chunk12048))) (.fork 12051 (.fork 12050 (.fork 12049 (.one 12049 Outputs.chunk12049) (.one 12050
    Outputs.chunk12050)) (.one 12051 Outputs.chunk12051)) (.fork 12053 (.fork 12052 (.one 12052 Outputs.chunk12052)
    (.one 12053 Outputs.chunk12053)) (.one 12054 Outputs.chunk12054)))) (.fork 12060 (.fork 12057 (.fork 12056
    (.fork 12055 (.one 12055 Outputs.chunk12055) (.one 12056 Outputs.chunk12056)) (.one 12057 Outputs.chunk12057))
    (.fork 12059 (.fork 12058 (.one 12058 Outputs.chunk12058) (.one 12059 Outputs.chunk12059)) (.one 12060
    Outputs.chunk12060))) (.fork 12063 (.fork 12062 (.fork 12061 (.one 12061 Outputs.chunk12061) (.one 12062
    Outputs.chunk12062)) (.one 12063 Outputs.chunk12063)) (.fork 12065 (.fork 12064 (.one 12064 Outputs.chunk12064)
    (.one 12065 Outputs.chunk12065)) (.one 12066 Outputs.chunk12066)))))))
  cstart := ChunkTree.get (.fork 92 (.fork 52 (.one 52 CopyStarts.chunk00052) (.one 92 CopyStarts.chunk00092))
    (.fork 115 (.one 115 CopyStarts.chunk00115) (.one 116 CopyStarts.chunk00116)))
  copy := ChunkTree.get (.fork 711 (.fork 497 (.fork 496 (.fork 495 (.one 495 Copies.chunk00495) (.one 496
    Copies.chunk00496)) (.one 497 Copies.chunk00497)) (.fork 499 (.fork 498 (.one 498 Copies.chunk00498) (.one 499
    Copies.chunk00499)) (.one 711 Copies.chunk00711))) (.fork 714 (.fork 713 (.fork 712 (.one 712 Copies.chunk00712)
    (.one 713 Copies.chunk00713)) (.one 714 Copies.chunk00714)) (.fork 822 (.fork 821 (.one 821 Copies.chunk00821)
    (.one 822 Copies.chunk00822)) (.one 823 Copies.chunk00823))))
  label := ChunkTree.get (.one 39 Labels.chunk00039)
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 237568 to 237575. -/
theorem rows000 : run test 237568 8 = true := by decide +kernel
/-- Rows 237576 to 237583. -/
theorem rows001 : run test 237576 8 = true := by decide +kernel
/-- Rows 237584 to 237591. -/
theorem rows002 : run test 237584 8 = true := by decide +kernel
/-- Rows 237592 to 237599. -/
theorem rows003 : run test 237592 8 = true := by decide +kernel
/-- Rows 237600 to 237607. -/
theorem rows004 : run test 237600 8 = true := by decide +kernel
/-- Rows 237608 to 237615. -/
theorem rows005 : run test 237608 8 = true := by decide +kernel
/-- Rows 237616 to 237623. -/
theorem rows006 : run test 237616 8 = true := by decide +kernel
/-- Rows 237624 to 237631. -/
theorem rows007 : run test 237624 8 = true := by decide +kernel
/-- Rows 237632 to 237639. -/
theorem rows008 : run test 237632 8 = true := by decide +kernel
/-- Rows 237640 to 237647. -/
theorem rows009 : run test 237640 8 = true := by decide +kernel
/-- Rows 237648 to 237655. -/
theorem rows010 : run test 237648 8 = true := by decide +kernel
/-- Rows 237656 to 237663. -/
theorem rows011 : run test 237656 8 = true := by decide +kernel
/-- Rows 237664 to 237671. -/
theorem rows012 : run test 237664 8 = true := by decide +kernel
/-- Rows 237672 to 237679. -/
theorem rows013 : run test 237672 8 = true := by decide +kernel
/-- Rows 237680 to 237687. -/
theorem rows014 : run test 237680 8 = true := by decide +kernel
/-- Rows 237688 to 237695. -/
theorem rows015 : run test 237688 8 = true := by decide +kernel
/-- Rows 237696 to 237703. -/
theorem rows016 : run test 237696 8 = true := by decide +kernel
/-- Rows 237704 to 237711. -/
theorem rows017 : run test 237704 8 = true := by decide +kernel
/-- Rows 237712 to 237719. -/
theorem rows018 : run test 237712 8 = true := by decide +kernel
/-- Rows 237720 to 237727. -/
theorem rows019 : run test 237720 8 = true := by decide +kernel
/-- Rows 237728 to 237735. -/
theorem rows020 : run test 237728 8 = true := by decide +kernel
/-- Rows 237736 to 237743. -/
theorem rows021 : run test 237736 8 = true := by decide +kernel
/-- Rows 237744 to 237751. -/
theorem rows022 : run test 237744 8 = true := by decide +kernel
/-- Rows 237752 to 237759. -/
theorem rows023 : run test 237752 8 = true := by decide +kernel
/-- Rows 237760 to 237767. -/
theorem rows024 : run test 237760 8 = true := by decide +kernel
/-- Rows 237768 to 237775. -/
theorem rows025 : run test 237768 8 = true := by decide +kernel
/-- Rows 237776 to 237783. -/
theorem rows026 : run test 237776 8 = true := by decide +kernel
/-- Rows 237784 to 237791. -/
theorem rows027 : run test 237784 8 = true := by decide +kernel
/-- Rows 237792 to 237799. -/
theorem rows028 : run test 237792 8 = true := by decide +kernel
/-- Rows 237800 to 237807. -/
theorem rows029 : run test 237800 8 = true := by decide +kernel
/-- Rows 237808 to 237815. -/
theorem rows030 : run test 237808 8 = true := by decide +kernel
/-- Rows 237816 to 237823. -/
theorem rows031 : run test 237816 8 = true := by decide +kernel
/-- Rows 237824 to 237831. -/
theorem rows032 : run test 237824 8 = true := by decide +kernel
/-- Rows 237832 to 237839. -/
theorem rows033 : run test 237832 8 = true := by decide +kernel
/-- Rows 237840 to 237847. -/
theorem rows034 : run test 237840 8 = true := by decide +kernel
/-- Rows 237848 to 237855. -/
theorem rows035 : run test 237848 8 = true := by decide +kernel
/-- Rows 237856 to 237863. -/
theorem rows036 : run test 237856 8 = true := by decide +kernel
/-- Rows 237864 to 237871. -/
theorem rows037 : run test 237864 8 = true := by decide +kernel
/-- Rows 237872 to 237879. -/
theorem rows038 : run test 237872 8 = true := by decide +kernel
/-- Rows 237880 to 237887. -/
theorem rows039 : run test 237880 8 = true := by decide +kernel
/-- Rows 237888 to 237895. -/
theorem rows040 : run test 237888 8 = true := by decide +kernel
/-- Rows 237896 to 237903. -/
theorem rows041 : run test 237896 8 = true := by decide +kernel
/-- Rows 237904 to 237911. -/
theorem rows042 : run test 237904 8 = true := by decide +kernel
/-- Rows 237912 to 237919. -/
theorem rows043 : run test 237912 8 = true := by decide +kernel
/-- Rows 237920 to 237927. -/
theorem rows044 : run test 237920 8 = true := by decide +kernel
/-- Rows 237928 to 237935. -/
theorem rows045 : run test 237928 8 = true := by decide +kernel
/-- Rows 237936 to 237943. -/
theorem rows046 : run test 237936 8 = true := by decide +kernel
/-- Rows 237944 to 237951. -/
theorem rows047 : run test 237944 8 = true := by decide +kernel
/-- Rows 237952 to 237959. -/
theorem rows048 : run test 237952 8 = true := by decide +kernel
/-- Rows 237960 to 237967. -/
theorem rows049 : run test 237960 8 = true := by decide +kernel
/-- Rows 237968 to 237975. -/
theorem rows050 : run test 237968 8 = true := by decide +kernel
/-- Rows 237976 to 237983. -/
theorem rows051 : run test 237976 8 = true := by decide +kernel
/-- Rows 237984 to 237991. -/
theorem rows052 : run test 237984 8 = true := by decide +kernel
/-- Rows 237992 to 237999. -/
theorem rows053 : run test 237992 8 = true := by decide +kernel
/-- Rows 238000 to 238007. -/
theorem rows054 : run test 238000 8 = true := by decide +kernel
/-- Rows 238008 to 238015. -/
theorem rows055 : run test 238008 8 = true := by decide +kernel
/-- Rows 238016 to 238023. -/
theorem rows056 : run test 238016 8 = true := by decide +kernel
/-- Rows 238024 to 238031. -/
theorem rows057 : run test 238024 8 = true := by decide +kernel
/-- Rows 238032 to 238039. -/
theorem rows058 : run test 238032 8 = true := by decide +kernel
/-- Rows 238040 to 238047. -/
theorem rows059 : run test 238040 8 = true := by decide +kernel
/-- Rows 238048 to 238055. -/
theorem rows060 : run test 238048 8 = true := by decide +kernel
/-- Rows 238056 to 238063. -/
theorem rows061 : run test 238056 8 = true := by decide +kernel
/-- Rows 238064 to 238071. -/
theorem rows062 : run test 238064 8 = true := by decide +kernel
/-- Rows 238072 to 238079. -/
theorem rows063 : run test 238072 8 = true := by decide +kernel
/-- Rows 238080 to 238087. -/
theorem rows064 : run test 238080 8 = true := by decide +kernel
/-- Rows 238088 to 238095. -/
theorem rows065 : run test 238088 8 = true := by decide +kernel
/-- Rows 238096 to 238103. -/
theorem rows066 : run test 238096 8 = true := by decide +kernel
/-- Rows 238104 to 238111. -/
theorem rows067 : run test 238104 8 = true := by decide +kernel
/-- Rows 238112 to 238119. -/
theorem rows068 : run test 238112 8 = true := by decide +kernel
/-- Rows 238120 to 238127. -/
theorem rows069 : run test 238120 8 = true := by decide +kernel
/-- Rows 238128 to 238135. -/
theorem rows070 : run test 238128 8 = true := by decide +kernel
/-- Rows 238136 to 238143. -/
theorem rows071 : run test 238136 8 = true := by decide +kernel
/-- Rows 238144 to 238151. -/
theorem rows072 : run test 238144 8 = true := by decide +kernel
/-- Rows 238152 to 238159. -/
theorem rows073 : run test 238152 8 = true := by decide +kernel
/-- Rows 238160 to 238167. -/
theorem rows074 : run test 238160 8 = true := by decide +kernel
/-- Rows 238168 to 238175. -/
theorem rows075 : run test 238168 8 = true := by decide +kernel
/-- Rows 238176 to 238183. -/
theorem rows076 : run test 238176 8 = true := by decide +kernel
/-- Rows 238184 to 238191. -/
theorem rows077 : run test 238184 8 = true := by decide +kernel
/-- Rows 238192 to 238199. -/
theorem rows078 : run test 238192 8 = true := by decide +kernel
/-- Rows 238200 to 238207. -/
theorem rows079 : run test 238200 8 = true := by decide +kernel
/-- Rows 238208 to 238215. -/
theorem rows080 : run test 238208 8 = true := by decide +kernel
/-- Rows 238216 to 238223. -/
theorem rows081 : run test 238216 8 = true := by decide +kernel
/-- Rows 238224 to 238231. -/
theorem rows082 : run test 238224 8 = true := by decide +kernel
/-- Rows 238232 to 238239. -/
theorem rows083 : run test 238232 8 = true := by decide +kernel
/-- Rows 238240 to 238247. -/
theorem rows084 : run test 238240 8 = true := by decide +kernel
/-- Rows 238248 to 238255. -/
theorem rows085 : run test 238248 8 = true := by decide +kernel
/-- Rows 238256 to 238263. -/
theorem rows086 : run test 238256 8 = true := by decide +kernel
/-- Rows 238264 to 238271. -/
theorem rows087 : run test 238264 8 = true := by decide +kernel
/-- Rows 238272 to 238279. -/
theorem rows088 : run test 238272 8 = true := by decide +kernel
/-- Rows 238280 to 238287. -/
theorem rows089 : run test 238280 8 = true := by decide +kernel
/-- Rows 238288 to 238295. -/
theorem rows090 : run test 238288 8 = true := by decide +kernel
/-- Rows 238296 to 238303. -/
theorem rows091 : run test 238296 8 = true := by decide +kernel
/-- Rows 238304 to 238311. -/
theorem rows092 : run test 238304 8 = true := by decide +kernel
/-- Rows 238312 to 238319. -/
theorem rows093 : run test 238312 8 = true := by decide +kernel
/-- Rows 238320 to 238327. -/
theorem rows094 : run test 238320 8 = true := by decide +kernel
/-- Rows 238328 to 238335. -/
theorem rows095 : run test 238328 8 = true := by decide +kernel
/-- Rows 238336 to 238343. -/
theorem rows096 : run test 238336 8 = true := by decide +kernel
/-- Rows 238344 to 238351. -/
theorem rows097 : run test 238344 8 = true := by decide +kernel
/-- Rows 238352 to 238359. -/
theorem rows098 : run test 238352 8 = true := by decide +kernel
/-- Rows 238360 to 238367. -/
theorem rows099 : run test 238360 8 = true := by decide +kernel
/-- Rows 238368 to 238375. -/
theorem rows100 : run test 238368 8 = true := by decide +kernel
/-- Rows 238376 to 238383. -/
theorem rows101 : run test 238376 8 = true := by decide +kernel
/-- Rows 238384 to 238391. -/
theorem rows102 : run test 238384 8 = true := by decide +kernel
/-- Rows 238392 to 238399. -/
theorem rows103 : run test 238392 8 = true := by decide +kernel
/-- Rows 238400 to 238407. -/
theorem rows104 : run test 238400 8 = true := by decide +kernel
/-- Rows 238408 to 238415. -/
theorem rows105 : run test 238408 8 = true := by decide +kernel
/-- Rows 238416 to 238423. -/
theorem rows106 : run test 238416 8 = true := by decide +kernel
/-- Rows 238424 to 238431. -/
theorem rows107 : run test 238424 8 = true := by decide +kernel
/-- Rows 238432 to 238439. -/
theorem rows108 : run test 238432 8 = true := by decide +kernel
/-- Rows 238440 to 238447. -/
theorem rows109 : run test 238440 8 = true := by decide +kernel
/-- Rows 238448 to 238455. -/
theorem rows110 : run test 238448 8 = true := by decide +kernel
/-- Rows 238456 to 238463. -/
theorem rows111 : run test 238456 8 = true := by decide +kernel
/-- Rows 238464 to 238471. -/
theorem rows112 : run test 238464 8 = true := by decide +kernel
/-- Rows 238472 to 238479. -/
theorem rows113 : run test 238472 8 = true := by decide +kernel
/-- Rows 238480 to 238487. -/
theorem rows114 : run test 238480 8 = true := by decide +kernel
/-- Rows 238488 to 238495. -/
theorem rows115 : run test 238488 8 = true := by decide +kernel
/-- Rows 238496 to 238503. -/
theorem rows116 : run test 238496 8 = true := by decide +kernel
/-- Rows 238504 to 238511. -/
theorem rows117 : run test 238504 8 = true := by decide +kernel
/-- Rows 238512 to 238519. -/
theorem rows118 : run test 238512 8 = true := by decide +kernel
/-- Rows 238520 to 238527. -/
theorem rows119 : run test 238520 8 = true := by decide +kernel
/-- Rows 238528 to 238535. -/
theorem rows120 : run test 238528 8 = true := by decide +kernel
/-- Rows 238536 to 238543. -/
theorem rows121 : run test 238536 8 = true := by decide +kernel
/-- Rows 238544 to 238551. -/
theorem rows122 : run test 238544 8 = true := by decide +kernel
/-- Rows 238552 to 238559. -/
theorem rows123 : run test 238552 8 = true := by decide +kernel
/-- Rows 238560 to 238567. -/
theorem rows124 : run test 238560 8 = true := by decide +kernel
/-- Rows 238568 to 238575. -/
theorem rows125 : run test 238568 8 = true := by decide +kernel
/-- Rows 238576 to 238583. -/
theorem rows126 : run test 238576 8 = true := by decide +kernel
/-- Rows 238584 to 238591. -/
theorem rows127 : run test 238584 8 = true := by decide +kernel

/-- Rows 237568 to 237695 pass. -/
theorem upto0016 : Upto test 237568 128 :=
  Upto.nil (p := test) (a := 237568) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 237568 to 237823 pass. -/
theorem upto0032 : Upto test 237568 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 237568 to 237951 pass. -/
theorem upto0048 : Upto test 237568 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 237568 to 238079 pass. -/
theorem upto0064 : Upto test 237568 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 237568 to 238207 pass. -/
theorem upto0080 : Upto test 237568 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 237568 to 238335 pass. -/
theorem upto0096 : Upto test 237568 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 237568 to 238463 pass. -/
theorem upto0112 : Upto test 237568 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 237568 to 238591 pass. -/
theorem rows : Upto test 237568 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part232

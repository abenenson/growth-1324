import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part006
import Growth1324.Upper.Data.Copies.Records.Part009
import Growth1324.Upper.Data.Copies.Records.Part010
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part004
import Growth1324.Upper.Data.Rows.Blocks.Part007
import Growth1324.Upper.Data.Rows.Blocks.Part009
import Growth1324.Upper.Data.Rows.Gauges.Part001
import Growth1324.Upper.Data.Labels.Values.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part071
import Growth1324.Upper.Data.Rows.Outputs.Part072
import Growth1324.Upper.Data.Rows.Outputs.Part073
import Growth1324.Upper.Data.Rows.Outputs.Part127
import Growth1324.Upper.Data.Rows.Outputs.Part128
import Growth1324.Upper.Data.Rows.Outputs.Part152
import Growth1324.Upper.Data.Rows.Outputs.Part153

/-! Rows 235520 to 236543 of the row test, window 230 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part230` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part230
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[408,410,414,415,733,735,736,737,912,914,916,918,919,920,921,922,923],
    [230],[51,91,92,114,115],[5581,5582,5583,5584,5585,5586,5587,5588,5648,5695,5698,5699,5702,5705,5706,5708,5709,
    5712,5713,5714,5715,9974,9975,9976,9977,9978,9979,9980,9981,9995,9996,10003,10004,10005,10006,10008,10009,10010,
    10011,10012,10013,10015,10016,10017,10018,11864,11865,11866,11867,11868,11882,11885,11886,11887,11888,11889,11890,
    11900,11901,11902,11903,11912,11913,11914,11915,11916,11917,11918,11919,11920,11921,11922,11923,11924,11925,11926,
    11927,11928,11929,11930,11931,11932,11933,11934,11935,11936,11937,11938,11939,11940,11941,11942,11943,11944,11945,
    11946,11947,11948,11949,11950,11951,11952,11953,11954,11955,11956,11957,11958,11959,11960,11961,11962,11963,11964,
    11965,11966,11967,11968,11969,11970,11971,11972,11973,11974,11975,11976,11977,11978,11979,11980],[51,92,114,115],
    [476,481,482,483,484,485,486,487,704,705,706,707,813,814,815,816,819],[38,39],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 912 (.fork 733 (.fork 414 (.fork 410 (.fork 408 (.one 408 Edges.chunk00408) (.one 410
    Edges.chunk00410)) (.one 414 Edges.chunk00414)) (.fork 415 (.one 415 Edges.chunk00415) (.one 733
    Edges.chunk00733))) (.fork 736 (.fork 735 (.one 735 Edges.chunk00735) (.one 736 Edges.chunk00736)) (.fork 737
    (.one 737 Edges.chunk00737) (.one 912 Edges.chunk00912)))) (.fork 919 (.fork 916 (.fork 914 (.one 914
    Edges.chunk00914) (.one 916 Edges.chunk00916)) (.fork 918 (.one 918 Edges.chunk00918) (.one 919
    Edges.chunk00919))) (.fork 921 (.fork 920 (.one 920 Edges.chunk00920) (.one 921 Edges.chunk00921)) (.fork 922
    (.one 922 Edges.chunk00922) (.one 923 Edges.chunk00923)))))
  gauge := ChunkTree.get (.one 230 Gauges.chunk00230)
  start := ChunkTree.get (.fork 92 (.fork 91 (.fork 51 (.one 51 OutputStarts.chunk00051) (.one 91
    OutputStarts.chunk00091)) (.one 92 OutputStarts.chunk00092)) (.fork 114 (.one 114 OutputStarts.chunk00114)
    (.one 115 OutputStarts.chunk00115)))
  out := ChunkTree.get (.fork 11915 (.fork 10004 (.fork 5709 (.fork 5648 (.fork 5585 (.fork 5583 (.fork 5582
    (.fork 5581 (.one 5581 Outputs.chunk05581) (.one 5582 Outputs.chunk05582)) (.one 5583 Outputs.chunk05583))
    (.fork 5584 (.one 5584 Outputs.chunk05584) (.one 5585 Outputs.chunk05585))) (.fork 5587 (.fork 5586 (.one 5586
    Outputs.chunk05586) (.one 5587 Outputs.chunk05587)) (.fork 5588 (.one 5588 Outputs.chunk05588) (.one 5648
    Outputs.chunk05648)))) (.fork 5702 (.fork 5698 (.fork 5695 (.one 5695 Outputs.chunk05695) (.one 5698
    Outputs.chunk05698)) (.fork 5699 (.one 5699 Outputs.chunk05699) (.one 5702 Outputs.chunk05702))) (.fork 5706
    (.fork 5705 (.one 5705 Outputs.chunk05705) (.one 5706 Outputs.chunk05706)) (.fork 5708 (.one 5708
    Outputs.chunk05708) (.one 5709 Outputs.chunk05709))))) (.fork 9977 (.fork 5715 (.fork 5713 (.fork 5712 (.one 5712
    Outputs.chunk05712) (.one 5713 Outputs.chunk05713)) (.fork 5714 (.one 5714 Outputs.chunk05714) (.one 5715
    Outputs.chunk05715))) (.fork 9975 (.fork 9974 (.one 9974 Outputs.chunk09974) (.one 9975 Outputs.chunk09975))
    (.fork 9976 (.one 9976 Outputs.chunk09976) (.one 9977 Outputs.chunk09977)))) (.fork 9981 (.fork 9979 (.fork 9978
    (.one 9978 Outputs.chunk09978) (.one 9979 Outputs.chunk09979)) (.fork 9980 (.one 9980 Outputs.chunk09980)
    (.one 9981 Outputs.chunk09981))) (.fork 9996 (.fork 9995 (.one 9995 Outputs.chunk09995) (.one 9996
    Outputs.chunk09996)) (.fork 10003 (.one 10003 Outputs.chunk10003) (.one 10004 Outputs.chunk10004))))))
    (.fork 11867 (.fork 10013 (.fork 10009 (.fork 10006 (.fork 10005 (.one 10005 Outputs.chunk10005) (.one 10006
    Outputs.chunk10006)) (.fork 10008 (.one 10008 Outputs.chunk10008) (.one 10009 Outputs.chunk10009))) (.fork 10011
    (.fork 10010 (.one 10010 Outputs.chunk10010) (.one 10011 Outputs.chunk10011)) (.fork 10012 (.one 10012
    Outputs.chunk10012) (.one 10013 Outputs.chunk10013)))) (.fork 10018 (.fork 10016 (.fork 10015 (.one 10015
    Outputs.chunk10015) (.one 10016 Outputs.chunk10016)) (.fork 10017 (.one 10017 Outputs.chunk10017) (.one 10018
    Outputs.chunk10018))) (.fork 11865 (.fork 11864 (.one 11864 Outputs.chunk11864) (.one 11865 Outputs.chunk11865))
    (.fork 11866 (.one 11866 Outputs.chunk11866) (.one 11867 Outputs.chunk11867))))) (.fork 11890 (.fork 11886
    (.fork 11882 (.fork 11868 (.one 11868 Outputs.chunk11868) (.one 11882 Outputs.chunk11882)) (.fork 11885
    (.one 11885 Outputs.chunk11885) (.one 11886 Outputs.chunk11886))) (.fork 11888 (.fork 11887 (.one 11887
    Outputs.chunk11887) (.one 11888 Outputs.chunk11888)) (.fork 11889 (.one 11889 Outputs.chunk11889) (.one 11890
    Outputs.chunk11890)))) (.fork 11903 (.fork 11901 (.fork 11900 (.one 11900 Outputs.chunk11900) (.one 11901
    Outputs.chunk11901)) (.fork 11902 (.one 11902 Outputs.chunk11902) (.one 11903 Outputs.chunk11903))) (.fork 11913
    (.fork 11912 (.one 11912 Outputs.chunk11912) (.one 11913 Outputs.chunk11913)) (.fork 11914 (.one 11914
    Outputs.chunk11914) (.one 11915 Outputs.chunk11915))))))) (.fork 11948 (.fork 11932 (.fork 11924 (.fork 11920
    (.fork 11918 (.fork 11917 (.fork 11916 (.one 11916 Outputs.chunk11916) (.one 11917 Outputs.chunk11917))
    (.one 11918 Outputs.chunk11918)) (.fork 11919 (.one 11919 Outputs.chunk11919) (.one 11920 Outputs.chunk11920)))
    (.fork 11922 (.fork 11921 (.one 11921 Outputs.chunk11921) (.one 11922 Outputs.chunk11922)) (.fork 11923
    (.one 11923 Outputs.chunk11923) (.one 11924 Outputs.chunk11924)))) (.fork 11928 (.fork 11926 (.fork 11925
    (.one 11925 Outputs.chunk11925) (.one 11926 Outputs.chunk11926)) (.fork 11927 (.one 11927 Outputs.chunk11927)
    (.one 11928 Outputs.chunk11928))) (.fork 11930 (.fork 11929 (.one 11929 Outputs.chunk11929) (.one 11930
    Outputs.chunk11930)) (.fork 11931 (.one 11931 Outputs.chunk11931) (.one 11932 Outputs.chunk11932)))))
    (.fork 11940 (.fork 11936 (.fork 11934 (.fork 11933 (.one 11933 Outputs.chunk11933) (.one 11934
    Outputs.chunk11934)) (.fork 11935 (.one 11935 Outputs.chunk11935) (.one 11936 Outputs.chunk11936))) (.fork 11938
    (.fork 11937 (.one 11937 Outputs.chunk11937) (.one 11938 Outputs.chunk11938)) (.fork 11939 (.one 11939
    Outputs.chunk11939) (.one 11940 Outputs.chunk11940)))) (.fork 11944 (.fork 11942 (.fork 11941 (.one 11941
    Outputs.chunk11941) (.one 11942 Outputs.chunk11942)) (.fork 11943 (.one 11943 Outputs.chunk11943) (.one 11944
    Outputs.chunk11944))) (.fork 11946 (.fork 11945 (.one 11945 Outputs.chunk11945) (.one 11946 Outputs.chunk11946))
    (.fork 11947 (.one 11947 Outputs.chunk11947) (.one 11948 Outputs.chunk11948)))))) (.fork 11964 (.fork 11956
    (.fork 11952 (.fork 11950 (.fork 11949 (.one 11949 Outputs.chunk11949) (.one 11950 Outputs.chunk11950))
    (.fork 11951 (.one 11951 Outputs.chunk11951) (.one 11952 Outputs.chunk11952))) (.fork 11954 (.fork 11953
    (.one 11953 Outputs.chunk11953) (.one 11954 Outputs.chunk11954)) (.fork 11955 (.one 11955 Outputs.chunk11955)
    (.one 11956 Outputs.chunk11956)))) (.fork 11960 (.fork 11958 (.fork 11957 (.one 11957 Outputs.chunk11957)
    (.one 11958 Outputs.chunk11958)) (.fork 11959 (.one 11959 Outputs.chunk11959) (.one 11960 Outputs.chunk11960)))
    (.fork 11962 (.fork 11961 (.one 11961 Outputs.chunk11961) (.one 11962 Outputs.chunk11962)) (.fork 11963
    (.one 11963 Outputs.chunk11963) (.one 11964 Outputs.chunk11964))))) (.fork 11972 (.fork 11968 (.fork 11966
    (.fork 11965 (.one 11965 Outputs.chunk11965) (.one 11966 Outputs.chunk11966)) (.fork 11967 (.one 11967
    Outputs.chunk11967) (.one 11968 Outputs.chunk11968))) (.fork 11970 (.fork 11969 (.one 11969 Outputs.chunk11969)
    (.one 11970 Outputs.chunk11970)) (.fork 11971 (.one 11971 Outputs.chunk11971) (.one 11972 Outputs.chunk11972))))
    (.fork 11976 (.fork 11974 (.fork 11973 (.one 11973 Outputs.chunk11973) (.one 11974 Outputs.chunk11974))
    (.fork 11975 (.one 11975 Outputs.chunk11975) (.one 11976 Outputs.chunk11976))) (.fork 11978 (.fork 11977
    (.one 11977 Outputs.chunk11977) (.one 11978 Outputs.chunk11978)) (.fork 11979 (.one 11979 Outputs.chunk11979)
    (.one 11980 Outputs.chunk11980))))))))
  cstart := ChunkTree.get (.fork 92 (.fork 51 (.one 51 CopyStarts.chunk00051) (.one 92 CopyStarts.chunk00092))
    (.fork 114 (.one 114 CopyStarts.chunk00114) (.one 115 CopyStarts.chunk00115)))
  copy := ChunkTree.get (.fork 704 (.fork 484 (.fork 482 (.fork 481 (.fork 476 (.one 476 Copies.chunk00476) (.one 481
    Copies.chunk00481)) (.one 482 Copies.chunk00482)) (.fork 483 (.one 483 Copies.chunk00483) (.one 484
    Copies.chunk00484))) (.fork 486 (.fork 485 (.one 485 Copies.chunk00485) (.one 486 Copies.chunk00486)) (.fork 487
    (.one 487 Copies.chunk00487) (.one 704 Copies.chunk00704)))) (.fork 813 (.fork 706 (.fork 705 (.one 705
    Copies.chunk00705) (.one 706 Copies.chunk00706)) (.fork 707 (.one 707 Copies.chunk00707) (.one 813
    Copies.chunk00813))) (.fork 815 (.fork 814 (.one 814 Copies.chunk00814) (.one 815 Copies.chunk00815)) (.fork 816
    (.one 816 Copies.chunk00816) (.one 819 Copies.chunk00819)))))
  label := ChunkTree.get (.fork 38 (.one 38 Labels.chunk00038) (.one 39 Labels.chunk00039))
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 235520 to 235527. -/
theorem rows000 : run test 235520 8 = true := by decide +kernel
/-- Rows 235528 to 235535. -/
theorem rows001 : run test 235528 8 = true := by decide +kernel
/-- Rows 235536 to 235543. -/
theorem rows002 : run test 235536 8 = true := by decide +kernel
/-- Rows 235544 to 235551. -/
theorem rows003 : run test 235544 8 = true := by decide +kernel
/-- Rows 235552 to 235559. -/
theorem rows004 : run test 235552 8 = true := by decide +kernel
/-- Rows 235560 to 235567. -/
theorem rows005 : run test 235560 8 = true := by decide +kernel
/-- Rows 235568 to 235575. -/
theorem rows006 : run test 235568 8 = true := by decide +kernel
/-- Rows 235576 to 235583. -/
theorem rows007 : run test 235576 8 = true := by decide +kernel
/-- Rows 235584 to 235591. -/
theorem rows008 : run test 235584 8 = true := by decide +kernel
/-- Rows 235592 to 235599. -/
theorem rows009 : run test 235592 8 = true := by decide +kernel
/-- Rows 235600 to 235607. -/
theorem rows010 : run test 235600 8 = true := by decide +kernel
/-- Rows 235608 to 235615. -/
theorem rows011 : run test 235608 8 = true := by decide +kernel
/-- Rows 235616 to 235623. -/
theorem rows012 : run test 235616 8 = true := by decide +kernel
/-- Rows 235624 to 235631. -/
theorem rows013 : run test 235624 8 = true := by decide +kernel
/-- Rows 235632 to 235639. -/
theorem rows014 : run test 235632 8 = true := by decide +kernel
/-- Rows 235640 to 235647. -/
theorem rows015 : run test 235640 8 = true := by decide +kernel
/-- Rows 235648 to 235655. -/
theorem rows016 : run test 235648 8 = true := by decide +kernel
/-- Rows 235656 to 235663. -/
theorem rows017 : run test 235656 8 = true := by decide +kernel
/-- Rows 235664 to 235671. -/
theorem rows018 : run test 235664 8 = true := by decide +kernel
/-- Rows 235672 to 235679. -/
theorem rows019 : run test 235672 8 = true := by decide +kernel
/-- Rows 235680 to 235687. -/
theorem rows020 : run test 235680 8 = true := by decide +kernel
/-- Rows 235688 to 235695. -/
theorem rows021 : run test 235688 8 = true := by decide +kernel
/-- Rows 235696 to 235703. -/
theorem rows022 : run test 235696 8 = true := by decide +kernel
/-- Rows 235704 to 235711. -/
theorem rows023 : run test 235704 8 = true := by decide +kernel
/-- Rows 235712 to 235719. -/
theorem rows024 : run test 235712 8 = true := by decide +kernel
/-- Rows 235720 to 235727. -/
theorem rows025 : run test 235720 8 = true := by decide +kernel
/-- Rows 235728 to 235735. -/
theorem rows026 : run test 235728 8 = true := by decide +kernel
/-- Rows 235736 to 235743. -/
theorem rows027 : run test 235736 8 = true := by decide +kernel
/-- Rows 235744 to 235751. -/
theorem rows028 : run test 235744 8 = true := by decide +kernel
/-- Rows 235752 to 235759. -/
theorem rows029 : run test 235752 8 = true := by decide +kernel
/-- Rows 235760 to 235767. -/
theorem rows030 : run test 235760 8 = true := by decide +kernel
/-- Rows 235768 to 235775. -/
theorem rows031 : run test 235768 8 = true := by decide +kernel
/-- Rows 235776 to 235783. -/
theorem rows032 : run test 235776 8 = true := by decide +kernel
/-- Rows 235784 to 235791. -/
theorem rows033 : run test 235784 8 = true := by decide +kernel
/-- Rows 235792 to 235799. -/
theorem rows034 : run test 235792 8 = true := by decide +kernel
/-- Rows 235800 to 235807. -/
theorem rows035 : run test 235800 8 = true := by decide +kernel
/-- Rows 235808 to 235815. -/
theorem rows036 : run test 235808 8 = true := by decide +kernel
/-- Rows 235816 to 235823. -/
theorem rows037 : run test 235816 8 = true := by decide +kernel
/-- Rows 235824 to 235831. -/
theorem rows038 : run test 235824 8 = true := by decide +kernel
/-- Rows 235832 to 235839. -/
theorem rows039 : run test 235832 8 = true := by decide +kernel
/-- Rows 235840 to 235847. -/
theorem rows040 : run test 235840 8 = true := by decide +kernel
/-- Rows 235848 to 235855. -/
theorem rows041 : run test 235848 8 = true := by decide +kernel
/-- Rows 235856 to 235863. -/
theorem rows042 : run test 235856 8 = true := by decide +kernel
/-- Rows 235864 to 235871. -/
theorem rows043 : run test 235864 8 = true := by decide +kernel
/-- Rows 235872 to 235879. -/
theorem rows044 : run test 235872 8 = true := by decide +kernel
/-- Rows 235880 to 235887. -/
theorem rows045 : run test 235880 8 = true := by decide +kernel
/-- Rows 235888 to 235895. -/
theorem rows046 : run test 235888 8 = true := by decide +kernel
/-- Rows 235896 to 235903. -/
theorem rows047 : run test 235896 8 = true := by decide +kernel
/-- Rows 235904 to 235911. -/
theorem rows048 : run test 235904 8 = true := by decide +kernel
/-- Rows 235912 to 235919. -/
theorem rows049 : run test 235912 8 = true := by decide +kernel
/-- Rows 235920 to 235927. -/
theorem rows050 : run test 235920 8 = true := by decide +kernel
/-- Rows 235928 to 235935. -/
theorem rows051 : run test 235928 8 = true := by decide +kernel
/-- Rows 235936 to 235943. -/
theorem rows052 : run test 235936 8 = true := by decide +kernel
/-- Rows 235944 to 235951. -/
theorem rows053 : run test 235944 8 = true := by decide +kernel
/-- Rows 235952 to 235959. -/
theorem rows054 : run test 235952 8 = true := by decide +kernel
/-- Rows 235960 to 235967. -/
theorem rows055 : run test 235960 8 = true := by decide +kernel
/-- Rows 235968 to 235975. -/
theorem rows056 : run test 235968 8 = true := by decide +kernel
/-- Rows 235976 to 235983. -/
theorem rows057 : run test 235976 8 = true := by decide +kernel
/-- Rows 235984 to 235991. -/
theorem rows058 : run test 235984 8 = true := by decide +kernel
/-- Rows 235992 to 235999. -/
theorem rows059 : run test 235992 8 = true := by decide +kernel
/-- Rows 236000 to 236007. -/
theorem rows060 : run test 236000 8 = true := by decide +kernel
/-- Rows 236008 to 236015. -/
theorem rows061 : run test 236008 8 = true := by decide +kernel
/-- Rows 236016 to 236023. -/
theorem rows062 : run test 236016 8 = true := by decide +kernel
/-- Rows 236024 to 236031. -/
theorem rows063 : run test 236024 8 = true := by decide +kernel
/-- Rows 236032 to 236039. -/
theorem rows064 : run test 236032 8 = true := by decide +kernel
/-- Rows 236040 to 236047. -/
theorem rows065 : run test 236040 8 = true := by decide +kernel
/-- Rows 236048 to 236055. -/
theorem rows066 : run test 236048 8 = true := by decide +kernel
/-- Rows 236056 to 236063. -/
theorem rows067 : run test 236056 8 = true := by decide +kernel
/-- Rows 236064 to 236071. -/
theorem rows068 : run test 236064 8 = true := by decide +kernel
/-- Rows 236072 to 236079. -/
theorem rows069 : run test 236072 8 = true := by decide +kernel
/-- Rows 236080 to 236087. -/
theorem rows070 : run test 236080 8 = true := by decide +kernel
/-- Rows 236088 to 236095. -/
theorem rows071 : run test 236088 8 = true := by decide +kernel
/-- Rows 236096 to 236103. -/
theorem rows072 : run test 236096 8 = true := by decide +kernel
/-- Rows 236104 to 236111. -/
theorem rows073 : run test 236104 8 = true := by decide +kernel
/-- Rows 236112 to 236119. -/
theorem rows074 : run test 236112 8 = true := by decide +kernel
/-- Rows 236120 to 236127. -/
theorem rows075 : run test 236120 8 = true := by decide +kernel
/-- Rows 236128 to 236135. -/
theorem rows076 : run test 236128 8 = true := by decide +kernel
/-- Rows 236136 to 236143. -/
theorem rows077 : run test 236136 8 = true := by decide +kernel
/-- Rows 236144 to 236151. -/
theorem rows078 : run test 236144 8 = true := by decide +kernel
/-- Rows 236152 to 236159. -/
theorem rows079 : run test 236152 8 = true := by decide +kernel
/-- Rows 236160 to 236167. -/
theorem rows080 : run test 236160 8 = true := by decide +kernel
/-- Rows 236168 to 236175. -/
theorem rows081 : run test 236168 8 = true := by decide +kernel
/-- Rows 236176 to 236183. -/
theorem rows082 : run test 236176 8 = true := by decide +kernel
/-- Rows 236184 to 236191. -/
theorem rows083 : run test 236184 8 = true := by decide +kernel
/-- Rows 236192 to 236199. -/
theorem rows084 : run test 236192 8 = true := by decide +kernel
/-- Rows 236200 to 236207. -/
theorem rows085 : run test 236200 8 = true := by decide +kernel
/-- Rows 236208 to 236215. -/
theorem rows086 : run test 236208 8 = true := by decide +kernel
/-- Rows 236216 to 236223. -/
theorem rows087 : run test 236216 8 = true := by decide +kernel
/-- Rows 236224 to 236231. -/
theorem rows088 : run test 236224 8 = true := by decide +kernel
/-- Rows 236232 to 236239. -/
theorem rows089 : run test 236232 8 = true := by decide +kernel
/-- Rows 236240 to 236247. -/
theorem rows090 : run test 236240 8 = true := by decide +kernel
/-- Rows 236248 to 236255. -/
theorem rows091 : run test 236248 8 = true := by decide +kernel
/-- Rows 236256 to 236263. -/
theorem rows092 : run test 236256 8 = true := by decide +kernel
/-- Rows 236264 to 236271. -/
theorem rows093 : run test 236264 8 = true := by decide +kernel
/-- Rows 236272 to 236279. -/
theorem rows094 : run test 236272 8 = true := by decide +kernel
/-- Rows 236280 to 236287. -/
theorem rows095 : run test 236280 8 = true := by decide +kernel
/-- Rows 236288 to 236295. -/
theorem rows096 : run test 236288 8 = true := by decide +kernel
/-- Rows 236296 to 236303. -/
theorem rows097 : run test 236296 8 = true := by decide +kernel
/-- Rows 236304 to 236311. -/
theorem rows098 : run test 236304 8 = true := by decide +kernel
/-- Rows 236312 to 236319. -/
theorem rows099 : run test 236312 8 = true := by decide +kernel
/-- Rows 236320 to 236327. -/
theorem rows100 : run test 236320 8 = true := by decide +kernel
/-- Rows 236328 to 236335. -/
theorem rows101 : run test 236328 8 = true := by decide +kernel
/-- Rows 236336 to 236343. -/
theorem rows102 : run test 236336 8 = true := by decide +kernel
/-- Rows 236344 to 236351. -/
theorem rows103 : run test 236344 8 = true := by decide +kernel
/-- Rows 236352 to 236359. -/
theorem rows104 : run test 236352 8 = true := by decide +kernel
/-- Rows 236360 to 236367. -/
theorem rows105 : run test 236360 8 = true := by decide +kernel
/-- Rows 236368 to 236375. -/
theorem rows106 : run test 236368 8 = true := by decide +kernel
/-- Rows 236376 to 236383. -/
theorem rows107 : run test 236376 8 = true := by decide +kernel
/-- Rows 236384 to 236391. -/
theorem rows108 : run test 236384 8 = true := by decide +kernel
/-- Rows 236392 to 236399. -/
theorem rows109 : run test 236392 8 = true := by decide +kernel
/-- Rows 236400 to 236407. -/
theorem rows110 : run test 236400 8 = true := by decide +kernel
/-- Rows 236408 to 236415. -/
theorem rows111 : run test 236408 8 = true := by decide +kernel
/-- Rows 236416 to 236423. -/
theorem rows112 : run test 236416 8 = true := by decide +kernel
/-- Rows 236424 to 236431. -/
theorem rows113 : run test 236424 8 = true := by decide +kernel
/-- Rows 236432 to 236439. -/
theorem rows114 : run test 236432 8 = true := by decide +kernel
/-- Rows 236440 to 236447. -/
theorem rows115 : run test 236440 8 = true := by decide +kernel
/-- Rows 236448 to 236455. -/
theorem rows116 : run test 236448 8 = true := by decide +kernel
/-- Rows 236456 to 236463. -/
theorem rows117 : run test 236456 8 = true := by decide +kernel
/-- Rows 236464 to 236471. -/
theorem rows118 : run test 236464 8 = true := by decide +kernel
/-- Rows 236472 to 236479. -/
theorem rows119 : run test 236472 8 = true := by decide +kernel
/-- Rows 236480 to 236487. -/
theorem rows120 : run test 236480 8 = true := by decide +kernel
/-- Rows 236488 to 236495. -/
theorem rows121 : run test 236488 8 = true := by decide +kernel
/-- Rows 236496 to 236503. -/
theorem rows122 : run test 236496 8 = true := by decide +kernel
/-- Rows 236504 to 236511. -/
theorem rows123 : run test 236504 8 = true := by decide +kernel
/-- Rows 236512 to 236519. -/
theorem rows124 : run test 236512 8 = true := by decide +kernel
/-- Rows 236520 to 236527. -/
theorem rows125 : run test 236520 8 = true := by decide +kernel
/-- Rows 236528 to 236535. -/
theorem rows126 : run test 236528 8 = true := by decide +kernel
/-- Rows 236536 to 236543. -/
theorem rows127 : run test 236536 8 = true := by decide +kernel

/-- Rows 235520 to 235647 pass. -/
theorem upto0016 : Upto test 235520 128 :=
  Upto.nil (p := test) (a := 235520) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 235520 to 235775 pass. -/
theorem upto0032 : Upto test 235520 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 235520 to 235903 pass. -/
theorem upto0048 : Upto test 235520 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 235520 to 236031 pass. -/
theorem upto0064 : Upto test 235520 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 235520 to 236159 pass. -/
theorem upto0080 : Upto test 235520 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 235520 to 236287 pass. -/
theorem upto0096 : Upto test 235520 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 235520 to 236415 pass. -/
theorem upto0112 : Upto test 235520 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 235520 to 236543 pass. -/
theorem rows : Upto test 235520 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part230

import Growth1324.Upper.Check.Rows.Windows.RowTest
import Growth1324.Upper.Data.Copies.Records.Part002
import Growth1324.Upper.Data.Copies.Records.Part003
import Growth1324.Upper.Data.Copies.Starts.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part000
import Growth1324.Upper.Data.Rows.Blocks.Part002
import Growth1324.Upper.Data.Rows.Gauges.Part000
import Growth1324.Upper.Data.Rows.OutputStarts.Part000
import Growth1324.Upper.Data.Rows.Outputs.Part025
import Growth1324.Upper.Data.Rows.Outputs.Part026
import Growth1324.Upper.Data.Rows.Outputs.Part028
import Growth1324.Upper.Data.Rows.Outputs.Part038

/-! Rows 68608 to 69631 of the row test, window 67 of the windows 0 to 383. Each row is tested on the stored chunks that it
reads: record indexes below the file sizes, both halves of the test and the index law, eight consecutive rows to a declaration.
`Growth1324.Upper.Data.Facts.Rows.Files.Part067` states the result for the complete record files. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Rows.Part067
open Growth1324.Upper.Check.Rows.Windows Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- The numbers of the chunks that these rows read: edges, gauges, output starts, outputs, copy starts, copies, labels
and label flags. -/
noncomputable def numbers : List (List Nat) := [[61,62,63,64,65,69,267,268,269,270,271],[67],[7,8,33,34],[1956,1957,
    1958,1959,1960,1961,1962,1963,1964,1965,1966,1967,1968,1969,1970,1971,1972,1973,1974,1975,1976,1977,1978,1979,
    1980,1981,1982,1983,1984,1985,1986,1987,1988,1989,1990,1991,1992,1993,1994,1995,1996,1997,1998,1999,2000,2001,
    2002,2003,2004,2005,2006,2007,2008,2009,2010,2011,2012,2013,2014,2015,2016,2017,2018,2019,2020,2021,2022,2023,
    2024,2025,2026,2027,2028,2029,2030,2031,2032,2033,2034,2035,2036,2037,2038,2039,2040,2041,2042,2043,2044,2045,
    2046,2047,2048,2049,2050,2051,2052,2053,2054,2055,2056,2057,2058,2059,2060,2061,2062,2063,2064,2065,2066,2067,
    2068,2069,2070,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2211,2212,2213,2214,2215,
    2216,2223,2224,2225,2226,2227,2228,3021,3022,3023,3024,3025,3026,3027,3028,3029,3030,3031,3032,3033,3034,3035,
    3036,3037],[7,8,33,34],[208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,243,244,246,247,248,249],
    [],[]]

/-- The chunks that these rows read. -/
noncomputable def chunks : RecordChunks where
  edge := ChunkTree.get (.fork 69 (.fork 63 (.fork 62 (.fork 61 (.one 61 Edges.chunk00061) (.one 62
    Edges.chunk00062)) (.one 63 Edges.chunk00063)) (.fork 65 (.fork 64 (.one 64 Edges.chunk00064) (.one 65
    Edges.chunk00065)) (.one 69 Edges.chunk00069))) (.fork 269 (.fork 268 (.fork 267 (.one 267 Edges.chunk00267)
    (.one 268 Edges.chunk00268)) (.one 269 Edges.chunk00269)) (.fork 270 (.one 270 Edges.chunk00270) (.one 271
    Edges.chunk00271))))
  gauge := ChunkTree.get (.one 67 Gauges.chunk00067)
  start := ChunkTree.get (.fork 8 (.fork 7 (.one 7 OutputStarts.chunk00007) (.one 8 OutputStarts.chunk00008))
    (.fork 33 (.one 33 OutputStarts.chunk00033) (.one 34 OutputStarts.chunk00034)))
  out := ChunkTree.get (.fork 2034 (.fork 1995 (.fork 1975 (.fork 1965 (.fork 1960 (.fork 1958 (.fork 1957
    (.fork 1956 (.one 1956 Outputs.chunk01956) (.one 1957 Outputs.chunk01957)) (.one 1958 Outputs.chunk01958))
    (.fork 1959 (.one 1959 Outputs.chunk01959) (.one 1960 Outputs.chunk01960))) (.fork 1963 (.fork 1962 (.fork 1961
    (.one 1961 Outputs.chunk01961) (.one 1962 Outputs.chunk01962)) (.one 1963 Outputs.chunk01963)) (.fork 1964
    (.one 1964 Outputs.chunk01964) (.one 1965 Outputs.chunk01965)))) (.fork 1970 (.fork 1968 (.fork 1967 (.fork 1966
    (.one 1966 Outputs.chunk01966) (.one 1967 Outputs.chunk01967)) (.one 1968 Outputs.chunk01968)) (.fork 1969
    (.one 1969 Outputs.chunk01969) (.one 1970 Outputs.chunk01970))) (.fork 1973 (.fork 1972 (.fork 1971 (.one 1971
    Outputs.chunk01971) (.one 1972 Outputs.chunk01972)) (.one 1973 Outputs.chunk01973)) (.fork 1974 (.one 1974
    Outputs.chunk01974) (.one 1975 Outputs.chunk01975))))) (.fork 1985 (.fork 1980 (.fork 1978 (.fork 1977
    (.fork 1976 (.one 1976 Outputs.chunk01976) (.one 1977 Outputs.chunk01977)) (.one 1978 Outputs.chunk01978))
    (.fork 1979 (.one 1979 Outputs.chunk01979) (.one 1980 Outputs.chunk01980))) (.fork 1983 (.fork 1982 (.fork 1981
    (.one 1981 Outputs.chunk01981) (.one 1982 Outputs.chunk01982)) (.one 1983 Outputs.chunk01983)) (.fork 1984
    (.one 1984 Outputs.chunk01984) (.one 1985 Outputs.chunk01985)))) (.fork 1990 (.fork 1988 (.fork 1987 (.fork 1986
    (.one 1986 Outputs.chunk01986) (.one 1987 Outputs.chunk01987)) (.one 1988 Outputs.chunk01988)) (.fork 1989
    (.one 1989 Outputs.chunk01989) (.one 1990 Outputs.chunk01990))) (.fork 1993 (.fork 1992 (.fork 1991 (.one 1991
    Outputs.chunk01991) (.one 1992 Outputs.chunk01992)) (.one 1993 Outputs.chunk01993)) (.fork 1994 (.one 1994
    Outputs.chunk01994) (.one 1995 Outputs.chunk01995)))))) (.fork 2015 (.fork 2005 (.fork 2000 (.fork 1998
    (.fork 1997 (.fork 1996 (.one 1996 Outputs.chunk01996) (.one 1997 Outputs.chunk01997)) (.one 1998
    Outputs.chunk01998)) (.fork 1999 (.one 1999 Outputs.chunk01999) (.one 2000 Outputs.chunk02000))) (.fork 2003
    (.fork 2002 (.fork 2001 (.one 2001 Outputs.chunk02001) (.one 2002 Outputs.chunk02002)) (.one 2003
    Outputs.chunk02003)) (.fork 2004 (.one 2004 Outputs.chunk02004) (.one 2005 Outputs.chunk02005)))) (.fork 2010
    (.fork 2008 (.fork 2007 (.fork 2006 (.one 2006 Outputs.chunk02006) (.one 2007 Outputs.chunk02007)) (.one 2008
    Outputs.chunk02008)) (.fork 2009 (.one 2009 Outputs.chunk02009) (.one 2010 Outputs.chunk02010))) (.fork 2013
    (.fork 2012 (.fork 2011 (.one 2011 Outputs.chunk02011) (.one 2012 Outputs.chunk02012)) (.one 2013
    Outputs.chunk02013)) (.fork 2014 (.one 2014 Outputs.chunk02014) (.one 2015 Outputs.chunk02015))))) (.fork 2025
    (.fork 2020 (.fork 2018 (.fork 2017 (.fork 2016 (.one 2016 Outputs.chunk02016) (.one 2017 Outputs.chunk02017))
    (.one 2018 Outputs.chunk02018)) (.fork 2019 (.one 2019 Outputs.chunk02019) (.one 2020 Outputs.chunk02020)))
    (.fork 2023 (.fork 2022 (.fork 2021 (.one 2021 Outputs.chunk02021) (.one 2022 Outputs.chunk02022)) (.one 2023
    Outputs.chunk02023)) (.fork 2024 (.one 2024 Outputs.chunk02024) (.one 2025 Outputs.chunk02025)))) (.fork 2030
    (.fork 2028 (.fork 2027 (.fork 2026 (.one 2026 Outputs.chunk02026) (.one 2027 Outputs.chunk02027)) (.one 2028
    Outputs.chunk02028)) (.fork 2029 (.one 2029 Outputs.chunk02029) (.one 2030 Outputs.chunk02030))) (.fork 2032
    (.fork 2031 (.one 2031 Outputs.chunk02031) (.one 2032 Outputs.chunk02032)) (.fork 2033 (.one 2033
    Outputs.chunk02033) (.one 2034 Outputs.chunk02034))))))) (.fork 2074 (.fork 2054 (.fork 2044 (.fork 2039
    (.fork 2037 (.fork 2036 (.fork 2035 (.one 2035 Outputs.chunk02035) (.one 2036 Outputs.chunk02036)) (.one 2037
    Outputs.chunk02037)) (.fork 2038 (.one 2038 Outputs.chunk02038) (.one 2039 Outputs.chunk02039))) (.fork 2042
    (.fork 2041 (.fork 2040 (.one 2040 Outputs.chunk02040) (.one 2041 Outputs.chunk02041)) (.one 2042
    Outputs.chunk02042)) (.fork 2043 (.one 2043 Outputs.chunk02043) (.one 2044 Outputs.chunk02044)))) (.fork 2049
    (.fork 2047 (.fork 2046 (.fork 2045 (.one 2045 Outputs.chunk02045) (.one 2046 Outputs.chunk02046)) (.one 2047
    Outputs.chunk02047)) (.fork 2048 (.one 2048 Outputs.chunk02048) (.one 2049 Outputs.chunk02049))) (.fork 2052
    (.fork 2051 (.fork 2050 (.one 2050 Outputs.chunk02050) (.one 2051 Outputs.chunk02051)) (.one 2052
    Outputs.chunk02052)) (.fork 2053 (.one 2053 Outputs.chunk02053) (.one 2054 Outputs.chunk02054))))) (.fork 2064
    (.fork 2059 (.fork 2057 (.fork 2056 (.fork 2055 (.one 2055 Outputs.chunk02055) (.one 2056 Outputs.chunk02056))
    (.one 2057 Outputs.chunk02057)) (.fork 2058 (.one 2058 Outputs.chunk02058) (.one 2059 Outputs.chunk02059)))
    (.fork 2062 (.fork 2061 (.fork 2060 (.one 2060 Outputs.chunk02060) (.one 2061 Outputs.chunk02061)) (.one 2062
    Outputs.chunk02062)) (.fork 2063 (.one 2063 Outputs.chunk02063) (.one 2064 Outputs.chunk02064)))) (.fork 2069
    (.fork 2067 (.fork 2066 (.fork 2065 (.one 2065 Outputs.chunk02065) (.one 2066 Outputs.chunk02066)) (.one 2067
    Outputs.chunk02067)) (.fork 2068 (.one 2068 Outputs.chunk02068) (.one 2069 Outputs.chunk02069))) (.fork 2072
    (.fork 2071 (.fork 2070 (.one 2070 Outputs.chunk02070) (.one 2071 Outputs.chunk02071)) (.one 2072
    Outputs.chunk02072)) (.fork 2073 (.one 2073 Outputs.chunk02073) (.one 2074 Outputs.chunk02074)))))) (.fork 2226
    (.fork 2084 (.fork 2079 (.fork 2077 (.fork 2076 (.fork 2075 (.one 2075 Outputs.chunk02075) (.one 2076
    Outputs.chunk02076)) (.one 2077 Outputs.chunk02077)) (.fork 2078 (.one 2078 Outputs.chunk02078) (.one 2079
    Outputs.chunk02079))) (.fork 2082 (.fork 2081 (.fork 2080 (.one 2080 Outputs.chunk02080) (.one 2081
    Outputs.chunk02081)) (.one 2082 Outputs.chunk02082)) (.fork 2083 (.one 2083 Outputs.chunk02083) (.one 2084
    Outputs.chunk02084)))) (.fork 2215 (.fork 2213 (.fork 2212 (.fork 2211 (.one 2211 Outputs.chunk02211) (.one 2212
    Outputs.chunk02212)) (.one 2213 Outputs.chunk02213)) (.fork 2214 (.one 2214 Outputs.chunk02214) (.one 2215
    Outputs.chunk02215))) (.fork 2224 (.fork 2223 (.fork 2216 (.one 2216 Outputs.chunk02216) (.one 2223
    Outputs.chunk02223)) (.one 2224 Outputs.chunk02224)) (.fork 2225 (.one 2225 Outputs.chunk02225) (.one 2226
    Outputs.chunk02226))))) (.fork 3028 (.fork 3023 (.fork 3021 (.fork 2228 (.fork 2227 (.one 2227
    Outputs.chunk02227) (.one 2228 Outputs.chunk02228)) (.one 3021 Outputs.chunk03021)) (.fork 3022 (.one 3022
    Outputs.chunk03022) (.one 3023 Outputs.chunk03023))) (.fork 3026 (.fork 3025 (.fork 3024 (.one 3024
    Outputs.chunk03024) (.one 3025 Outputs.chunk03025)) (.one 3026 Outputs.chunk03026)) (.fork 3027 (.one 3027
    Outputs.chunk03027) (.one 3028 Outputs.chunk03028)))) (.fork 3033 (.fork 3031 (.fork 3030 (.fork 3029 (.one 3029
    Outputs.chunk03029) (.one 3030 Outputs.chunk03030)) (.one 3031 Outputs.chunk03031)) (.fork 3032 (.one 3032
    Outputs.chunk03032) (.one 3033 Outputs.chunk03033))) (.fork 3035 (.fork 3034 (.one 3034 Outputs.chunk03034)
    (.one 3035 Outputs.chunk03035)) (.fork 3036 (.one 3036 Outputs.chunk03036) (.one 3037 Outputs.chunk03037))))))))
  cstart := ChunkTree.get (.fork 8 (.fork 7 (.one 7 CopyStarts.chunk00007) (.one 8 CopyStarts.chunk00008)) (.fork 33
    (.one 33 CopyStarts.chunk00033) (.one 34 CopyStarts.chunk00034)))
  copy := ChunkTree.get (.fork 218 (.fork 213 (.fork 210 (.fork 209 (.fork 208 (.one 208 Copies.chunk00208) (.one 209
    Copies.chunk00209)) (.one 210 Copies.chunk00210)) (.fork 212 (.fork 211 (.one 211 Copies.chunk00211) (.one 212
    Copies.chunk00212)) (.one 213 Copies.chunk00213))) (.fork 216 (.fork 215 (.fork 214 (.one 214 Copies.chunk00214)
    (.one 215 Copies.chunk00215)) (.one 216 Copies.chunk00216)) (.fork 217 (.one 217 Copies.chunk00217) (.one 218
    Copies.chunk00218)))) (.fork 243 (.fork 221 (.fork 220 (.fork 219 (.one 219 Copies.chunk00219) (.one 220
    Copies.chunk00220)) (.one 221 Copies.chunk00221)) (.fork 223 (.fork 222 (.one 222 Copies.chunk00222) (.one 223
    Copies.chunk00223)) (.one 243 Copies.chunk00243))) (.fork 247 (.fork 246 (.fork 244 (.one 244 Copies.chunk00244)
    (.one 246 Copies.chunk00246)) (.one 247 Copies.chunk00247)) (.fork 248 (.one 248 Copies.chunk00248) (.one 249
    Copies.chunk00249)))))
  label := ChunkTree.get .none
  labc := ChunkTree.get .none

/-- All tests of one row on these chunks. -/
noncomputable def test : Nat → Bool := rowTest (filesOf chunks) (pick numbers)

/-- Rows 68608 to 68615. -/
theorem rows000 : run test 68608 8 = true := by decide +kernel
/-- Rows 68616 to 68623. -/
theorem rows001 : run test 68616 8 = true := by decide +kernel
/-- Rows 68624 to 68631. -/
theorem rows002 : run test 68624 8 = true := by decide +kernel
/-- Rows 68632 to 68639. -/
theorem rows003 : run test 68632 8 = true := by decide +kernel
/-- Rows 68640 to 68647. -/
theorem rows004 : run test 68640 8 = true := by decide +kernel
/-- Rows 68648 to 68655. -/
theorem rows005 : run test 68648 8 = true := by decide +kernel
/-- Rows 68656 to 68663. -/
theorem rows006 : run test 68656 8 = true := by decide +kernel
/-- Rows 68664 to 68671. -/
theorem rows007 : run test 68664 8 = true := by decide +kernel
/-- Rows 68672 to 68679. -/
theorem rows008 : run test 68672 8 = true := by decide +kernel
/-- Rows 68680 to 68687. -/
theorem rows009 : run test 68680 8 = true := by decide +kernel
/-- Rows 68688 to 68695. -/
theorem rows010 : run test 68688 8 = true := by decide +kernel
/-- Rows 68696 to 68703. -/
theorem rows011 : run test 68696 8 = true := by decide +kernel
/-- Rows 68704 to 68711. -/
theorem rows012 : run test 68704 8 = true := by decide +kernel
/-- Rows 68712 to 68719. -/
theorem rows013 : run test 68712 8 = true := by decide +kernel
/-- Rows 68720 to 68727. -/
theorem rows014 : run test 68720 8 = true := by decide +kernel
/-- Rows 68728 to 68735. -/
theorem rows015 : run test 68728 8 = true := by decide +kernel
/-- Rows 68736 to 68743. -/
theorem rows016 : run test 68736 8 = true := by decide +kernel
/-- Rows 68744 to 68751. -/
theorem rows017 : run test 68744 8 = true := by decide +kernel
/-- Rows 68752 to 68759. -/
theorem rows018 : run test 68752 8 = true := by decide +kernel
/-- Rows 68760 to 68767. -/
theorem rows019 : run test 68760 8 = true := by decide +kernel
/-- Rows 68768 to 68775. -/
theorem rows020 : run test 68768 8 = true := by decide +kernel
/-- Rows 68776 to 68783. -/
theorem rows021 : run test 68776 8 = true := by decide +kernel
/-- Rows 68784 to 68791. -/
theorem rows022 : run test 68784 8 = true := by decide +kernel
/-- Rows 68792 to 68799. -/
theorem rows023 : run test 68792 8 = true := by decide +kernel
/-- Rows 68800 to 68807. -/
theorem rows024 : run test 68800 8 = true := by decide +kernel
/-- Rows 68808 to 68815. -/
theorem rows025 : run test 68808 8 = true := by decide +kernel
/-- Rows 68816 to 68823. -/
theorem rows026 : run test 68816 8 = true := by decide +kernel
/-- Rows 68824 to 68831. -/
theorem rows027 : run test 68824 8 = true := by decide +kernel
/-- Rows 68832 to 68839. -/
theorem rows028 : run test 68832 8 = true := by decide +kernel
/-- Rows 68840 to 68847. -/
theorem rows029 : run test 68840 8 = true := by decide +kernel
/-- Rows 68848 to 68855. -/
theorem rows030 : run test 68848 8 = true := by decide +kernel
/-- Rows 68856 to 68863. -/
theorem rows031 : run test 68856 8 = true := by decide +kernel
/-- Rows 68864 to 68871. -/
theorem rows032 : run test 68864 8 = true := by decide +kernel
/-- Rows 68872 to 68879. -/
theorem rows033 : run test 68872 8 = true := by decide +kernel
/-- Rows 68880 to 68887. -/
theorem rows034 : run test 68880 8 = true := by decide +kernel
/-- Rows 68888 to 68895. -/
theorem rows035 : run test 68888 8 = true := by decide +kernel
/-- Rows 68896 to 68903. -/
theorem rows036 : run test 68896 8 = true := by decide +kernel
/-- Rows 68904 to 68911. -/
theorem rows037 : run test 68904 8 = true := by decide +kernel
/-- Rows 68912 to 68919. -/
theorem rows038 : run test 68912 8 = true := by decide +kernel
/-- Rows 68920 to 68927. -/
theorem rows039 : run test 68920 8 = true := by decide +kernel
/-- Rows 68928 to 68935. -/
theorem rows040 : run test 68928 8 = true := by decide +kernel
/-- Rows 68936 to 68943. -/
theorem rows041 : run test 68936 8 = true := by decide +kernel
/-- Rows 68944 to 68951. -/
theorem rows042 : run test 68944 8 = true := by decide +kernel
/-- Rows 68952 to 68959. -/
theorem rows043 : run test 68952 8 = true := by decide +kernel
/-- Rows 68960 to 68967. -/
theorem rows044 : run test 68960 8 = true := by decide +kernel
/-- Rows 68968 to 68975. -/
theorem rows045 : run test 68968 8 = true := by decide +kernel
/-- Rows 68976 to 68983. -/
theorem rows046 : run test 68976 8 = true := by decide +kernel
/-- Rows 68984 to 68991. -/
theorem rows047 : run test 68984 8 = true := by decide +kernel
/-- Rows 68992 to 68999. -/
theorem rows048 : run test 68992 8 = true := by decide +kernel
/-- Rows 69000 to 69007. -/
theorem rows049 : run test 69000 8 = true := by decide +kernel
/-- Rows 69008 to 69015. -/
theorem rows050 : run test 69008 8 = true := by decide +kernel
/-- Rows 69016 to 69023. -/
theorem rows051 : run test 69016 8 = true := by decide +kernel
/-- Rows 69024 to 69031. -/
theorem rows052 : run test 69024 8 = true := by decide +kernel
/-- Rows 69032 to 69039. -/
theorem rows053 : run test 69032 8 = true := by decide +kernel
/-- Rows 69040 to 69047. -/
theorem rows054 : run test 69040 8 = true := by decide +kernel
/-- Rows 69048 to 69055. -/
theorem rows055 : run test 69048 8 = true := by decide +kernel
/-- Rows 69056 to 69063. -/
theorem rows056 : run test 69056 8 = true := by decide +kernel
/-- Rows 69064 to 69071. -/
theorem rows057 : run test 69064 8 = true := by decide +kernel
/-- Rows 69072 to 69079. -/
theorem rows058 : run test 69072 8 = true := by decide +kernel
/-- Rows 69080 to 69087. -/
theorem rows059 : run test 69080 8 = true := by decide +kernel
/-- Rows 69088 to 69095. -/
theorem rows060 : run test 69088 8 = true := by decide +kernel
/-- Rows 69096 to 69103. -/
theorem rows061 : run test 69096 8 = true := by decide +kernel
/-- Rows 69104 to 69111. -/
theorem rows062 : run test 69104 8 = true := by decide +kernel
/-- Rows 69112 to 69119. -/
theorem rows063 : run test 69112 8 = true := by decide +kernel
/-- Rows 69120 to 69127. -/
theorem rows064 : run test 69120 8 = true := by decide +kernel
/-- Rows 69128 to 69135. -/
theorem rows065 : run test 69128 8 = true := by decide +kernel
/-- Rows 69136 to 69143. -/
theorem rows066 : run test 69136 8 = true := by decide +kernel
/-- Rows 69144 to 69151. -/
theorem rows067 : run test 69144 8 = true := by decide +kernel
/-- Rows 69152 to 69159. -/
theorem rows068 : run test 69152 8 = true := by decide +kernel
/-- Rows 69160 to 69167. -/
theorem rows069 : run test 69160 8 = true := by decide +kernel
/-- Rows 69168 to 69175. -/
theorem rows070 : run test 69168 8 = true := by decide +kernel
/-- Rows 69176 to 69183. -/
theorem rows071 : run test 69176 8 = true := by decide +kernel
/-- Rows 69184 to 69191. -/
theorem rows072 : run test 69184 8 = true := by decide +kernel
/-- Rows 69192 to 69199. -/
theorem rows073 : run test 69192 8 = true := by decide +kernel
/-- Rows 69200 to 69207. -/
theorem rows074 : run test 69200 8 = true := by decide +kernel
/-- Rows 69208 to 69215. -/
theorem rows075 : run test 69208 8 = true := by decide +kernel
/-- Rows 69216 to 69223. -/
theorem rows076 : run test 69216 8 = true := by decide +kernel
/-- Rows 69224 to 69231. -/
theorem rows077 : run test 69224 8 = true := by decide +kernel
/-- Rows 69232 to 69239. -/
theorem rows078 : run test 69232 8 = true := by decide +kernel
/-- Rows 69240 to 69247. -/
theorem rows079 : run test 69240 8 = true := by decide +kernel
/-- Rows 69248 to 69255. -/
theorem rows080 : run test 69248 8 = true := by decide +kernel
/-- Rows 69256 to 69263. -/
theorem rows081 : run test 69256 8 = true := by decide +kernel
/-- Rows 69264 to 69271. -/
theorem rows082 : run test 69264 8 = true := by decide +kernel
/-- Rows 69272 to 69279. -/
theorem rows083 : run test 69272 8 = true := by decide +kernel
/-- Rows 69280 to 69287. -/
theorem rows084 : run test 69280 8 = true := by decide +kernel
/-- Rows 69288 to 69295. -/
theorem rows085 : run test 69288 8 = true := by decide +kernel
/-- Rows 69296 to 69303. -/
theorem rows086 : run test 69296 8 = true := by decide +kernel
/-- Rows 69304 to 69311. -/
theorem rows087 : run test 69304 8 = true := by decide +kernel
/-- Rows 69312 to 69319. -/
theorem rows088 : run test 69312 8 = true := by decide +kernel
/-- Rows 69320 to 69327. -/
theorem rows089 : run test 69320 8 = true := by decide +kernel
/-- Rows 69328 to 69335. -/
theorem rows090 : run test 69328 8 = true := by decide +kernel
/-- Rows 69336 to 69343. -/
theorem rows091 : run test 69336 8 = true := by decide +kernel
/-- Rows 69344 to 69351. -/
theorem rows092 : run test 69344 8 = true := by decide +kernel
/-- Rows 69352 to 69359. -/
theorem rows093 : run test 69352 8 = true := by decide +kernel
/-- Rows 69360 to 69367. -/
theorem rows094 : run test 69360 8 = true := by decide +kernel
/-- Rows 69368 to 69375. -/
theorem rows095 : run test 69368 8 = true := by decide +kernel
/-- Rows 69376 to 69383. -/
theorem rows096 : run test 69376 8 = true := by decide +kernel
/-- Rows 69384 to 69391. -/
theorem rows097 : run test 69384 8 = true := by decide +kernel
/-- Rows 69392 to 69399. -/
theorem rows098 : run test 69392 8 = true := by decide +kernel
/-- Rows 69400 to 69407. -/
theorem rows099 : run test 69400 8 = true := by decide +kernel
/-- Rows 69408 to 69415. -/
theorem rows100 : run test 69408 8 = true := by decide +kernel
/-- Rows 69416 to 69423. -/
theorem rows101 : run test 69416 8 = true := by decide +kernel
/-- Rows 69424 to 69431. -/
theorem rows102 : run test 69424 8 = true := by decide +kernel
/-- Rows 69432 to 69439. -/
theorem rows103 : run test 69432 8 = true := by decide +kernel
/-- Rows 69440 to 69447. -/
theorem rows104 : run test 69440 8 = true := by decide +kernel
/-- Rows 69448 to 69455. -/
theorem rows105 : run test 69448 8 = true := by decide +kernel
/-- Rows 69456 to 69463. -/
theorem rows106 : run test 69456 8 = true := by decide +kernel
/-- Rows 69464 to 69471. -/
theorem rows107 : run test 69464 8 = true := by decide +kernel
/-- Rows 69472 to 69479. -/
theorem rows108 : run test 69472 8 = true := by decide +kernel
/-- Rows 69480 to 69487. -/
theorem rows109 : run test 69480 8 = true := by decide +kernel
/-- Rows 69488 to 69495. -/
theorem rows110 : run test 69488 8 = true := by decide +kernel
/-- Rows 69496 to 69503. -/
theorem rows111 : run test 69496 8 = true := by decide +kernel
/-- Rows 69504 to 69511. -/
theorem rows112 : run test 69504 8 = true := by decide +kernel
/-- Rows 69512 to 69519. -/
theorem rows113 : run test 69512 8 = true := by decide +kernel
/-- Rows 69520 to 69527. -/
theorem rows114 : run test 69520 8 = true := by decide +kernel
/-- Rows 69528 to 69535. -/
theorem rows115 : run test 69528 8 = true := by decide +kernel
/-- Rows 69536 to 69543. -/
theorem rows116 : run test 69536 8 = true := by decide +kernel
/-- Rows 69544 to 69551. -/
theorem rows117 : run test 69544 8 = true := by decide +kernel
/-- Rows 69552 to 69559. -/
theorem rows118 : run test 69552 8 = true := by decide +kernel
/-- Rows 69560 to 69567. -/
theorem rows119 : run test 69560 8 = true := by decide +kernel
/-- Rows 69568 to 69575. -/
theorem rows120 : run test 69568 8 = true := by decide +kernel
/-- Rows 69576 to 69583. -/
theorem rows121 : run test 69576 8 = true := by decide +kernel
/-- Rows 69584 to 69591. -/
theorem rows122 : run test 69584 8 = true := by decide +kernel
/-- Rows 69592 to 69599. -/
theorem rows123 : run test 69592 8 = true := by decide +kernel
/-- Rows 69600 to 69607. -/
theorem rows124 : run test 69600 8 = true := by decide +kernel
/-- Rows 69608 to 69615. -/
theorem rows125 : run test 69608 8 = true := by decide +kernel
/-- Rows 69616 to 69623. -/
theorem rows126 : run test 69616 8 = true := by decide +kernel
/-- Rows 69624 to 69631. -/
theorem rows127 : run test 69624 8 = true := by decide +kernel

/-- Rows 68608 to 68735 pass. -/
theorem upto0016 : Upto test 68608 128 :=
  Upto.nil (p := test) (a := 68608) |>.add rows000 |>.add rows001 |>.add rows002 |>.add rows003 |>.add rows004
    |>.add rows005 |>.add rows006 |>.add rows007 |>.add rows008 |>.add rows009 |>.add rows010 |>.add rows011
    |>.add rows012 |>.add rows013 |>.add rows014 |>.add rows015
/-- Rows 68608 to 68863 pass. -/
theorem upto0032 : Upto test 68608 256 :=
  upto0016 |>.add rows016 |>.add rows017 |>.add rows018 |>.add rows019 |>.add rows020 |>.add rows021 |>.add rows022
    |>.add rows023 |>.add rows024 |>.add rows025 |>.add rows026 |>.add rows027 |>.add rows028 |>.add rows029
    |>.add rows030 |>.add rows031
/-- Rows 68608 to 68991 pass. -/
theorem upto0048 : Upto test 68608 384 :=
  upto0032 |>.add rows032 |>.add rows033 |>.add rows034 |>.add rows035 |>.add rows036 |>.add rows037 |>.add rows038
    |>.add rows039 |>.add rows040 |>.add rows041 |>.add rows042 |>.add rows043 |>.add rows044 |>.add rows045
    |>.add rows046 |>.add rows047
/-- Rows 68608 to 69119 pass. -/
theorem upto0064 : Upto test 68608 512 :=
  upto0048 |>.add rows048 |>.add rows049 |>.add rows050 |>.add rows051 |>.add rows052 |>.add rows053 |>.add rows054
    |>.add rows055 |>.add rows056 |>.add rows057 |>.add rows058 |>.add rows059 |>.add rows060 |>.add rows061
    |>.add rows062 |>.add rows063
/-- Rows 68608 to 69247 pass. -/
theorem upto0080 : Upto test 68608 640 :=
  upto0064 |>.add rows064 |>.add rows065 |>.add rows066 |>.add rows067 |>.add rows068 |>.add rows069 |>.add rows070
    |>.add rows071 |>.add rows072 |>.add rows073 |>.add rows074 |>.add rows075 |>.add rows076 |>.add rows077
    |>.add rows078 |>.add rows079
/-- Rows 68608 to 69375 pass. -/
theorem upto0096 : Upto test 68608 768 :=
  upto0080 |>.add rows080 |>.add rows081 |>.add rows082 |>.add rows083 |>.add rows084 |>.add rows085 |>.add rows086
    |>.add rows087 |>.add rows088 |>.add rows089 |>.add rows090 |>.add rows091 |>.add rows092 |>.add rows093
    |>.add rows094 |>.add rows095
/-- Rows 68608 to 69503 pass. -/
theorem upto0112 : Upto test 68608 896 :=
  upto0096 |>.add rows096 |>.add rows097 |>.add rows098 |>.add rows099 |>.add rows100 |>.add rows101 |>.add rows102
    |>.add rows103 |>.add rows104 |>.add rows105 |>.add rows106 |>.add rows107 |>.add rows108 |>.add rows109
    |>.add rows110 |>.add rows111
/-- Rows 68608 to 69631 pass. -/
theorem rows : Upto test 68608 1024 :=
  upto0112 |>.add rows112 |>.add rows113 |>.add rows114 |>.add rows115 |>.add rows116 |>.add rows117 |>.add rows118
    |>.add rows119 |>.add rows120 |>.add rows121 |>.add rows122 |>.add rows123 |>.add rows124 |>.add rows125
    |>.add rows126 |>.add rows127

end Growth1324.Upper.Data.RowWindows.Rows.Part067

module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part175
public import Growth1324.Lower.Data.Facts.Slope.Part179
public import Growth1324.Lower.Data.Facts.Slope.Part183
public import Growth1324.Lower.Data.Facts.Slope.Part187
public import Growth1324.Lower.Data.Facts.Slope.Part191
public import Growth1324.Lower.Data.Facts.Slope.Part195
public import Growth1324.Lower.Data.Facts.Slope.Part199
public import Growth1324.Lower.Data.Facts.Slope.Part203
public import Growth1324.Lower.Data.Facts.Slope.Part207
public import Growth1324.Lower.Data.Facts.Slope.Part211
public import Growth1324.Lower.Data.Facts.Slope.Part215
public import Growth1324.Lower.Data.Facts.Slope.Part219
public import Growth1324.Lower.Data.Facts.Slope.Part223
public import Growth1324.Lower.Data.Facts.Slope.Part227
public import Growth1324.Lower.Data.Facts.Slope.Part231
public import Growth1324.Lower.Data.Facts.Slope.Part235
public import Growth1324.Lower.Data.Facts.Slope.Part239
public import Growth1324.Lower.Data.Facts.Slope.Part243
public import Growth1324.Lower.Data.Facts.Slope.Part247
public import Growth1324.Lower.Data.Facts.Slope.Part251
public import Growth1324.Lower.Data.Facts.Slope.Part255
public import Growth1324.Lower.Data.Facts.Slope.Part259
public import Growth1324.Lower.Data.Facts.Slope.Part263
public import Growth1324.Lower.Data.Facts.Slope.Part267
public import Growth1324.Lower.Data.Facts.Slope.Part271
public import Growth1324.Lower.Data.Facts.Slope.Part275
public import Growth1324.Lower.Data.Facts.Slope.Part279
public import Growth1324.Lower.Data.Facts.Slope.Part283
public import Growth1324.Lower.Data.Facts.Slope.Part287
public import Growth1324.Lower.Data.Facts.Slope.Part291
public import Growth1324.Lower.Data.Facts.Slope.Part295
public import Growth1324.Lower.Data.Facts.Slope.Part299
public import Growth1324.Lower.Data.Facts.Slope.Part303
public import Growth1324.Lower.Data.Facts.Slope.Part307
public import Growth1324.Lower.Data.Facts.Slope.Part311
public import Growth1324.Lower.Data.Facts.Slope.Part315
public import Growth1324.Lower.Data.Facts.Slope.Part319
public import Growth1324.Lower.Data.Facts.Slope.Part323
public import Growth1324.Lower.Data.Facts.Slope.Part327
public import Growth1324.Lower.Data.Facts.Slope.Part331
public import Growth1324.Lower.Data.Facts.Slope.Part335
public import Growth1324.Lower.Data.Facts.Slope.Part339
public import Growth1324.Lower.Data.Facts.Slope.Part343

/-! # Spans of 43 pages, 175 to 343

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list175 : List Wide := [Page175.cells1750,Page175.cells1751,Page175.cells1752,Page175.cells1753,Page175.cells1754,Page175.cells1755,Page175.cells1756,Page175.cells1757,Page175.cells1758,Page175.cells1759]

noncomputable def total175 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 75678741632)),(.ofNat (nat_lit 75678773644)),true⟩,⟨(.ofNat (nat_lit 183204928240)),(.ofNat (nat_lit 183204960255)),true⟩,⟨(.ofNat (nat_lit 203828570707853)),(.ofNat (nat_lit 203828570739863)),true⟩,⟨(.ofNat (nat_lit 78088449833048)),(.ofNat (nat_lit 78088449865059)),true⟩,⟨(.ofNat (nat_lit 16475279084343)),(.ofNat (nat_lit 16475279116355)),true⟩,⟨(.ofNat (nat_lit 32011858939867)),(.ofNat (nat_lit 32011858971880)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1688365011161504)),(.ofNat (nat_lit 1688365012167947)),true⟩,⟨(.ofNat (nat_lit 644429136601474)),(.ofNat (nat_lit 644429137074108)),true⟩,⟨(.ofNat (nat_lit 138454132573990)),(.ofNat (nat_lit 138454132716702)),true⟩,⟨(.ofNat (nat_lit 256075261501184)),(.ofNat (nat_lit 256075261716593)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1054638461)),(.ofNat (nat_lit 1054670472)),true⟩,⟨(.ofNat (nat_lit 2357030205)),(.ofNat (nat_lit 2357062215)),true⟩,⟨(.ofNat (nat_lit 954054831321)),(.ofNat (nat_lit 954054863331)),true⟩,⟨(.ofNat (nat_lit 518008367382)),(.ofNat (nat_lit 518008399392)),true⟩,⟨(.ofNat (nat_lit 90761422731)),(.ofNat (nat_lit 90761454741)),true⟩,⟨(.ofNat (nat_lit 258228735707)),(.ofNat (nat_lit 258228767717)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8432289581536)),(.ofNat (nat_lit 8432289617774)),true⟩,⟨(.ofNat (nat_lit 4327338672198)),(.ofNat (nat_lit 4327338706468)),true⟩,⟨(.ofNat (nat_lit 738052542103)),(.ofNat (nat_lit 738052574498)),true⟩,⟨(.ofNat (nat_lit 2039759632016)),(.ofNat (nat_lit 2039759665115)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 218715039508133060063)),(.ofNat (nat_lit 218715039508133062783)),true⟩⟩

theorem page175 : Span 1750 1760 list175 total175 :=
  ⟨.link (by decide +kernel) Page175.sums1750 <|
    .link (by decide +kernel) Page175.sums1751 <|
    .link (by decide +kernel) Page175.sums1752 <|
    .link (by decide +kernel) Page175.sums1753 <|
    .link (by decide +kernel) Page175.sums1754 <|
    .link (by decide +kernel) Page175.sums1755 <|
    .link (by decide +kernel) Page175.sums1756 <|
    .link (by decide +kernel) Page175.sums1757 <|
    .link (by decide +kernel) Page175.sums1758 <|
    .link (by decide +kernel) Page175.sums1759 <| .nil 1760,
    by decide +kernel⟩

noncomputable def list179 : List Wide := [Page179.cells1790,Page179.cells1791,Page179.cells1792,Page179.cells1793,Page179.cells1794,Page179.cells1795,Page179.cells1796,Page179.cells1797,Page179.cells1798,Page179.cells1799]

noncomputable def total179 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 76710834188)),(.ofNat (nat_lit 76710866200)),true⟩,⟨(.ofNat (nat_lit 185121042493)),(.ofNat (nat_lit 185121074506)),true⟩,⟨(.ofNat (nat_lit 214032467869802)),(.ofNat (nat_lit 214032467901816)),true⟩,⟨(.ofNat (nat_lit 81159194108593)),(.ofNat (nat_lit 81159194140608)),true⟩,⟨(.ofNat (nat_lit 17609422211858)),(.ofNat (nat_lit 17609422243869)),true⟩,⟨(.ofNat (nat_lit 32877002226844)),(.ofNat (nat_lit 32877002258859)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1741395494326149)),(.ofNat (nat_lit 1741395495349092)),true⟩,⟨(.ofNat (nat_lit 659741845901251)),(.ofNat (nat_lit 659741846381827)),true⟩,⟨(.ofNat (nat_lit 144938839174767)),(.ofNat (nat_lit 144938839321006)),true⟩,⟨(.ofNat (nat_lit 259964042023981)),(.ofNat (nat_lit 259964042242179)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2045805528)),(.ofNat (nat_lit 2045837538)),true⟩,⟨(.ofNat (nat_lit 4567540496)),(.ofNat (nat_lit 4567572506)),true⟩,⟨(.ofNat (nat_lit 1609893231161)),(.ofNat (nat_lit 1609893263171)),true⟩,⟨(.ofNat (nat_lit 821386095560)),(.ofNat (nat_lit 821386127570)),true⟩,⟨(.ofNat (nat_lit 171274883858)),(.ofNat (nat_lit 171274915868)),true⟩,⟨(.ofNat (nat_lit 400308010939)),(.ofNat (nat_lit 400308042950)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13392570390664)),(.ofNat (nat_lit 13392570428911)),true⟩,⟨(.ofNat (nat_lit 6433238100982)),(.ofNat (nat_lit 6433238136129)),true⟩,⟨(.ofNat (nat_lit 1309178314705)),(.ofNat (nat_lit 1309178347353)),true⟩,⟨(.ofNat (nat_lit 2946023636740)),(.ofNat (nat_lit 2946023670224)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 205860577676952776953)),(.ofNat (nat_lit 205860577676952779673)),true⟩⟩

theorem page179 : Span 1790 1800 list179 total179 :=
  ⟨.link (by decide +kernel) Page179.sums1790 <|
    .link (by decide +kernel) Page179.sums1791 <|
    .link (by decide +kernel) Page179.sums1792 <|
    .link (by decide +kernel) Page179.sums1793 <|
    .link (by decide +kernel) Page179.sums1794 <|
    .link (by decide +kernel) Page179.sums1795 <|
    .link (by decide +kernel) Page179.sums1796 <|
    .link (by decide +kernel) Page179.sums1797 <|
    .link (by decide +kernel) Page179.sums1798 <|
    .link (by decide +kernel) Page179.sums1799 <| .nil 1800,
    by decide +kernel⟩

noncomputable def list183 : List Wide := [Page183.cells1830,Page183.cells1831,Page183.cells1832,Page183.cells1833,Page183.cells1834,Page183.cells1835,Page183.cells1836,Page183.cells1837,Page183.cells1838,Page183.cells1839]

noncomputable def total183 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 96433136520)),(.ofNat (nat_lit 96433168533)),true⟩,⟨(.ofNat (nat_lit 233561813800)),(.ofNat (nat_lit 233561845814)),true⟩,⟨(.ofNat (nat_lit 311213718945899)),(.ofNat (nat_lit 311213718977911)),true⟩,⟨(.ofNat (nat_lit 118662944993804)),(.ofNat (nat_lit 118662945025817)),true⟩,⟨(.ofNat (nat_lit 24997974230278)),(.ofNat (nat_lit 24997974262291)),true⟩,⟨(.ofNat (nat_lit 47863912121727)),(.ofNat (nat_lit 47863912153742)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2673260933637781)),(.ofNat (nat_lit 2673260935254607)),true⟩,⟨(.ofNat (nat_lit 1014318933981392)),(.ofNat (nat_lit 1014318934719035)),true⟩,⟨(.ofNat (nat_lit 217281189673386)),(.ofNat (nat_lit 217281189881307)),true⟩,⟨(.ofNat (nat_lit 397615929984064)),(.ofNat (nat_lit 397615930306140)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3692901982)),(.ofNat (nat_lit 3692933993)),true⟩,⟨(.ofNat (nat_lit 8252617675)),(.ofNat (nat_lit 8252649686)),true⟩,⟨(.ofNat (nat_lit 4027828306767)),(.ofNat (nat_lit 4027828338779)),true⟩,⟨(.ofNat (nat_lit 2132995089389)),(.ofNat (nat_lit 2132995121399)),true⟩,⟨(.ofNat (nat_lit 373605920003)),(.ofNat (nat_lit 373605952013)),true⟩,⟨(.ofNat (nat_lit 1007817664383)),(.ofNat (nat_lit 1007817696393)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 36102985251466)),(.ofNat (nat_lit 36102985302379)),true⟩,⟨(.ofNat (nat_lit 18104548939445)),(.ofNat (nat_lit 18104548981238)),true⟩,⟨(.ofNat (nat_lit 3062160357098)),(.ofNat (nat_lit 3062160390760)),true⟩,⟨(.ofNat (nat_lit 8082582335618)),(.ofNat (nat_lit 8082582372046)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 270728519995315516087)),(.ofNat (nat_lit 270728519995315518807)),true⟩⟩

theorem page183 : Span 1830 1840 list183 total183 :=
  ⟨.link (by decide +kernel) Page183.sums1830 <|
    .link (by decide +kernel) Page183.sums1831 <|
    .link (by decide +kernel) Page183.sums1832 <|
    .link (by decide +kernel) Page183.sums1833 <|
    .link (by decide +kernel) Page183.sums1834 <|
    .link (by decide +kernel) Page183.sums1835 <|
    .link (by decide +kernel) Page183.sums1836 <|
    .link (by decide +kernel) Page183.sums1837 <|
    .link (by decide +kernel) Page183.sums1838 <|
    .link (by decide +kernel) Page183.sums1839 <| .nil 1840,
    by decide +kernel⟩

noncomputable def list187 : List Wide := [Page187.cells1870,Page187.cells1871,Page187.cells1872,Page187.cells1873,Page187.cells1874,Page187.cells1875,Page187.cells1876,Page187.cells1877,Page187.cells1878,Page187.cells1879]

noncomputable def total187 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 80235439508)),(.ofNat (nat_lit 80235471519)),true⟩,⟨(.ofNat (nat_lit 199241042788)),(.ofNat (nat_lit 199241074799)),true⟩,⟨(.ofNat (nat_lit 410707571351809)),(.ofNat (nat_lit 410707571383820)),true⟩,⟨(.ofNat (nat_lit 155114312017153)),(.ofNat (nat_lit 155114312049164)),true⟩,⟨(.ofNat (nat_lit 32325109405263)),(.ofNat (nat_lit 32325109437275)),true⟩,⟨(.ofNat (nat_lit 61728513421860)),(.ofNat (nat_lit 61728513453871)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3980834331709896)),(.ofNat (nat_lit 3980834334250571)),true⟩,⟨(.ofNat (nat_lit 1491217835299313)),(.ofNat (nat_lit 1491217836412379)),true⟩,⟨(.ofNat (nat_lit 316450188160159)),(.ofNat (nat_lit 316450188455785)),true⟩,⟨(.ofNat (nat_lit 576346086383719)),(.ofNat (nat_lit 576346086852387)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10170071371)),(.ofNat (nat_lit 10170103381)),true⟩,⟨(.ofNat (nat_lit 22744125385)),(.ofNat (nat_lit 22744157397)),true⟩,⟨(.ofNat (nat_lit 10635500954857)),(.ofNat (nat_lit 10635500986868)),true⟩,⟨(.ofNat (nat_lit 5604331702206)),(.ofNat (nat_lit 5604331734218)),true⟩,⟨(.ofNat (nat_lit 923901868624)),(.ofNat (nat_lit 923901900635)),true⟩,⟨(.ofNat (nat_lit 2603201493012)),(.ofNat (nat_lit 2603201525022)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 92720873519896)),(.ofNat (nat_lit 92720873599797)),true⟩,⟨(.ofNat (nat_lit 46247787605404)),(.ofNat (nat_lit 46247787661930)),true⟩,⟨(.ofNat (nat_lit 7298506052589)),(.ofNat (nat_lit 7298506088453)),true⟩,⟨(.ofNat (nat_lit 20262435528115)),(.ofNat (nat_lit 20262435570934)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 185874449368307080351)),(.ofNat (nat_lit 185874449368307083072)),true⟩⟩

theorem page187 : Span 1870 1880 list187 total187 :=
  ⟨.link (by decide +kernel) Page187.sums1870 <|
    .link (by decide +kernel) Page187.sums1871 <|
    .link (by decide +kernel) Page187.sums1872 <|
    .link (by decide +kernel) Page187.sums1873 <|
    .link (by decide +kernel) Page187.sums1874 <|
    .link (by decide +kernel) Page187.sums1875 <|
    .link (by decide +kernel) Page187.sums1876 <|
    .link (by decide +kernel) Page187.sums1877 <|
    .link (by decide +kernel) Page187.sums1878 <|
    .link (by decide +kernel) Page187.sums1879 <| .nil 1880,
    by decide +kernel⟩

noncomputable def list191 : List Wide := [Page191.cells1910,Page191.cells1911,Page191.cells1912,Page191.cells1913,Page191.cells1914,Page191.cells1915,Page191.cells1916,Page191.cells1917,Page191.cells1918,Page191.cells1919]

noncomputable def total191 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 94473916381)),(.ofNat (nat_lit 94473948396)),true⟩,⟨(.ofNat (nat_lit 227647503644)),(.ofNat (nat_lit 227647535657)),true⟩,⟨(.ofNat (nat_lit 284833805358023)),(.ofNat (nat_lit 284833805390037)),true⟩,⟨(.ofNat (nat_lit 107529508060998)),(.ofNat (nat_lit 107529508093011)),true⟩,⟨(.ofNat (nat_lit 23450011491989)),(.ofNat (nat_lit 23450011524001)),true⟩,⟨(.ofNat (nat_lit 43178660264782)),(.ofNat (nat_lit 43178660296797)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2316349805379523)),(.ofNat (nat_lit 2316349806737640)),true⟩,⟨(.ofNat (nat_lit 874463780202187)),(.ofNat (nat_lit 874463780832070)),true⟩,⟨(.ofNat (nat_lit 192716887759156)),(.ofNat (nat_lit 192716887943513)),true⟩,⟨(.ofNat (nat_lit 342505378965260)),(.ofNat (nat_lit 342505379244349)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2106885145)),(.ofNat (nat_lit 2106917155)),true⟩,⟨(.ofNat (nat_lit 4709768361)),(.ofNat (nat_lit 4709800371)),true⟩,⟨(.ofNat (nat_lit 1868294763831)),(.ofNat (nat_lit 1868294795841)),true⟩,⟨(.ofNat (nat_lit 947983146994)),(.ofNat (nat_lit 947983179005)),true⟩,⟨(.ofNat (nat_lit 195471822068)),(.ofNat (nat_lit 195471854079)),true⟩,⟨(.ofNat (nat_lit 455224524371)),(.ofNat (nat_lit 455224556381)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15805123693448)),(.ofNat (nat_lit 15805123733023)),true⟩,⟨(.ofNat (nat_lit 7550268702304)),(.ofNat (nat_lit 7550268738072)),true⟩,⟨(.ofNat (nat_lit 1519361465009)),(.ofNat (nat_lit 1519361497778)),true⟩,⟨(.ofNat (nat_lit 3409457441058)),(.ofNat (nat_lit 3409457474796)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 295588208003686329915)),(.ofNat (nat_lit 295588208003686332636)),true⟩⟩

theorem page191 : Span 1910 1920 list191 total191 :=
  ⟨.link (by decide +kernel) Page191.sums1910 <|
    .link (by decide +kernel) Page191.sums1911 <|
    .link (by decide +kernel) Page191.sums1912 <|
    .link (by decide +kernel) Page191.sums1913 <|
    .link (by decide +kernel) Page191.sums1914 <|
    .link (by decide +kernel) Page191.sums1915 <|
    .link (by decide +kernel) Page191.sums1916 <|
    .link (by decide +kernel) Page191.sums1917 <|
    .link (by decide +kernel) Page191.sums1918 <|
    .link (by decide +kernel) Page191.sums1919 <| .nil 1920,
    by decide +kernel⟩

noncomputable def list195 : List Wide := [Page195.cells1950,Page195.cells1951,Page195.cells1952,Page195.cells1953,Page195.cells1954,Page195.cells1955,Page195.cells1956,Page195.cells1957,Page195.cells1958,Page195.cells1959]

noncomputable def total195 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 94174076385)),(.ofNat (nat_lit 94174108399)),true⟩,⟨(.ofNat (nat_lit 223787342961)),(.ofNat (nat_lit 223787374974)),true⟩,⟨(.ofNat (nat_lit 214263478778520)),(.ofNat (nat_lit 214263478810533)),true⟩,⟨(.ofNat (nat_lit 80902282377002)),(.ofNat (nat_lit 80902282409014)),true⟩,⟨(.ofNat (nat_lit 18139148598600)),(.ofNat (nat_lit 18139148630612)),true⟩,⟨(.ofNat (nat_lit 32440590474770)),(.ofNat (nat_lit 32440590506784)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1470771807498736)),(.ofNat (nat_lit 1470771808292132)),true⟩,⟨(.ofNat (nat_lit 560614994051808)),(.ofNat (nat_lit 560614994446017)),true⟩,⟨(.ofNat (nat_lit 127001499544382)),(.ofNat (nat_lit 127001499672332)),true⟩,⟨(.ofNat (nat_lit 220993558525493)),(.ofNat (nat_lit 220993558710131)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 117989611)),(.ofNat (nat_lit 118021621)),true⟩,⟨(.ofNat (nat_lit 268352436)),(.ofNat (nat_lit 268384446)),true⟩,⟨(.ofNat (nat_lit 97196731855)),(.ofNat (nat_lit 97196763865)),true⟩,⟨(.ofNat (nat_lit 48345673757)),(.ofNat (nat_lit 48345705767)),true⟩,⟨(.ofNat (nat_lit 11204691599)),(.ofNat (nat_lit 11204723609)),true⟩,⟨(.ofNat (nat_lit 23670884846)),(.ofNat (nat_lit 23670916856)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 795321167246)),(.ofNat (nat_lit 795321199570)),true⟩,⟨(.ofNat (nat_lit 372177086377)),(.ofNat (nat_lit 372177118540)),true⟩,⟨(.ofNat (nat_lit 84735337621)),(.ofNat (nat_lit 84735369667)),true⟩,⟨(.ofNat (nat_lit 171381856457)),(.ofNat (nat_lit 171381888541)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 286054529050354289624)),(.ofNat (nat_lit 286054529050354292344)),true⟩⟩

theorem page195 : Span 1950 1960 list195 total195 :=
  ⟨.link (by decide +kernel) Page195.sums1950 <|
    .link (by decide +kernel) Page195.sums1951 <|
    .link (by decide +kernel) Page195.sums1952 <|
    .link (by decide +kernel) Page195.sums1953 <|
    .link (by decide +kernel) Page195.sums1954 <|
    .link (by decide +kernel) Page195.sums1955 <|
    .link (by decide +kernel) Page195.sums1956 <|
    .link (by decide +kernel) Page195.sums1957 <|
    .link (by decide +kernel) Page195.sums1958 <|
    .link (by decide +kernel) Page195.sums1959 <| .nil 1960,
    by decide +kernel⟩

noncomputable def list199 : List Wide := [Page199.cells1990,Page199.cells1991,Page199.cells1992,Page199.cells1993,Page199.cells1994,Page199.cells1995,Page199.cells1996,Page199.cells1997,Page199.cells1998,Page199.cells1999]

noncomputable def total199 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 135214765685)),(.ofNat (nat_lit 135214797697)),true⟩,⟨(.ofNat (nat_lit 323258182696)),(.ofNat (nat_lit 323258214708)),true⟩,⟨(.ofNat (nat_lit 393140482617243)),(.ofNat (nat_lit 393140482649258)),true⟩,⟨(.ofNat (nat_lit 148493946276988)),(.ofNat (nat_lit 148493946308999)),true⟩,⟨(.ofNat (nat_lit 32542882775079)),(.ofNat (nat_lit 32542882807092)),true⟩,⟨(.ofNat (nat_lit 58830339472246)),(.ofNat (nat_lit 58830339504260)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2874132202115923)),(.ofNat (nat_lit 2874132203699590)),true⟩,⟨(.ofNat (nat_lit 1093271318596068)),(.ofNat (nat_lit 1093271319350165)),true⟩,⟨(.ofNat (nat_lit 242313183761048)),(.ofNat (nat_lit 242313183980693)),true⟩,⟨(.ofNat (nat_lit 426532790186536)),(.ofNat (nat_lit 426532790519134)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 435948397)),(.ofNat (nat_lit 435980407)),true⟩,⟨(.ofNat (nat_lit 984538332)),(.ofNat (nat_lit 984570342)),true⟩,⟨(.ofNat (nat_lit 395178446572)),(.ofNat (nat_lit 395178478582)),true⟩,⟨(.ofNat (nat_lit 200131809943)),(.ofNat (nat_lit 200131841953)),true⟩,⟨(.ofNat (nat_lit 43261365591)),(.ofNat (nat_lit 43261397601)),true⟩,⟨(.ofNat (nat_lit 94889968543)),(.ofNat (nat_lit 94890000553)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3238977092598)),(.ofNat (nat_lit 3238977125912)),true⟩,⟨(.ofNat (nat_lit 1551375104593)),(.ofNat (nat_lit 1551375137259)),true⟩,⟨(.ofNat (nat_lit 326709377318)),(.ofNat (nat_lit 326709409470)),true⟩,⟨(.ofNat (nat_lit 694978186532)),(.ofNat (nat_lit 694978218847)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 367742902457945243870)),(.ofNat (nat_lit 367742902457945246590)),true⟩⟩

theorem page199 : Span 1990 2000 list199 total199 :=
  ⟨.link (by decide +kernel) Page199.sums1990 <|
    .link (by decide +kernel) Page199.sums1991 <|
    .link (by decide +kernel) Page199.sums1992 <|
    .link (by decide +kernel) Page199.sums1993 <|
    .link (by decide +kernel) Page199.sums1994 <|
    .link (by decide +kernel) Page199.sums1995 <|
    .link (by decide +kernel) Page199.sums1996 <|
    .link (by decide +kernel) Page199.sums1997 <|
    .link (by decide +kernel) Page199.sums1998 <|
    .link (by decide +kernel) Page199.sums1999 <| .nil 2000,
    by decide +kernel⟩

noncomputable def list203 : List Wide := [Page203.cells2030,Page203.cells2031,Page203.cells2032,Page203.cells2033,Page203.cells2034,Page203.cells2035,Page203.cells2036,Page203.cells2037,Page203.cells2038,Page203.cells2039]

noncomputable def total203 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 64550143330)),(.ofNat (nat_lit 64550175342)),true⟩,⟨(.ofNat (nat_lit 155520547252)),(.ofNat (nat_lit 155520579262)),true⟩,⟨(.ofNat (nat_lit 197304710129866)),(.ofNat (nat_lit 197304710161879)),true⟩,⟨(.ofNat (nat_lit 74027718174071)),(.ofNat (nat_lit 74027718206083)),true⟩,⟨(.ofNat (nat_lit 16043374548989)),(.ofNat (nat_lit 16043374581000)),true⟩,⟨(.ofNat (nat_lit 29341777013797)),(.ofNat (nat_lit 29341777045808)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1564183434062334)),(.ofNat (nat_lit 1564183434978610)),true⟩,⟨(.ofNat (nat_lit 589656232015923)),(.ofNat (nat_lit 589656232449084)),true⟩,⟨(.ofNat (nat_lit 129176246815291)),(.ofNat (nat_lit 129176246949787)),true⟩,⟨(.ofNat (nat_lit 229193854728498)),(.ofNat (nat_lit 229193854926169)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 916848634)),(.ofNat (nat_lit 916880644)),true⟩,⟨(.ofNat (nat_lit 2050067500)),(.ofNat (nat_lit 2050099510)),true⟩,⟨(.ofNat (nat_lit 732075903838)),(.ofNat (nat_lit 732075935848)),true⟩,⟨(.ofNat (nat_lit 379350959361)),(.ofNat (nat_lit 379350991371)),true⟩,⟨(.ofNat (nat_lit 73565249413)),(.ofNat (nat_lit 73565281423)),true⟩,⟨(.ofNat (nat_lit 182507904951)),(.ofNat (nat_lit 182507936961)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6039326339266)),(.ofNat (nat_lit 6039326374055)),true⟩,⟨(.ofNat (nat_lit 2955217568758)),(.ofNat (nat_lit 2955217602189)),true⟩,⟨(.ofNat (nat_lit 554531932666)),(.ofNat (nat_lit 554531964947)),true⟩,⟨(.ofNat (nat_lit 1337737242737)),(.ofNat (nat_lit 1337737275405)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 231342210569524531912)),(.ofNat (nat_lit 231342210569524534633)),true⟩⟩

theorem page203 : Span 2030 2040 list203 total203 :=
  ⟨.link (by decide +kernel) Page203.sums2030 <|
    .link (by decide +kernel) Page203.sums2031 <|
    .link (by decide +kernel) Page203.sums2032 <|
    .link (by decide +kernel) Page203.sums2033 <|
    .link (by decide +kernel) Page203.sums2034 <|
    .link (by decide +kernel) Page203.sums2035 <|
    .link (by decide +kernel) Page203.sums2036 <|
    .link (by decide +kernel) Page203.sums2037 <|
    .link (by decide +kernel) Page203.sums2038 <|
    .link (by decide +kernel) Page203.sums2039 <| .nil 2040,
    by decide +kernel⟩

noncomputable def list207 : List Wide := [Page207.cells2070,Page207.cells2071,Page207.cells2072,Page207.cells2073,Page207.cells2074,Page207.cells2075,Page207.cells2076,Page207.cells2077,Page207.cells2078,Page207.cells2079]

noncomputable def total207 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 76186490759)),(.ofNat (nat_lit 76186522774)),true⟩,⟨(.ofNat (nat_lit 181465092462)),(.ofNat (nat_lit 181465124475)),true⟩,⟨(.ofNat (nat_lit 193876903405460)),(.ofNat (nat_lit 193876903437471)),true⟩,⟨(.ofNat (nat_lit 72490446062700)),(.ofNat (nat_lit 72490446094713)),true⟩,⟨(.ofNat (nat_lit 15827445424887)),(.ofNat (nat_lit 15827445456900)),true⟩,⟨(.ofNat (nat_lit 28465431536109)),(.ofNat (nat_lit 28465431568123)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1341976562235428)),(.ofNat (nat_lit 1341976562979250)),true⟩,⟨(.ofNat (nat_lit 508591254883077)),(.ofNat (nat_lit 508591255250318)),true⟩,⟨(.ofNat (nat_lit 112419790661078)),(.ofNat (nat_lit 112419790780896)),true⟩,⟨(.ofNat (nat_lit 197514227806574)),(.ofNat (nat_lit 197514227978573)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13349486)),(.ofNat (nat_lit 13381496)),true⟩,⟨(.ofNat (nat_lit 32339563)),(.ofNat (nat_lit 32371573)),true⟩,⟨(.ofNat (nat_lit 23482213131)),(.ofNat (nat_lit 23482245141)),true⟩,⟨(.ofNat (nat_lit 11444907926)),(.ofNat (nat_lit 11444939936)),true⟩,⟨(.ofNat (nat_lit 2449451167)),(.ofNat (nat_lit 2449483177)),true⟩,⟨(.ofNat (nat_lit 5312011205)),(.ofNat (nat_lit 5312043215)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 208903810858)),(.ofNat (nat_lit 208903842955)),true⟩,⟨(.ofNat (nat_lit 97545472472)),(.ofNat (nat_lit 97545504525)),true⟩,⟨(.ofNat (nat_lit 20284535635)),(.ofNat (nat_lit 20284567654)),true⟩,⟨(.ofNat (nat_lit 43167626391)),(.ofNat (nat_lit 43167658421)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 301992315622203196138)),(.ofNat (nat_lit 301992315622203198858)),true⟩⟩

theorem page207 : Span 2070 2080 list207 total207 :=
  ⟨.link (by decide +kernel) Page207.sums2070 <|
    .link (by decide +kernel) Page207.sums2071 <|
    .link (by decide +kernel) Page207.sums2072 <|
    .link (by decide +kernel) Page207.sums2073 <|
    .link (by decide +kernel) Page207.sums2074 <|
    .link (by decide +kernel) Page207.sums2075 <|
    .link (by decide +kernel) Page207.sums2076 <|
    .link (by decide +kernel) Page207.sums2077 <|
    .link (by decide +kernel) Page207.sums2078 <|
    .link (by decide +kernel) Page207.sums2079 <| .nil 2080,
    by decide +kernel⟩

noncomputable def list211 : List Wide := [Page211.cells2110,Page211.cells2111,Page211.cells2112,Page211.cells2113,Page211.cells2114,Page211.cells2115,Page211.cells2116,Page211.cells2117,Page211.cells2118,Page211.cells2119]

noncomputable def total211 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 157976599955)),(.ofNat (nat_lit 157976631969)),true⟩,⟨(.ofNat (nat_lit 379791627460)),(.ofNat (nat_lit 379791659475)),true⟩,⟨(.ofNat (nat_lit 596464740791857)),(.ofNat (nat_lit 596464740823872)),true⟩,⟨(.ofNat (nat_lit 221744234530685)),(.ofNat (nat_lit 221744234562698)),true⟩,⟨(.ofNat (nat_lit 48472958430943)),(.ofNat (nat_lit 48472958462957)),true⟩,⟨(.ofNat (nat_lit 85893880635284)),(.ofNat (nat_lit 85893880667297)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4594883764612292)),(.ofNat (nat_lit 4594883767199110)),true⟩,⟨(.ofNat (nat_lit 1723638855889870)),(.ofNat (nat_lit 1723638857085286)),true⟩,⟨(.ofNat (nat_lit 380452899760732)),(.ofNat (nat_lit 380452900092526)),true⟩,⟨(.ofNat (nat_lit 660558071765922)),(.ofNat (nat_lit 660558072275877)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2525976699)),(.ofNat (nat_lit 2526008709)),true⟩,⟨(.ofNat (nat_lit 5650716580)),(.ofNat (nat_lit 5650748590)),true⟩,⟨(.ofNat (nat_lit 2566404509902)),(.ofNat (nat_lit 2566404541912)),true⟩,⟨(.ofNat (nat_lit 1259202173506)),(.ofNat (nat_lit 1259202205516)),true⟩,⟨(.ofNat (nat_lit 272972302305)),(.ofNat (nat_lit 272972334315)),true⟩,⟨(.ofNat (nat_lit 572855134966)),(.ofNat (nat_lit 572855166976)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 21319742488357)),(.ofNat (nat_lit 21319742529908)),true⟩,⟨(.ofNat (nat_lit 9921215995319)),(.ofNat (nat_lit 9921216031957)),true⟩,⟨(.ofNat (nat_lit 2078702374772)),(.ofNat (nat_lit 2078702407772)),true⟩,⟨(.ofNat (nat_lit 4256239421590)),(.ofNat (nat_lit 4256239455642)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 396777204659616163311)),(.ofNat (nat_lit 396777204659616166033)),true⟩⟩

theorem page211 : Span 2110 2120 list211 total211 :=
  ⟨.link (by decide +kernel) Page211.sums2110 <|
    .link (by decide +kernel) Page211.sums2111 <|
    .link (by decide +kernel) Page211.sums2112 <|
    .link (by decide +kernel) Page211.sums2113 <|
    .link (by decide +kernel) Page211.sums2114 <|
    .link (by decide +kernel) Page211.sums2115 <|
    .link (by decide +kernel) Page211.sums2116 <|
    .link (by decide +kernel) Page211.sums2117 <|
    .link (by decide +kernel) Page211.sums2118 <|
    .link (by decide +kernel) Page211.sums2119 <| .nil 2120,
    by decide +kernel⟩

noncomputable def list215 : List Wide := [Page215.cells2150,Page215.cells2151,Page215.cells2152,Page215.cells2153,Page215.cells2154,Page215.cells2155,Page215.cells2156,Page215.cells2157,Page215.cells2158,Page215.cells2159]

noncomputable def total215 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 57104134547)),(.ofNat (nat_lit 57104166558)),true⟩,⟨(.ofNat (nat_lit 141937021447)),(.ofNat (nat_lit 141937053459)),true⟩,⟨(.ofNat (nat_lit 321331422810702)),(.ofNat (nat_lit 321331422842713)),true⟩,⟨(.ofNat (nat_lit 119813400174585)),(.ofNat (nat_lit 119813400206596)),true⟩,⟨(.ofNat (nat_lit 25294216303782)),(.ofNat (nat_lit 25294216335792)),true⟩,⟨(.ofNat (nat_lit 46895626560615)),(.ofNat (nat_lit 46895626592626)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3082730234827783)),(.ofNat (nat_lit 3082730236806797)),true⟩,⟨(.ofNat (nat_lit 1145351593187725)),(.ofNat (nat_lit 1145351594057329)),true⟩,⟨(.ofNat (nat_lit 245328881381994)),(.ofNat (nat_lit 245328881619311)),true⟩,⟨(.ofNat (nat_lit 438012659561382)),(.ofNat (nat_lit 438012659930115)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7347235312)),(.ofNat (nat_lit 7347267324)),true⟩,⟨(.ofNat (nat_lit 16422246598)),(.ofNat (nat_lit 16422278609)),true⟩,⟨(.ofNat (nat_lit 8561970310436)),(.ofNat (nat_lit 8561970342447)),true⟩,⟨(.ofNat (nat_lit 4225449774625)),(.ofNat (nat_lit 4225449806635)),true⟩,⟨(.ofNat (nat_lit 746690078270)),(.ofNat (nat_lit 746690110280)),true⟩,⟨(.ofNat (nat_lit 1875385626984)),(.ofNat (nat_lit 1875385658995)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 74745527468642)),(.ofNat (nat_lit 74745527549310)),true⟩,⟨(.ofNat (nat_lit 34846193931223)),(.ofNat (nat_lit 34846193986180)),true⟩,⟨(.ofNat (nat_lit 5862987391586)),(.ofNat (nat_lit 5862987427424)),true⟩,⟨(.ofNat (nat_lit 14506576299807)),(.ofNat (nat_lit 14506576341332)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 136606214912975429535)),(.ofNat (nat_lit 136606214912975432255)),true⟩⟩

theorem page215 : Span 2150 2160 list215 total215 :=
  ⟨.link (by decide +kernel) Page215.sums2150 <|
    .link (by decide +kernel) Page215.sums2151 <|
    .link (by decide +kernel) Page215.sums2152 <|
    .link (by decide +kernel) Page215.sums2153 <|
    .link (by decide +kernel) Page215.sums2154 <|
    .link (by decide +kernel) Page215.sums2155 <|
    .link (by decide +kernel) Page215.sums2156 <|
    .link (by decide +kernel) Page215.sums2157 <|
    .link (by decide +kernel) Page215.sums2158 <|
    .link (by decide +kernel) Page215.sums2159 <| .nil 2160,
    by decide +kernel⟩

noncomputable def list219 : List Wide := [Page219.cells2190,Page219.cells2191,Page219.cells2192,Page219.cells2193,Page219.cells2194,Page219.cells2195,Page219.cells2196,Page219.cells2197,Page219.cells2198,Page219.cells2199]

noncomputable def total219 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 54438698473)),(.ofNat (nat_lit 54438730485)),true⟩,⟨(.ofNat (nat_lit 130976364839)),(.ofNat (nat_lit 130976396851)),true⟩,⟨(.ofNat (nat_lit 147657369387691)),(.ofNat (nat_lit 147657369419701)),true⟩,⟨(.ofNat (nat_lit 54495498082930)),(.ofNat (nat_lit 54495498114941)),true⟩,⟨(.ofNat (nat_lit 12135620513097)),(.ofNat (nat_lit 12135620545109)),true⟩,⟨(.ofNat (nat_lit 21722806811644)),(.ofNat (nat_lit 21722806843656)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1130646795783807)),(.ofNat (nat_lit 1130646796444992)),true⟩,⟨(.ofNat (nat_lit 421162997161007)),(.ofNat (nat_lit 421162997479559)),true⟩,⟨(.ofNat (nat_lit 94574551397519)),(.ofNat (nat_lit 94574551503953)),true⟩,⟨(.ofNat (nat_lit 164535726264689)),(.ofNat (nat_lit 164535726415802)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 37350733)),(.ofNat (nat_lit 37382743)),true⟩,⟨(.ofNat (nat_lit 85169703)),(.ofNat (nat_lit 85201713)),true⟩,⟨(.ofNat (nat_lit 35499472436)),(.ofNat (nat_lit 35499504446)),true⟩,⟨(.ofNat (nat_lit 16737806682)),(.ofNat (nat_lit 16737838692)),true⟩,⟨(.ofNat (nat_lit 3879028387)),(.ofNat (nat_lit 3879060397)),true⟩,⟨(.ofNat (nat_lit 8202245549)),(.ofNat (nat_lit 8202277559)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 297912265309)),(.ofNat (nat_lit 297912297447)),true⟩,⟨(.ofNat (nat_lit 133190604877)),(.ofNat (nat_lit 133190636947)),true⟩,⟨(.ofNat (nat_lit 30182198267)),(.ofNat (nat_lit 30182230292)),true⟩,⟨(.ofNat (nat_lit 61601731356)),(.ofNat (nat_lit 61601763397)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 228199699674910243502)),(.ofNat (nat_lit 228199699674910246224)),true⟩⟩

theorem page219 : Span 2190 2200 list219 total219 :=
  ⟨.link (by decide +kernel) Page219.sums2190 <|
    .link (by decide +kernel) Page219.sums2191 <|
    .link (by decide +kernel) Page219.sums2192 <|
    .link (by decide +kernel) Page219.sums2193 <|
    .link (by decide +kernel) Page219.sums2194 <|
    .link (by decide +kernel) Page219.sums2195 <|
    .link (by decide +kernel) Page219.sums2196 <|
    .link (by decide +kernel) Page219.sums2197 <|
    .link (by decide +kernel) Page219.sums2198 <|
    .link (by decide +kernel) Page219.sums2199 <| .nil 2200,
    by decide +kernel⟩

noncomputable def list223 : List Wide := [Page223.cells2230,Page223.cells2231,Page223.cells2232,Page223.cells2233,Page223.cells2234,Page223.cells2235,Page223.cells2236,Page223.cells2237,Page223.cells2238,Page223.cells2239]

noncomputable def total223 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 76809775944)),(.ofNat (nat_lit 76809807956)),true⟩,⟨(.ofNat (nat_lit 183663007860)),(.ofNat (nat_lit 183663039872)),true⟩,⟨(.ofNat (nat_lit 215532426813284)),(.ofNat (nat_lit 215532426845299)),true⟩,⟨(.ofNat (nat_lit 79348465852436)),(.ofNat (nat_lit 79348465884449)),true⟩,⟨(.ofNat (nat_lit 17703768992508)),(.ofNat (nat_lit 17703769024522)),true⟩,⟨(.ofNat (nat_lit 31306002065396)),(.ofNat (nat_lit 31306002097407)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1610869684745255)),(.ofNat (nat_lit 1610869685672562)),true⟩,⟨(.ofNat (nat_lit 599790924961771)),(.ofNat (nat_lit 599790925402290)),true⟩,⟨(.ofNat (nat_lit 134833698546468)),(.ofNat (nat_lit 134833698684764)),true⟩,⟨(.ofNat (nat_lit 232892600056824)),(.ofNat (nat_lit 232892600258078)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 662150407)),(.ofNat (nat_lit 662182417)),true⟩,⟨(.ofNat (nat_lit 1480167799)),(.ofNat (nat_lit 1480199809)),true⟩,⟨(.ofNat (nat_lit 623047032470)),(.ofNat (nat_lit 623047064480)),true⟩,⟨(.ofNat (nat_lit 295365258198)),(.ofNat (nat_lit 295365290208)),true⟩,⟨(.ofNat (nat_lit 68718585724)),(.ofNat (nat_lit 68718617734)),true⟩,⟨(.ofNat (nat_lit 139595142625)),(.ofNat (nat_lit 139595174635)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5220182488132)),(.ofNat (nat_lit 5220182522578)),true⟩,⟨(.ofNat (nat_lit 2334766216804)),(.ofNat (nat_lit 2334766249951)),true⟩,⟨(.ofNat (nat_lit 530102094288)),(.ofNat (nat_lit 530102126559)),true⟩,⟨(.ofNat (nat_lit 1037658575567)),(.ofNat (nat_lit 1037658608095)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 315118316108394241156)),(.ofNat (nat_lit 315118316108394243876)),true⟩⟩

theorem page223 : Span 2230 2240 list223 total223 :=
  ⟨.link (by decide +kernel) Page223.sums2230 <|
    .link (by decide +kernel) Page223.sums2231 <|
    .link (by decide +kernel) Page223.sums2232 <|
    .link (by decide +kernel) Page223.sums2233 <|
    .link (by decide +kernel) Page223.sums2234 <|
    .link (by decide +kernel) Page223.sums2235 <|
    .link (by decide +kernel) Page223.sums2236 <|
    .link (by decide +kernel) Page223.sums2237 <|
    .link (by decide +kernel) Page223.sums2238 <|
    .link (by decide +kernel) Page223.sums2239 <| .nil 2240,
    by decide +kernel⟩

noncomputable def list227 : List Wide := [Page227.cells2270,Page227.cells2271,Page227.cells2272,Page227.cells2273,Page227.cells2274,Page227.cells2275,Page227.cells2276,Page227.cells2277,Page227.cells2278,Page227.cells2279]

noncomputable def total227 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 49638455140)),(.ofNat (nat_lit 49638487150)),true⟩,⟨(.ofNat (nat_lit 118619042036)),(.ofNat (nat_lit 118619074048)),true⟩,⟨(.ofNat (nat_lit 167364802415647)),(.ofNat (nat_lit 167364802447657)),true⟩,⟨(.ofNat (nat_lit 59990397979765)),(.ofNat (nat_lit 59990398011776)),true⟩,⟨(.ofNat (nat_lit 13814647351077)),(.ofNat (nat_lit 13814647383088)),true⟩,⟨(.ofNat (nat_lit 22893684308158)),(.ofNat (nat_lit 22893684340170)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1218255902561220)),(.ofNat (nat_lit 1218255903246394)),true⟩,⟨(.ofNat (nat_lit 444945966084541)),(.ofNat (nat_lit 444945966415740)),true⟩,⟨(.ofNat (nat_lit 102763122509859)),(.ofNat (nat_lit 102763122621288)),true⟩,⟨(.ofNat (nat_lit 168767997621156)),(.ofNat (nat_lit 168767997776478)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 334776646)),(.ofNat (nat_lit 334808656)),true⟩,⟨(.ofNat (nat_lit 747990404)),(.ofNat (nat_lit 748022414)),true⟩,⟨(.ofNat (nat_lit 344748506663)),(.ofNat (nat_lit 344748538673)),true⟩,⟨(.ofNat (nat_lit 145211082849)),(.ofNat (nat_lit 145211114859)),true⟩,⟨(.ofNat (nat_lit 39708923268)),(.ofNat (nat_lit 39708955278)),true⟩,⟨(.ofNat (nat_lit 64601038718)),(.ofNat (nat_lit 64601070728)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2779625149243)),(.ofNat (nat_lit 2779625182418)),true⟩,⟨(.ofNat (nat_lit 1110348973933)),(.ofNat (nat_lit 1110349006429)),true⟩,⟨(.ofNat (nat_lit 295502210092)),(.ofNat (nat_lit 295502242233)),true⟩,⟨(.ofNat (nat_lit 463251412883)),(.ofNat (nat_lit 463251445106)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 172649882893855271877)),(.ofNat (nat_lit 172649882893855274597)),true⟩⟩

theorem page227 : Span 2270 2280 list227 total227 :=
  ⟨.link (by decide +kernel) Page227.sums2270 <|
    .link (by decide +kernel) Page227.sums2271 <|
    .link (by decide +kernel) Page227.sums2272 <|
    .link (by decide +kernel) Page227.sums2273 <|
    .link (by decide +kernel) Page227.sums2274 <|
    .link (by decide +kernel) Page227.sums2275 <|
    .link (by decide +kernel) Page227.sums2276 <|
    .link (by decide +kernel) Page227.sums2277 <|
    .link (by decide +kernel) Page227.sums2278 <|
    .link (by decide +kernel) Page227.sums2279 <| .nil 2280,
    by decide +kernel⟩

noncomputable def list231 : List Wide := [Page231.cells2310,Page231.cells2311,Page231.cells2312,Page231.cells2313,Page231.cells2314,Page231.cells2315,Page231.cells2316,Page231.cells2317,Page231.cells2318,Page231.cells2319]

noncomputable def total231 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 66478637216)),(.ofNat (nat_lit 66478669228)),true⟩,⟨(.ofNat (nat_lit 158481437187)),(.ofNat (nat_lit 158481469199)),true⟩,⟨(.ofNat (nat_lit 175618202865362)),(.ofNat (nat_lit 175618202897377)),true⟩,⟨(.ofNat (nat_lit 64047325963704)),(.ofNat (nat_lit 64047325995718)),true⟩,⟨(.ofNat (nat_lit 14466077926221)),(.ofNat (nat_lit 14466077958234)),true⟩,⟨(.ofNat (nat_lit 25008028730721)),(.ofNat (nat_lit 25008028762734)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1219588555664728)),(.ofNat (nat_lit 1219588556346312)),true⟩,⟨(.ofNat (nat_lit 452575604682850)),(.ofNat (nat_lit 452575605017541)),true⟩,⟨(.ofNat (nat_lit 103046464306759)),(.ofNat (nat_lit 103046464418966)),true⟩,⟨(.ofNat (nat_lit 174960776829753)),(.ofNat (nat_lit 174960776987926)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 22165640)),(.ofNat (nat_lit 22197650)),true⟩,⟨(.ofNat (nat_lit 51223199)),(.ofNat (nat_lit 51255209)),true⟩,⟨(.ofNat (nat_lit 25045580570)),(.ofNat (nat_lit 25045612580)),true⟩,⟨(.ofNat (nat_lit 11423816575)),(.ofNat (nat_lit 11423848585)),true⟩,⟨(.ofNat (nat_lit 2795828690)),(.ofNat (nat_lit 2795860700)),true⟩,⟨(.ofNat (nat_lit 5404565866)),(.ofNat (nat_lit 5404597876)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 212910662061)),(.ofNat (nat_lit 212910694160)),true⟩,⟨(.ofNat (nat_lit 92121310091)),(.ofNat (nat_lit 92121342142)),true⟩,⟨(.ofNat (nat_lit 22032117721)),(.ofNat (nat_lit 22032149740)),true⟩,⟨(.ofNat (nat_lit 41117208310)),(.ofNat (nat_lit 41117240340)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 286318308750146157513)),(.ofNat (nat_lit 286318308750146160233)),true⟩⟩

theorem page231 : Span 2310 2320 list231 total231 :=
  ⟨.link (by decide +kernel) Page231.sums2310 <|
    .link (by decide +kernel) Page231.sums2311 <|
    .link (by decide +kernel) Page231.sums2312 <|
    .link (by decide +kernel) Page231.sums2313 <|
    .link (by decide +kernel) Page231.sums2314 <|
    .link (by decide +kernel) Page231.sums2315 <|
    .link (by decide +kernel) Page231.sums2316 <|
    .link (by decide +kernel) Page231.sums2317 <|
    .link (by decide +kernel) Page231.sums2318 <|
    .link (by decide +kernel) Page231.sums2319 <| .nil 2320,
    by decide +kernel⟩

noncomputable def list235 : List Wide := [Page235.cells2350,Page235.cells2351,Page235.cells2352,Page235.cells2353,Page235.cells2354,Page235.cells2355,Page235.cells2356,Page235.cells2357,Page235.cells2358,Page235.cells2359]

noncomputable def total235 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 132723869128)),(.ofNat (nat_lit 132723901140)),true⟩,⟨(.ofNat (nat_lit 320591603877)),(.ofNat (nat_lit 320591635892)),true⟩,⟨(.ofNat (nat_lit 528863363311014)),(.ofNat (nat_lit 528863363343025)),true⟩,⟨(.ofNat (nat_lit 193313044017361)),(.ofNat (nat_lit 193313044049373)),true⟩,⟨(.ofNat (nat_lit 43469938049330)),(.ofNat (nat_lit 43469938081344)),true⟩,⟨(.ofNat (nat_lit 74833197223406)),(.ofNat (nat_lit 74833197255417)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4220070827108397)),(.ofNat (nat_lit 4220070829522167)),true⟩,⟨(.ofNat (nat_lit 1558343176139254)),(.ofNat (nat_lit 1558343177239479)),true⟩,⟨(.ofNat (nat_lit 351782512824585)),(.ofNat (nat_lit 351782513133269)),true⟩,⟨(.ofNat (nat_lit 595642772456089)),(.ofNat (nat_lit 595642772925376)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2119685560)),(.ofNat (nat_lit 2119717571)),true⟩,⟨(.ofNat (nat_lit 4751753090)),(.ofNat (nat_lit 4751785100)),true⟩,⟨(.ofNat (nat_lit 2419982120751)),(.ofNat (nat_lit 2419982152761)),true⟩,⟨(.ofNat (nat_lit 1099259074708)),(.ofNat (nat_lit 1099259106719)),true⟩,⟨(.ofNat (nat_lit 272883488537)),(.ofNat (nat_lit 272883520547)),true⟩,⟨(.ofNat (nat_lit 500130036135)),(.ofNat (nat_lit 500130068146)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 20344004925864)),(.ofNat (nat_lit 20344004967082)),true⟩,⟨(.ofNat (nat_lit 8760731307910)),(.ofNat (nat_lit 8760731344054)),true⟩,⟨(.ofNat (nat_lit 2116925964617)),(.ofNat (nat_lit 2116925997644)),true⟩,⟨(.ofNat (nat_lit 3757386917254)),(.ofNat (nat_lit 3757386951088)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 357304789601639442628)),(.ofNat (nat_lit 357304789601639445348)),true⟩⟩

theorem page235 : Span 2350 2360 list235 total235 :=
  ⟨.link (by decide +kernel) Page235.sums2350 <|
    .link (by decide +kernel) Page235.sums2351 <|
    .link (by decide +kernel) Page235.sums2352 <|
    .link (by decide +kernel) Page235.sums2353 <|
    .link (by decide +kernel) Page235.sums2354 <|
    .link (by decide +kernel) Page235.sums2355 <|
    .link (by decide +kernel) Page235.sums2356 <|
    .link (by decide +kernel) Page235.sums2357 <|
    .link (by decide +kernel) Page235.sums2358 <|
    .link (by decide +kernel) Page235.sums2359 <| .nil 2360,
    by decide +kernel⟩

noncomputable def list239 : List Wide := [Page239.cells2390,Page239.cells2391,Page239.cells2392,Page239.cells2393,Page239.cells2394,Page239.cells2395,Page239.cells2396,Page239.cells2397,Page239.cells2398,Page239.cells2399]

noncomputable def total239 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 62991692588)),(.ofNat (nat_lit 62991724602)),true⟩,⟨(.ofNat (nat_lit 150026699942)),(.ofNat (nat_lit 150026731954)),true⟩,⟨(.ofNat (nat_lit 176568919128666)),(.ofNat (nat_lit 176568919160681)),true⟩,⟨(.ofNat (nat_lit 63434716167191)),(.ofNat (nat_lit 63434716199203)),true⟩,⟨(.ofNat (nat_lit 14541802938092)),(.ofNat (nat_lit 14541802970104)),true⟩,⟨(.ofNat (nat_lit 24415542893885)),(.ofNat (nat_lit 24415542925898)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1213741587976368)),(.ofNat (nat_lit 1213741588651782)),true⟩,⟨(.ofNat (nat_lit 445198202014566)),(.ofNat (nat_lit 445198202345623)),true⟩,⟨(.ofNat (nat_lit 102683036567428)),(.ofNat (nat_lit 102683036679237)),true⟩,⟨(.ofNat (nat_lit 170287057568798)),(.ofNat (nat_lit 170287057725028)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 24413129)),(.ofNat (nat_lit 24445139)),true⟩,⟨(.ofNat (nat_lit 55618491)),(.ofNat (nat_lit 55650501)),true⟩,⟨(.ofNat (nat_lit 26675029045)),(.ofNat (nat_lit 26675061055)),true⟩,⟨(.ofNat (nat_lit 11233041891)),(.ofNat (nat_lit 11233073901)),true⟩,⟨(.ofNat (nat_lit 2963868380)),(.ofNat (nat_lit 2963900390)),true⟩,⟨(.ofNat (nat_lit 5103658372)),(.ofNat (nat_lit 5103690382)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 216583347660)),(.ofNat (nat_lit 216583379765)),true⟩,⟨(.ofNat (nat_lit 87651432652)),(.ofNat (nat_lit 87651464703)),true⟩,⟨(.ofNat (nat_lit 22454056759)),(.ofNat (nat_lit 22454088779)),true⟩,⟨(.ofNat (nat_lit 37748835568)),(.ofNat (nat_lit 37748867597)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 265782780655873000849)),(.ofNat (nat_lit 265782780655873003569)),true⟩⟩

theorem page239 : Span 2390 2400 list239 total239 :=
  ⟨.link (by decide +kernel) Page239.sums2390 <|
    .link (by decide +kernel) Page239.sums2391 <|
    .link (by decide +kernel) Page239.sums2392 <|
    .link (by decide +kernel) Page239.sums2393 <|
    .link (by decide +kernel) Page239.sums2394 <|
    .link (by decide +kernel) Page239.sums2395 <|
    .link (by decide +kernel) Page239.sums2396 <|
    .link (by decide +kernel) Page239.sums2397 <|
    .link (by decide +kernel) Page239.sums2398 <|
    .link (by decide +kernel) Page239.sums2399 <| .nil 2400,
    by decide +kernel⟩

noncomputable def list243 : List Wide := [Page243.cells2430,Page243.cells2431,Page243.cells2432,Page243.cells2433,Page243.cells2434,Page243.cells2435,Page243.cells2436,Page243.cells2437,Page243.cells2438,Page243.cells2439]

noncomputable def total243 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 94361048843)),(.ofNat (nat_lit 94361080856)),true⟩,⟨(.ofNat (nat_lit 225210565098)),(.ofNat (nat_lit 225210597111)),true⟩,⟨(.ofNat (nat_lit 320123043078219)),(.ofNat (nat_lit 320123043110232)),true⟩,⟨(.ofNat (nat_lit 114830299814887)),(.ofNat (nat_lit 114830299846901)),true⟩,⟨(.ofNat (nat_lit 26385159962495)),(.ofNat (nat_lit 26385159994509)),true⟩,⟨(.ofNat (nat_lit 43807091428089)),(.ofNat (nat_lit 43807091460102)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2305442031349946)),(.ofNat (nat_lit 2305442032625278)),true⟩,⟨(.ofNat (nat_lit 843125447218851)),(.ofNat (nat_lit 843125447820650)),true⟩,⟨(.ofNat (nat_lit 194384427973844)),(.ofNat (nat_lit 194384428156929)),true⟩,⟨(.ofNat (nat_lit 319997555728528)),(.ofNat (nat_lit 319997555995306)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 498122626)),(.ofNat (nat_lit 498154636)),true⟩,⟨(.ofNat (nat_lit 1116013518)),(.ofNat (nat_lit 1116045528)),true⟩,⟨(.ofNat (nat_lit 540110316747)),(.ofNat (nat_lit 540110348757)),true⟩,⟨(.ofNat (nat_lit 227205628353)),(.ofNat (nat_lit 227205660363)),true⟩,⟨(.ofNat (nat_lit 62055356146)),(.ofNat (nat_lit 62055388156)),true⟩,⟨(.ofNat (nat_lit 100772425473)),(.ofNat (nat_lit 100772457483)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4385933407924)),(.ofNat (nat_lit 4385933441776)),true⟩,⟨(.ofNat (nat_lit 1750909632546)),(.ofNat (nat_lit 1750909665326)),true⟩,⟨(.ofNat (nat_lit 465271475547)),(.ofNat (nat_lit 465271507764)),true⟩,⟨(.ofNat (nat_lit 729287626139)),(.ofNat (nat_lit 729287658480)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 317005214949936848094)),(.ofNat (nat_lit 317005214949936850814)),true⟩⟩

theorem page243 : Span 2430 2440 list243 total243 :=
  ⟨.link (by decide +kernel) Page243.sums2430 <|
    .link (by decide +kernel) Page243.sums2431 <|
    .link (by decide +kernel) Page243.sums2432 <|
    .link (by decide +kernel) Page243.sums2433 <|
    .link (by decide +kernel) Page243.sums2434 <|
    .link (by decide +kernel) Page243.sums2435 <|
    .link (by decide +kernel) Page243.sums2436 <|
    .link (by decide +kernel) Page243.sums2437 <|
    .link (by decide +kernel) Page243.sums2438 <|
    .link (by decide +kernel) Page243.sums2439 <| .nil 2440,
    by decide +kernel⟩

noncomputable def list247 : List Wide := [Page247.cells2470,Page247.cells2471,Page247.cells2472,Page247.cells2473,Page247.cells2474,Page247.cells2475,Page247.cells2476,Page247.cells2477,Page247.cells2478,Page247.cells2479]

noncomputable def total247 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 78133194854)),(.ofNat (nat_lit 78133226866)),true⟩,⟨(.ofNat (nat_lit 188673066229)),(.ofNat (nat_lit 188673098242)),true⟩,⟨(.ofNat (nat_lit 362209495735361)),(.ofNat (nat_lit 362209495767374)),true⟩,⟨(.ofNat (nat_lit 130661994266867)),(.ofNat (nat_lit 130661994298879)),true⟩,⟨(.ofNat (nat_lit 29535673846815)),(.ofNat (nat_lit 29535673878830)),true⟩,⟨(.ofNat (nat_lit 49837252452495)),(.ofNat (nat_lit 49837252484510)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3151600653864404)),(.ofNat (nat_lit 3151600655799106)),true⟩,⟨(.ofNat (nat_lit 1148958596010411)),(.ofNat (nat_lit 1148958596867310)),true⟩,⟨(.ofNat (nat_lit 259243824874787)),(.ofNat (nat_lit 259243825116883)),true⟩,⟨(.ofNat (nat_lit 433352088787300)),(.ofNat (nat_lit 433352089151365)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2981589660)),(.ofNat (nat_lit 2981621671)),true⟩,⟨(.ofNat (nat_lit 6673628430)),(.ofNat (nat_lit 6673660440)),true⟩,⟨(.ofNat (nat_lit 4759807052007)),(.ofNat (nat_lit 4759807084017)),true⟩,⟨(.ofNat (nat_lit 2157093727985)),(.ofNat (nat_lit 2157093759995)),true⟩,⟨(.ofNat (nat_lit 536492479059)),(.ofNat (nat_lit 536492511069)),true⟩,⟨(.ofNat (nat_lit 948198434439)),(.ofNat (nat_lit 948198466449)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 43766360164003)),(.ofNat (nat_lit 43766360219212)),true⟩,⟨(.ofNat (nat_lit 18814928188202)),(.ofNat (nat_lit 18814928230513)),true⟩,⟨(.ofNat (nat_lit 4561153545227)),(.ofNat (nat_lit 4561153579752)),true⟩,⟨(.ofNat (nat_lit 7809519598178)),(.ofNat (nat_lit 7809519634522)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 277049841451470861323)),(.ofNat (nat_lit 277049841451470864043)),true⟩⟩

theorem page247 : Span 2470 2480 list247 total247 :=
  ⟨.link (by decide +kernel) Page247.sums2470 <|
    .link (by decide +kernel) Page247.sums2471 <|
    .link (by decide +kernel) Page247.sums2472 <|
    .link (by decide +kernel) Page247.sums2473 <|
    .link (by decide +kernel) Page247.sums2474 <|
    .link (by decide +kernel) Page247.sums2475 <|
    .link (by decide +kernel) Page247.sums2476 <|
    .link (by decide +kernel) Page247.sums2477 <|
    .link (by decide +kernel) Page247.sums2478 <|
    .link (by decide +kernel) Page247.sums2479 <| .nil 2480,
    by decide +kernel⟩

noncomputable def list251 : List Wide := [Page251.cells2510,Page251.cells2511,Page251.cells2512,Page251.cells2513,Page251.cells2514,Page251.cells2515,Page251.cells2516,Page251.cells2517,Page251.cells2518,Page251.cells2519]

noncomputable def total251 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 116605228368)),(.ofNat (nat_lit 116605260381)),true⟩,⟨(.ofNat (nat_lit 274697869018)),(.ofNat (nat_lit 274697901030)),true⟩,⟨(.ofNat (nat_lit 423428018967715)),(.ofNat (nat_lit 423428018999730)),true⟩,⟨(.ofNat (nat_lit 148251084251604)),(.ofNat (nat_lit 148251084283617)),true⟩,⟨(.ofNat (nat_lit 34261217878920)),(.ofNat (nat_lit 34261217910935)),true⟩,⟨(.ofNat (nat_lit 54441853393803)),(.ofNat (nat_lit 54441853425817)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2523597181507069)),(.ofNat (nat_lit 2523597182802123)),true⟩,⟨(.ofNat (nat_lit 913724929778098)),(.ofNat (nat_lit 913724930416984)),true⟩,⟨(.ofNat (nat_lit 213711782289198)),(.ofNat (nat_lit 213711782487173)),true⟩,⟨(.ofNat (nat_lit 339886474857526)),(.ofNat (nat_lit 339886475141676)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 100638322)),(.ofNat (nat_lit 100670332)),true⟩,⟨(.ofNat (nat_lit 225642166)),(.ofNat (nat_lit 225674176)),true⟩,⟨(.ofNat (nat_lit 114475287112)),(.ofNat (nat_lit 114475319122)),true⟩,⟨(.ofNat (nat_lit 43009394739)),(.ofNat (nat_lit 43009426749)),true⟩,⟨(.ofNat (nat_lit 12084873088)),(.ofNat (nat_lit 12084905098)),true⟩,⟨(.ofNat (nat_lit 17249380839)),(.ofNat (nat_lit 17249412849)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 799891471896)),(.ofNat (nat_lit 799891504186)),true⟩,⟨(.ofNat (nat_lit 289073222786)),(.ofNat (nat_lit 289073254898)),true⟩,⟨(.ofNat (nat_lit 78469084656)),(.ofNat (nat_lit 78469116695)),true⟩,⟨(.ofNat (nat_lit 109664782172)),(.ofNat (nat_lit 109664814224)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 388499816512625798558)),(.ofNat (nat_lit 388499816512625801279)),true⟩⟩

theorem page251 : Span 2510 2520 list251 total251 :=
  ⟨.link (by decide +kernel) Page251.sums2510 <|
    .link (by decide +kernel) Page251.sums2511 <|
    .link (by decide +kernel) Page251.sums2512 <|
    .link (by decide +kernel) Page251.sums2513 <|
    .link (by decide +kernel) Page251.sums2514 <|
    .link (by decide +kernel) Page251.sums2515 <|
    .link (by decide +kernel) Page251.sums2516 <|
    .link (by decide +kernel) Page251.sums2517 <|
    .link (by decide +kernel) Page251.sums2518 <|
    .link (by decide +kernel) Page251.sums2519 <| .nil 2520,
    by decide +kernel⟩

noncomputable def list255 : List Wide := [Page255.cells2550,Page255.cells2551,Page255.cells2552,Page255.cells2553,Page255.cells2554,Page255.cells2555,Page255.cells2556,Page255.cells2557,Page255.cells2558,Page255.cells2559]

noncomputable def total255 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 75817938894)),(.ofNat (nat_lit 75817970906)),true⟩,⟨(.ofNat (nat_lit 185497966160)),(.ofNat (nat_lit 185497998170)),true⟩,⟨(.ofNat (nat_lit 319566327378929)),(.ofNat (nat_lit 319566327410941)),true⟩,⟨(.ofNat (nat_lit 118493662597553)),(.ofNat (nat_lit 118493662629565)),true⟩,⟨(.ofNat (nat_lit 26316195494704)),(.ofNat (nat_lit 26316195526717)),true⟩,⟨(.ofNat (nat_lit 46382816130404)),(.ofNat (nat_lit 46382816162416)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2755518476336410)),(.ofNat (nat_lit 2755518477982162)),true⟩,⟨(.ofNat (nat_lit 1022953077033162)),(.ofNat (nat_lit 1022953077777407)),true⟩,⟨(.ofNat (nat_lit 228219843115551)),(.ofNat (nat_lit 228219843329001)),true⟩,⟨(.ofNat (nat_lit 392085318104001)),(.ofNat (nat_lit 392085318425601)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2197736445)),(.ofNat (nat_lit 2197768455)),true⟩,⟨(.ofNat (nat_lit 4944949427)),(.ofNat (nat_lit 4944981438)),true⟩,⟨(.ofNat (nat_lit 2649065081731)),(.ofNat (nat_lit 2649065113741)),true⟩,⟨(.ofNat (nat_lit 1241841768016)),(.ofNat (nat_lit 1241841800026)),true⟩,⟨(.ofNat (nat_lit 290954665585)),(.ofNat (nat_lit 290954697595)),true⟩,⟨(.ofNat (nat_lit 555254059531)),(.ofNat (nat_lit 555254091543)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22844688601523)),(.ofNat (nat_lit 22844688644566)),true⟩,⟨(.ofNat (nat_lit 10104664346893)),(.ofNat (nat_lit 10104664383923)),true⟩,⟨(.ofNat (nat_lit 2307625887436)),(.ofNat (nat_lit 2307625920599)),true⟩,⟨(.ofNat (nat_lit 4241442865467)),(.ofNat (nat_lit 4241442899604)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 229318962425648178047)),(.ofNat (nat_lit 229318962425648180767)),true⟩⟩

theorem page255 : Span 2550 2560 list255 total255 :=
  ⟨.link (by decide +kernel) Page255.sums2550 <|
    .link (by decide +kernel) Page255.sums2551 <|
    .link (by decide +kernel) Page255.sums2552 <|
    .link (by decide +kernel) Page255.sums2553 <|
    .link (by decide +kernel) Page255.sums2554 <|
    .link (by decide +kernel) Page255.sums2555 <|
    .link (by decide +kernel) Page255.sums2556 <|
    .link (by decide +kernel) Page255.sums2557 <|
    .link (by decide +kernel) Page255.sums2558 <|
    .link (by decide +kernel) Page255.sums2559 <| .nil 2560,
    by decide +kernel⟩

noncomputable def list259 : List Wide := [Page259.cells2590,Page259.cells2591,Page259.cells2592,Page259.cells2593,Page259.cells2594,Page259.cells2595,Page259.cells2596,Page259.cells2597,Page259.cells2598,Page259.cells2599]

noncomputable def total259 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 60148436691)),(.ofNat (nat_lit 60148468702)),true⟩,⟨(.ofNat (nat_lit 148451974255)),(.ofNat (nat_lit 148452006266)),true⟩,⟨(.ofNat (nat_lit 316669084716204)),(.ofNat (nat_lit 316669084748215)),true⟩,⟨(.ofNat (nat_lit 117251410827281)),(.ofNat (nat_lit 117251410859293)),true⟩,⟨(.ofNat (nat_lit 25473147944989)),(.ofNat (nat_lit 25473147977001)),true⟩,⟨(.ofNat (nat_lit 45542342399067)),(.ofNat (nat_lit 45542342431077)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2912448986112984)),(.ofNat (nat_lit 2912448987942435)),true⟩,⟨(.ofNat (nat_lit 1077633759839426)),(.ofNat (nat_lit 1077633760649570)),true⟩,⟨(.ofNat (nat_lit 235999015190914)),(.ofNat (nat_lit 235999015417168)),true⟩,⟨(.ofNat (nat_lit 410203230222265)),(.ofNat (nat_lit 410203230567281)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4173357670)),(.ofNat (nat_lit 4173389680)),true⟩,⟨(.ofNat (nat_lit 9374337360)),(.ofNat (nat_lit 9374369370)),true⟩,⟨(.ofNat (nat_lit 5302984585652)),(.ofNat (nat_lit 5302984617662)),true⟩,⟨(.ofNat (nat_lit 2490116355705)),(.ofNat (nat_lit 2490116387715)),true⟩,⟨(.ofNat (nat_lit 525922544762)),(.ofNat (nat_lit 525922576773)),true⟩,⟨(.ofNat (nat_lit 1080745560363)),(.ofNat (nat_lit 1080745592373)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 46107774098527)),(.ofNat (nat_lit 46107774159253)),true⟩,⟨(.ofNat (nat_lit 20436995407106)),(.ofNat (nat_lit 20436995452022)),true⟩,⟨(.ofNat (nat_lit 4163806977729)),(.ofNat (nat_lit 4163807012360)),true⟩,⟨(.ofNat (nat_lit 8312888421904)),(.ofNat (nat_lit 8312888459149)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 156168965331474546993)),(.ofNat (nat_lit 156168965331474549715)),true⟩⟩

theorem page259 : Span 2590 2600 list259 total259 :=
  ⟨.link (by decide +kernel) Page259.sums2590 <|
    .link (by decide +kernel) Page259.sums2591 <|
    .link (by decide +kernel) Page259.sums2592 <|
    .link (by decide +kernel) Page259.sums2593 <|
    .link (by decide +kernel) Page259.sums2594 <|
    .link (by decide +kernel) Page259.sums2595 <|
    .link (by decide +kernel) Page259.sums2596 <|
    .link (by decide +kernel) Page259.sums2597 <|
    .link (by decide +kernel) Page259.sums2598 <|
    .link (by decide +kernel) Page259.sums2599 <| .nil 2600,
    by decide +kernel⟩

noncomputable def list263 : List Wide := [Page263.cells2630,Page263.cells2631,Page263.cells2632,Page263.cells2633,Page263.cells2634,Page263.cells2635,Page263.cells2636,Page263.cells2637,Page263.cells2638,Page263.cells2639]

noncomputable def total263 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 98422326318)),(.ofNat (nat_lit 98422358329)),true⟩,⟨(.ofNat (nat_lit 249843594609)),(.ofNat (nat_lit 249843626621)),true⟩,⟨(.ofNat (nat_lit 1170275479508821)),(.ofNat (nat_lit 1170275479540833)),true⟩,⟨(.ofNat (nat_lit 425961211064269)),(.ofNat (nat_lit 425961211096281)),true⟩,⟨(.ofNat (nat_lit 92149393544085)),(.ofNat (nat_lit 92149393576097)),true⟩,⟨(.ofNat (nat_lit 161552847730564)),(.ofNat (nat_lit 161552847762578)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13711997668437664)),(.ofNat (nat_lit 13711997678178634)),true⟩,⟨(.ofNat (nat_lit 4966036180469955)),(.ofNat (nat_lit 4966036184442084)),true⟩,⟨(.ofNat (nat_lit 1078426553769070)),(.ofNat (nat_lit 1078426554746879)),true⟩,⟨(.ofNat (nat_lit 1847432508098303)),(.ofNat (nat_lit 1847432509662029)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 24932650484)),(.ofNat (nat_lit 24932682495)),true⟩,⟨(.ofNat (nat_lit 55775959944)),(.ofNat (nat_lit 55775991954)),true⟩,⟨(.ofNat (nat_lit 55362485360246)),(.ofNat (nat_lit 55362485392256)),true⟩,⟨(.ofNat (nat_lit 24647397248782)),(.ofNat (nat_lit 24647397280794)),true⟩,⟨(.ofNat (nat_lit 5139172257535)),(.ofNat (nat_lit 5139172289546)),true⟩,⟨(.ofNat (nat_lit 9737429617772)),(.ofNat (nat_lit 9737429649786)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 536544508907018)),(.ofNat (nat_lit 536544509336796)),true⟩,⟨(.ofNat (nat_lit 226604276741508)),(.ofNat (nat_lit 226604276942627)),true⟩,⟨(.ofNat (nat_lit 45144606884416)),(.ofNat (nat_lit 45144606949627)),true⟩,⟨(.ofNat (nat_lit 84180252736625)),(.ofNat (nat_lit 84180252830614)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 143947274235008144907)),(.ofNat (nat_lit 143947274235008147628)),true⟩⟩

theorem page263 : Span 2630 2640 list263 total263 :=
  ⟨.link (by decide +kernel) Page263.sums2630 <|
    .link (by decide +kernel) Page263.sums2631 <|
    .link (by decide +kernel) Page263.sums2632 <|
    .link (by decide +kernel) Page263.sums2633 <|
    .link (by decide +kernel) Page263.sums2634 <|
    .link (by decide +kernel) Page263.sums2635 <|
    .link (by decide +kernel) Page263.sums2636 <|
    .link (by decide +kernel) Page263.sums2637 <|
    .link (by decide +kernel) Page263.sums2638 <|
    .link (by decide +kernel) Page263.sums2639 <| .nil 2640,
    by decide +kernel⟩

noncomputable def list267 : List Wide := [Page267.cells2670,Page267.cells2671,Page267.cells2672,Page267.cells2673,Page267.cells2674,Page267.cells2675,Page267.cells2676,Page267.cells2677,Page267.cells2678,Page267.cells2679]

noncomputable def total267 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 35363568362)),(.ofNat (nat_lit 35363600374)),true⟩,⟨(.ofNat (nat_lit 87812052678)),(.ofNat (nat_lit 87812084688)),true⟩,⟨(.ofNat (nat_lit 230941894980784)),(.ofNat (nat_lit 230941895012796)),true⟩,⟨(.ofNat (nat_lit 84412993896830)),(.ofNat (nat_lit 84412993928840)),true⟩,⟨(.ofNat (nat_lit 18242782563881)),(.ofNat (nat_lit 18242782595892)),true⟩,⟨(.ofNat (nat_lit 32245814958730)),(.ofNat (nat_lit 32245814990741)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2113555039207169)),(.ofNat (nat_lit 2113555040553054)),true⟩,⟨(.ofNat (nat_lit 776521733178932)),(.ofNat (nat_lit 776521733778288)),true⟩,⟨(.ofNat (nat_lit 169324169775688)),(.ofNat (nat_lit 169324169949099)),true⟩,⟨(.ofNat (nat_lit 292937817440538)),(.ofNat (nat_lit 292937817699950)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4656647524)),(.ofNat (nat_lit 4656679534)),true⟩,⟨(.ofNat (nat_lit 10397646065)),(.ofNat (nat_lit 10397678077)),true⟩,⟨(.ofNat (nat_lit 5478361320558)),(.ofNat (nat_lit 5478361352570)),true⟩,⟨(.ofNat (nat_lit 2405091632062)),(.ofNat (nat_lit 2405091664072)),true⟩,⟨(.ofNat (nat_lit 503358469459)),(.ofNat (nat_lit 503358501469)),true⟩,⟨(.ofNat (nat_lit 1008883537339)),(.ofNat (nat_lit 1008883569350)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 44984236780147)),(.ofNat (nat_lit 44984236846003)),true⟩,⟨(.ofNat (nat_lit 18657658828993)),(.ofNat (nat_lit 18657658875017)),true⟩,⟨(.ofNat (nat_lit 3709593906274)),(.ofNat (nat_lit 3709593941044)),true⟩,⟨(.ofNat (nat_lit 7315086865390)),(.ofNat (nat_lit 7315086902872)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 97201550069665264141)),(.ofNat (nat_lit 97201550069665266863)),true⟩⟩

theorem page267 : Span 2670 2680 list267 total267 :=
  ⟨.link (by decide +kernel) Page267.sums2670 <|
    .link (by decide +kernel) Page267.sums2671 <|
    .link (by decide +kernel) Page267.sums2672 <|
    .link (by decide +kernel) Page267.sums2673 <|
    .link (by decide +kernel) Page267.sums2674 <|
    .link (by decide +kernel) Page267.sums2675 <|
    .link (by decide +kernel) Page267.sums2676 <|
    .link (by decide +kernel) Page267.sums2677 <|
    .link (by decide +kernel) Page267.sums2678 <|
    .link (by decide +kernel) Page267.sums2679 <| .nil 2680,
    by decide +kernel⟩

noncomputable def list271 : List Wide := [Page271.cells2710,Page271.cells2711,Page271.cells2712,Page271.cells2713,Page271.cells2714,Page271.cells2715,Page271.cells2716,Page271.cells2717,Page271.cells2718,Page271.cells2719]

noncomputable def total271 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 56003968748)),(.ofNat (nat_lit 56004000759)),true⟩,⟨(.ofNat (nat_lit 142410228648)),(.ofNat (nat_lit 142410260659)),true⟩,⟨(.ofNat (nat_lit 650403972176099)),(.ofNat (nat_lit 650403972208111)),true⟩,⟨(.ofNat (nat_lit 235695210155475)),(.ofNat (nat_lit 235695210187488)),true⟩,⟨(.ofNat (nat_lit 50510839721888)),(.ofNat (nat_lit 50510839753899)),true⟩,⟨(.ofNat (nat_lit 89110046446954)),(.ofNat (nat_lit 89110046478966)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7693217079745535)),(.ofNat (nat_lit 7693217085326364)),true⟩,⟨(.ofNat (nat_lit 2777860899550656)),(.ofNat (nat_lit 2777860901823040)),true⟩,⟨(.ofNat (nat_lit 599166291809196)),(.ofNat (nat_lit 599166292375194)),true⟩,⟨(.ofNat (nat_lit 1031206694571160)),(.ofNat (nat_lit 1031206695471356)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14287891277)),(.ofNat (nat_lit 14287923288)),true⟩,⟨(.ofNat (nat_lit 31936641567)),(.ofNat (nat_lit 31936673578)),true⟩,⟨(.ofNat (nat_lit 32328962018549)),(.ofNat (nat_lit 32328962050560)),true⟩,⟨(.ofNat (nat_lit 13727020018218)),(.ofNat (nat_lit 13727020050228)),true⟩,⟨(.ofNat (nat_lit 2657087930707)),(.ofNat (nat_lit 2657087962717)),true⟩,⟨(.ofNat (nat_lit 5309319643663)),(.ofNat (nat_lit 5309319675675)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 317652024136867)),(.ofNat (nat_lit 317652024477611)),true⟩,⟨(.ofNat (nat_lit 127190761548877)),(.ofNat (nat_lit 127190761703050)),true⟩,⟨(.ofNat (nat_lit 23132282144423)),(.ofNat (nat_lit 23132282198099)),true⟩,⟨(.ofNat (nat_lit 45886694225565)),(.ofNat (nat_lit 45886694300572)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 114278781628164073309)),(.ofNat (nat_lit 114278781628164076030)),true⟩⟩

theorem page271 : Span 2710 2720 list271 total271 :=
  ⟨.link (by decide +kernel) Page271.sums2710 <|
    .link (by decide +kernel) Page271.sums2711 <|
    .link (by decide +kernel) Page271.sums2712 <|
    .link (by decide +kernel) Page271.sums2713 <|
    .link (by decide +kernel) Page271.sums2714 <|
    .link (by decide +kernel) Page271.sums2715 <|
    .link (by decide +kernel) Page271.sums2716 <|
    .link (by decide +kernel) Page271.sums2717 <|
    .link (by decide +kernel) Page271.sums2718 <|
    .link (by decide +kernel) Page271.sums2719 <| .nil 2720,
    by decide +kernel⟩

noncomputable def list275 : List Wide := [Page275.cells2750,Page275.cells2751,Page275.cells2752,Page275.cells2753,Page275.cells2754,Page275.cells2755,Page275.cells2756,Page275.cells2757,Page275.cells2758,Page275.cells2759]

noncomputable def total275 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 67376806499)),(.ofNat (nat_lit 67376838509)),true⟩,⟨(.ofNat (nat_lit 171790411158)),(.ofNat (nat_lit 171790443173)),true⟩,⟨(.ofNat (nat_lit 816495251709584)),(.ofNat (nat_lit 816495251741595)),true⟩,⟨(.ofNat (nat_lit 295539734480568)),(.ofNat (nat_lit 295539734512579)),true⟩,⟨(.ofNat (nat_lit 63403869816814)),(.ofNat (nat_lit 63403869848825)),true⟩,⟨(.ofNat (nat_lit 111369109103952)),(.ofNat (nat_lit 111369109135963)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9520317818878472)),(.ofNat (nat_lit 9520317825737097)),true⟩,⟨(.ofNat (nat_lit 3435131576951440)),(.ofNat (nat_lit 3435131579742882)),true⟩,⟨(.ofNat (nat_lit 741457392686724)),(.ofNat (nat_lit 741457393377812)),true⟩,⟨(.ofNat (nat_lit 1272612662715771)),(.ofNat (nat_lit 1272612663816017)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 20874007047)),(.ofNat (nat_lit 20874039057)),true⟩,⟨(.ofNat (nat_lit 46724315783)),(.ofNat (nat_lit 46724347794)),true⟩,⟨(.ofNat (nat_lit 45005973926609)),(.ofNat (nat_lit 45005973958620)),true⟩,⟨(.ofNat (nat_lit 18478951242086)),(.ofNat (nat_lit 18478951274096)),true⟩,⟨(.ofNat (nat_lit 3653744054899)),(.ofNat (nat_lit 3653744086914)),true⟩,⟨(.ofNat (nat_lit 6926983253236)),(.ofNat (nat_lit 6926983285248)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 426325783369184)),(.ofNat (nat_lit 426325783804415)),true⟩,⟨(.ofNat (nat_lit 164881195396088)),(.ofNat (nat_lit 164881195581558)),true⟩,⟨(.ofNat (nat_lit 30434434104332)),(.ofNat (nat_lit 30434434163766)),true⟩,⟨(.ofNat (nat_lit 57378317038061)),(.ofNat (nat_lit 57378317121832)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 108644061182502189106)),(.ofNat (nat_lit 108644061182502191826)),true⟩⟩

theorem page275 : Span 2750 2760 list275 total275 :=
  ⟨.link (by decide +kernel) Page275.sums2750 <|
    .link (by decide +kernel) Page275.sums2751 <|
    .link (by decide +kernel) Page275.sums2752 <|
    .link (by decide +kernel) Page275.sums2753 <|
    .link (by decide +kernel) Page275.sums2754 <|
    .link (by decide +kernel) Page275.sums2755 <|
    .link (by decide +kernel) Page275.sums2756 <|
    .link (by decide +kernel) Page275.sums2757 <|
    .link (by decide +kernel) Page275.sums2758 <|
    .link (by decide +kernel) Page275.sums2759 <| .nil 2760,
    by decide +kernel⟩

noncomputable def list279 : List Wide := [Page279.cells2790,Page279.cells2791,Page279.cells2792,Page279.cells2793,Page279.cells2794,Page279.cells2795,Page279.cells2796,Page279.cells2797,Page279.cells2798,Page279.cells2799]

noncomputable def total279 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 56563627335)),(.ofNat (nat_lit 56563659345)),true⟩,⟨(.ofNat (nat_lit 143736128158)),(.ofNat (nat_lit 143736160169)),true⟩,⟨(.ofNat (nat_lit 552800654296471)),(.ofNat (nat_lit 552800654328483)),true⟩,⟨(.ofNat (nat_lit 198252555461975)),(.ofNat (nat_lit 198252555493986)),true⟩,⟨(.ofNat (nat_lit 43339218245301)),(.ofNat (nat_lit 43339218277315)),true⟩,⟨(.ofNat (nat_lit 75331549313108)),(.ofNat (nat_lit 75331549345118)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5913613394189866)),(.ofNat (nat_lit 5913613398235314)),true⟩,⟨(.ofNat (nat_lit 2129808509493517)),(.ofNat (nat_lit 2129808511177934)),true⟩,⟨(.ofNat (nat_lit 467030582998443)),(.ofNat (nat_lit 467030583435063)),true⟩,⟨(.ofNat (nat_lit 796592034417586)),(.ofNat (nat_lit 796592035100943)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 18297055803)),(.ofNat (nat_lit 18297087816)),true⟩,⟨(.ofNat (nat_lit 40800993451)),(.ofNat (nat_lit 40801025463)),true⟩,⟨(.ofNat (nat_lit 24683838916316)),(.ofNat (nat_lit 24683838948327)),true⟩,⟨(.ofNat (nat_lit 9618080517123)),(.ofNat (nat_lit 9618080549133)),true⟩,⟨(.ofNat (nat_lit 2231468891530)),(.ofNat (nat_lit 2231468923541)),true⟩,⟨(.ofNat (nat_lit 4150475217352)),(.ofNat (nat_lit 4150475249362)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 216197293151929)),(.ofNat (nat_lit 216197293396873)),true⟩,⟨(.ofNat (nat_lit 78399053456963)),(.ofNat (nat_lit 78399053563725)),true⟩,⟨(.ofNat (nat_lit 17395478921484)),(.ofNat (nat_lit 17395478969834)),true⟩,⟨(.ofNat (nat_lit 31402312234893)),(.ofNat (nat_lit 31402312296491)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 110452520392040704781)),(.ofNat (nat_lit 110452520392040707501)),true⟩⟩

theorem page279 : Span 2790 2800 list279 total279 :=
  ⟨.link (by decide +kernel) Page279.sums2790 <|
    .link (by decide +kernel) Page279.sums2791 <|
    .link (by decide +kernel) Page279.sums2792 <|
    .link (by decide +kernel) Page279.sums2793 <|
    .link (by decide +kernel) Page279.sums2794 <|
    .link (by decide +kernel) Page279.sums2795 <|
    .link (by decide +kernel) Page279.sums2796 <|
    .link (by decide +kernel) Page279.sums2797 <|
    .link (by decide +kernel) Page279.sums2798 <|
    .link (by decide +kernel) Page279.sums2799 <| .nil 2800,
    by decide +kernel⟩

noncomputable def list283 : List Wide := [Page283.cells2830,Page283.cells2831,Page283.cells2832,Page283.cells2833,Page283.cells2834,Page283.cells2835,Page283.cells2836,Page283.cells2837,Page283.cells2838,Page283.cells2839]

noncomputable def total283 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 49056426102)),(.ofNat (nat_lit 49056458116)),true⟩,⟨(.ofNat (nat_lit 124020930327)),(.ofNat (nat_lit 124020962337)),true⟩,⟨(.ofNat (nat_lit 528106528653278)),(.ofNat (nat_lit 528106528685289)),true⟩,⟨(.ofNat (nat_lit 187895111351331)),(.ofNat (nat_lit 187895111383341)),true⟩,⟨(.ofNat (nat_lit 41498091720159)),(.ofNat (nat_lit 41498091752169)),true⟩,⟨(.ofNat (nat_lit 70419270908631)),(.ofNat (nat_lit 70419270940645)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5488857959441971)),(.ofNat (nat_lit 5488857963140347)),true⟩,⟨(.ofNat (nat_lit 1969126057085408)),(.ofNat (nat_lit 1969126058631418)),true⟩,⟨(.ofNat (nat_lit 435024468360414)),(.ofNat (nat_lit 435024468766595)),true⟩,⟨(.ofNat (nat_lit 731075698469507)),(.ofNat (nat_lit 731075699097002)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14506515086)),(.ofNat (nat_lit 14506547096)),true⟩,⟨(.ofNat (nat_lit 32350605702)),(.ofNat (nat_lit 32350637714)),true⟩,⟨(.ofNat (nat_lit 21996511209673)),(.ofNat (nat_lit 21996511241685)),true⟩,⟨(.ofNat (nat_lit 8115805629231)),(.ofNat (nat_lit 8115805661241)),true⟩,⟨(.ofNat (nat_lit 2066597424504)),(.ofNat (nat_lit 2066597456515)),true⟩,⟨(.ofNat (nat_lit 3323822646991)),(.ofNat (nat_lit 3323822679001)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 189797785551795)),(.ofNat (nat_lit 189797785766394)),true⟩,⟨(.ofNat (nat_lit 65493924493802)),(.ofNat (nat_lit 65493924586923)),true⟩,⟨(.ofNat (nat_lit 15918480580088)),(.ofNat (nat_lit 15918480626741)),true⟩,⟨(.ofNat (nat_lit 24892077751560)),(.ofNat (nat_lit 24892077806540)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 96748826403674906131)),(.ofNat (nat_lit 96748826403674908852)),true⟩⟩

theorem page283 : Span 2830 2840 list283 total283 :=
  ⟨.link (by decide +kernel) Page283.sums2830 <|
    .link (by decide +kernel) Page283.sums2831 <|
    .link (by decide +kernel) Page283.sums2832 <|
    .link (by decide +kernel) Page283.sums2833 <|
    .link (by decide +kernel) Page283.sums2834 <|
    .link (by decide +kernel) Page283.sums2835 <|
    .link (by decide +kernel) Page283.sums2836 <|
    .link (by decide +kernel) Page283.sums2837 <|
    .link (by decide +kernel) Page283.sums2838 <|
    .link (by decide +kernel) Page283.sums2839 <| .nil 2840,
    by decide +kernel⟩

noncomputable def list287 : List Wide := [Page287.cells2870,Page287.cells2871,Page287.cells2872,Page287.cells2873,Page287.cells2874,Page287.cells2875,Page287.cells2876,Page287.cells2877,Page287.cells2878,Page287.cells2879]

noncomputable def total287 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 55133744092)),(.ofNat (nat_lit 55133776103)),true⟩,⟨(.ofNat (nat_lit 140675886839)),(.ofNat (nat_lit 140675918850)),true⟩,⟨(.ofNat (nat_lit 659011349513499)),(.ofNat (nat_lit 659011349545509)),true⟩,⟨(.ofNat (nat_lit 235666368641424)),(.ofNat (nat_lit 235666368673434)),true⟩,⟨(.ofNat (nat_lit 51453964911877)),(.ofNat (nat_lit 51453964943888)),true⟩,⟨(.ofNat (nat_lit 88505696030405)),(.ofNat (nat_lit 88505696062416)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7193621399378904)),(.ofNat (nat_lit 7193621404389181)),true⟩,⟨(.ofNat (nat_lit 2581593223191511)),(.ofNat (nat_lit 2581593225251730)),true⟩,⟨(.ofNat (nat_lit 564742558798384)),(.ofNat (nat_lit 564742559324126)),true⟩,⟨(.ofNat (nat_lit 956924876587728)),(.ofNat (nat_lit 956924877410298)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 26368503436)),(.ofNat (nat_lit 26368535448)),true⟩,⟨(.ofNat (nat_lit 58870610721)),(.ofNat (nat_lit 58870642733)),true⟩,⟨(.ofNat (nat_lit 45308661533286)),(.ofNat (nat_lit 45308661565298)),true⟩,⟨(.ofNat (nat_lit 16277373670690)),(.ofNat (nat_lit 16277373702701)),true⟩,⟨(.ofNat (nat_lit 3858748061494)),(.ofNat (nat_lit 3858748093507)),true⟩,⟨(.ofNat (nat_lit 6256044887580)),(.ofNat (nat_lit 6256044919591)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 392157911893755)),(.ofNat (nat_lit 392157912321589)),true⟩,⟨(.ofNat (nat_lit 130672689942527)),(.ofNat (nat_lit 130672690100314)),true⟩,⟨(.ofNat (nat_lit 29194517897611)),(.ofNat (nat_lit 29194517956917)),true⟩,⟨(.ofNat (nat_lit 46209383219326)),(.ofNat (nat_lit 46209383294194)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 87511754281153299139)),(.ofNat (nat_lit 87511754281153301861)),true⟩⟩

theorem page287 : Span 2870 2880 list287 total287 :=
  ⟨.link (by decide +kernel) Page287.sums2870 <|
    .link (by decide +kernel) Page287.sums2871 <|
    .link (by decide +kernel) Page287.sums2872 <|
    .link (by decide +kernel) Page287.sums2873 <|
    .link (by decide +kernel) Page287.sums2874 <|
    .link (by decide +kernel) Page287.sums2875 <|
    .link (by decide +kernel) Page287.sums2876 <|
    .link (by decide +kernel) Page287.sums2877 <|
    .link (by decide +kernel) Page287.sums2878 <|
    .link (by decide +kernel) Page287.sums2879 <| .nil 2880,
    by decide +kernel⟩

noncomputable def list291 : List Wide := [Page291.cells2910,Page291.cells2911,Page291.cells2912,Page291.cells2913,Page291.cells2914,Page291.cells2915,Page291.cells2916,Page291.cells2917,Page291.cells2918,Page291.cells2919]

noncomputable def total291 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 46668844543)),(.ofNat (nat_lit 46668876554)),true⟩,⟨(.ofNat (nat_lit 118760539057)),(.ofNat (nat_lit 118760571067)),true⟩,⟨(.ofNat (nat_lit 522115310247012)),(.ofNat (nat_lit 522115310279022)),true⟩,⟨(.ofNat (nat_lit 185538843573089)),(.ofNat (nat_lit 185538843605101)),true⟩,⟨(.ofNat (nat_lit 40686570306221)),(.ofNat (nat_lit 40686570338232)),true⟩,⟨(.ofNat (nat_lit 69295086499391)),(.ofNat (nat_lit 69295086531402)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5524726519060372)),(.ofNat (nat_lit 5524726522856071)),true⟩,⟨(.ofNat (nat_lit 1977620497844681)),(.ofNat (nat_lit 1977620499416030)),true⟩,⟨(.ofNat (nat_lit 434202682202250)),(.ofNat (nat_lit 434202682611512)),true⟩,⟨(.ofNat (nat_lit 731527657178011)),(.ofNat (nat_lit 731527657811100)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14721540681)),(.ofNat (nat_lit 14721572694)),true⟩,⟨(.ofNat (nat_lit 32843993832)),(.ofNat (nat_lit 32844025842)),true⟩,⟨(.ofNat (nat_lit 24788303577009)),(.ofNat (nat_lit 24788303609020)),true⟩,⟨(.ofNat (nat_lit 8372826304826)),(.ofNat (nat_lit 8372826336837)),true⟩,⟨(.ofNat (nat_lit 2095910700801)),(.ofNat (nat_lit 2095910732811)),true⟩,⟨(.ofNat (nat_lit 3173416931633)),(.ofNat (nat_lit 3173416963644)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 214805180223620)),(.ofNat (nat_lit 214805180471808)),true⟩,⟨(.ofNat (nat_lit 67330221021080)),(.ofNat (nat_lit 67330221117340)),true⟩,⟨(.ofNat (nat_lit 15836088405763)),(.ofNat (nat_lit 15836088452336)),true⟩,⟨(.ofNat (nat_lit 23351212266170)),(.ofNat (nat_lit 23351212319589)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 87894583792932500821)),(.ofNat (nat_lit 87894583792932503541)),true⟩⟩

theorem page291 : Span 2910 2920 list291 total291 :=
  ⟨.link (by decide +kernel) Page291.sums2910 <|
    .link (by decide +kernel) Page291.sums2911 <|
    .link (by decide +kernel) Page291.sums2912 <|
    .link (by decide +kernel) Page291.sums2913 <|
    .link (by decide +kernel) Page291.sums2914 <|
    .link (by decide +kernel) Page291.sums2915 <|
    .link (by decide +kernel) Page291.sums2916 <|
    .link (by decide +kernel) Page291.sums2917 <|
    .link (by decide +kernel) Page291.sums2918 <|
    .link (by decide +kernel) Page291.sums2919 <| .nil 2920,
    by decide +kernel⟩

noncomputable def list295 : List Wide := [Page295.cells2950,Page295.cells2951,Page295.cells2952,Page295.cells2953,Page295.cells2954,Page295.cells2955,Page295.cells2956,Page295.cells2957,Page295.cells2958,Page295.cells2959]

noncomputable def total295 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 59886320219)),(.ofNat (nat_lit 59886352230)),true⟩,⟨(.ofNat (nat_lit 153665059866)),(.ofNat (nat_lit 153665091877)),true⟩,⟨(.ofNat (nat_lit 901365020951414)),(.ofNat (nat_lit 901365020983424)),true⟩,⟨(.ofNat (nat_lit 319782870976607)),(.ofNat (nat_lit 319782871008618)),true⟩,⟨(.ofNat (nat_lit 70030970367631)),(.ofNat (nat_lit 70030970399641)),true⟩,⟨(.ofNat (nat_lit 118832860986492)),(.ofNat (nat_lit 118832861018502)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10485197844351533)),(.ofNat (nat_lit 10485197851887235)),true⟩,⟨(.ofNat (nat_lit 3736292929253273)),(.ofNat (nat_lit 3736292932289394)),true⟩,⟨(.ofNat (nat_lit 817497308407971)),(.ofNat (nat_lit 817497309165392)),true⟩,⟨(.ofNat (nat_lit 1373837957580532)),(.ofNat (nat_lit 1373837958771626)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 28368281841)),(.ofNat (nat_lit 28368313852)),true⟩,⟨(.ofNat (nat_lit 63341913222)),(.ofNat (nat_lit 63341945233)),true⟩,⟨(.ofNat (nat_lit 61684816884445)),(.ofNat (nat_lit 61684816916459)),true⟩,⟨(.ofNat (nat_lit 20441420337261)),(.ofNat (nat_lit 20441420369273)),true⟩,⟨(.ofNat (nat_lit 5130597673370)),(.ofNat (nat_lit 5130597705381)),true⟩,⟨(.ofNat (nat_lit 7390153158301)),(.ofNat (nat_lit 7390153190315)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 559452364507467)),(.ofNat (nat_lit 559452365137157)),true⟩,⟨(.ofNat (nat_lit 171914968361815)),(.ofNat (nat_lit 171914968568089)),true⟩,⟨(.ofNat (nat_lit 40351725606171)),(.ofNat (nat_lit 40351725677495)),true⟩,⟨(.ofNat (nat_lit 56885832871204)),(.ofNat (nat_lit 56885832958306)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 85239165952566904929)),(.ofNat (nat_lit 85239165952566907650)),true⟩⟩

theorem page295 : Span 2950 2960 list295 total295 :=
  ⟨.link (by decide +kernel) Page295.sums2950 <|
    .link (by decide +kernel) Page295.sums2951 <|
    .link (by decide +kernel) Page295.sums2952 <|
    .link (by decide +kernel) Page295.sums2953 <|
    .link (by decide +kernel) Page295.sums2954 <|
    .link (by decide +kernel) Page295.sums2955 <|
    .link (by decide +kernel) Page295.sums2956 <|
    .link (by decide +kernel) Page295.sums2957 <|
    .link (by decide +kernel) Page295.sums2958 <|
    .link (by decide +kernel) Page295.sums2959 <| .nil 2960,
    by decide +kernel⟩

noncomputable def list299 : List Wide := [Page299.cells2990,Page299.cells2991,Page299.cells2992,Page299.cells2993,Page299.cells2994,Page299.cells2995,Page299.cells2996,Page299.cells2997,Page299.cells2998,Page299.cells2999]

noncomputable def total299 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 43676235720)),(.ofNat (nat_lit 43676267731)),true⟩,⟨(.ofNat (nat_lit 111259708990)),(.ofNat (nat_lit 111259741001)),true⟩,⟨(.ofNat (nat_lit 513309820224132)),(.ofNat (nat_lit 513309820256142)),true⟩,⟨(.ofNat (nat_lit 182331722765307)),(.ofNat (nat_lit 182331722797317)),true⟩,⟨(.ofNat (nat_lit 39896004564687)),(.ofNat (nat_lit 39896004596699)),true⟩,⟨(.ofNat (nat_lit 67745032499976)),(.ofNat (nat_lit 67745032531987)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5320633346651892)),(.ofNat (nat_lit 5320633350310263)),true⟩,⟨(.ofNat (nat_lit 1904235918237814)),(.ofNat (nat_lit 1904235919753664)),true⟩,⟨(.ofNat (nat_lit 417403908132407)),(.ofNat (nat_lit 417403908527944)),true⟩,⟨(.ofNat (nat_lit 702176563431980)),(.ofNat (nat_lit 702176564041670)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12974643870)),(.ofNat (nat_lit 12974675881)),true⟩,⟨(.ofNat (nat_lit 29047699809)),(.ofNat (nat_lit 29047731819)),true⟩,⟨(.ofNat (nat_lit 25830720226434)),(.ofNat (nat_lit 25830720258444)),true⟩,⟨(.ofNat (nat_lit 8287091722819)),(.ofNat (nat_lit 8287091754830)),true⟩,⟨(.ofNat (nat_lit 2062048224360)),(.ofNat (nat_lit 2062048256370)),true⟩,⟨(.ofNat (nat_lit 2887687170902)),(.ofNat (nat_lit 2887687202914)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 220045323598683)),(.ofNat (nat_lit 220045323852148)),true⟩,⟨(.ofNat (nat_lit 65594580765002)),(.ofNat (nat_lit 65594580859276)),true⟩,⟨(.ofNat (nat_lit 15181324959654)),(.ofNat (nat_lit 15181325005356)),true⟩,⟨(.ofNat (nat_lit 20854461021567)),(.ofNat (nat_lit 20854461072303)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74665862553043690203)),(.ofNat (nat_lit 74665862553043692923)),true⟩⟩

theorem page299 : Span 2990 3000 list299 total299 :=
  ⟨.link (by decide +kernel) Page299.sums2990 <|
    .link (by decide +kernel) Page299.sums2991 <|
    .link (by decide +kernel) Page299.sums2992 <|
    .link (by decide +kernel) Page299.sums2993 <|
    .link (by decide +kernel) Page299.sums2994 <|
    .link (by decide +kernel) Page299.sums2995 <|
    .link (by decide +kernel) Page299.sums2996 <|
    .link (by decide +kernel) Page299.sums2997 <|
    .link (by decide +kernel) Page299.sums2998 <|
    .link (by decide +kernel) Page299.sums2999 <| .nil 3000,
    by decide +kernel⟩

noncomputable def list303 : List Wide := [Page303.cells3030,Page303.cells3031,Page303.cells3032,Page303.cells3033,Page303.cells3034,Page303.cells3035,Page303.cells3036,Page303.cells3037,Page303.cells3038,Page303.cells3039]

noncomputable def total303 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 40885924427)),(.ofNat (nat_lit 40885956438)),true⟩,⟨(.ofNat (nat_lit 104473759728)),(.ofNat (nat_lit 104473791739)),true⟩,⟨(.ofNat (nat_lit 484877323860973)),(.ofNat (nat_lit 484877323892984)),true⟩,⟨(.ofNat (nat_lit 172476496881140)),(.ofNat (nat_lit 172476496913152)),true⟩,⟨(.ofNat (nat_lit 37704658563324)),(.ofNat (nat_lit 37704658595335)),true⟩,⟨(.ofNat (nat_lit 64031489129010)),(.ofNat (nat_lit 64031489161021)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4953947412170611)),(.ofNat (nat_lit 4953947415593152)),true⟩,⟨(.ofNat (nat_lit 1774179798435916)),(.ofNat (nat_lit 1774179799855703)),true⟩,⟨(.ofNat (nat_lit 388554356304863)),(.ofNat (nat_lit 388554356676651)),true⟩,⟨(.ofNat (nat_lit 653673833703676)),(.ofNat (nat_lit 653673834275202)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11852325097)),(.ofNat (nat_lit 11852357107)),true⟩,⟨(.ofNat (nat_lit 26649329306)),(.ofNat (nat_lit 26649361316)),true⟩,⟨(.ofNat (nat_lit 26635140667963)),(.ofNat (nat_lit 26635140699977)),true⟩,⟨(.ofNat (nat_lit 8384079869860)),(.ofNat (nat_lit 8384079901871)),true⟩,⟨(.ofNat (nat_lit 2058411274687)),(.ofNat (nat_lit 2058411306697)),true⟩,⟨(.ofNat (nat_lit 2788862449162)),(.ofNat (nat_lit 2788862481174)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 223804061174718)),(.ofNat (nat_lit 223804061430876)),true⟩,⟨(.ofNat (nat_lit 65513654223510)),(.ofNat (nat_lit 65513654317367)),true⟩,⟨(.ofNat (nat_lit 14894154279016)),(.ofNat (nat_lit 14894154324296)),true⟩,⟨(.ofNat (nat_lit 19913691630619)),(.ofNat (nat_lit 19913691680321)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 71163049969282692942)),(.ofNat (nat_lit 71163049969282695662)),true⟩⟩

theorem page303 : Span 3030 3040 list303 total303 :=
  ⟨.link (by decide +kernel) Page303.sums3030 <|
    .link (by decide +kernel) Page303.sums3031 <|
    .link (by decide +kernel) Page303.sums3032 <|
    .link (by decide +kernel) Page303.sums3033 <|
    .link (by decide +kernel) Page303.sums3034 <|
    .link (by decide +kernel) Page303.sums3035 <|
    .link (by decide +kernel) Page303.sums3036 <|
    .link (by decide +kernel) Page303.sums3037 <|
    .link (by decide +kernel) Page303.sums3038 <|
    .link (by decide +kernel) Page303.sums3039 <| .nil 3040,
    by decide +kernel⟩

noncomputable def list307 : List Wide := [Page307.cells3070,Page307.cells3071,Page307.cells3072,Page307.cells3073,Page307.cells3074,Page307.cells3075,Page307.cells3076,Page307.cells3077,Page307.cells3078,Page307.cells3079]

noncomputable def total307 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 14316781464)),(.ofNat (nat_lit 14316813476)),true⟩,⟨(.ofNat (nat_lit 38031022850)),(.ofNat (nat_lit 38031054864)),true⟩,⟨(.ofNat (nat_lit 110397661063956)),(.ofNat (nat_lit 110397661095968)),true⟩,⟨(.ofNat (nat_lit 41562837873257)),(.ofNat (nat_lit 41562837905268)),true⟩,⟨(.ofNat (nat_lit 8722604325316)),(.ofNat (nat_lit 8722604357328)),true⟩,⟨(.ofNat (nat_lit 16668414187670)),(.ofNat (nat_lit 16668414219681)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1116190752922093)),(.ofNat (nat_lit 1116190753645227)),true⟩,⟨(.ofNat (nat_lit 417627373709483)),(.ofNat (nat_lit 417627374038868)),true⟩,⟨(.ofNat (nat_lit 89123809518871)),(.ofNat (nat_lit 89123809623520)),true⟩,⟨(.ofNat (nat_lit 162647100545616)),(.ofNat (nat_lit 162647100698502)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 211234909)),(.ofNat (nat_lit 211266919)),true⟩,⟨(.ofNat (nat_lit 509299159)),(.ofNat (nat_lit 509331169)),true⟩,⟨(.ofNat (nat_lit 342676831606)),(.ofNat (nat_lit 342676863617)),true⟩,⟨(.ofNat (nat_lit 187556149388)),(.ofNat (nat_lit 187556181398)),true⟩,⟨(.ofNat (nat_lit 31689800353)),(.ofNat (nat_lit 31689832363)),true⟩,⟨(.ofNat (nat_lit 93197344288)),(.ofNat (nat_lit 93197376298)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3135698975482)),(.ofNat (nat_lit 3135699009089)),true⟩,⟨(.ofNat (nat_lit 1627480585214)),(.ofNat (nat_lit 1627480618085)),true⟩,⟨(.ofNat (nat_lit 267999537312)),(.ofNat (nat_lit 267999569464)),true⟩,⟨(.ofNat (nat_lit 767813593106)),(.ofNat (nat_lit 767813625528)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 186130149133439292468)),(.ofNat (nat_lit 186130149133439295189)),true⟩⟩

theorem page307 : Span 3070 3080 list307 total307 :=
  ⟨.link (by decide +kernel) Page307.sums3070 <|
    .link (by decide +kernel) Page307.sums3071 <|
    .link (by decide +kernel) Page307.sums3072 <|
    .link (by decide +kernel) Page307.sums3073 <|
    .link (by decide +kernel) Page307.sums3074 <|
    .link (by decide +kernel) Page307.sums3075 <|
    .link (by decide +kernel) Page307.sums3076 <|
    .link (by decide +kernel) Page307.sums3077 <|
    .link (by decide +kernel) Page307.sums3078 <|
    .link (by decide +kernel) Page307.sums3079 <| .nil 3080,
    by decide +kernel⟩

noncomputable def list311 : List Wide := [Page311.cells3110,Page311.cells3111,Page311.cells3112,Page311.cells3113,Page311.cells3114,Page311.cells3115,Page311.cells3116,Page311.cells3117,Page311.cells3118,Page311.cells3119]

noncomputable def total311 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15851538795)),(.ofNat (nat_lit 15851570807)),true⟩,⟨(.ofNat (nat_lit 41834269572)),(.ofNat (nat_lit 41834301583)),true⟩,⟨(.ofNat (nat_lit 121384733358946)),(.ofNat (nat_lit 121384733390958)),true⟩,⟨(.ofNat (nat_lit 45450303056639)),(.ofNat (nat_lit 45450303088651)),true⟩,⟨(.ofNat (nat_lit 9712262429629)),(.ofNat (nat_lit 9712262461641)),true⟩,⟨(.ofNat (nat_lit 18009745701489)),(.ofNat (nat_lit 18009745733500)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1176358048837640)),(.ofNat (nat_lit 1176358049576761)),true⟩,⟨(.ofNat (nat_lit 439302363721188)),(.ofNat (nat_lit 439302364060114)),true⟩,⟨(.ofNat (nat_lit 95023184421040)),(.ofNat (nat_lit 95023184529112)),true⟩,⟨(.ofNat (nat_lit 169938440831327)),(.ofNat (nat_lit 169938440988077)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 116694236)),(.ofNat (nat_lit 116726246)),true⟩,⟨(.ofNat (nat_lit 281731708)),(.ofNat (nat_lit 281763718)),true⟩,⟨(.ofNat (nat_lit 239776244978)),(.ofNat (nat_lit 239776276988)),true⟩,⟨(.ofNat (nat_lit 126511444674)),(.ofNat (nat_lit 126511476684)),true⟩,⟨(.ofNat (nat_lit 23713920749)),(.ofNat (nat_lit 23713952759)),true⟩,⟨(.ofNat (nat_lit 60983320620)),(.ofNat (nat_lit 60983352630)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2314756590751)),(.ofNat (nat_lit 2314756623997)),true⟩,⟨(.ofNat (nat_lit 1161140937338)),(.ofNat (nat_lit 1161140969991)),true⟩,⟨(.ofNat (nat_lit 212644547143)),(.ofNat (nat_lit 212644579271)),true⟩,⟨(.ofNat (nat_lit 531892480889)),(.ofNat (nat_lit 531892513199)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 187919657182902103925)),(.ofNat (nat_lit 187919657182902106645)),true⟩⟩

theorem page311 : Span 3110 3120 list311 total311 :=
  ⟨.link (by decide +kernel) Page311.sums3110 <|
    .link (by decide +kernel) Page311.sums3111 <|
    .link (by decide +kernel) Page311.sums3112 <|
    .link (by decide +kernel) Page311.sums3113 <|
    .link (by decide +kernel) Page311.sums3114 <|
    .link (by decide +kernel) Page311.sums3115 <|
    .link (by decide +kernel) Page311.sums3116 <|
    .link (by decide +kernel) Page311.sums3117 <|
    .link (by decide +kernel) Page311.sums3118 <|
    .link (by decide +kernel) Page311.sums3119 <| .nil 3120,
    by decide +kernel⟩

noncomputable def list315 : List Wide := [Page315.cells3150,Page315.cells3151,Page315.cells3152,Page315.cells3153,Page315.cells3154,Page315.cells3155,Page315.cells3156,Page315.cells3157,Page315.cells3158,Page315.cells3159]

noncomputable def total315 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16545779242)),(.ofNat (nat_lit 16545811254)),true⟩,⟨(.ofNat (nat_lit 44558862718)),(.ofNat (nat_lit 44558894729)),true⟩,⟨(.ofNat (nat_lit 189111425651924)),(.ofNat (nat_lit 189111425683934)),true⟩,⟨(.ofNat (nat_lit 70544629066353)),(.ofNat (nat_lit 70544629098364)),true⟩,⟨(.ofNat (nat_lit 14779938889042)),(.ofNat (nat_lit 14779938921053)),true⟩,⟨(.ofNat (nat_lit 27742773059559)),(.ofNat (nat_lit 27742773091569)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2062911097687146)),(.ofNat (nat_lit 2062911099061166)),true⟩,⟨(.ofNat (nat_lit 763475229108317)),(.ofNat (nat_lit 763475229703854)),true⟩,⟨(.ofNat (nat_lit 162524586516217)),(.ofNat (nat_lit 162524586684090)),true⟩,⟨(.ofNat (nat_lit 292197719017533)),(.ofNat (nat_lit 292197719274463)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 322857235)),(.ofNat (nat_lit 322889245)),true⟩,⟨(.ofNat (nat_lit 781866611)),(.ofNat (nat_lit 781898621)),true⟩,⟨(.ofNat (nat_lit 844633061996)),(.ofNat (nat_lit 844633094006)),true⟩,⟨(.ofNat (nat_lit 446282794844)),(.ofNat (nat_lit 446282826854)),true⟩,⟨(.ofNat (nat_lit 73441399274)),(.ofNat (nat_lit 73441431285)),true⟩,⟨(.ofNat (nat_lit 207061084268)),(.ofNat (nat_lit 207061116279)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8533154607822)),(.ofNat (nat_lit 8533154644779)),true⟩,⟨(.ofNat (nat_lit 4305626868788)),(.ofNat (nat_lit 4305626903356)),true⟩,⟨(.ofNat (nat_lit 685698822998)),(.ofNat (nat_lit 685698855413)),true⟩,⟨(.ofNat (nat_lit 1904128450500)),(.ofNat (nat_lit 1904128483649)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 190089734083437579541)),(.ofNat (nat_lit 190089734083437582261)),true⟩⟩

theorem page315 : Span 3150 3160 list315 total315 :=
  ⟨.link (by decide +kernel) Page315.sums3150 <|
    .link (by decide +kernel) Page315.sums3151 <|
    .link (by decide +kernel) Page315.sums3152 <|
    .link (by decide +kernel) Page315.sums3153 <|
    .link (by decide +kernel) Page315.sums3154 <|
    .link (by decide +kernel) Page315.sums3155 <|
    .link (by decide +kernel) Page315.sums3156 <|
    .link (by decide +kernel) Page315.sums3157 <|
    .link (by decide +kernel) Page315.sums3158 <|
    .link (by decide +kernel) Page315.sums3159 <| .nil 3160,
    by decide +kernel⟩

noncomputable def list319 : List Wide := [Page319.cells3190,Page319.cells3191,Page319.cells3192,Page319.cells3193,Page319.cells3194,Page319.cells3195,Page319.cells3196,Page319.cells3197,Page319.cells3198,Page319.cells3199]

noncomputable def total319 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12339818606)),(.ofNat (nat_lit 12339850617)),true⟩,⟨(.ofNat (nat_lit 32476327999)),(.ofNat (nat_lit 32476360010)),true⟩,⟨(.ofNat (nat_lit 109022679959968)),(.ofNat (nat_lit 109022679991979)),true⟩,⟨(.ofNat (nat_lit 39534267347029)),(.ofNat (nat_lit 39534267379040)),true⟩,⟨(.ofNat (nat_lit 8898092360876)),(.ofNat (nat_lit 8898092392887)),true⟩,⟨(.ofNat (nat_lit 15222129772581)),(.ofNat (nat_lit 15222129804594)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1039130921194228)),(.ofNat (nat_lit 1039130921840474)),true⟩,⟨(.ofNat (nat_lit 379166255061070)),(.ofNat (nat_lit 379166255357795)),true⟩,⟨(.ofNat (nat_lit 85359333444435)),(.ofNat (nat_lit 85359333543638)),true⟩,⟨(.ofNat (nat_lit 143801047042232)),(.ofNat (nat_lit 143801047181029)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 110879149)),(.ofNat (nat_lit 110911159)),true⟩,⟨(.ofNat (nat_lit 267367745)),(.ofNat (nat_lit 267399755)),true⟩,⟨(.ofNat (nat_lit 270875263781)),(.ofNat (nat_lit 270875295791)),true⟩,⟨(.ofNat (nat_lit 125368087072)),(.ofNat (nat_lit 125368119082)),true⟩,⟨(.ofNat (nat_lit 30845458970)),(.ofNat (nat_lit 30845490980)),true⟩,⟨(.ofNat (nat_lit 58185582008)),(.ofNat (nat_lit 58185614018)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2660596265681)),(.ofNat (nat_lit 2660596299115)),true⟩,⟨(.ofNat (nat_lit 1173324718755)),(.ofNat (nat_lit 1173324751415)),true⟩,⟨(.ofNat (nat_lit 282646450473)),(.ofNat (nat_lit 282646482641)),true⟩,⟨(.ofNat (nat_lit 516796321143)),(.ofNat (nat_lit 516796353448)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 132784497761503201120)),(.ofNat (nat_lit 132784497761503203840)),true⟩⟩

theorem page319 : Span 3190 3200 list319 total319 :=
  ⟨.link (by decide +kernel) Page319.sums3190 <|
    .link (by decide +kernel) Page319.sums3191 <|
    .link (by decide +kernel) Page319.sums3192 <|
    .link (by decide +kernel) Page319.sums3193 <|
    .link (by decide +kernel) Page319.sums3194 <|
    .link (by decide +kernel) Page319.sums3195 <|
    .link (by decide +kernel) Page319.sums3196 <|
    .link (by decide +kernel) Page319.sums3197 <|
    .link (by decide +kernel) Page319.sums3198 <|
    .link (by decide +kernel) Page319.sums3199 <| .nil 3200,
    by decide +kernel⟩

noncomputable def list323 : List Wide := [Page323.cells3230,Page323.cells3231,Page323.cells3232,Page323.cells3233,Page323.cells3234,Page323.cells3235,Page323.cells3236,Page323.cells3237,Page323.cells3238,Page323.cells3239]

noncomputable def total323 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 22195877817)),(.ofNat (nat_lit 22195909829)),true⟩,⟨(.ofNat (nat_lit 57817170502)),(.ofNat (nat_lit 57817202515)),true⟩,⟨(.ofNat (nat_lit 159590791548878)),(.ofNat (nat_lit 159590791580890)),true⟩,⟨(.ofNat (nat_lit 59378878562055)),(.ofNat (nat_lit 59378878594070)),true⟩,⟨(.ofNat (nat_lit 12999581284632)),(.ofNat (nat_lit 12999581316646)),true⟩,⟨(.ofNat (nat_lit 23154554365147)),(.ofNat (nat_lit 23154554397161)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1379827483005716)),(.ofNat (nat_lit 1379827483816560)),true⟩,⟨(.ofNat (nat_lit 515606477086443)),(.ofNat (nat_lit 515606477465541)),true⟩,⟨(.ofNat (nat_lit 113852047981919)),(.ofNat (nat_lit 113852048102278)),true⟩,⟨(.ofNat (nat_lit 198203259266661)),(.ofNat (nat_lit 198203259440560)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 39726497)),(.ofNat (nat_lit 39758507)),true⟩,⟨(.ofNat (nat_lit 95908661)),(.ofNat (nat_lit 95940671)),true⟩,⟨(.ofNat (nat_lit 55669078889)),(.ofNat (nat_lit 55669110899)),true⟩,⟨(.ofNat (nat_lit 28520729148)),(.ofNat (nat_lit 28520761158)),true⟩,⟨(.ofNat (nat_lit 6013271557)),(.ofNat (nat_lit 6013303567)),true⟩,⟨(.ofNat (nat_lit 13665089863)),(.ofNat (nat_lit 13665121873)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 471133253948)),(.ofNat (nat_lit 471133286162)),true⟩,⟨(.ofNat (nat_lit 228221162499)),(.ofNat (nat_lit 228221194612)),true⟩,⟨(.ofNat (nat_lit 47085379323)),(.ofNat (nat_lit 47085411354)),true⟩,⟨(.ofNat (nat_lit 103319672656)),(.ofNat (nat_lit 103319704713)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 276644727236263371470)),(.ofNat (nat_lit 276644727236263374190)),true⟩⟩

theorem page323 : Span 3230 3240 list323 total323 :=
  ⟨.link (by decide +kernel) Page323.sums3230 <|
    .link (by decide +kernel) Page323.sums3231 <|
    .link (by decide +kernel) Page323.sums3232 <|
    .link (by decide +kernel) Page323.sums3233 <|
    .link (by decide +kernel) Page323.sums3234 <|
    .link (by decide +kernel) Page323.sums3235 <|
    .link (by decide +kernel) Page323.sums3236 <|
    .link (by decide +kernel) Page323.sums3237 <|
    .link (by decide +kernel) Page323.sums3238 <|
    .link (by decide +kernel) Page323.sums3239 <| .nil 3240,
    by decide +kernel⟩

noncomputable def list327 : List Wide := [Page327.cells3270,Page327.cells3271,Page327.cells3272,Page327.cells3273,Page327.cells3274,Page327.cells3275,Page327.cells3276,Page327.cells3277,Page327.cells3278,Page327.cells3279]

noncomputable def total327 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13353985167)),(.ofNat (nat_lit 13354017179)),true⟩,⟨(.ofNat (nat_lit 35293032078)),(.ofNat (nat_lit 35293064090)),true⟩,⟨(.ofNat (nat_lit 112548547243242)),(.ofNat (nat_lit 112548547275252)),true⟩,⟨(.ofNat (nat_lit 41651711295844)),(.ofNat (nat_lit 41651711327857)),true⟩,⟨(.ofNat (nat_lit 9011891203012)),(.ofNat (nat_lit 9011891235022)),true⟩,⟨(.ofNat (nat_lit 16270305946830)),(.ofNat (nat_lit 16270305978842)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1085615421758882)),(.ofNat (nat_lit 1085615422443122)),true⟩,⟨(.ofNat (nat_lit 402132676336496)),(.ofNat (nat_lit 402132676650602)),true⟩,⟨(.ofNat (nat_lit 87763176181620)),(.ofNat (nat_lit 87763176283931)),true⟩,⟨(.ofNat (nat_lit 154032095471858)),(.ofNat (nat_lit 154032095617974)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 32761404)),(.ofNat (nat_lit 32793414)),true⟩,⟨(.ofNat (nat_lit 79156079)),(.ofNat (nat_lit 79188089)),true⟩,⟨(.ofNat (nat_lit 60308744953)),(.ofNat (nat_lit 60308776963)),true⟩,⟨(.ofNat (nat_lit 30063847619)),(.ofNat (nat_lit 30063879629)),true⟩,⟨(.ofNat (nat_lit 6302709336)),(.ofNat (nat_lit 6302741346)),true⟩,⟨(.ofNat (nat_lit 14177852236)),(.ofNat (nat_lit 14177884246)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 553602059124)),(.ofNat (nat_lit 553602091394)),true⟩,⟨(.ofNat (nat_lit 263652778771)),(.ofNat (nat_lit 263652810911)),true⟩,⟨(.ofNat (nat_lit 53509342089)),(.ofNat (nat_lit 53509374126)),true⟩,⟨(.ofNat (nat_lit 118180602861)),(.ofNat (nat_lit 118180634931)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 195407209881212408876)),(.ofNat (nat_lit 195407209881212411597)),true⟩⟩

theorem page327 : Span 3270 3280 list327 total327 :=
  ⟨.link (by decide +kernel) Page327.sums3270 <|
    .link (by decide +kernel) Page327.sums3271 <|
    .link (by decide +kernel) Page327.sums3272 <|
    .link (by decide +kernel) Page327.sums3273 <|
    .link (by decide +kernel) Page327.sums3274 <|
    .link (by decide +kernel) Page327.sums3275 <|
    .link (by decide +kernel) Page327.sums3276 <|
    .link (by decide +kernel) Page327.sums3277 <|
    .link (by decide +kernel) Page327.sums3278 <|
    .link (by decide +kernel) Page327.sums3279 <| .nil 3280,
    by decide +kernel⟩

noncomputable def list331 : List Wide := [Page331.cells3310,Page331.cells3311,Page331.cells3312,Page331.cells3313,Page331.cells3314,Page331.cells3315,Page331.cells3316,Page331.cells3317,Page331.cells3318,Page331.cells3319]

noncomputable def total331 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19097927180)),(.ofNat (nat_lit 19097959191)),true⟩,⟨(.ofNat (nat_lit 49762951058)),(.ofNat (nat_lit 49762983072)),true⟩,⟨(.ofNat (nat_lit 139702550408313)),(.ofNat (nat_lit 139702550440326)),true⟩,⟨(.ofNat (nat_lit 51516691448376)),(.ofNat (nat_lit 51516691480389)),true⟩,⟨(.ofNat (nat_lit 11234824473129)),(.ofNat (nat_lit 11234824505140)),true⟩,⟨(.ofNat (nat_lit 19887109078675)),(.ofNat (nat_lit 19887109110689)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1201331014143179)),(.ofNat (nat_lit 1201331014855162)),true⟩,⟨(.ofNat (nat_lit 446312512180457)),(.ofNat (nat_lit 446312512514732)),true⟩,⟨(.ofNat (nat_lit 98202502597434)),(.ofNat (nat_lit 98202502706377)),true⟩,⟨(.ofNat (nat_lit 170347912314118)),(.ofNat (nat_lit 170347912469310)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 48050217)),(.ofNat (nat_lit 48082227)),true⟩,⟨(.ofNat (nat_lit 115726906)),(.ofNat (nat_lit 115758916)),true⟩,⟨(.ofNat (nat_lit 76008068268)),(.ofNat (nat_lit 76008100278)),true⟩,⟨(.ofNat (nat_lit 37104644067)),(.ofNat (nat_lit 37104676077)),true⟩,⟨(.ofNat (nat_lit 8090523927)),(.ofNat (nat_lit 8090555937)),true⟩,⟨(.ofNat (nat_lit 17148663032)),(.ofNat (nat_lit 17148695042)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 643984091321)),(.ofNat (nat_lit 643984123611)),true⟩,⟨(.ofNat (nat_lit 298780696375)),(.ofNat (nat_lit 298780728520)),true⟩,⟨(.ofNat (nat_lit 63116799024)),(.ofNat (nat_lit 63116831063)),true⟩,⟨(.ofNat (nat_lit 130547168677)),(.ofNat (nat_lit 130547200748)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 276404310761436624484)),(.ofNat (nat_lit 276404310761436627205)),true⟩⟩

theorem page331 : Span 3310 3320 list331 total331 :=
  ⟨.link (by decide +kernel) Page331.sums3310 <|
    .link (by decide +kernel) Page331.sums3311 <|
    .link (by decide +kernel) Page331.sums3312 <|
    .link (by decide +kernel) Page331.sums3313 <|
    .link (by decide +kernel) Page331.sums3314 <|
    .link (by decide +kernel) Page331.sums3315 <|
    .link (by decide +kernel) Page331.sums3316 <|
    .link (by decide +kernel) Page331.sums3317 <|
    .link (by decide +kernel) Page331.sums3318 <|
    .link (by decide +kernel) Page331.sums3319 <| .nil 3320,
    by decide +kernel⟩

noncomputable def list335 : List Wide := [Page335.cells3350,Page335.cells3351,Page335.cells3352,Page335.cells3353,Page335.cells3354,Page335.cells3355,Page335.cells3356,Page335.cells3357,Page335.cells3358,Page335.cells3359]

noncomputable def total335 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19787777014)),(.ofNat (nat_lit 19787809026)),true⟩,⟨(.ofNat (nat_lit 53019949171)),(.ofNat (nat_lit 53019981183)),true⟩,⟨(.ofNat (nat_lit 235665019327085)),(.ofNat (nat_lit 235665019359098)),true⟩,⟨(.ofNat (nat_lit 87065535075119)),(.ofNat (nat_lit 87065535107131)),true⟩,⟨(.ofNat (nat_lit 18740963410653)),(.ofNat (nat_lit 18740963442666)),true⟩,⟨(.ofNat (nat_lit 33782439937722)),(.ofNat (nat_lit 33782439969735)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2528333716044520)),(.ofNat (nat_lit 2528333717697290)),true⟩,⟨(.ofNat (nat_lit 929915300852060)),(.ofNat (nat_lit 929915301564856)),true⟩,⟨(.ofNat (nat_lit 201806587837578)),(.ofNat (nat_lit 201806588035998)),true⟩,⟨(.ofNat (nat_lit 352794491461136)),(.ofNat (nat_lit 352794491764053)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 809865502)),(.ofNat (nat_lit 809897513)),true⟩,⟨(.ofNat (nat_lit 1954501033)),(.ofNat (nat_lit 1954533043)),true⟩,⟨(.ofNat (nat_lit 2026743671600)),(.ofNat (nat_lit 2026743703610)),true⟩,⟨(.ofNat (nat_lit 1018991454674)),(.ofNat (nat_lit 1018991486685)),true⟩,⟨(.ofNat (nat_lit 203644040030)),(.ofNat (nat_lit 203644072041)),true⟩,⟨(.ofNat (nat_lit 460301464790)),(.ofNat (nat_lit 460301496800)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 19863628370767)),(.ofNat (nat_lit 19863628413832)),true⟩,⟨(.ofNat (nat_lit 9518700125303)),(.ofNat (nat_lit 9518700162762)),true⟩,⟨(.ofNat (nat_lit 1845861905828)),(.ofNat (nat_lit 1845861938899)),true⟩,⟨(.ofNat (nat_lit 4083420472224)),(.ofNat (nat_lit 4083420506594)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 220027794188794097495)),(.ofNat (nat_lit 220027794188794100215)),true⟩⟩

theorem page335 : Span 3350 3360 list335 total335 :=
  ⟨.link (by decide +kernel) Page335.sums3350 <|
    .link (by decide +kernel) Page335.sums3351 <|
    .link (by decide +kernel) Page335.sums3352 <|
    .link (by decide +kernel) Page335.sums3353 <|
    .link (by decide +kernel) Page335.sums3354 <|
    .link (by decide +kernel) Page335.sums3355 <|
    .link (by decide +kernel) Page335.sums3356 <|
    .link (by decide +kernel) Page335.sums3357 <|
    .link (by decide +kernel) Page335.sums3358 <|
    .link (by decide +kernel) Page335.sums3359 <| .nil 3360,
    by decide +kernel⟩

noncomputable def list339 : List Wide := [Page339.cells3390,Page339.cells3391,Page339.cells3392,Page339.cells3393,Page339.cells3394,Page339.cells3395,Page339.cells3396,Page339.cells3397,Page339.cells3398,Page339.cells3399]

noncomputable def total339 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12497353518)),(.ofNat (nat_lit 12497385528)),true⟩,⟨(.ofNat (nat_lit 33907026462)),(.ofNat (nat_lit 33907058474)),true⟩,⟨(.ofNat (nat_lit 184670903019070)),(.ofNat (nat_lit 184670903051081)),true⟩,⟨(.ofNat (nat_lit 67923993532322)),(.ofNat (nat_lit 67923993564334)),true⟩,⟨(.ofNat (nat_lit 14371381290895)),(.ofNat (nat_lit 14371381322907)),true⟩,⟨(.ofNat (nat_lit 26182068822196)),(.ofNat (nat_lit 26182068854208)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2066608632863111)),(.ofNat (nat_lit 2066608634269085)),true⟩,⟨(.ofNat (nat_lit 756703594274121)),(.ofNat (nat_lit 756703594876619)),true⟩,⟨(.ofNat (nat_lit 162116118972616)),(.ofNat (nat_lit 162116119141972)),true⟩,⟨(.ofNat (nat_lit 285558138039865)),(.ofNat (nat_lit 285558138297215)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 622544690)),(.ofNat (nat_lit 622576700)),true⟩,⟨(.ofNat (nat_lit 1502221308)),(.ofNat (nat_lit 1502253318)),true⟩,⟨(.ofNat (nat_lit 1669540129590)),(.ofNat (nat_lit 1669540161601)),true⟩,⟨(.ofNat (nat_lit 815353489434)),(.ofNat (nat_lit 815353521444)),true⟩,⟨(.ofNat (nat_lit 142120543404)),(.ofNat (nat_lit 142120575415)),true⟩,⟨(.ofNat (nat_lit 355094348019)),(.ofNat (nat_lit 355094380029)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 16493994971826)),(.ofNat (nat_lit 16493995015814)),true⟩,⟨(.ofNat (nat_lit 7659479661723)),(.ofNat (nat_lit 7659479699341)),true⟩,⟨(.ofNat (nat_lit 1277065016416)),(.ofNat (nat_lit 1277065049350)),true⟩,⟨(.ofNat (nat_lit 3152097247288)),(.ofNat (nat_lit 3152097281589)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 128584738188992818451)),(.ofNat (nat_lit 128584738188992821171)),true⟩⟩

theorem page339 : Span 3390 3400 list339 total339 :=
  ⟨.link (by decide +kernel) Page339.sums3390 <|
    .link (by decide +kernel) Page339.sums3391 <|
    .link (by decide +kernel) Page339.sums3392 <|
    .link (by decide +kernel) Page339.sums3393 <|
    .link (by decide +kernel) Page339.sums3394 <|
    .link (by decide +kernel) Page339.sums3395 <|
    .link (by decide +kernel) Page339.sums3396 <|
    .link (by decide +kernel) Page339.sums3397 <|
    .link (by decide +kernel) Page339.sums3398 <|
    .link (by decide +kernel) Page339.sums3399 <| .nil 3400,
    by decide +kernel⟩

noncomputable def list343 : List Wide := [Page343.cells3430,Page343.cells3431,Page343.cells3432,Page343.cells3433,Page343.cells3434,Page343.cells3435,Page343.cells3436,Page343.cells3437,Page343.cells3438,Page343.cells3439]

noncomputable def total343 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13052538163)),(.ofNat (nat_lit 13052570175)),true⟩,⟨(.ofNat (nat_lit 35235163928)),(.ofNat (nat_lit 35235195938)),true⟩,⟨(.ofNat (nat_lit 253778567679119)),(.ofNat (nat_lit 253778567711131)),true⟩,⟨(.ofNat (nat_lit 91914961071735)),(.ofNat (nat_lit 91914961103745)),true⟩,⟨(.ofNat (nat_lit 19703179308361)),(.ofNat (nat_lit 19703179340372)),true⟩,⟨(.ofNat (nat_lit 34913789734501)),(.ofNat (nat_lit 34913789766515)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3304780195291640)),(.ofNat (nat_lit 3304780197757362)),true⟩,⟨(.ofNat (nat_lit 1190711639494681)),(.ofNat (nat_lit 1190711640495771)),true⟩,⟨(.ofNat (nat_lit 256458774054519)),(.ofNat (nat_lit 256458774315140)),true⟩,⟨(.ofNat (nat_lit 442667510160832)),(.ofNat (nat_lit 442667510566984)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1330978533)),(.ofNat (nat_lit 1331010543)),true⟩,⟨(.ofNat (nat_lit 3210790062)),(.ofNat (nat_lit 3210822072)),true⟩,⟨(.ofNat (nat_lit 8435930697267)),(.ofNat (nat_lit 8435930729277)),true⟩,⟨(.ofNat (nat_lit 3888262963414)),(.ofNat (nat_lit 3888262995424)),true⟩,⟨(.ofNat (nat_lit 666130715719)),(.ofNat (nat_lit 666130747729)),true⟩,⟨(.ofNat (nat_lit 1531798823883)),(.ofNat (nat_lit 1531798855893)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 97144803681340)),(.ofNat (nat_lit 97144803797966)),true⟩,⟨(.ofNat (nat_lit 42836118643950)),(.ofNat (nat_lit 42836118713400)),true⟩,⟨(.ofNat (nat_lit 6953032061693)),(.ofNat (nat_lit 6953032099650)),true⟩,⟨(.ofNat (nat_lit 16040768391971)),(.ofNat (nat_lit 16040768437819)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 170459658132823138086)),(.ofNat (nat_lit 170459658132823140807)),true⟩⟩

theorem page343 : Span 3430 3440 list343 total343 :=
  ⟨.link (by decide +kernel) Page343.sums3430 <|
    .link (by decide +kernel) Page343.sums3431 <|
    .link (by decide +kernel) Page343.sums3432 <|
    .link (by decide +kernel) Page343.sums3433 <|
    .link (by decide +kernel) Page343.sums3434 <|
    .link (by decide +kernel) Page343.sums3435 <|
    .link (by decide +kernel) Page343.sums3436 <|
    .link (by decide +kernel) Page343.sums3437 <|
    .link (by decide +kernel) Page343.sums3438 <|
    .link (by decide +kernel) Page343.sums3439 <| .nil 3440,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

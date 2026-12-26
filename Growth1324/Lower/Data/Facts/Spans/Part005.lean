module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part173
public import Growth1324.Lower.Data.Facts.Slope.Part177
public import Growth1324.Lower.Data.Facts.Slope.Part181
public import Growth1324.Lower.Data.Facts.Slope.Part185
public import Growth1324.Lower.Data.Facts.Slope.Part189
public import Growth1324.Lower.Data.Facts.Slope.Part193
public import Growth1324.Lower.Data.Facts.Slope.Part197
public import Growth1324.Lower.Data.Facts.Slope.Part201
public import Growth1324.Lower.Data.Facts.Slope.Part205
public import Growth1324.Lower.Data.Facts.Slope.Part209
public import Growth1324.Lower.Data.Facts.Slope.Part213
public import Growth1324.Lower.Data.Facts.Slope.Part217
public import Growth1324.Lower.Data.Facts.Slope.Part221
public import Growth1324.Lower.Data.Facts.Slope.Part225
public import Growth1324.Lower.Data.Facts.Slope.Part229
public import Growth1324.Lower.Data.Facts.Slope.Part233
public import Growth1324.Lower.Data.Facts.Slope.Part237
public import Growth1324.Lower.Data.Facts.Slope.Part241
public import Growth1324.Lower.Data.Facts.Slope.Part245
public import Growth1324.Lower.Data.Facts.Slope.Part249
public import Growth1324.Lower.Data.Facts.Slope.Part253
public import Growth1324.Lower.Data.Facts.Slope.Part257
public import Growth1324.Lower.Data.Facts.Slope.Part261
public import Growth1324.Lower.Data.Facts.Slope.Part265
public import Growth1324.Lower.Data.Facts.Slope.Part269
public import Growth1324.Lower.Data.Facts.Slope.Part273
public import Growth1324.Lower.Data.Facts.Slope.Part277
public import Growth1324.Lower.Data.Facts.Slope.Part281
public import Growth1324.Lower.Data.Facts.Slope.Part285
public import Growth1324.Lower.Data.Facts.Slope.Part289
public import Growth1324.Lower.Data.Facts.Slope.Part293
public import Growth1324.Lower.Data.Facts.Slope.Part297
public import Growth1324.Lower.Data.Facts.Slope.Part301
public import Growth1324.Lower.Data.Facts.Slope.Part305
public import Growth1324.Lower.Data.Facts.Slope.Part309
public import Growth1324.Lower.Data.Facts.Slope.Part313
public import Growth1324.Lower.Data.Facts.Slope.Part317
public import Growth1324.Lower.Data.Facts.Slope.Part321
public import Growth1324.Lower.Data.Facts.Slope.Part325
public import Growth1324.Lower.Data.Facts.Slope.Part329
public import Growth1324.Lower.Data.Facts.Slope.Part333
public import Growth1324.Lower.Data.Facts.Slope.Part337
public import Growth1324.Lower.Data.Facts.Slope.Part341

/-! # Spans of 43 pages, 173 to 341

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list173 : List Wide := [Page173.cells1730,Page173.cells1731,Page173.cells1732,Page173.cells1733,Page173.cells1734,Page173.cells1735,Page173.cells1736,Page173.cells1737,Page173.cells1738,Page173.cells1739]

noncomputable def total173 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 543370878307)),(.ofNat (nat_lit 543370910317)),true⟩,⟨(.ofNat (nat_lit 1297526526327)),(.ofNat (nat_lit 1297526558338)),true⟩,⟨(.ofNat (nat_lit 5129834927071782)),(.ofNat (nat_lit 5129834927103792)),true⟩,⟨(.ofNat (nat_lit 1822743271414138)),(.ofNat (nat_lit 1822743271446149)),true⟩,⟨(.ofNat (nat_lit 398269866362715)),(.ofNat (nat_lit 398269866394725)),true⟩,⟨(.ofNat (nat_lit 675611908940975)),(.ofNat (nat_lit 675611908972986)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 58857907547493645)),(.ofNat (nat_lit 58857907591223318)),true⟩,⟨(.ofNat (nat_lit 20963631226139154)),(.ofNat (nat_lit 20963631243554759)),true⟩,⟨(.ofNat (nat_lit 4572780433204308)),(.ofNat (nat_lit 4572780437408641)),true⟩,⟨(.ofNat (nat_lit 7683187943806319)),(.ofNat (nat_lit 7683187950504815)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 337490568311)),(.ofNat (nat_lit 337490600324)),true⟩,⟨(.ofNat (nat_lit 694429155770)),(.ofNat (nat_lit 694429187783)),true⟩,⟨(.ofNat (nat_lit 496191359903522)),(.ofNat (nat_lit 496191359935537)),true⟩,⟨(.ofNat (nat_lit 157004212079851)),(.ofNat (nat_lit 157004212111865)),true⟩,⟨(.ofNat (nat_lit 38663862470207)),(.ofNat (nat_lit 38663862502221)),true⟩,⟨(.ofNat (nat_lit 51886053177092)),(.ofNat (nat_lit 51886053209108)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4344863779488316)),(.ofNat (nat_lit 4344863784269457)),true⟩,⟨(.ofNat (nat_lit 1264033934482552)),(.ofNat (nat_lit 1264033935821592)),true⟩,⟨(.ofNat (nat_lit 284323067669999)),(.ofNat (nat_lit 284323067980303)),true⟩,⟨(.ofNat (nat_lit 377389986553594)),(.ofNat (nat_lit 377389986954135)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 108799307825396065390)),(.ofNat (nat_lit 108799307825396068112)),true⟩⟩

theorem page173 : Span 1730 1740 list173 total173 :=
  ⟨.link (by decide +kernel) Page173.sums1730 <|
    .link (by decide +kernel) Page173.sums1731 <|
    .link (by decide +kernel) Page173.sums1732 <|
    .link (by decide +kernel) Page173.sums1733 <|
    .link (by decide +kernel) Page173.sums1734 <|
    .link (by decide +kernel) Page173.sums1735 <|
    .link (by decide +kernel) Page173.sums1736 <|
    .link (by decide +kernel) Page173.sums1737 <|
    .link (by decide +kernel) Page173.sums1738 <|
    .link (by decide +kernel) Page173.sums1739 <| .nil 1740,
    by decide +kernel⟩

noncomputable def list177 : List Wide := [Page177.cells1770,Page177.cells1771,Page177.cells1772,Page177.cells1773,Page177.cells1774,Page177.cells1775,Page177.cells1776,Page177.cells1777,Page177.cells1778,Page177.cells1779]

noncomputable def total177 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 77882251396)),(.ofNat (nat_lit 77882283407)),true⟩,⟨(.ofNat (nat_lit 190512859361)),(.ofNat (nat_lit 190512891375)),true⟩,⟨(.ofNat (nat_lit 274349806726829)),(.ofNat (nat_lit 274349806758842)),true⟩,⟨(.ofNat (nat_lit 104306709651117)),(.ofNat (nat_lit 104306709683128)),true⟩,⟨(.ofNat (nat_lit 21873473396846)),(.ofNat (nat_lit 21873473428857)),true⟩,⟨(.ofNat (nat_lit 42257204185530)),(.ofNat (nat_lit 42257204217541)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2464813955280286)),(.ofNat (nat_lit 2464813956802767)),true⟩,⟨(.ofNat (nat_lit 931569946661379)),(.ofNat (nat_lit 931569947350488)),true⟩,⟨(.ofNat (nat_lit 198745614671086)),(.ofNat (nat_lit 198745614865465)),true⟩,⟨(.ofNat (nat_lit 365725805937420)),(.ofNat (nat_lit 365725806239122)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3557853412)),(.ofNat (nat_lit 3557885422)),true⟩,⟨(.ofNat (nat_lit 7950699759)),(.ofNat (nat_lit 7950731769)),true⟩,⟨(.ofNat (nat_lit 3521051061058)),(.ofNat (nat_lit 3521051093069)),true⟩,⟨(.ofNat (nat_lit 1914737951544)),(.ofNat (nat_lit 1914737983554)),true⟩,⟨(.ofNat (nat_lit 302027731578)),(.ofNat (nat_lit 302027763588)),true⟩,⟨(.ofNat (nat_lit 924507090518)),(.ofNat (nat_lit 924507122528)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 31367548268423)),(.ofNat (nat_lit 31367548316852)),true⟩,⟨(.ofNat (nat_lit 16157027537466)),(.ofNat (nat_lit 16157027578211)),true⟩,⟨(.ofNat (nat_lit 2444037320450)),(.ofNat (nat_lit 2444037353770)),true⟩,⟨(.ofNat (nat_lit 7373245180964)),(.ofNat (nat_lit 7373245217002)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 219226275344148535541)),(.ofNat (nat_lit 219226275344148538261)),true⟩⟩

theorem page177 : Span 1770 1780 list177 total177 :=
  ⟨.link (by decide +kernel) Page177.sums1770 <|
    .link (by decide +kernel) Page177.sums1771 <|
    .link (by decide +kernel) Page177.sums1772 <|
    .link (by decide +kernel) Page177.sums1773 <|
    .link (by decide +kernel) Page177.sums1774 <|
    .link (by decide +kernel) Page177.sums1775 <|
    .link (by decide +kernel) Page177.sums1776 <|
    .link (by decide +kernel) Page177.sums1777 <|
    .link (by decide +kernel) Page177.sums1778 <|
    .link (by decide +kernel) Page177.sums1779 <| .nil 1780,
    by decide +kernel⟩

noncomputable def list181 : List Wide := [Page181.cells1810,Page181.cells1811,Page181.cells1812,Page181.cells1813,Page181.cells1814,Page181.cells1815,Page181.cells1816,Page181.cells1817,Page181.cells1818,Page181.cells1819]

noncomputable def total181 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 63218436200)),(.ofNat (nat_lit 63218468212)),true⟩,⟨(.ofNat (nat_lit 153494209415)),(.ofNat (nat_lit 153494241425)),true⟩,⟨(.ofNat (nat_lit 212715587592448)),(.ofNat (nat_lit 212715587624460)),true⟩,⟨(.ofNat (nat_lit 80418565598426)),(.ofNat (nat_lit 80418565630437)),true⟩,⟨(.ofNat (nat_lit 17176910642523)),(.ofNat (nat_lit 17176910674534)),true⟩,⟨(.ofNat (nat_lit 32282387662105)),(.ofNat (nat_lit 32282387694116)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1865082703058259)),(.ofNat (nat_lit 1865082704203432)),true⟩,⟨(.ofNat (nat_lit 702684839888413)),(.ofNat (nat_lit 702684840412586)),true⟩,⟨(.ofNat (nat_lit 152083442854285)),(.ofNat (nat_lit 152083443009277)),true⟩,⟨(.ofNat (nat_lit 274267178820739)),(.ofNat (nat_lit 274267179054520)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3076847502)),(.ofNat (nat_lit 3076879512)),true⟩,⟨(.ofNat (nat_lit 6874203939)),(.ofNat (nat_lit 6874235949)),true⟩,⟨(.ofNat (nat_lit 3482259215414)),(.ofNat (nat_lit 3482259247424)),true⟩,⟨(.ofNat (nat_lit 1808972520075)),(.ofNat (nat_lit 1808972552085)),true⟩,⟨(.ofNat (nat_lit 334418222296)),(.ofNat (nat_lit 334418254306)),true⟩,⟨(.ofNat (nat_lit 854814330427)),(.ofNat (nat_lit 854814362437)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 31441312100500)),(.ofNat (nat_lit 31441312149133)),true⟩,⟨(.ofNat (nat_lit 15459991548704)),(.ofNat (nat_lit 15459991589162)),true⟩,⟨(.ofNat (nat_lit 2771535243673)),(.ofNat (nat_lit 2771535277191)),true⟩,⟨(.ofNat (nat_lit 6904747269628)),(.ofNat (nat_lit 6904747305457)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 171879547179131065857)),(.ofNat (nat_lit 171879547179131068578)),true⟩⟩

theorem page181 : Span 1810 1820 list181 total181 :=
  ⟨.link (by decide +kernel) Page181.sums1810 <|
    .link (by decide +kernel) Page181.sums1811 <|
    .link (by decide +kernel) Page181.sums1812 <|
    .link (by decide +kernel) Page181.sums1813 <|
    .link (by decide +kernel) Page181.sums1814 <|
    .link (by decide +kernel) Page181.sums1815 <|
    .link (by decide +kernel) Page181.sums1816 <|
    .link (by decide +kernel) Page181.sums1817 <|
    .link (by decide +kernel) Page181.sums1818 <|
    .link (by decide +kernel) Page181.sums1819 <| .nil 1820,
    by decide +kernel⟩

noncomputable def list185 : List Wide := [Page185.cells1850,Page185.cells1851,Page185.cells1852,Page185.cells1853,Page185.cells1854,Page185.cells1855,Page185.cells1856,Page185.cells1857,Page185.cells1858,Page185.cells1859]

noncomputable def total185 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 101278383506)),(.ofNat (nat_lit 101278415519)),true⟩,⟨(.ofNat (nat_lit 239972170996)),(.ofNat (nat_lit 239972203008)),true⟩,⟨(.ofNat (nat_lit 216165777419899)),(.ofNat (nat_lit 216165777451913)),true⟩,⟨(.ofNat (nat_lit 83152327126804)),(.ofNat (nat_lit 83152327158818)),true⟩,⟨(.ofNat (nat_lit 17515685540438)),(.ofNat (nat_lit 17515685572452)),true⟩,⟨(.ofNat (nat_lit 33453451943588)),(.ofNat (nat_lit 33453451975602)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1427871147522850)),(.ofNat (nat_lit 1427871148297739)),true⟩,⟨(.ofNat (nat_lit 555273047994232)),(.ofNat (nat_lit 555273048384274)),true⟩,⟨(.ofNat (nat_lit 119153582594444)),(.ofNat (nat_lit 119153582719669)),true⟩,⟨(.ofNat (nat_lit 220262923580002)),(.ofNat (nat_lit 220262923763335)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 128244186)),(.ofNat (nat_lit 128276196)),true⟩,⟨(.ofNat (nat_lit 288257977)),(.ofNat (nat_lit 288289987)),true⟩,⟨(.ofNat (nat_lit 89030561829)),(.ofNat (nat_lit 89030593839)),true⟩,⟨(.ofNat (nat_lit 47051381570)),(.ofNat (nat_lit 47051413580)),true⟩,⟨(.ofNat (nat_lit 8868159470)),(.ofNat (nat_lit 8868191480)),true⟩,⟨(.ofNat (nat_lit 22887424078)),(.ofNat (nat_lit 22887456088)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 690916393798)),(.ofNat (nat_lit 690916426075)),true⟩,⟨(.ofNat (nat_lit 345164660176)),(.ofNat (nat_lit 345164692327)),true⟩,⟨(.ofNat (nat_lit 62794650535)),(.ofNat (nat_lit 62794682572)),true⟩,⟨(.ofNat (nat_lit 158343869730)),(.ofNat (nat_lit 158343901809)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 372451707869214658326)),(.ofNat (nat_lit 372451707869214661046)),true⟩⟩

theorem page185 : Span 1850 1860 list185 total185 :=
  ⟨.link (by decide +kernel) Page185.sums1850 <|
    .link (by decide +kernel) Page185.sums1851 <|
    .link (by decide +kernel) Page185.sums1852 <|
    .link (by decide +kernel) Page185.sums1853 <|
    .link (by decide +kernel) Page185.sums1854 <|
    .link (by decide +kernel) Page185.sums1855 <|
    .link (by decide +kernel) Page185.sums1856 <|
    .link (by decide +kernel) Page185.sums1857 <|
    .link (by decide +kernel) Page185.sums1858 <|
    .link (by decide +kernel) Page185.sums1859 <| .nil 1860,
    by decide +kernel⟩

noncomputable def list189 : List Wide := [Page189.cells1890,Page189.cells1891,Page189.cells1892,Page189.cells1893,Page189.cells1894,Page189.cells1895,Page189.cells1896,Page189.cells1897,Page189.cells1898,Page189.cells1899]

noncomputable def total189 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 55107187743)),(.ofNat (nat_lit 55107219757)),true⟩,⟨(.ofNat (nat_lit 133172281593)),(.ofNat (nat_lit 133172313604)),true⟩,⟨(.ofNat (nat_lit 177744355801269)),(.ofNat (nat_lit 177744355833281)),true⟩,⟨(.ofNat (nat_lit 65856696471722)),(.ofNat (nat_lit 65856696503734)),true⟩,⟨(.ofNat (nat_lit 14711938149301)),(.ofNat (nat_lit 14711938181311)),true⟩,⟨(.ofNat (nat_lit 26142320740913)),(.ofNat (nat_lit 26142320772924)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1467289239460671)),(.ofNat (nat_lit 1467289240333069)),true⟩,⟨(.ofNat (nat_lit 545883675577478)),(.ofNat (nat_lit 545883675985185)),true⟩,⟨(.ofNat (nat_lit 122583251157733)),(.ofNat (nat_lit 122583251286272)),true⟩,⟨(.ofNat (nat_lit 211859582923458)),(.ofNat (nat_lit 211859583110156)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1049615330)),(.ofNat (nat_lit 1049647340)),true⟩,⟨(.ofNat (nat_lit 2345988489)),(.ofNat (nat_lit 2346020500)),true⟩,⟨(.ofNat (nat_lit 1028878008584)),(.ofNat (nat_lit 1028878040594)),true⟩,⟨(.ofNat (nat_lit 500521184146)),(.ofNat (nat_lit 500521216156)),true⟩,⟨(.ofNat (nat_lit 112615048224)),(.ofNat (nat_lit 112615080234)),true⟩,⟨(.ofNat (nat_lit 240119911931)),(.ofNat (nat_lit 240119943942)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8918511403906)),(.ofNat (nat_lit 8918511440252)),true⟩,⟨(.ofNat (nat_lit 4098006202701)),(.ofNat (nat_lit 4098006236791)),true⟩,⟨(.ofNat (nat_lit 900492246695)),(.ofNat (nat_lit 900492279164)),true⟩,⟨(.ofNat (nat_lit 1852475482625)),(.ofNat (nat_lit 1852475515599)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 178831102046611373954)),(.ofNat (nat_lit 178831102046611376674)),true⟩⟩

theorem page189 : Span 1890 1900 list189 total189 :=
  ⟨.link (by decide +kernel) Page189.sums1890 <|
    .link (by decide +kernel) Page189.sums1891 <|
    .link (by decide +kernel) Page189.sums1892 <|
    .link (by decide +kernel) Page189.sums1893 <|
    .link (by decide +kernel) Page189.sums1894 <|
    .link (by decide +kernel) Page189.sums1895 <|
    .link (by decide +kernel) Page189.sums1896 <|
    .link (by decide +kernel) Page189.sums1897 <|
    .link (by decide +kernel) Page189.sums1898 <|
    .link (by decide +kernel) Page189.sums1899 <| .nil 1900,
    by decide +kernel⟩

noncomputable def list193 : List Wide := [Page193.cells1930,Page193.cells1931,Page193.cells1932,Page193.cells1933,Page193.cells1934,Page193.cells1935,Page193.cells1936,Page193.cells1937,Page193.cells1938,Page193.cells1939]

noncomputable def total193 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 58539004960)),(.ofNat (nat_lit 58539036973)),true⟩,⟨(.ofNat (nat_lit 140598563654)),(.ofNat (nat_lit 140598595665)),true⟩,⟨(.ofNat (nat_lit 187610622480895)),(.ofNat (nat_lit 187610622512909)),true⟩,⟨(.ofNat (nat_lit 68730899896496)),(.ofNat (nat_lit 68730899928507)),true⟩,⟨(.ofNat (nat_lit 15619431471392)),(.ofNat (nat_lit 15619431503402)),true⟩,⟨(.ofNat (nat_lit 26848281761116)),(.ofNat (nat_lit 26848281793129)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1456655279143942)),(.ofNat (nat_lit 1456655279981779)),true⟩,⟨(.ofNat (nat_lit 538971480205454)),(.ofNat (nat_lit 538971480602511)),true⟩,⟨(.ofNat (nat_lit 122848986757740)),(.ofNat (nat_lit 122848986885076)),true⟩,⟨(.ofNat (nat_lit 207288867948327)),(.ofNat (nat_lit 207288868130812)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1590604629)),(.ofNat (nat_lit 1590636639)),true⟩,⟨(.ofNat (nat_lit 3555886396)),(.ofNat (nat_lit 3555918406)),true⟩,⟨(.ofNat (nat_lit 1410306956083)),(.ofNat (nat_lit 1410306988093)),true⟩,⟨(.ofNat (nat_lit 648377693983)),(.ofNat (nat_lit 648377725993)),true⟩,⟨(.ofNat (nat_lit 160897673626)),(.ofNat (nat_lit 160897705636)),true⟩,⟨(.ofNat (nat_lit 301746140588)),(.ofNat (nat_lit 301746172598)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11447906664443)),(.ofNat (nat_lit 11447906701514)),true⟩,⟨(.ofNat (nat_lit 4962157271222)),(.ofNat (nat_lit 4962157305532)),true⟩,⟨(.ofNat (nat_lit 1201901282639)),(.ofNat (nat_lit 1201901315210)),true⟩,⟨(.ofNat (nat_lit 2164427188415)),(.ofNat (nat_lit 2164427221460)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 159379477397960854104)),(.ofNat (nat_lit 159379477397960856824)),true⟩⟩

theorem page193 : Span 1930 1940 list193 total193 :=
  ⟨.link (by decide +kernel) Page193.sums1930 <|
    .link (by decide +kernel) Page193.sums1931 <|
    .link (by decide +kernel) Page193.sums1932 <|
    .link (by decide +kernel) Page193.sums1933 <|
    .link (by decide +kernel) Page193.sums1934 <|
    .link (by decide +kernel) Page193.sums1935 <|
    .link (by decide +kernel) Page193.sums1936 <|
    .link (by decide +kernel) Page193.sums1937 <|
    .link (by decide +kernel) Page193.sums1938 <|
    .link (by decide +kernel) Page193.sums1939 <| .nil 1940,
    by decide +kernel⟩

noncomputable def list197 : List Wide := [Page197.cells1970,Page197.cells1971,Page197.cells1972,Page197.cells1973,Page197.cells1974,Page197.cells1975,Page197.cells1976,Page197.cells1977,Page197.cells1978,Page197.cells1979]

noncomputable def total197 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 94174544014)),(.ofNat (nat_lit 94174576027)),true⟩,⟨(.ofNat (nat_lit 224406510228)),(.ofNat (nat_lit 224406542242)),true⟩,⟨(.ofNat (nat_lit 214510636609834)),(.ofNat (nat_lit 214510636641846)),true⟩,⟨(.ofNat (nat_lit 81708604382434)),(.ofNat (nat_lit 81708604414446)),true⟩,⟨(.ofNat (nat_lit 17798699658890)),(.ofNat (nat_lit 17798699690902)),true⟩,⟨(.ofNat (nat_lit 32953119737259)),(.ofNat (nat_lit 32953119769272)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1515300979121256)),(.ofNat (nat_lit 1515300979958438)),true⟩,⟨(.ofNat (nat_lit 581210302616824)),(.ofNat (nat_lit 581210303028839)),true⟩,⟨(.ofNat (nat_lit 128376226943073)),(.ofNat (nat_lit 128376227074179)),true⟩,⟨(.ofNat (nat_lit 229933627342013)),(.ofNat (nat_lit 229933627533843)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 200719816)),(.ofNat (nat_lit 200751826)),true⟩,⟨(.ofNat (nat_lit 452195333)),(.ofNat (nat_lit 452227343)),true⟩,⟨(.ofNat (nat_lit 143466090325)),(.ofNat (nat_lit 143466122335)),true⟩,⟨(.ofNat (nat_lit 73999823757)),(.ofNat (nat_lit 73999855767)),true⟩,⟨(.ofNat (nat_lit 15550256273)),(.ofNat (nat_lit 15550288283)),true⟩,⟨(.ofNat (nat_lit 36173460640)),(.ofNat (nat_lit 36173492650)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1130908096849)),(.ofNat (nat_lit 1130908129315)),true⟩,⟨(.ofNat (nat_lit 549435804032)),(.ofNat (nat_lit 549435836276)),true⟩,⟨(.ofNat (nat_lit 112594225933)),(.ofNat (nat_lit 112594257990)),true⟩,⟨(.ofNat (nat_lit 252734233677)),(.ofNat (nat_lit 252734265798)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 303120467435418910132)),(.ofNat (nat_lit 303120467435418912852)),true⟩⟩

theorem page197 : Span 1970 1980 list197 total197 :=
  ⟨.link (by decide +kernel) Page197.sums1970 <|
    .link (by decide +kernel) Page197.sums1971 <|
    .link (by decide +kernel) Page197.sums1972 <|
    .link (by decide +kernel) Page197.sums1973 <|
    .link (by decide +kernel) Page197.sums1974 <|
    .link (by decide +kernel) Page197.sums1975 <|
    .link (by decide +kernel) Page197.sums1976 <|
    .link (by decide +kernel) Page197.sums1977 <|
    .link (by decide +kernel) Page197.sums1978 <|
    .link (by decide +kernel) Page197.sums1979 <| .nil 1980,
    by decide +kernel⟩

noncomputable def list201 : List Wide := [Page201.cells2010,Page201.cells2011,Page201.cells2012,Page201.cells2013,Page201.cells2014,Page201.cells2015,Page201.cells2016,Page201.cells2017,Page201.cells2018,Page201.cells2019]

noncomputable def total201 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 66594127753)),(.ofNat (nat_lit 66594159765)),true⟩,⟨(.ofNat (nat_lit 165088203543)),(.ofNat (nat_lit 165088235555)),true⟩,⟨(.ofNat (nat_lit 408787918651758)),(.ofNat (nat_lit 408787918683769)),true⟩,⟨(.ofNat (nat_lit 151806223610404)),(.ofNat (nat_lit 151806223642416)),true⟩,⟨(.ofNat (nat_lit 32513900706928)),(.ofNat (nat_lit 32513900738938)),true⟩,⟨(.ofNat (nat_lit 59289698360269)),(.ofNat (nat_lit 59289698392281)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4217894664662133)),(.ofNat (nat_lit 4217894667456988)),true⟩,⟨(.ofNat (nat_lit 1555892045702417)),(.ofNat (nat_lit 1555892046896963)),true⟩,⟨(.ofNat (nat_lit 336519590243089)),(.ofNat (nat_lit 336519590558567)),true⟩,⟨(.ofNat (nat_lit 591954038341792)),(.ofNat (nat_lit 591954038836603)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13112230257)),(.ofNat (nat_lit 13112262268)),true⟩,⟨(.ofNat (nat_lit 29321179042)),(.ofNat (nat_lit 29321211053)),true⟩,⟨(.ofNat (nat_lit 19478407874533)),(.ofNat (nat_lit 19478407906543)),true⟩,⟨(.ofNat (nat_lit 9537554159071)),(.ofNat (nat_lit 9537554191081)),true⟩,⟨(.ofNat (nat_lit 1846138220615)),(.ofNat (nat_lit 1846138252627)),true⟩,⟨(.ofNat (nat_lit 4178639107473)),(.ofNat (nat_lit 4178639139484)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 179592213811469)),(.ofNat (nat_lit 179592213943687)),true⟩,⟨(.ofNat (nat_lit 83320621318589)),(.ofNat (nat_lit 83320621398078)),true⟩,⟨(.ofNat (nat_lit 15543823857727)),(.ofNat (nat_lit 15543823898516)),true⟩,⟨(.ofNat (nat_lit 34435066504164)),(.ofNat (nat_lit 34435066555784)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 170019507463716450284)),(.ofNat (nat_lit 170019507463716453006)),true⟩⟩

theorem page201 : Span 2010 2020 list201 total201 :=
  ⟨.link (by decide +kernel) Page201.sums2010 <|
    .link (by decide +kernel) Page201.sums2011 <|
    .link (by decide +kernel) Page201.sums2012 <|
    .link (by decide +kernel) Page201.sums2013 <|
    .link (by decide +kernel) Page201.sums2014 <|
    .link (by decide +kernel) Page201.sums2015 <|
    .link (by decide +kernel) Page201.sums2016 <|
    .link (by decide +kernel) Page201.sums2017 <|
    .link (by decide +kernel) Page201.sums2018 <|
    .link (by decide +kernel) Page201.sums2019 <| .nil 2020,
    by decide +kernel⟩

noncomputable def list205 : List Wide := [Page205.cells2050,Page205.cells2051,Page205.cells2052,Page205.cells2053,Page205.cells2054,Page205.cells2055,Page205.cells2056,Page205.cells2057,Page205.cells2058,Page205.cells2059]

noncomputable def total205 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 116177881268)),(.ofNat (nat_lit 116177913283)),true⟩,⟨(.ofNat (nat_lit 276363683347)),(.ofNat (nat_lit 276363715362)),true⟩,⟨(.ofNat (nat_lit 303182401582887)),(.ofNat (nat_lit 303182401614902)),true⟩,⟨(.ofNat (nat_lit 114226986386232)),(.ofNat (nat_lit 114226986418246)),true⟩,⟨(.ofNat (nat_lit 24717341196782)),(.ofNat (nat_lit 24717341228795)),true⟩,⟨(.ofNat (nat_lit 45134340380935)),(.ofNat (nat_lit 45134340412946)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2095618762874782)),(.ofNat (nat_lit 2095618764018533)),true⟩,⟨(.ofNat (nat_lit 799065886620976)),(.ofNat (nat_lit 799065887177604)),true⟩,⟨(.ofNat (nat_lit 175328215622418)),(.ofNat (nat_lit 175328215791344)),true⟩,⟨(.ofNat (nat_lit 312025743608029)),(.ofNat (nat_lit 312025743859451)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 243661147)),(.ofNat (nat_lit 243693157)),true⟩,⟨(.ofNat (nat_lit 547465710)),(.ofNat (nat_lit 547497720)),true⟩,⟨(.ofNat (nat_lit 239269057578)),(.ofNat (nat_lit 239269089588)),true⟩,⟨(.ofNat (nat_lit 119931635561)),(.ofNat (nat_lit 119931667571)),true⟩,⟨(.ofNat (nat_lit 24996427793)),(.ofNat (nat_lit 24996459803)),true⟩,⟨(.ofNat (nat_lit 56485125568)),(.ofNat (nat_lit 56485157578)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1994471110516)),(.ofNat (nat_lit 1994471143392)),true⟩,⟨(.ofNat (nat_lit 949188249021)),(.ofNat (nat_lit 949188281461)),true⟩,⟨(.ofNat (nat_lit 191526963261)),(.ofNat (nat_lit 191526995361)),true⟩,⟨(.ofNat (nat_lit 422942411389)),(.ofNat (nat_lit 422942443598)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 398581160519648510868)),(.ofNat (nat_lit 398581160519648513588)),true⟩⟩

theorem page205 : Span 2050 2060 list205 total205 :=
  ⟨.link (by decide +kernel) Page205.sums2050 <|
    .link (by decide +kernel) Page205.sums2051 <|
    .link (by decide +kernel) Page205.sums2052 <|
    .link (by decide +kernel) Page205.sums2053 <|
    .link (by decide +kernel) Page205.sums2054 <|
    .link (by decide +kernel) Page205.sums2055 <|
    .link (by decide +kernel) Page205.sums2056 <|
    .link (by decide +kernel) Page205.sums2057 <|
    .link (by decide +kernel) Page205.sums2058 <|
    .link (by decide +kernel) Page205.sums2059 <| .nil 2060,
    by decide +kernel⟩

noncomputable def list209 : List Wide := [Page209.cells2090,Page209.cells2091,Page209.cells2092,Page209.cells2093,Page209.cells2094,Page209.cells2095,Page209.cells2096,Page209.cells2097,Page209.cells2098,Page209.cells2099]

noncomputable def total209 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 102135483042)),(.ofNat (nat_lit 102135515055)),true⟩,⟨(.ofNat (nat_lit 245208580814)),(.ofNat (nat_lit 245208612828)),true⟩,⟨(.ofNat (nat_lit 324666382065067)),(.ofNat (nat_lit 324666382097082)),true⟩,⟨(.ofNat (nat_lit 121243486271531)),(.ofNat (nat_lit 121243486303543)),true⟩,⟨(.ofNat (nat_lit 26435241881693)),(.ofNat (nat_lit 26435241913704)),true⟩,⟨(.ofNat (nat_lit 47501727102245)),(.ofNat (nat_lit 47501727134262)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2512150641091645)),(.ofNat (nat_lit 2512150642532120)),true⟩,⟨(.ofNat (nat_lit 944829849780264)),(.ofNat (nat_lit 944829850453261)),true⟩,⟨(.ofNat (nat_lit 208052623354128)),(.ofNat (nat_lit 208052623550843)),true⟩,⟨(.ofNat (nat_lit 364616403957636)),(.ofNat (nat_lit 364616404253713)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 850049580)),(.ofNat (nat_lit 850081590)),true⟩,⟨(.ofNat (nat_lit 1903913501)),(.ofNat (nat_lit 1903945511)),true⟩,⟨(.ofNat (nat_lit 950871931937)),(.ofNat (nat_lit 950871963947)),true⟩,⟨(.ofNat (nat_lit 473231842052)),(.ofNat (nat_lit 473231874062)),true⟩,⟨(.ofNat (nat_lit 100049633858)),(.ofNat (nat_lit 100049665868)),true⟩,⟨(.ofNat (nat_lit 218970213455)),(.ofNat (nat_lit 218970245465)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8337086001664)),(.ofNat (nat_lit 8337086037671)),true⟩,⟨(.ofNat (nat_lit 3941792282036)),(.ofNat (nat_lit 3941792316015)),true⟩,⟨(.ofNat (nat_lit 806780991277)),(.ofNat (nat_lit 806781023696)),true⟩,⟨(.ofNat (nat_lit 1724247564109)),(.ofNat (nat_lit 1724247597001)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 354596987816466290175)),(.ofNat (nat_lit 354596987816466292898)),true⟩⟩

theorem page209 : Span 2090 2100 list209 total209 :=
  ⟨.link (by decide +kernel) Page209.sums2090 <|
    .link (by decide +kernel) Page209.sums2091 <|
    .link (by decide +kernel) Page209.sums2092 <|
    .link (by decide +kernel) Page209.sums2093 <|
    .link (by decide +kernel) Page209.sums2094 <|
    .link (by decide +kernel) Page209.sums2095 <|
    .link (by decide +kernel) Page209.sums2096 <|
    .link (by decide +kernel) Page209.sums2097 <|
    .link (by decide +kernel) Page209.sums2098 <|
    .link (by decide +kernel) Page209.sums2099 <| .nil 2100,
    by decide +kernel⟩

noncomputable def list213 : List Wide := [Page213.cells2130,Page213.cells2131,Page213.cells2132,Page213.cells2133,Page213.cells2134,Page213.cells2135,Page213.cells2136,Page213.cells2137,Page213.cells2138,Page213.cells2139]

noncomputable def total213 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 72556699575)),(.ofNat (nat_lit 72556731587)),true⟩,⟨(.ofNat (nat_lit 178642162313)),(.ofNat (nat_lit 178642194323)),true⟩,⟨(.ofNat (nat_lit 318100412097148)),(.ofNat (nat_lit 318100412129159)),true⟩,⟨(.ofNat (nat_lit 119892073903732)),(.ofNat (nat_lit 119892073935746)),true⟩,⟨(.ofNat (nat_lit 25393014369369)),(.ofNat (nat_lit 25393014401380)),true⟩,⟨(.ofNat (nat_lit 47539653266134)),(.ofNat (nat_lit 47539653298145)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2910494036433414)),(.ofNat (nat_lit 2910494038244610)),true⟩,⟨(.ofNat (nat_lit 1090917476978106)),(.ofNat (nat_lit 1090917477786345)),true⟩,⟨(.ofNat (nat_lit 234440542690086)),(.ofNat (nat_lit 234440542914288)),true⟩,⟨(.ofNat (nat_lit 421096354511907)),(.ofNat (nat_lit 421096354858536)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5764378730)),(.ofNat (nat_lit 5764410740)),true⟩,⟨(.ofNat (nat_lit 12920626763)),(.ofNat (nat_lit 12920658774)),true⟩,⟨(.ofNat (nat_lit 5612478167432)),(.ofNat (nat_lit 5612478199442)),true⟩,⟨(.ofNat (nat_lit 2864430365506)),(.ofNat (nat_lit 2864430397516)),true⟩,⟨(.ofNat (nat_lit 524851300742)),(.ofNat (nat_lit 524851332754)),true⟩,⟨(.ofNat (nat_lit 1308228392475)),(.ofNat (nat_lit 1308228424487)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 47627486368168)),(.ofNat (nat_lit 47627486423900)),true⟩,⟨(.ofNat (nat_lit 22944672490198)),(.ofNat (nat_lit 22944672533919)),true⟩,⟨(.ofNat (nat_lit 4041081058601)),(.ofNat (nat_lit 4041081092672)),true⟩,⟨(.ofNat (nat_lit 9833825385668)),(.ofNat (nat_lit 9833825422720)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 203719881563874642415)),(.ofNat (nat_lit 203719881563874645136)),true⟩⟩

theorem page213 : Span 2130 2140 list213 total213 :=
  ⟨.link (by decide +kernel) Page213.sums2130 <|
    .link (by decide +kernel) Page213.sums2131 <|
    .link (by decide +kernel) Page213.sums2132 <|
    .link (by decide +kernel) Page213.sums2133 <|
    .link (by decide +kernel) Page213.sums2134 <|
    .link (by decide +kernel) Page213.sums2135 <|
    .link (by decide +kernel) Page213.sums2136 <|
    .link (by decide +kernel) Page213.sums2137 <|
    .link (by decide +kernel) Page213.sums2138 <|
    .link (by decide +kernel) Page213.sums2139 <| .nil 2140,
    by decide +kernel⟩

noncomputable def list217 : List Wide := [Page217.cells2170,Page217.cells2171,Page217.cells2172,Page217.cells2173,Page217.cells2174,Page217.cells2175,Page217.cells2176,Page217.cells2177,Page217.cells2178,Page217.cells2179]

noncomputable def total217 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 56411471009)),(.ofNat (nat_lit 56411503020)),true⟩,⟨(.ofNat (nat_lit 141037634734)),(.ofNat (nat_lit 141037666747)),true⟩,⟨(.ofNat (nat_lit 396034036821100)),(.ofNat (nat_lit 396034036853110)),true⟩,⟨(.ofNat (nat_lit 146781749715590)),(.ofNat (nat_lit 146781749747602)),true⟩,⟨(.ofNat (nat_lit 30985986809064)),(.ofNat (nat_lit 30985986841075)),true⟩,⟨(.ofNat (nat_lit 56730921352867)),(.ofNat (nat_lit 56730921384877)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4004171737583421)),(.ofNat (nat_lit 4004171740251374)),true⟩,⟨(.ofNat (nat_lit 1475898573686965)),(.ofNat (nat_lit 1475898574830363)),true⟩,⟨(.ofNat (nat_lit 315829719957104)),(.ofNat (nat_lit 315829720258746)),true⟩,⟨(.ofNat (nat_lit 557966835398284)),(.ofNat (nat_lit 557966835870954)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13862511010)),(.ofNat (nat_lit 13862543025)),true⟩,⟨(.ofNat (nat_lit 31078542686)),(.ofNat (nat_lit 31078574698)),true⟩,⟨(.ofNat (nat_lit 20195713402169)),(.ofNat (nat_lit 20195713434182)),true⟩,⟨(.ofNat (nat_lit 9542484743357)),(.ofNat (nat_lit 9542484775369)),true⟩,⟨(.ofNat (nat_lit 1683725042223)),(.ofNat (nat_lit 1683725074234)),true⟩,⟨(.ofNat (nat_lit 3963444484264)),(.ofNat (nat_lit 3963444516276)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 178424002945045)),(.ofNat (nat_lit 178424003098547)),true⟩,⟨(.ofNat (nat_lit 79778949191797)),(.ofNat (nat_lit 79778949278415)),true⟩,⟨(.ofNat (nat_lit 13267226178755)),(.ofNat (nat_lit 13267226219657)),true⟩,⟨(.ofNat (nat_lit 31050525897489)),(.ofNat (nat_lit 31050525950448)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 115004576226257801969)),(.ofNat (nat_lit 115004576226257804689)),true⟩⟩

theorem page217 : Span 2170 2180 list217 total217 :=
  ⟨.link (by decide +kernel) Page217.sums2170 <|
    .link (by decide +kernel) Page217.sums2171 <|
    .link (by decide +kernel) Page217.sums2172 <|
    .link (by decide +kernel) Page217.sums2173 <|
    .link (by decide +kernel) Page217.sums2174 <|
    .link (by decide +kernel) Page217.sums2175 <|
    .link (by decide +kernel) Page217.sums2176 <|
    .link (by decide +kernel) Page217.sums2177 <|
    .link (by decide +kernel) Page217.sums2178 <|
    .link (by decide +kernel) Page217.sums2179 <| .nil 2180,
    by decide +kernel⟩

noncomputable def list221 : List Wide := [Page221.cells2210,Page221.cells2211,Page221.cells2212,Page221.cells2213,Page221.cells2214,Page221.cells2215,Page221.cells2216,Page221.cells2217,Page221.cells2218,Page221.cells2219]

noncomputable def total221 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 63491991273)),(.ofNat (nat_lit 63492023284)),true⟩,⟨(.ofNat (nat_lit 152411947961)),(.ofNat (nat_lit 152411979973)),true⟩,⟨(.ofNat (nat_lit 182806004101378)),(.ofNat (nat_lit 182806004133392)),true⟩,⟨(.ofNat (nat_lit 67068711918984)),(.ofNat (nat_lit 67068711950998)),true⟩,⟨(.ofNat (nat_lit 15125464066687)),(.ofNat (nat_lit 15125464098701)),true⟩,⟨(.ofNat (nat_lit 26454487509889)),(.ofNat (nat_lit 26454487541900)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1377693683377134)),(.ofNat (nat_lit 1377693684165809)),true⟩,⟨(.ofNat (nat_lit 511163633188112)),(.ofNat (nat_lit 511163633565728)),true⟩,⟨(.ofNat (nat_lit 115989993060895)),(.ofNat (nat_lit 115989993183339)),true⟩,⟨(.ofNat (nat_lit 198257111871143)),(.ofNat (nat_lit 198257112046500)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 327760788)),(.ofNat (nat_lit 327792798)),true⟩,⟨(.ofNat (nat_lit 734368941)),(.ofNat (nat_lit 734400951)),true⟩,⟨(.ofNat (nat_lit 234279361181)),(.ofNat (nat_lit 234279393191)),true⟩,⟨(.ofNat (nat_lit 107865813201)),(.ofNat (nat_lit 107865845211)),true⟩,⟨(.ofNat (nat_lit 26435913890)),(.ofNat (nat_lit 26435945900)),true⟩,⟨(.ofNat (nat_lit 51738295037)),(.ofNat (nat_lit 51738327047)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1788786519608)),(.ofNat (nat_lit 1788786552318)),true⟩,⟨(.ofNat (nat_lit 774556178922)),(.ofNat (nat_lit 774556211252)),true⟩,⟨(.ofNat (nat_lit 185558680131)),(.ofNat (nat_lit 185558712220)),true⟩,⟨(.ofNat (nat_lit 347394525777)),(.ofNat (nat_lit 347394557936)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 245971664163768498218)),(.ofNat (nat_lit 245971664163768500938)),true⟩⟩

theorem page221 : Span 2210 2220 list221 total221 :=
  ⟨.link (by decide +kernel) Page221.sums2210 <|
    .link (by decide +kernel) Page221.sums2211 <|
    .link (by decide +kernel) Page221.sums2212 <|
    .link (by decide +kernel) Page221.sums2213 <|
    .link (by decide +kernel) Page221.sums2214 <|
    .link (by decide +kernel) Page221.sums2215 <|
    .link (by decide +kernel) Page221.sums2216 <|
    .link (by decide +kernel) Page221.sums2217 <|
    .link (by decide +kernel) Page221.sums2218 <|
    .link (by decide +kernel) Page221.sums2219 <| .nil 2220,
    by decide +kernel⟩

noncomputable def list225 : List Wide := [Page225.cells2250,Page225.cells2251,Page225.cells2252,Page225.cells2253,Page225.cells2254,Page225.cells2255,Page225.cells2256,Page225.cells2257,Page225.cells2258,Page225.cells2259]

noncomputable def total225 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 58103851787)),(.ofNat (nat_lit 58103883799)),true⟩,⟨(.ofNat (nat_lit 142101554246)),(.ofNat (nat_lit 142101586258)),true⟩,⟨(.ofNat (nat_lit 267248671083810)),(.ofNat (nat_lit 267248671115823)),true⟩,⟨(.ofNat (nat_lit 98094137044696)),(.ofNat (nat_lit 98094137076709)),true⟩,⟨(.ofNat (nat_lit 21742042142120)),(.ofNat (nat_lit 21742042174130)),true⟩,⟨(.ofNat (nat_lit 38306110011840)),(.ofNat (nat_lit 38306110043853)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2437599158519231)),(.ofNat (nat_lit 2437599160040150)),true⟩,⟨(.ofNat (nat_lit 897152245178760)),(.ofNat (nat_lit 897152245854918)),true⟩,⟨(.ofNat (nat_lit 199393897857796)),(.ofNat (nat_lit 199393898051941)),true⟩,⟨(.ofNat (nat_lit 343005634380268)),(.ofNat (nat_lit 343005634672650)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3303470608)),(.ofNat (nat_lit 3303502620)),true⟩,⟨(.ofNat (nat_lit 7393716298)),(.ofNat (nat_lit 7393748308)),true⟩,⟨(.ofNat (nat_lit 3969936293979)),(.ofNat (nat_lit 3969936325991)),true⟩,⟨(.ofNat (nat_lit 1908556250081)),(.ofNat (nat_lit 1908556282091)),true⟩,⟨(.ofNat (nat_lit 419052802409)),(.ofNat (nat_lit 419052834420)),true⟩,⟨(.ofNat (nat_lit 877901500420)),(.ofNat (nat_lit 877901532430)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 35333701691271)),(.ofNat (nat_lit 35333701741575)),true⟩,⟨(.ofNat (nat_lit 16071164108511)),(.ofNat (nat_lit 16071164149129)),true⟩,⟨(.ofNat (nat_lit 3432592428117)),(.ofNat (nat_lit 3432592461967)),true⟩,⟨(.ofNat (nat_lit 6970966602436)),(.ofNat (nat_lit 6970966638227)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 203236289313840380282)),(.ofNat (nat_lit 203236289313840383002)),true⟩⟩

theorem page225 : Span 2250 2260 list225 total225 :=
  ⟨.link (by decide +kernel) Page225.sums2250 <|
    .link (by decide +kernel) Page225.sums2251 <|
    .link (by decide +kernel) Page225.sums2252 <|
    .link (by decide +kernel) Page225.sums2253 <|
    .link (by decide +kernel) Page225.sums2254 <|
    .link (by decide +kernel) Page225.sums2255 <|
    .link (by decide +kernel) Page225.sums2256 <|
    .link (by decide +kernel) Page225.sums2257 <|
    .link (by decide +kernel) Page225.sums2258 <|
    .link (by decide +kernel) Page225.sums2259 <| .nil 2260,
    by decide +kernel⟩

noncomputable def list229 : List Wide := [Page229.cells2290,Page229.cells2291,Page229.cells2292,Page229.cells2293,Page229.cells2294,Page229.cells2295,Page229.cells2296,Page229.cells2297,Page229.cells2298,Page229.cells2299]

noncomputable def total229 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 95775415233)),(.ofNat (nat_lit 95775447249)),true⟩,⟨(.ofNat (nat_lit 227010466489)),(.ofNat (nat_lit 227010498504)),true⟩,⟨(.ofNat (nat_lit 257389950350937)),(.ofNat (nat_lit 257389950382952)),true⟩,⟨(.ofNat (nat_lit 93686344606638)),(.ofNat (nat_lit 93686344638654)),true⟩,⟨(.ofNat (nat_lit 21369572554758)),(.ofNat (nat_lit 21369572586772)),true⟩,⟨(.ofNat (nat_lit 36394806673107)),(.ofNat (nat_lit 36394806705121)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1698015434103962)),(.ofNat (nat_lit 1698015435014543)),true⟩,⟨(.ofNat (nat_lit 630765646733587)),(.ofNat (nat_lit 630765647181251)),true⟩,⟨(.ofNat (nat_lit 145094161143204)),(.ofNat (nat_lit 145094161286563)),true⟩,⟨(.ofNat (nat_lit 243565153546380)),(.ofNat (nat_lit 243565153752275)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 113972634)),(.ofNat (nat_lit 114004644)),true⟩,⟨(.ofNat (nat_lit 256824362)),(.ofNat (nat_lit 256856372)),true⟩,⟨(.ofNat (nat_lit 101207720952)),(.ofNat (nat_lit 101207752962)),true⟩,⟨(.ofNat (nat_lit 44443672493)),(.ofNat (nat_lit 44443704503)),true⟩,⟨(.ofNat (nat_lit 11407165498)),(.ofNat (nat_lit 11407197508)),true⟩,⟨(.ofNat (nat_lit 20564637916)),(.ofNat (nat_lit 20564669926)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 783642072875)),(.ofNat (nat_lit 783642105182)),true⟩,⟨(.ofNat (nat_lit 327450085007)),(.ofNat (nat_lit 327450117147)),true⟩,⟨(.ofNat (nat_lit 81772944474)),(.ofNat (nat_lit 81772976516)),true⟩,⟨(.ofNat (nat_lit 142934431578)),(.ofNat (nat_lit 142934463648)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 356512989270332569626)),(.ofNat (nat_lit 356512989270332572346)),true⟩⟩

theorem page229 : Span 2290 2300 list229 total229 :=
  ⟨.link (by decide +kernel) Page229.sums2290 <|
    .link (by decide +kernel) Page229.sums2291 <|
    .link (by decide +kernel) Page229.sums2292 <|
    .link (by decide +kernel) Page229.sums2293 <|
    .link (by decide +kernel) Page229.sums2294 <|
    .link (by decide +kernel) Page229.sums2295 <|
    .link (by decide +kernel) Page229.sums2296 <|
    .link (by decide +kernel) Page229.sums2297 <|
    .link (by decide +kernel) Page229.sums2298 <|
    .link (by decide +kernel) Page229.sums2299 <| .nil 2300,
    by decide +kernel⟩

noncomputable def list233 : List Wide := [Page233.cells2330,Page233.cells2331,Page233.cells2332,Page233.cells2333,Page233.cells2334,Page233.cells2335,Page233.cells2336,Page233.cells2337,Page233.cells2338,Page233.cells2339]

noncomputable def total233 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 87469541399)),(.ofNat (nat_lit 87469573411)),true⟩,⟨(.ofNat (nat_lit 209744016239)),(.ofNat (nat_lit 209744048251)),true⟩,⟨(.ofNat (nat_lit 288372026871177)),(.ofNat (nat_lit 288372026903190)),true⟩,⟨(.ofNat (nat_lit 105307499351349)),(.ofNat (nat_lit 105307499383363)),true⟩,⟨(.ofNat (nat_lit 23695279273854)),(.ofNat (nat_lit 23695279305867)),true⟩,⟨(.ofNat (nat_lit 40913045200813)),(.ofNat (nat_lit 40913045232824)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2211609113708468)),(.ofNat (nat_lit 2211609114982757)),true⟩,⟨(.ofNat (nat_lit 817677597096832)),(.ofNat (nat_lit 817677597690094)),true⟩,⟨(.ofNat (nat_lit 184804080593200)),(.ofNat (nat_lit 184804080771099)),true⟩,⟨(.ofNat (nat_lit 313763870297213)),(.ofNat (nat_lit 313763870559969)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 902451619)),(.ofNat (nat_lit 902483629)),true⟩,⟨(.ofNat (nat_lit 2025221185)),(.ofNat (nat_lit 2025253195)),true⟩,⟨(.ofNat (nat_lit 978487802647)),(.ofNat (nat_lit 978487834657)),true⟩,⟨(.ofNat (nat_lit 451424675652)),(.ofNat (nat_lit 451424707662)),true⟩,⟨(.ofNat (nat_lit 109581641204)),(.ofNat (nat_lit 109581673214)),true⟩,⟨(.ofNat (nat_lit 209717135142)),(.ofNat (nat_lit 209717167152)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8405203868385)),(.ofNat (nat_lit 8405203904334)),true⟩,⟨(.ofNat (nat_lit 3673875465132)),(.ofNat (nat_lit 3673875498937)),true⟩,⟨(.ofNat (nat_lit 869277457229)),(.ofNat (nat_lit 869277489670)),true⟩,⟨(.ofNat (nat_lit 1608243756452)),(.ofNat (nat_lit 1608243789271)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 332191397119860086868)),(.ofNat (nat_lit 332191397119860089588)),true⟩⟩

theorem page233 : Span 2330 2340 list233 total233 :=
  ⟨.link (by decide +kernel) Page233.sums2330 <|
    .link (by decide +kernel) Page233.sums2331 <|
    .link (by decide +kernel) Page233.sums2332 <|
    .link (by decide +kernel) Page233.sums2333 <|
    .link (by decide +kernel) Page233.sums2334 <|
    .link (by decide +kernel) Page233.sums2335 <|
    .link (by decide +kernel) Page233.sums2336 <|
    .link (by decide +kernel) Page233.sums2337 <|
    .link (by decide +kernel) Page233.sums2338 <|
    .link (by decide +kernel) Page233.sums2339 <| .nil 2340,
    by decide +kernel⟩

noncomputable def list237 : List Wide := [Page237.cells2370,Page237.cells2371,Page237.cells2372,Page237.cells2373,Page237.cells2374,Page237.cells2375,Page237.cells2376,Page237.cells2377,Page237.cells2378,Page237.cells2379]

noncomputable def total237 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 64309985652)),(.ofNat (nat_lit 64310017664)),true⟩,⟨(.ofNat (nat_lit 158585332760)),(.ofNat (nat_lit 158585364773)),true⟩,⟨(.ofNat (nat_lit 318967850298817)),(.ofNat (nat_lit 318967850330829)),true⟩,⟨(.ofNat (nat_lit 118539515568509)),(.ofNat (nat_lit 118539515600522)),true⟩,⟨(.ofNat (nat_lit 25852305164661)),(.ofNat (nat_lit 25852305196673)),true⟩,⟨(.ofNat (nat_lit 46456049147545)),(.ofNat (nat_lit 46456049179557)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2946761300322413)),(.ofNat (nat_lit 2946761302160608)),true⟩,⟨(.ofNat (nat_lit 1092368222680941)),(.ofNat (nat_lit 1092368223494995)),true⟩,⟨(.ofNat (nat_lit 239939063014191)),(.ofNat (nat_lit 239939063241716)),true⟩,⟨(.ofNat (nat_lit 418101008345832)),(.ofNat (nat_lit 418101008693308)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5127409327)),(.ofNat (nat_lit 5127441338)),true⟩,⟨(.ofNat (nat_lit 11519413336)),(.ofNat (nat_lit 11519445347)),true⟩,⟨(.ofNat (nat_lit 5866892900860)),(.ofNat (nat_lit 5866892932870)),true⟩,⟨(.ofNat (nat_lit 2814747162288)),(.ofNat (nat_lit 2814747194299)),true⟩,⟨(.ofNat (nat_lit 604888131729)),(.ofNat (nat_lit 604888163739)),true⟩,⟨(.ofNat (nat_lit 1260561590725)),(.ofNat (nat_lit 1260561622736)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 50398301868574)),(.ofNat (nat_lit 50398301925798)),true⟩,⟨(.ofNat (nat_lit 22816310424382)),(.ofNat (nat_lit 22816310468107)),true⟩,⟨(.ofNat (nat_lit 4755676944749)),(.ofNat (nat_lit 4755676979200)),true⟩,⟨(.ofNat (nat_lit 9596373226961)),(.ofNat (nat_lit 9596373263922)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 184858019692177202710)),(.ofNat (nat_lit 184858019692177205431)),true⟩⟩

theorem page237 : Span 2370 2380 list237 total237 :=
  ⟨.link (by decide +kernel) Page237.sums2370 <|
    .link (by decide +kernel) Page237.sums2371 <|
    .link (by decide +kernel) Page237.sums2372 <|
    .link (by decide +kernel) Page237.sums2373 <|
    .link (by decide +kernel) Page237.sums2374 <|
    .link (by decide +kernel) Page237.sums2375 <|
    .link (by decide +kernel) Page237.sums2376 <|
    .link (by decide +kernel) Page237.sums2377 <|
    .link (by decide +kernel) Page237.sums2378 <|
    .link (by decide +kernel) Page237.sums2379 <| .nil 2380,
    by decide +kernel⟩

noncomputable def list241 : List Wide := [Page241.cells2410,Page241.cells2411,Page241.cells2412,Page241.cells2413,Page241.cells2414,Page241.cells2415,Page241.cells2416,Page241.cells2417,Page241.cells2418,Page241.cells2419]

noncomputable def total241 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 84892433506)),(.ofNat (nat_lit 84892465518)),true⟩,⟨(.ofNat (nat_lit 204020910886)),(.ofNat (nat_lit 204020942901)),true⟩,⟨(.ofNat (nat_lit 307096928697486)),(.ofNat (nat_lit 307096928729498)),true⟩,⟨(.ofNat (nat_lit 110931404232773)),(.ofNat (nat_lit 110931404264790)),true⟩,⟨(.ofNat (nat_lit 25256763581145)),(.ofNat (nat_lit 25256763613158)),true⟩,⟨(.ofNat (nat_lit 42692549529373)),(.ofNat (nat_lit 42692549561385)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2373531464166199)),(.ofNat (nat_lit 2373531465530448)),true⟩,⟨(.ofNat (nat_lit 869925197618252)),(.ofNat (nat_lit 869925198249235)),true⟩,⟨(.ofNat (nat_lit 198489731045472)),(.ofNat (nat_lit 198489731233863)),true⟩,⟨(.ofNat (nat_lit 331405342012234)),(.ofNat (nat_lit 331405342289705)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 736915121)),(.ofNat (nat_lit 736947131)),true⟩,⟨(.ofNat (nat_lit 1653372422)),(.ofNat (nat_lit 1653404432)),true⟩,⟨(.ofNat (nat_lit 950477611204)),(.ofNat (nat_lit 950477643214)),true⟩,⟨(.ofNat (nat_lit 420774165138)),(.ofNat (nat_lit 420774197148)),true⟩,⟨(.ofNat (nat_lit 108452101496)),(.ofNat (nat_lit 108452133506)),true⟩,⟨(.ofNat (nat_lit 191301475923)),(.ofNat (nat_lit 191301507933)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8368880419565)),(.ofNat (nat_lit 8368880455606)),true⟩,⟨(.ofNat (nat_lit 3518554288838)),(.ofNat (nat_lit 3518554322613)),true⟩,⟨(.ofNat (nat_lit 884465056562)),(.ofNat (nat_lit 884465089022)),true⟩,⟨(.ofNat (nat_lit 1509026901110)),(.ofNat (nat_lit 1509026933895)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 292665435917226788705)),(.ofNat (nat_lit 292665435917226791427)),true⟩⟩

theorem page241 : Span 2410 2420 list241 total241 :=
  ⟨.link (by decide +kernel) Page241.sums2410 <|
    .link (by decide +kernel) Page241.sums2411 <|
    .link (by decide +kernel) Page241.sums2412 <|
    .link (by decide +kernel) Page241.sums2413 <|
    .link (by decide +kernel) Page241.sums2414 <|
    .link (by decide +kernel) Page241.sums2415 <|
    .link (by decide +kernel) Page241.sums2416 <|
    .link (by decide +kernel) Page241.sums2417 <|
    .link (by decide +kernel) Page241.sums2418 <|
    .link (by decide +kernel) Page241.sums2419 <| .nil 2420,
    by decide +kernel⟩

noncomputable def list245 : List Wide := [Page245.cells2450,Page245.cells2451,Page245.cells2452,Page245.cells2453,Page245.cells2454,Page245.cells2455,Page245.cells2456,Page245.cells2457,Page245.cells2458,Page245.cells2459]

noncomputable def total245 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 141711630281)),(.ofNat (nat_lit 141711662296)),true⟩,⟨(.ofNat (nat_lit 337163425696)),(.ofNat (nat_lit 337163457710)),true⟩,⟨(.ofNat (nat_lit 517076068898268)),(.ofNat (nat_lit 517076068930282)),true⟩,⟨(.ofNat (nat_lit 184442270950857)),(.ofNat (nat_lit 184442270982871)),true⟩,⟨(.ofNat (nat_lit 42348581359319)),(.ofNat (nat_lit 42348581391334)),true⟩,⟨(.ofNat (nat_lit 69621188189057)),(.ofNat (nat_lit 69621188221071)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3555047493875830)),(.ofNat (nat_lit 3555047495794151)),true⟩,⟨(.ofNat (nat_lit 1298197127162895)),(.ofNat (nat_lit 1298197128068389)),true⟩,⟨(.ofNat (nat_lit 299731729675011)),(.ofNat (nat_lit 299731729940078)),true⟩,⟨(.ofNat (nat_lit 490471343342499)),(.ofNat (nat_lit 490471343734961)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 625006634)),(.ofNat (nat_lit 625038644)),true⟩,⟨(.ofNat (nat_lit 1397616155)),(.ofNat (nat_lit 1397648166)),true⟩,⟨(.ofNat (nat_lit 756043343665)),(.ofNat (nat_lit 756043375675)),true⟩,⟨(.ofNat (nat_lit 316185161400)),(.ofNat (nat_lit 316185193410)),true⟩,⟨(.ofNat (nat_lit 85817151469)),(.ofNat (nat_lit 85817183479)),true⟩,⟨(.ofNat (nat_lit 139304258104)),(.ofNat (nat_lit 139304290114)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6214903698947)),(.ofNat (nat_lit 6214903733629)),true⟩,⟨(.ofNat (nat_lit 2475982691155)),(.ofNat (nat_lit 2475982724278)),true⟩,⟨(.ofNat (nat_lit 653018055004)),(.ofNat (nat_lit 653018087315)),true⟩,⟨(.ofNat (nat_lit 1028828425920)),(.ofNat (nat_lit 1028828458411)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 422174315625713878848)),(.ofNat (nat_lit 422174315625713881568)),true⟩⟩

theorem page245 : Span 2450 2460 list245 total245 :=
  ⟨.link (by decide +kernel) Page245.sums2450 <|
    .link (by decide +kernel) Page245.sums2451 <|
    .link (by decide +kernel) Page245.sums2452 <|
    .link (by decide +kernel) Page245.sums2453 <|
    .link (by decide +kernel) Page245.sums2454 <|
    .link (by decide +kernel) Page245.sums2455 <|
    .link (by decide +kernel) Page245.sums2456 <|
    .link (by decide +kernel) Page245.sums2457 <|
    .link (by decide +kernel) Page245.sums2458 <|
    .link (by decide +kernel) Page245.sums2459 <| .nil 2460,
    by decide +kernel⟩

noncomputable def list249 : List Wide := [Page249.cells2490,Page249.cells2491,Page249.cells2492,Page249.cells2493,Page249.cells2494,Page249.cells2495,Page249.cells2496,Page249.cells2497,Page249.cells2498,Page249.cells2499]

noncomputable def total249 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 94517146269)),(.ofNat (nat_lit 94517178282)),true⟩,⟨(.ofNat (nat_lit 223741288084)),(.ofNat (nat_lit 223741320095)),true⟩,⟨(.ofNat (nat_lit 330112748843342)),(.ofNat (nat_lit 330112748875354)),true⟩,⟨(.ofNat (nat_lit 116552609526187)),(.ofNat (nat_lit 116552609558202)),true⟩,⟨(.ofNat (nat_lit 26910949139290)),(.ofNat (nat_lit 26910949171305)),true⟩,⟨(.ofNat (nat_lit 43419742913621)),(.ofNat (nat_lit 43419742945635)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2152328926016117)),(.ofNat (nat_lit 2152328927166691)),true⟩,⟨(.ofNat (nat_lit 781417561948036)),(.ofNat (nat_lit 781417562504046)),true⟩,⟨(.ofNat (nat_lit 181708928314251)),(.ofNat (nat_lit 181708928487468)),true⟩,⟨(.ofNat (nat_lit 292782290121084)),(.ofNat (nat_lit 292782290369618)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 452715069)),(.ofNat (nat_lit 452747079)),true⟩,⟨(.ofNat (nat_lit 1011613067)),(.ofNat (nat_lit 1011645077)),true⟩,⟨(.ofNat (nat_lit 507685166434)),(.ofNat (nat_lit 507685198444)),true⟩,⟨(.ofNat (nat_lit 205620716048)),(.ofNat (nat_lit 205620748058)),true⟩,⟨(.ofNat (nat_lit 57586820090)),(.ofNat (nat_lit 57586852100)),true⟩,⟨(.ofNat (nat_lit 88013322798)),(.ofNat (nat_lit 88013354808)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3997939437289)),(.ofNat (nat_lit 3997939470938)),true⟩,⟨(.ofNat (nat_lit 1542432042057)),(.ofNat (nat_lit 1542432074728)),true⟩,⟨(.ofNat (nat_lit 418707348110)),(.ofNat (nat_lit 418707380305)),true⟩,⟨(.ofNat (nat_lit 620395548868)),(.ofNat (nat_lit 620395581154)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 328607367358404585104)),(.ofNat (nat_lit 328607367358404587824)),true⟩⟩

theorem page249 : Span 2490 2500 list249 total249 :=
  ⟨.link (by decide +kernel) Page249.sums2490 <|
    .link (by decide +kernel) Page249.sums2491 <|
    .link (by decide +kernel) Page249.sums2492 <|
    .link (by decide +kernel) Page249.sums2493 <|
    .link (by decide +kernel) Page249.sums2494 <|
    .link (by decide +kernel) Page249.sums2495 <|
    .link (by decide +kernel) Page249.sums2496 <|
    .link (by decide +kernel) Page249.sums2497 <|
    .link (by decide +kernel) Page249.sums2498 <|
    .link (by decide +kernel) Page249.sums2499 <| .nil 2500,
    by decide +kernel⟩

noncomputable def list253 : List Wide := [Page253.cells2530,Page253.cells2531,Page253.cells2532,Page253.cells2533,Page253.cells2534,Page253.cells2535,Page253.cells2536,Page253.cells2537,Page253.cells2538,Page253.cells2539]

noncomputable def total253 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 148863013908)),(.ofNat (nat_lit 148863045920)),true⟩,⟨(.ofNat (nat_lit 361808288575)),(.ofNat (nat_lit 361808320588)),true⟩,⟨(.ofNat (nat_lit 723452473651899)),(.ofNat (nat_lit 723452473683913)),true⟩,⟨(.ofNat (nat_lit 261549413876660)),(.ofNat (nat_lit 261549413908671)),true⟩,⟨(.ofNat (nat_lit 59751698308128)),(.ofNat (nat_lit 59751698340142)),true⟩,⟨(.ofNat (nat_lit 99786406614717)),(.ofNat (nat_lit 99786406646732)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6140445516427389)),(.ofNat (nat_lit 6140445519985144)),true⟩,⟨(.ofNat (nat_lit 2241208289168362)),(.ofNat (nat_lit 2241208290753048)),true⟩,⟨(.ofNat (nat_lit 511138054626036)),(.ofNat (nat_lit 511138055059797)),true⟩,⟨(.ofNat (nat_lit 845119068551861)),(.ofNat (nat_lit 845119069212718)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3736058741)),(.ofNat (nat_lit 3736090752)),true⟩,⟨(.ofNat (nat_lit 8353629793)),(.ofNat (nat_lit 8353661803)),true⟩,⟨(.ofNat (nat_lit 4789768884785)),(.ofNat (nat_lit 4789768916795)),true⟩,⟨(.ofNat (nat_lit 2038658478926)),(.ofNat (nat_lit 2038658510936)),true⟩,⟨(.ofNat (nat_lit 556152633494)),(.ofNat (nat_lit 556152665505)),true⟩,⟨(.ofNat (nat_lit 882975200711)),(.ofNat (nat_lit 882975232723)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 40238446208209)),(.ofNat (nat_lit 40238446258319)),true⟩,⟨(.ofNat (nat_lit 16246283643120)),(.ofNat (nat_lit 16246283682730)),true⟩,⟨(.ofNat (nat_lit 4312673302352)),(.ofNat (nat_lit 4312673336421)),true⟩,⟨(.ofNat (nat_lit 6614182118852)),(.ofNat (nat_lit 6614182154044)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 344756686897414578012)),(.ofNat (nat_lit 344756686897414580732)),true⟩⟩

theorem page253 : Span 2530 2540 list253 total253 :=
  ⟨.link (by decide +kernel) Page253.sums2530 <|
    .link (by decide +kernel) Page253.sums2531 <|
    .link (by decide +kernel) Page253.sums2532 <|
    .link (by decide +kernel) Page253.sums2533 <|
    .link (by decide +kernel) Page253.sums2534 <|
    .link (by decide +kernel) Page253.sums2535 <|
    .link (by decide +kernel) Page253.sums2536 <|
    .link (by decide +kernel) Page253.sums2537 <|
    .link (by decide +kernel) Page253.sums2538 <|
    .link (by decide +kernel) Page253.sums2539 <| .nil 2540,
    by decide +kernel⟩

noncomputable def list257 : List Wide := [Page257.cells2570,Page257.cells2571,Page257.cells2572,Page257.cells2573,Page257.cells2574,Page257.cells2575,Page257.cells2576,Page257.cells2577,Page257.cells2578,Page257.cells2579]

noncomputable def total257 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 84590010999)),(.ofNat (nat_lit 84590043011)),true⟩,⟨(.ofNat (nat_lit 210836891341)),(.ofNat (nat_lit 210836923352)),true⟩,⟨(.ofNat (nat_lit 643374165852443)),(.ofNat (nat_lit 643374165884455)),true⟩,⟨(.ofNat (nat_lit 235414805736562)),(.ofNat (nat_lit 235414805768573)),true⟩,⟨(.ofNat (nat_lit 51690260692472)),(.ofNat (nat_lit 51690260724483)),true⟩,⟨(.ofNat (nat_lit 90374728821613)),(.ofNat (nat_lit 90374728853624)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6843839623165469)),(.ofNat (nat_lit 6843839627735861)),true⟩,⟨(.ofNat (nat_lit 2495972844281005)),(.ofNat (nat_lit 2495972846200460)),true⟩,⟨(.ofNat (nat_lit 549275734777503)),(.ofNat (nat_lit 549275735272721)),true⟩,⟨(.ofNat (nat_lit 938116617270314)),(.ofNat (nat_lit 938116618047480)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9546475269)),(.ofNat (nat_lit 9546507279)),true⟩,⟨(.ofNat (nat_lit 21349135594)),(.ofNat (nat_lit 21349167605)),true⟩,⟨(.ofNat (nat_lit 17431764114501)),(.ofNat (nat_lit 17431764146512)),true⟩,⟨(.ofNat (nat_lit 7934032963191)),(.ofNat (nat_lit 7934032995201)),true⟩,⟨(.ofNat (nat_lit 1856058732852)),(.ofNat (nat_lit 1856058764862)),true⟩,⟨(.ofNat (nat_lit 3337900054459)),(.ofNat (nat_lit 3337900086469)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 164118543682495)),(.ofNat (nat_lit 164118543807819)),true⟩,⟨(.ofNat (nat_lit 70845692857461)),(.ofNat (nat_lit 70845692930655)),true⟩,⟨(.ofNat (nat_lit 16088825896878)),(.ofNat (nat_lit 16088825938240)),true⟩,⟨(.ofNat (nat_lit 28105982762188)),(.ofNat (nat_lit 28105982810561)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 182720943926729180182)),(.ofNat (nat_lit 182720943926729182903)),true⟩⟩

theorem page257 : Span 2570 2580 list257 total257 :=
  ⟨.link (by decide +kernel) Page257.sums2570 <|
    .link (by decide +kernel) Page257.sums2571 <|
    .link (by decide +kernel) Page257.sums2572 <|
    .link (by decide +kernel) Page257.sums2573 <|
    .link (by decide +kernel) Page257.sums2574 <|
    .link (by decide +kernel) Page257.sums2575 <|
    .link (by decide +kernel) Page257.sums2576 <|
    .link (by decide +kernel) Page257.sums2577 <|
    .link (by decide +kernel) Page257.sums2578 <|
    .link (by decide +kernel) Page257.sums2579 <| .nil 2580,
    by decide +kernel⟩

noncomputable def list261 : List Wide := [Page261.cells2610,Page261.cells2611,Page261.cells2612,Page261.cells2613,Page261.cells2614,Page261.cells2615,Page261.cells2616,Page261.cells2617,Page261.cells2618,Page261.cells2619]

noncomputable def total261 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 58955678748)),(.ofNat (nat_lit 58955710760)),true⟩,⟨(.ofNat (nat_lit 145777897521)),(.ofNat (nat_lit 145777929531)),true⟩,⟨(.ofNat (nat_lit 326381992626557)),(.ofNat (nat_lit 326381992658567)),true⟩,⟨(.ofNat (nat_lit 120668151684295)),(.ofNat (nat_lit 120668151716305)),true⟩,⟨(.ofNat (nat_lit 26199003179051)),(.ofNat (nat_lit 26199003211064)),true⟩,⟨(.ofNat (nat_lit 46606589862848)),(.ofNat (nat_lit 46606589894859)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2949837134838017)),(.ofNat (nat_lit 2949837136685737)),true⟩,⟨(.ofNat (nat_lit 1090696775761128)),(.ofNat (nat_lit 1090696776580455)),true⟩,⟨(.ofNat (nat_lit 238732706444237)),(.ofNat (nat_lit 238732706673033)),true⟩,⟨(.ofNat (nat_lit 413729519330025)),(.ofNat (nat_lit 413729519678086)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5185254055)),(.ofNat (nat_lit 5185286068)),true⟩,⟨(.ofNat (nat_lit 11694776165)),(.ofNat (nat_lit 11694808175)),true⟩,⟨(.ofNat (nat_lit 6774988738930)),(.ofNat (nat_lit 6774988770942)),true⟩,⟨(.ofNat (nat_lit 3086137972016)),(.ofNat (nat_lit 3086138004027)),true⟩,⟨(.ofNat (nat_lit 654343722505)),(.ofNat (nat_lit 654343754515)),true⟩,⟨(.ofNat (nat_lit 1286695566554)),(.ofNat (nat_lit 1286695598564)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 56399616518053)),(.ofNat (nat_lit 56399616583961)),true⟩,⟨(.ofNat (nat_lit 24258671035286)),(.ofNat (nat_lit 24258671082017)),true⟩,⟨(.ofNat (nat_lit 4934109225638)),(.ofNat (nat_lit 4934109260611)),true⟩,⟨(.ofNat (nat_lit 9463763693669)),(.ofNat (nat_lit 9463763731362)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 146470722335295888608)),(.ofNat (nat_lit 146470722335295891330)),true⟩⟩

theorem page261 : Span 2610 2620 list261 total261 :=
  ⟨.link (by decide +kernel) Page261.sums2610 <|
    .link (by decide +kernel) Page261.sums2611 <|
    .link (by decide +kernel) Page261.sums2612 <|
    .link (by decide +kernel) Page261.sums2613 <|
    .link (by decide +kernel) Page261.sums2614 <|
    .link (by decide +kernel) Page261.sums2615 <|
    .link (by decide +kernel) Page261.sums2616 <|
    .link (by decide +kernel) Page261.sums2617 <|
    .link (by decide +kernel) Page261.sums2618 <|
    .link (by decide +kernel) Page261.sums2619 <| .nil 2620,
    by decide +kernel⟩

noncomputable def list265 : List Wide := [Page265.cells2650,Page265.cells2651,Page265.cells2652,Page265.cells2653,Page265.cells2654,Page265.cells2655,Page265.cells2656,Page265.cells2657,Page265.cells2658,Page265.cells2659]

noncomputable def total265 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 46678830937)),(.ofNat (nat_lit 46678862949)),true⟩,⟨(.ofNat (nat_lit 116617881428)),(.ofNat (nat_lit 116617913439)),true⟩,⟨(.ofNat (nat_lit 295498138863561)),(.ofNat (nat_lit 295498138895571)),true⟩,⟨(.ofNat (nat_lit 108520832015135)),(.ofNat (nat_lit 108520832047146)),true⟩,⟨(.ofNat (nat_lit 23290191674843)),(.ofNat (nat_lit 23290191706854)),true⟩,⟨(.ofNat (nat_lit 41920155495564)),(.ofNat (nat_lit 41920155527575)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2847491135400404)),(.ofNat (nat_lit 2847491137253529)),true⟩,⟨(.ofNat (nat_lit 1046462237624906)),(.ofNat (nat_lit 1046462238434275)),true⟩,⟨(.ofNat (nat_lit 226896589090907)),(.ofNat (nat_lit 226896589314476)),true⟩,⟨(.ofNat (nat_lit 396596508317434)),(.ofNat (nat_lit 396596508660362)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6393738505)),(.ofNat (nat_lit 6393770516)),true⟩,⟨(.ofNat (nat_lit 14281122449)),(.ofNat (nat_lit 14281154460)),true⟩,⟨(.ofNat (nat_lit 7642365009615)),(.ofNat (nat_lit 7642365041626)),true⟩,⟨(.ofNat (nat_lit 3445800071153)),(.ofNat (nat_lit 3445800103163)),true⟩,⟨(.ofNat (nat_lit 684910743590)),(.ofNat (nat_lit 684910775601)),true⟩,⟨(.ofNat (nat_lit 1485929381680)),(.ofNat (nat_lit 1485929413690)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 65690780816211)),(.ofNat (nat_lit 65690780901166)),true⟩,⟨(.ofNat (nat_lit 27862446973907)),(.ofNat (nat_lit 27862447028264)),true⟩,⟨(.ofNat (nat_lit 5275696050750)),(.ofNat (nat_lit 5275696086948)),true⟩,⟨(.ofNat (nat_lit 11201522873015)),(.ofNat (nat_lit 11201522913925)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 117861508042674792184)),(.ofNat (nat_lit 117861508042674794905)),true⟩⟩

theorem page265 : Span 2650 2660 list265 total265 :=
  ⟨.link (by decide +kernel) Page265.sums2650 <|
    .link (by decide +kernel) Page265.sums2651 <|
    .link (by decide +kernel) Page265.sums2652 <|
    .link (by decide +kernel) Page265.sums2653 <|
    .link (by decide +kernel) Page265.sums2654 <|
    .link (by decide +kernel) Page265.sums2655 <|
    .link (by decide +kernel) Page265.sums2656 <|
    .link (by decide +kernel) Page265.sums2657 <|
    .link (by decide +kernel) Page265.sums2658 <|
    .link (by decide +kernel) Page265.sums2659 <| .nil 2660,
    by decide +kernel⟩

noncomputable def list269 : List Wide := [Page269.cells2690,Page269.cells2691,Page269.cells2692,Page269.cells2693,Page269.cells2694,Page269.cells2695,Page269.cells2696,Page269.cells2697,Page269.cells2698,Page269.cells2699]

noncomputable def total269 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 48153773824)),(.ofNat (nat_lit 48153805835)),true⟩,⟨(.ofNat (nat_lit 120481864754)),(.ofNat (nat_lit 120481896765)),true⟩,⟨(.ofNat (nat_lit 319222904839487)),(.ofNat (nat_lit 319222904871497)),true⟩,⟨(.ofNat (nat_lit 117160952327785)),(.ofNat (nat_lit 117160952359795)),true⟩,⟨(.ofNat (nat_lit 25089227543118)),(.ofNat (nat_lit 25089227575128)),true⟩,⟨(.ofNat (nat_lit 45024095722335)),(.ofNat (nat_lit 45024095754346)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3059176617511174)),(.ofNat (nat_lit 3059176619512496)),true⟩,⟨(.ofNat (nat_lit 1122991364259475)),(.ofNat (nat_lit 1122991365129784)),true⟩,⟨(.ofNat (nat_lit 243035396519892)),(.ofNat (nat_lit 243035396758108)),true⟩,⟨(.ofNat (nat_lit 423844893612868)),(.ofNat (nat_lit 423844893978563)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7991526323)),(.ofNat (nat_lit 7991558333)),true⟩,⟨(.ofNat (nat_lit 17918579987)),(.ofNat (nat_lit 17918611999)),true⟩,⟨(.ofNat (nat_lit 10464620267526)),(.ofNat (nat_lit 10464620299537)),true⟩,⟨(.ofNat (nat_lit 4569289032909)),(.ofNat (nat_lit 4569289064921)),true⟩,⟨(.ofNat (nat_lit 898990626001)),(.ofNat (nat_lit 898990658011)),true⟩,⟨(.ofNat (nat_lit 1875117666567)),(.ofNat (nat_lit 1875117698578)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 88602907360245)),(.ofNat (nat_lit 88602907464035)),true⟩,⟨(.ofNat (nat_lit 36364000775727)),(.ofNat (nat_lit 36364000836837)),true⟩,⟨(.ofNat (nat_lit 6760189627527)),(.ofNat (nat_lit 6760189664839)),true⟩,⟨(.ofNat (nat_lit 13858294769882)),(.ofNat (nat_lit 13858294812734)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 117555569466452949300)),(.ofNat (nat_lit 117555569466452952020)),true⟩⟩

theorem page269 : Span 2690 2700 list269 total269 :=
  ⟨.link (by decide +kernel) Page269.sums2690 <|
    .link (by decide +kernel) Page269.sums2691 <|
    .link (by decide +kernel) Page269.sums2692 <|
    .link (by decide +kernel) Page269.sums2693 <|
    .link (by decide +kernel) Page269.sums2694 <|
    .link (by decide +kernel) Page269.sums2695 <|
    .link (by decide +kernel) Page269.sums2696 <|
    .link (by decide +kernel) Page269.sums2697 <|
    .link (by decide +kernel) Page269.sums2698 <|
    .link (by decide +kernel) Page269.sums2699 <| .nil 2700,
    by decide +kernel⟩

noncomputable def list273 : List Wide := [Page273.cells2730,Page273.cells2731,Page273.cells2732,Page273.cells2733,Page273.cells2734,Page273.cells2735,Page273.cells2736,Page273.cells2737,Page273.cells2738,Page273.cells2739]

noncomputable def total273 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 36157995217)),(.ofNat (nat_lit 36158027228)),true⟩,⟨(.ofNat (nat_lit 90725646931)),(.ofNat (nat_lit 90725678942)),true⟩,⟨(.ofNat (nat_lit 311443804826043)),(.ofNat (nat_lit 311443804858054)),true⟩,⟨(.ofNat (nat_lit 113305714737448)),(.ofNat (nat_lit 113305714769459)),true⟩,⟨(.ofNat (nat_lit 24343826040462)),(.ofNat (nat_lit 24343826072473)),true⟩,⟨(.ofNat (nat_lit 42889791446063)),(.ofNat (nat_lit 42889791478073)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3116499434246468)),(.ofNat (nat_lit 3116499436339638)),true⟩,⟨(.ofNat (nat_lit 1135678253834268)),(.ofNat (nat_lit 1135678254729969)),true⟩,⟨(.ofNat (nat_lit 246067953895212)),(.ofNat (nat_lit 246067954138335)),true⟩,⟨(.ofNat (nat_lit 424263647243959)),(.ofNat (nat_lit 424263647616254)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6706503480)),(.ofNat (nat_lit 6706535491)),true⟩,⟨(.ofNat (nat_lit 15014459411)),(.ofNat (nat_lit 15014491421)),true⟩,⟨(.ofNat (nat_lit 11253309824319)),(.ofNat (nat_lit 11253309856329)),true⟩,⟨(.ofNat (nat_lit 4676459429171)),(.ofNat (nat_lit 4676459461181)),true⟩,⟨(.ofNat (nat_lit 944618089006)),(.ofNat (nat_lit 944618121016)),true⟩,⟨(.ofNat (nat_lit 1811953536052)),(.ofNat (nat_lit 1811953568064)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 98708237111243)),(.ofNat (nat_lit 98708237227510)),true⟩,⟨(.ofNat (nat_lit 38694447186048)),(.ofNat (nat_lit 38694447250592)),true⟩,⟨(.ofNat (nat_lit 7329972242080)),(.ofNat (nat_lit 7329972280070)),true⟩,⟨(.ofNat (nat_lit 13941732487131)),(.ofNat (nat_lit 13941732530549)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 95096889922907236170)),(.ofNat (nat_lit 95096889922907238891)),true⟩⟩

theorem page273 : Span 2730 2740 list273 total273 :=
  ⟨.link (by decide +kernel) Page273.sums2730 <|
    .link (by decide +kernel) Page273.sums2731 <|
    .link (by decide +kernel) Page273.sums2732 <|
    .link (by decide +kernel) Page273.sums2733 <|
    .link (by decide +kernel) Page273.sums2734 <|
    .link (by decide +kernel) Page273.sums2735 <|
    .link (by decide +kernel) Page273.sums2736 <|
    .link (by decide +kernel) Page273.sums2737 <|
    .link (by decide +kernel) Page273.sums2738 <|
    .link (by decide +kernel) Page273.sums2739 <| .nil 2740,
    by decide +kernel⟩

noncomputable def list277 : List Wide := [Page277.cells2770,Page277.cells2771,Page277.cells2772,Page277.cells2773,Page277.cells2774,Page277.cells2775,Page277.cells2776,Page277.cells2777,Page277.cells2778,Page277.cells2779]

noncomputable def total277 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 66993838744)),(.ofNat (nat_lit 66993870756)),true⟩,⟨(.ofNat (nat_lit 171123842025)),(.ofNat (nat_lit 171123874035)),true⟩,⟨(.ofNat (nat_lit 853764706168874)),(.ofNat (nat_lit 853764706200884)),true⟩,⟨(.ofNat (nat_lit 308846980822185)),(.ofNat (nat_lit 308846980854195)),true⟩,⟨(.ofNat (nat_lit 66252923257899)),(.ofNat (nat_lit 66252923289910)),true⟩,⟨(.ofNat (nat_lit 116089809586099)),(.ofNat (nat_lit 116089809618110)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9893606154935821)),(.ofNat (nat_lit 9893606162049648)),true⟩,⟨(.ofNat (nat_lit 3568667645708487)),(.ofNat (nat_lit 3568667648604041)),true⟩,⟨(.ofNat (nat_lit 770198572670268)),(.ofNat (nat_lit 770198573386514)),true⟩,⟨(.ofNat (nat_lit 1320196033451562)),(.ofNat (nat_lit 1320196034591120)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 24416363388)),(.ofNat (nat_lit 24416395400)),true⟩,⟨(.ofNat (nat_lit 54658967765)),(.ofNat (nat_lit 54658999775)),true⟩,⟨(.ofNat (nat_lit 52767515713607)),(.ofNat (nat_lit 52767515745618)),true⟩,⟨(.ofNat (nat_lit 21345310738889)),(.ofNat (nat_lit 21345310770899)),true⟩,⟨(.ofNat (nat_lit 4227300826151)),(.ofNat (nat_lit 4227300858163)),true⟩,⟨(.ofNat (nat_lit 7818564831764)),(.ofNat (nat_lit 7818564863775)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 488166430208261)),(.ofNat (nat_lit 488166430693924)),true⟩,⟨(.ofNat (nat_lit 186195189282904)),(.ofNat (nat_lit 186195189485107)),true⟩,⟨(.ofNat (nat_lit 34290486361834)),(.ofNat (nat_lit 34290486424053)),true⟩,⟨(.ofNat (nat_lit 63327531804670)),(.ofNat (nat_lit 63327531892685)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 99344411899449818989)),(.ofNat (nat_lit 99344411899449821710)),true⟩⟩

theorem page277 : Span 2770 2780 list277 total277 :=
  ⟨.link (by decide +kernel) Page277.sums2770 <|
    .link (by decide +kernel) Page277.sums2771 <|
    .link (by decide +kernel) Page277.sums2772 <|
    .link (by decide +kernel) Page277.sums2773 <|
    .link (by decide +kernel) Page277.sums2774 <|
    .link (by decide +kernel) Page277.sums2775 <|
    .link (by decide +kernel) Page277.sums2776 <|
    .link (by decide +kernel) Page277.sums2777 <|
    .link (by decide +kernel) Page277.sums2778 <|
    .link (by decide +kernel) Page277.sums2779 <| .nil 2780,
    by decide +kernel⟩

noncomputable def list281 : List Wide := [Page281.cells2810,Page281.cells2811,Page281.cells2812,Page281.cells2813,Page281.cells2814,Page281.cells2815,Page281.cells2816,Page281.cells2817,Page281.cells2818,Page281.cells2819]

noncomputable def total281 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 55383298041)),(.ofNat (nat_lit 55383330052)),true⟩,⟨(.ofNat (nat_lit 140964312658)),(.ofNat (nat_lit 140964344669)),true⟩,⟨(.ofNat (nat_lit 605230331197416)),(.ofNat (nat_lit 605230331229426)),true⟩,⟨(.ofNat (nat_lit 216905249930590)),(.ofNat (nat_lit 216905249962601)),true⟩,⟨(.ofNat (nat_lit 47380859375818)),(.ofNat (nat_lit 47380859407829)),true⟩,⟨(.ofNat (nat_lit 82016763748899)),(.ofNat (nat_lit 82016763780910)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6584768310557048)),(.ofNat (nat_lit 6584768315105418)),true⟩,⟨(.ofNat (nat_lit 2368381734196623)),(.ofNat (nat_lit 2368381736078039)),true⟩,⟨(.ofNat (nat_lit 518689405146687)),(.ofNat (nat_lit 518689405629997)),true⟩,⟨(.ofNat (nat_lit 882398217897388)),(.ofNat (nat_lit 882398218654597)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 22751123528)),(.ofNat (nat_lit 22751155538)),true⟩,⟨(.ofNat (nat_lit 50758019097)),(.ofNat (nat_lit 50758051107)),true⟩,⟨(.ofNat (nat_lit 33780856688751)),(.ofNat (nat_lit 33780856720761)),true⟩,⟨(.ofNat (nat_lit 12876695859969)),(.ofNat (nat_lit 12876695891982)),true⟩,⟨(.ofNat (nat_lit 3011183403392)),(.ofNat (nat_lit 3011183435404)),true⟩,⟨(.ofNat (nat_lit 5333740761531)),(.ofNat (nat_lit 5333740793542)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 295495537067354)),(.ofNat (nat_lit 295495537393646)),true⟩,⟨(.ofNat (nat_lit 104756496161213)),(.ofNat (nat_lit 104756496293727)),true⟩,⟨(.ofNat (nat_lit 23330301780840)),(.ofNat (nat_lit 23330301834855)),true⟩,⟨(.ofNat (nat_lit 40198568437458)),(.ofNat (nat_lit 40198568507268)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 94836139777725911796)),(.ofNat (nat_lit 94836139777725914516)),true⟩⟩

theorem page281 : Span 2810 2820 list281 total281 :=
  ⟨.link (by decide +kernel) Page281.sums2810 <|
    .link (by decide +kernel) Page281.sums2811 <|
    .link (by decide +kernel) Page281.sums2812 <|
    .link (by decide +kernel) Page281.sums2813 <|
    .link (by decide +kernel) Page281.sums2814 <|
    .link (by decide +kernel) Page281.sums2815 <|
    .link (by decide +kernel) Page281.sums2816 <|
    .link (by decide +kernel) Page281.sums2817 <|
    .link (by decide +kernel) Page281.sums2818 <|
    .link (by decide +kernel) Page281.sums2819 <| .nil 2820,
    by decide +kernel⟩

noncomputable def list285 : List Wide := [Page285.cells2850,Page285.cells2851,Page285.cells2852,Page285.cells2853,Page285.cells2854,Page285.cells2855,Page285.cells2856,Page285.cells2857,Page285.cells2858,Page285.cells2859]

noncomputable def total285 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 57304194847)),(.ofNat (nat_lit 57304226858)),true⟩,⟨(.ofNat (nat_lit 146129219068)),(.ofNat (nat_lit 146129251079)),true⟩,⟨(.ofNat (nat_lit 703554686374586)),(.ofNat (nat_lit 703554686406596)),true⟩,⟨(.ofNat (nat_lit 251222802129075)),(.ofNat (nat_lit 251222802161085)),true⟩,⟨(.ofNat (nat_lit 55205599285775)),(.ofNat (nat_lit 55205599317786)),true⟩,⟨(.ofNat (nat_lit 94334964286107)),(.ofNat (nat_lit 94334964318118)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7790569680468243)),(.ofNat (nat_lit 7790569685885471)),true⟩,⟨(.ofNat (nat_lit 2792987705598328)),(.ofNat (nat_lit 2792987707822675)),true⟩,⟨(.ofNat (nat_lit 613692128347867)),(.ofNat (nat_lit 613692128914865)),true⟩,⟨(.ofNat (nat_lit 1035244862510219)),(.ofNat (nat_lit 1035244863397550)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 27203121531)),(.ofNat (nat_lit 27203153543)),true⟩,⟨(.ofNat (nat_lit 60718941968)),(.ofNat (nat_lit 60718973980)),true⟩,⟨(.ofNat (nat_lit 45613442906907)),(.ofNat (nat_lit 45613442938919)),true⟩,⟨(.ofNat (nat_lit 16760707516253)),(.ofNat (nat_lit 16760707548264)),true⟩,⟨(.ofNat (nat_lit 4160039935528)),(.ofNat (nat_lit 4160039967540)),true⟩,⟨(.ofNat (nat_lit 6656140534276)),(.ofNat (nat_lit 6656140566287)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 400062118257208)),(.ofNat (nat_lit 400062118690076)),true⟩,⟨(.ofNat (nat_lit 136845008320647)),(.ofNat (nat_lit 136845008484740)),true⟩,⟨(.ofNat (nat_lit 32311407886887)),(.ofNat (nat_lit 32311407949498)),true⟩,⟨(.ofNat (nat_lit 50269128535911)),(.ofNat (nat_lit 50269128615315)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 91049983239779668479)),(.ofNat (nat_lit 91049983239779671200)),true⟩⟩

theorem page285 : Span 2850 2860 list285 total285 :=
  ⟨.link (by decide +kernel) Page285.sums2850 <|
    .link (by decide +kernel) Page285.sums2851 <|
    .link (by decide +kernel) Page285.sums2852 <|
    .link (by decide +kernel) Page285.sums2853 <|
    .link (by decide +kernel) Page285.sums2854 <|
    .link (by decide +kernel) Page285.sums2855 <|
    .link (by decide +kernel) Page285.sums2856 <|
    .link (by decide +kernel) Page285.sums2857 <|
    .link (by decide +kernel) Page285.sums2858 <|
    .link (by decide +kernel) Page285.sums2859 <| .nil 2860,
    by decide +kernel⟩

noncomputable def list289 : List Wide := [Page289.cells2890,Page289.cells2891,Page289.cells2892,Page289.cells2893,Page289.cells2894,Page289.cells2895,Page289.cells2896,Page289.cells2897,Page289.cells2898,Page289.cells2899]

noncomputable def total289 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 63592984278)),(.ofNat (nat_lit 63593016288)),true⟩,⟨(.ofNat (nat_lit 163797862332)),(.ofNat (nat_lit 163797894343)),true⟩,⟨(.ofNat (nat_lit 1007994988665697)),(.ofNat (nat_lit 1007994988697708)),true⟩,⟨(.ofNat (nat_lit 359442712405598)),(.ofNat (nat_lit 359442712437609)),true⟩,⟨(.ofNat (nat_lit 78268807100762)),(.ofNat (nat_lit 78268807132772)),true⟩,⟨(.ofNat (nat_lit 134086393468542)),(.ofNat (nat_lit 134086393500553)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12041150567158100)),(.ofNat (nat_lit 12041150575983112)),true⟩,⟨(.ofNat (nat_lit 4298652193940009)),(.ofNat (nat_lit 4298652197477357)),true⟩,⟨(.ofNat (nat_lit 936520937446407)),(.ofNat (nat_lit 936520938318723)),true⟩,⟨(.ofNat (nat_lit 1582392489905475)),(.ofNat (nat_lit 1582392491286638)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 34611869475)),(.ofNat (nat_lit 34611901488)),true⟩,⟨(.ofNat (nat_lit 77360300263)),(.ofNat (nat_lit 77360332277)),true⟩,⟨(.ofNat (nat_lit 81674259279345)),(.ofNat (nat_lit 81674259311357)),true⟩,⟨(.ofNat (nat_lit 28485542433511)),(.ofNat (nat_lit 28485542465525)),true⟩,⟨(.ofNat (nat_lit 6671645899201)),(.ofNat (nat_lit 6671645931213)),true⟩,⟨(.ofNat (nat_lit 10315375844260)),(.ofNat (nat_lit 10315375876273)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 755129005257952)),(.ofNat (nat_lit 755129006120811)),true⟩,⟨(.ofNat (nat_lit 244188422007445)),(.ofNat (nat_lit 244188422296017)),true⟩,⟨(.ofNat (nat_lit 53549816517539)),(.ofNat (nat_lit 53549816603884)),true⟩,⟨(.ofNat (nat_lit 81423513767210)),(.ofNat (nat_lit 81423513881278)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 84101516090012715952)),(.ofNat (nat_lit 84101516090012718673)),true⟩⟩

theorem page289 : Span 2890 2900 list289 total289 :=
  ⟨.link (by decide +kernel) Page289.sums2890 <|
    .link (by decide +kernel) Page289.sums2891 <|
    .link (by decide +kernel) Page289.sums2892 <|
    .link (by decide +kernel) Page289.sums2893 <|
    .link (by decide +kernel) Page289.sums2894 <|
    .link (by decide +kernel) Page289.sums2895 <|
    .link (by decide +kernel) Page289.sums2896 <|
    .link (by decide +kernel) Page289.sums2897 <|
    .link (by decide +kernel) Page289.sums2898 <|
    .link (by decide +kernel) Page289.sums2899 <| .nil 2900,
    by decide +kernel⟩

noncomputable def list293 : List Wide := [Page293.cells2930,Page293.cells2931,Page293.cells2932,Page293.cells2933,Page293.cells2934,Page293.cells2935,Page293.cells2936,Page293.cells2937,Page293.cells2938,Page293.cells2939]

noncomputable def total293 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 49434021131)),(.ofNat (nat_lit 49434053142)),true⟩,⟨(.ofNat (nat_lit 126188015758)),(.ofNat (nat_lit 126188047769)),true⟩,⟨(.ofNat (nat_lit 672405595119912)),(.ofNat (nat_lit 672405595151925)),true⟩,⟨(.ofNat (nat_lit 238504660661264)),(.ofNat (nat_lit 238504660693275)),true⟩,⟨(.ofNat (nat_lit 52200834314985)),(.ofNat (nat_lit 52200834346995)),true⟩,⟨(.ofNat (nat_lit 88670033009863)),(.ofNat (nat_lit 88670033041874)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7602407737992686)),(.ofNat (nat_lit 7602407743425280)),true⟩,⟨(.ofNat (nat_lit 2711703359871399)),(.ofNat (nat_lit 2711703362075649)),true⟩,⟨(.ofNat (nat_lit 593478419113584)),(.ofNat (nat_lit 593478419671623)),true⟩,⟨(.ofNat (nat_lit 998374874870729)),(.ofNat (nat_lit 998374875743096)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 15363223283)),(.ofNat (nat_lit 15363255294)),true⟩,⟨(.ofNat (nat_lit 34288921143)),(.ofNat (nat_lit 34288953156)),true⟩,⟨(.ofNat (nat_lit 34644949850014)),(.ofNat (nat_lit 34644949882024)),true⟩,⟨(.ofNat (nat_lit 11548283852531)),(.ofNat (nat_lit 11548283884541)),true⟩,⟨(.ofNat (nat_lit 2843003883981)),(.ofNat (nat_lit 2843003915992)),true⟩,⟨(.ofNat (nat_lit 4209907484145)),(.ofNat (nat_lit 4209907516155)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 323127988723816)),(.ofNat (nat_lit 323127989111982)),true⟩,⟨(.ofNat (nat_lit 99735908857682)),(.ofNat (nat_lit 99735908994083)),true⟩,⟨(.ofNat (nat_lit 22949147729123)),(.ofNat (nat_lit 22949147784222)),true⟩,⟨(.ofNat (nat_lit 33268707374447)),(.ofNat (nat_lit 33268707439735)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 92511506980270170824)),(.ofNat (nat_lit 92511506980270173545)),true⟩⟩

theorem page293 : Span 2930 2940 list293 total293 :=
  ⟨.link (by decide +kernel) Page293.sums2930 <|
    .link (by decide +kernel) Page293.sums2931 <|
    .link (by decide +kernel) Page293.sums2932 <|
    .link (by decide +kernel) Page293.sums2933 <|
    .link (by decide +kernel) Page293.sums2934 <|
    .link (by decide +kernel) Page293.sums2935 <|
    .link (by decide +kernel) Page293.sums2936 <|
    .link (by decide +kernel) Page293.sums2937 <|
    .link (by decide +kernel) Page293.sums2938 <|
    .link (by decide +kernel) Page293.sums2939 <| .nil 2940,
    by decide +kernel⟩

noncomputable def list297 : List Wide := [Page297.cells2970,Page297.cells2971,Page297.cells2972,Page297.cells2973,Page297.cells2974,Page297.cells2975,Page297.cells2976,Page297.cells2977,Page297.cells2978,Page297.cells2979]

noncomputable def total297 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 67129062790)),(.ofNat (nat_lit 67129094802)),true⟩,⟨(.ofNat (nat_lit 173163364612)),(.ofNat (nat_lit 173163396623)),true⟩,⟨(.ofNat (nat_lit 1093497332449138)),(.ofNat (nat_lit 1093497332481150)),true⟩,⟨(.ofNat (nat_lit 388381770926612)),(.ofNat (nat_lit 388381770958623)),true⟩,⟨(.ofNat (nat_lit 84779317689647)),(.ofNat (nat_lit 84779317721657)),true⟩,⟨(.ofNat (nat_lit 144279037564894)),(.ofNat (nat_lit 144279037596905)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12999110008292820)),(.ofNat (nat_lit 12999110017817945)),true⟩,⟨(.ofNat (nat_lit 4629172830066219)),(.ofNat (nat_lit 4629172833874643)),true⟩,⟨(.ofNat (nat_lit 1009857632954620)),(.ofNat (nat_lit 1009857633892992)),true⟩,⟨(.ofNat (nat_lit 1699781673300643)),(.ofNat (nat_lit 1699781674783572)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 33146734707)),(.ofNat (nat_lit 33146766721)),true⟩,⟨(.ofNat (nat_lit 74105534950)),(.ofNat (nat_lit 74105566960)),true⟩,⟨(.ofNat (nat_lit 81174988986204)),(.ofNat (nat_lit 81174989018215)),true⟩,⟨(.ofNat (nat_lit 26532004981969)),(.ofNat (nat_lit 26532005013984)),true⟩,⟨(.ofNat (nat_lit 6478461906699)),(.ofNat (nat_lit 6478461938710)),true⟩,⟨(.ofNat (nat_lit 9247979148427)),(.ofNat (nat_lit 9247979180438)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 742650179320491)),(.ofNat (nat_lit 742650180168006)),true⟩,⟨(.ofNat (nat_lit 224436216154009)),(.ofNat (nat_lit 224436216419431)),true⟩,⟨(.ofNat (nat_lit 50944768166400)),(.ofNat (nat_lit 50944768249066)),true⟩,⟨(.ofNat (nat_lit 71449495313163)),(.ofNat (nat_lit 71449495415680)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 87324795358366062281)),(.ofNat (nat_lit 87324795358366065001)),true⟩⟩

theorem page297 : Span 2970 2980 list297 total297 :=
  ⟨.link (by decide +kernel) Page297.sums2970 <|
    .link (by decide +kernel) Page297.sums2971 <|
    .link (by decide +kernel) Page297.sums2972 <|
    .link (by decide +kernel) Page297.sums2973 <|
    .link (by decide +kernel) Page297.sums2974 <|
    .link (by decide +kernel) Page297.sums2975 <|
    .link (by decide +kernel) Page297.sums2976 <|
    .link (by decide +kernel) Page297.sums2977 <|
    .link (by decide +kernel) Page297.sums2978 <|
    .link (by decide +kernel) Page297.sums2979 <| .nil 2980,
    by decide +kernel⟩

noncomputable def list301 : List Wide := [Page301.cells3010,Page301.cells3011,Page301.cells3012,Page301.cells3013,Page301.cells3014,Page301.cells3015,Page301.cells3016,Page301.cells3017,Page301.cells3018,Page301.cells3019]

noncomputable def total301 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 53108992225)),(.ofNat (nat_lit 53109024235)),true⟩,⟨(.ofNat (nat_lit 136123848061)),(.ofNat (nat_lit 136123880071)),true⟩,⟨(.ofNat (nat_lit 834505935615281)),(.ofNat (nat_lit 834505935647291)),true⟩,⟨(.ofNat (nat_lit 295707981604059)),(.ofNat (nat_lit 295707981636070)),true⟩,⟨(.ofNat (nat_lit 64619895193796)),(.ofNat (nat_lit 64619895225806)),true⟩,⟨(.ofNat (nat_lit 109348130345591)),(.ofNat (nat_lit 109348130377602)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9448299032606572)),(.ofNat (nat_lit 9448299039369706)),true⟩,⟨(.ofNat (nat_lit 3366447804929688)),(.ofNat (nat_lit 3366447807662506)),true⟩,⟨(.ofNat (nat_lit 735731253909656)),(.ofNat (nat_lit 735731254594533)),true⟩,⟨(.ofNat (nat_lit 1235118249582479)),(.ofNat (nat_lit 1235118250655477)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 20734119305)),(.ofNat (nat_lit 20734151315)),true⟩,⟨(.ofNat (nat_lit 46362385063)),(.ofNat (nat_lit 46362417077)),true⟩,⟨(.ofNat (nat_lit 51958310331886)),(.ofNat (nat_lit 51958310363896)),true⟩,⟨(.ofNat (nat_lit 16511134774011)),(.ofNat (nat_lit 16511134806024)),true⟩,⟨(.ofNat (nat_lit 4095837467853)),(.ofNat (nat_lit 4095837499866)),true⟩,⟨(.ofNat (nat_lit 5597241889698)),(.ofNat (nat_lit 5597241921709)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 466052995554458)),(.ofNat (nat_lit 466052996084834)),true⟩,⟨(.ofNat (nat_lit 137585627940443)),(.ofNat (nat_lit 137585628111638)),true⟩,⟨(.ofNat (nat_lit 31655637676532)),(.ofNat (nat_lit 31655637738968)),true⟩,⟨(.ofNat (nat_lit 42648959469711)),(.ofNat (nat_lit 42648959542565)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 73881666776925057672)),(.ofNat (nat_lit 73881666776925060392)),true⟩⟩

theorem page301 : Span 3010 3020 list301 total301 :=
  ⟨.link (by decide +kernel) Page301.sums3010 <|
    .link (by decide +kernel) Page301.sums3011 <|
    .link (by decide +kernel) Page301.sums3012 <|
    .link (by decide +kernel) Page301.sums3013 <|
    .link (by decide +kernel) Page301.sums3014 <|
    .link (by decide +kernel) Page301.sums3015 <|
    .link (by decide +kernel) Page301.sums3016 <|
    .link (by decide +kernel) Page301.sums3017 <|
    .link (by decide +kernel) Page301.sums3018 <|
    .link (by decide +kernel) Page301.sums3019 <| .nil 3020,
    by decide +kernel⟩

noncomputable def list305 : List Wide := [Page305.cells3050,Page305.cells3051,Page305.cells3052,Page305.cells3053,Page305.cells3054,Page305.cells3055,Page305.cells3056,Page305.cells3057,Page305.cells3058,Page305.cells3059]

noncomputable def total305 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 81563174912)),(.ofNat (nat_lit 81563206923)),true⟩,⟨(.ofNat (nat_lit 212477372543)),(.ofNat (nat_lit 212477404555)),true⟩,⟨(.ofNat (nat_lit 1818765169042219)),(.ofNat (nat_lit 1818765169074230)),true⟩,⟨(.ofNat (nat_lit 643402283393320)),(.ofNat (nat_lit 643402283425331)),true⟩,⟨(.ofNat (nat_lit 140092351731249)),(.ofNat (nat_lit 140092351763260)),true⟩,⟨(.ofNat (nat_lit 237089957583623)),(.ofNat (nat_lit 237089957615633)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 23406168785147576)),(.ofNat (nat_lit 23406168803084492)),true⟩,⟨(.ofNat (nat_lit 8294513078592850)),(.ofNat (nat_lit 8294513085622116)),true⟩,⟨(.ofNat (nat_lit 1803057751261984)),(.ofNat (nat_lit 1803057752952116)),true⟩,⟨(.ofNat (nat_lit 3025724698457606)),(.ofNat (nat_lit 3025724701149053)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 37813007963)),(.ofNat (nat_lit 37813039975)),true⟩,⟨(.ofNat (nat_lit 84577383244)),(.ofNat (nat_lit 84577415255)),true⟩,⟨(.ofNat (nat_lit 129632594163919)),(.ofNat (nat_lit 129632594195933)),true⟩,⟨(.ofNat (nat_lit 40407097169004)),(.ofNat (nat_lit 40407097201015)),true⟩,⟨(.ofNat (nat_lit 9778493580384)),(.ofNat (nat_lit 9778493612396)),true⟩,⟨(.ofNat (nat_lit 13007288772489)),(.ofNat (nat_lit 13007288804501)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1264709982175607)),(.ofNat (nat_lit 1264709983702780)),true⟩,⟨(.ofNat (nat_lit 365060089680221)),(.ofNat (nat_lit 365060090122282)),true⟩,⟨(.ofNat (nat_lit 81327959351173)),(.ofNat (nat_lit 81327959469858)),true⟩,⟨(.ofNat (nat_lit 107382184397749)),(.ofNat (nat_lit 107382184543940)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 84273242514744510098)),(.ofNat (nat_lit 84273242514744512818)),true⟩⟩

theorem page305 : Span 3050 3060 list305 total305 :=
  ⟨.link (by decide +kernel) Page305.sums3050 <|
    .link (by decide +kernel) Page305.sums3051 <|
    .link (by decide +kernel) Page305.sums3052 <|
    .link (by decide +kernel) Page305.sums3053 <|
    .link (by decide +kernel) Page305.sums3054 <|
    .link (by decide +kernel) Page305.sums3055 <|
    .link (by decide +kernel) Page305.sums3056 <|
    .link (by decide +kernel) Page305.sums3057 <|
    .link (by decide +kernel) Page305.sums3058 <|
    .link (by decide +kernel) Page305.sums3059 <| .nil 3060,
    by decide +kernel⟩

noncomputable def list309 : List Wide := [Page309.cells3090,Page309.cells3091,Page309.cells3092,Page309.cells3093,Page309.cells3094,Page309.cells3095,Page309.cells3096,Page309.cells3097,Page309.cells3098,Page309.cells3099]

noncomputable def total309 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13450436071)),(.ofNat (nat_lit 13450468082)),true⟩,⟨(.ofNat (nat_lit 35704392925)),(.ofNat (nat_lit 35704424939)),true⟩,⟨(.ofNat (nat_lit 115585112599699)),(.ofNat (nat_lit 115585112631711)),true⟩,⟨(.ofNat (nat_lit 42832517628026)),(.ofNat (nat_lit 42832517660038)),true⟩,⟨(.ofNat (nat_lit 9295286095513)),(.ofNat (nat_lit 9295286127524)),true⟩,⟨(.ofNat (nat_lit 16901655011874)),(.ofNat (nat_lit 16901655043884)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1172486251223470)),(.ofNat (nat_lit 1172486251978438)),true⟩,⟨(.ofNat (nat_lit 433543424644024)),(.ofNat (nat_lit 433543424985144)),true⟩,⟨(.ofNat (nat_lit 94875591916835)),(.ofNat (nat_lit 94875592025367)),true⟩,⟨(.ofNat (nat_lit 166902846517882)),(.ofNat (nat_lit 166902846674807)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 145332135)),(.ofNat (nat_lit 145364145)),true⟩,⟨(.ofNat (nat_lit 350845007)),(.ofNat (nat_lit 350877017)),true⟩,⟨(.ofNat (nat_lit 283171158652)),(.ofNat (nat_lit 283171190662)),true⟩,⟨(.ofNat (nat_lit 145561768680)),(.ofNat (nat_lit 145561800690)),true⟩,⟨(.ofNat (nat_lit 29358840226)),(.ofNat (nat_lit 29358872236)),true⟩,⟨(.ofNat (nat_lit 70643381503)),(.ofNat (nat_lit 70643413513)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2672207996139)),(.ofNat (nat_lit 2672208029543)),true⟩,⟨(.ofNat (nat_lit 1301664722855)),(.ofNat (nat_lit 1301664755569)),true⟩,⟨(.ofNat (nat_lit 258207531587)),(.ofNat (nat_lit 258207563737)),true⟩,⟨(.ofNat (nat_lit 599544519911)),(.ofNat (nat_lit 599544552252)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 156771196695353217237)),(.ofNat (nat_lit 156771196695353219958)),true⟩⟩

theorem page309 : Span 3090 3100 list309 total309 :=
  ⟨.link (by decide +kernel) Page309.sums3090 <|
    .link (by decide +kernel) Page309.sums3091 <|
    .link (by decide +kernel) Page309.sums3092 <|
    .link (by decide +kernel) Page309.sums3093 <|
    .link (by decide +kernel) Page309.sums3094 <|
    .link (by decide +kernel) Page309.sums3095 <|
    .link (by decide +kernel) Page309.sums3096 <|
    .link (by decide +kernel) Page309.sums3097 <|
    .link (by decide +kernel) Page309.sums3098 <|
    .link (by decide +kernel) Page309.sums3099 <| .nil 3100,
    by decide +kernel⟩

noncomputable def list313 : List Wide := [Page313.cells3130,Page313.cells3131,Page313.cells3132,Page313.cells3133,Page313.cells3134,Page313.cells3135,Page313.cells3136,Page313.cells3137,Page313.cells3138,Page313.cells3139]

noncomputable def total313 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18865150051)),(.ofNat (nat_lit 18865182062)),true⟩,⟨(.ofNat (nat_lit 49573911234)),(.ofNat (nat_lit 49573943246)),true⟩,⟨(.ofNat (nat_lit 132394462675132)),(.ofNat (nat_lit 132394462707146)),true⟩,⟨(.ofNat (nat_lit 49780626419020)),(.ofNat (nat_lit 49780626451034)),true⟩,⟨(.ofNat (nat_lit 10524816483177)),(.ofNat (nat_lit 10524816515188)),true⟩,⟨(.ofNat (nat_lit 19726820284529)),(.ofNat (nat_lit 19726820316541)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1223540527476830)),(.ofNat (nat_lit 1223540528230713)),true⟩,⟨(.ofNat (nat_lit 459437593012420)),(.ofNat (nat_lit 459437593361606)),true⟩,⟨(.ofNat (nat_lit 98578904729469)),(.ofNat (nat_lit 98578904840276)),true⟩,⟨(.ofNat (nat_lit 178120198068002)),(.ofNat (nat_lit 178120198229455)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 34650290)),(.ofNat (nat_lit 34682300)),true⟩,⟨(.ofNat (nat_lit 83819714)),(.ofNat (nat_lit 83851724)),true⟩,⟨(.ofNat (nat_lit 54602972652)),(.ofNat (nat_lit 54603004662)),true⟩,⟨(.ofNat (nat_lit 29645725388)),(.ofNat (nat_lit 29645757398)),true⟩,⟨(.ofNat (nat_lit 5220024582)),(.ofNat (nat_lit 5220056592)),true⟩,⟨(.ofNat (nat_lit 14605667465)),(.ofNat (nat_lit 14605699475)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 499585507102)),(.ofNat (nat_lit 499585539354)),true⟩,⟨(.ofNat (nat_lit 257796895132)),(.ofNat (nat_lit 257796927271)),true⟩,⟨(.ofNat (nat_lit 44008475359)),(.ofNat (nat_lit 44008507391)),true⟩,⟨(.ofNat (nat_lit 120597407717)),(.ofNat (nat_lit 120597439792)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 262881726918557818600)),(.ofNat (nat_lit 262881726918557821322)),true⟩⟩

theorem page313 : Span 3130 3140 list313 total313 :=
  ⟨.link (by decide +kernel) Page313.sums3130 <|
    .link (by decide +kernel) Page313.sums3131 <|
    .link (by decide +kernel) Page313.sums3132 <|
    .link (by decide +kernel) Page313.sums3133 <|
    .link (by decide +kernel) Page313.sums3134 <|
    .link (by decide +kernel) Page313.sums3135 <|
    .link (by decide +kernel) Page313.sums3136 <|
    .link (by decide +kernel) Page313.sums3137 <|
    .link (by decide +kernel) Page313.sums3138 <|
    .link (by decide +kernel) Page313.sums3139 <| .nil 3140,
    by decide +kernel⟩

noncomputable def list317 : List Wide := [Page317.cells3170,Page317.cells3171,Page317.cells3172,Page317.cells3173,Page317.cells3174,Page317.cells3175,Page317.cells3176,Page317.cells3177,Page317.cells3178,Page317.cells3179]

noncomputable def total317 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12218833576)),(.ofNat (nat_lit 12218865589)),true⟩,⟨(.ofNat (nat_lit 32430938739)),(.ofNat (nat_lit 32430970751)),true⟩,⟨(.ofNat (nat_lit 113019698563121)),(.ofNat (nat_lit 113019698595131)),true⟩,⟨(.ofNat (nat_lit 41467990168615)),(.ofNat (nat_lit 41467990200626)),true⟩,⟨(.ofNat (nat_lit 9130021121342)),(.ofNat (nat_lit 9130021153352)),true⟩,⟨(.ofNat (nat_lit 16209554580352)),(.ofNat (nat_lit 16209554612364)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1145262422606660)),(.ofNat (nat_lit 1145262423343549)),true⟩,⟨(.ofNat (nat_lit 420456335798068)),(.ofNat (nat_lit 420456336130364)),true⟩,⟨(.ofNat (nat_lit 92986055010868)),(.ofNat (nat_lit 92986055117681)),true⟩,⟨(.ofNat (nat_lit 160825820751667)),(.ofNat (nat_lit 160825820904639)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 117260665)),(.ofNat (nat_lit 117292676)),true⟩,⟨(.ofNat (nat_lit 283046161)),(.ofNat (nat_lit 283078171)),true⟩,⟨(.ofNat (nat_lit 267552374492)),(.ofNat (nat_lit 267552406502)),true⟩,⟨(.ofNat (nat_lit 130080722815)),(.ofNat (nat_lit 130080754825)),true⟩,⟨(.ofNat (nat_lit 29131353877)),(.ofNat (nat_lit 29131385887)),true⟩,⟨(.ofNat (nat_lit 62000407024)),(.ofNat (nat_lit 62000439034)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2615736325132)),(.ofNat (nat_lit 2615736358550)),true⟩,⟨(.ofNat (nat_lit 1208997451620)),(.ofNat (nat_lit 1208997484306)),true⟩,⟨(.ofNat (nat_lit 265771522891)),(.ofNat (nat_lit 265771555052)),true⟩,⟨(.ofNat (nat_lit 547228285941)),(.ofNat (nat_lit 547228318263)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 152291779846668964619)),(.ofNat (nat_lit 152291779846668967339)),true⟩⟩

theorem page317 : Span 3170 3180 list317 total317 :=
  ⟨.link (by decide +kernel) Page317.sums3170 <|
    .link (by decide +kernel) Page317.sums3171 <|
    .link (by decide +kernel) Page317.sums3172 <|
    .link (by decide +kernel) Page317.sums3173 <|
    .link (by decide +kernel) Page317.sums3174 <|
    .link (by decide +kernel) Page317.sums3175 <|
    .link (by decide +kernel) Page317.sums3176 <|
    .link (by decide +kernel) Page317.sums3177 <|
    .link (by decide +kernel) Page317.sums3178 <|
    .link (by decide +kernel) Page317.sums3179 <| .nil 3180,
    by decide +kernel⟩

noncomputable def list321 : List Wide := [Page321.cells3210,Page321.cells3211,Page321.cells3212,Page321.cells3213,Page321.cells3214,Page321.cells3215,Page321.cells3216,Page321.cells3217,Page321.cells3218,Page321.cells3219]

noncomputable def total321 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15412104411)),(.ofNat (nat_lit 15412136425)),true⟩,⟨(.ofNat (nat_lit 41137875317)),(.ofNat (nat_lit 41137907330)),true⟩,⟨(.ofNat (nat_lit 166434856896028)),(.ofNat (nat_lit 166434856928041)),true⟩,⟨(.ofNat (nat_lit 61172313712085)),(.ofNat (nat_lit 61172313744096)),true⟩,⟨(.ofNat (nat_lit 13394499777323)),(.ofNat (nat_lit 13394499809337)),true⟩,⟨(.ofNat (nat_lit 23800779706364)),(.ofNat (nat_lit 23800779738376)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1758104583915212)),(.ofNat (nat_lit 1758104585057192)),true⟩,⟨(.ofNat (nat_lit 644887098494937)),(.ofNat (nat_lit 644887098994873)),true⟩,⟨(.ofNat (nat_lit 141884755720272)),(.ofNat (nat_lit 141884755867818)),true⟩,⟨(.ofNat (nat_lit 245371684901154)),(.ofNat (nat_lit 245371685120232)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 512686193)),(.ofNat (nat_lit 512718204)),true⟩,⟨(.ofNat (nat_lit 1237141219)),(.ofNat (nat_lit 1237173229)),true⟩,⟨(.ofNat (nat_lit 1656914294856)),(.ofNat (nat_lit 1656914326866)),true⟩,⟨(.ofNat (nat_lit 796723042220)),(.ofNat (nat_lit 796723074230)),true⟩,⟨(.ofNat (nat_lit 178038266582)),(.ofNat (nat_lit 178038298594)),true⟩,⟨(.ofNat (nat_lit 361021053356)),(.ofNat (nat_lit 361021085366)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17128019715021)),(.ofNat (nat_lit 17128019757061)),true⟩,⟨(.ofNat (nat_lit 7848141532735)),(.ofNat (nat_lit 7848141569475)),true⟩,⟨(.ofNat (nat_lit 1718499544756)),(.ofNat (nat_lit 1718499577804)),true⟩,⟨(.ofNat (nat_lit 3384227276041)),(.ofNat (nat_lit 3384227310114)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 166760958671516878844)),(.ofNat (nat_lit 166760958671516881565)),true⟩⟩

theorem page321 : Span 3210 3220 list321 total321 :=
  ⟨.link (by decide +kernel) Page321.sums3210 <|
    .link (by decide +kernel) Page321.sums3211 <|
    .link (by decide +kernel) Page321.sums3212 <|
    .link (by decide +kernel) Page321.sums3213 <|
    .link (by decide +kernel) Page321.sums3214 <|
    .link (by decide +kernel) Page321.sums3215 <|
    .link (by decide +kernel) Page321.sums3216 <|
    .link (by decide +kernel) Page321.sums3217 <|
    .link (by decide +kernel) Page321.sums3218 <|
    .link (by decide +kernel) Page321.sums3219 <| .nil 3220,
    by decide +kernel⟩

noncomputable def list325 : List Wide := [Page325.cells3250,Page325.cells3251,Page325.cells3252,Page325.cells3253,Page325.cells3254,Page325.cells3255,Page325.cells3256,Page325.cells3257,Page325.cells3258,Page325.cells3259]

noncomputable def total325 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12813221818)),(.ofNat (nat_lit 12813253830)),true⟩,⟨(.ofNat (nat_lit 34776232425)),(.ofNat (nat_lit 34776264436)),true⟩,⟨(.ofNat (nat_lit 196223105884439)),(.ofNat (nat_lit 196223105916450)),true⟩,⟨(.ofNat (nat_lit 72137588408837)),(.ofNat (nat_lit 72137588440847)),true⟩,⟨(.ofNat (nat_lit 15453697960428)),(.ofNat (nat_lit 15453697992440)),true⟩,⟨(.ofNat (nat_lit 27856130004586)),(.ofNat (nat_lit 27856130036598)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2236269515315981)),(.ofNat (nat_lit 2236269516837722)),true⟩,⟨(.ofNat (nat_lit 817700636832256)),(.ofNat (nat_lit 817700637479914)),true⟩,⟨(.ofNat (nat_lit 176735403353869)),(.ofNat (nat_lit 176735403534633)),true⟩,⟨(.ofNat (nat_lit 308702039021760)),(.ofNat (nat_lit 308702039296703)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 759905928)),(.ofNat (nat_lit 759937938)),true⟩,⟨(.ofNat (nat_lit 1837969943)),(.ofNat (nat_lit 1838001954)),true⟩,⟨(.ofNat (nat_lit 2405897790254)),(.ofNat (nat_lit 2405897822266)),true⟩,⟨(.ofNat (nat_lit 1179988204111)),(.ofNat (nat_lit 1179988236121)),true⟩,⟨(.ofNat (nat_lit 226908232729)),(.ofNat (nat_lit 226908264741)),true⟩,⟨(.ofNat (nat_lit 518564004229)),(.ofNat (nat_lit 518564036239)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 24593537557406)),(.ofNat (nat_lit 24593537604107)),true⟩,⟨(.ofNat (nat_lit 11492121246104)),(.ofNat (nat_lit 11492121285109)),true⟩,⟨(.ofNat (nat_lit 2143366891677)),(.ofNat (nat_lit 2143366924979)),true⟩,⟨(.ofNat (nat_lit 4795440496539)),(.ofNat (nat_lit 4795440531464)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 125918443350971468671)),(.ofNat (nat_lit 125918443350971471392)),true⟩⟩

theorem page325 : Span 3250 3260 list325 total325 :=
  ⟨.link (by decide +kernel) Page325.sums3250 <|
    .link (by decide +kernel) Page325.sums3251 <|
    .link (by decide +kernel) Page325.sums3252 <|
    .link (by decide +kernel) Page325.sums3253 <|
    .link (by decide +kernel) Page325.sums3254 <|
    .link (by decide +kernel) Page325.sums3255 <|
    .link (by decide +kernel) Page325.sums3256 <|
    .link (by decide +kernel) Page325.sums3257 <|
    .link (by decide +kernel) Page325.sums3258 <|
    .link (by decide +kernel) Page325.sums3259 <| .nil 3260,
    by decide +kernel⟩

noncomputable def list329 : List Wide := [Page329.cells3290,Page329.cells3291,Page329.cells3292,Page329.cells3293,Page329.cells3294,Page329.cells3295,Page329.cells3296,Page329.cells3297,Page329.cells3298,Page329.cells3299]

noncomputable def total329 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15925540348)),(.ofNat (nat_lit 15925572361)),true⟩,⟨(.ofNat (nat_lit 42521058848)),(.ofNat (nat_lit 42521090860)),true⟩,⟨(.ofNat (nat_lit 157416425357273)),(.ofNat (nat_lit 157416425389286)),true⟩,⟨(.ofNat (nat_lit 58457981324370)),(.ofNat (nat_lit 58457981356384)),true⟩,⟨(.ofNat (nat_lit 12525908812163)),(.ofNat (nat_lit 12525908844176)),true⟩,⟨(.ofNat (nat_lit 22909276273101)),(.ofNat (nat_lit 22909276305113)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1616170056958689)),(.ofNat (nat_lit 1616170057997952)),true⟩,⟨(.ofNat (nat_lit 597992384826256)),(.ofNat (nat_lit 597992385287396)),true⟩,⟨(.ofNat (nat_lit 129472049921661)),(.ofNat (nat_lit 129472050059158)),true⟩,⟨(.ofNat (nat_lit 228858002081554)),(.ofNat (nat_lit 228858002285958)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 58853194)),(.ofNat (nat_lit 58885205)),true⟩,⟨(.ofNat (nat_lit 143137296)),(.ofNat (nat_lit 143169306)),true⟩,⟨(.ofNat (nat_lit 179813768149)),(.ofNat (nat_lit 179813800159)),true⟩,⟨(.ofNat (nat_lit 92062982733)),(.ofNat (nat_lit 92063014743)),true⟩,⟨(.ofNat (nat_lit 18042803363)),(.ofNat (nat_lit 18042835373)),true⟩,⟨(.ofNat (nat_lit 43028019774)),(.ofNat (nat_lit 43028051784)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1847148419024)),(.ofNat (nat_lit 1847148452060)),true⟩,⟨(.ofNat (nat_lit 904351571376)),(.ofNat (nat_lit 904351603902)),true⟩,⟨(.ofNat (nat_lit 172678961152)),(.ofNat (nat_lit 172678993262)),true⟩,⟨(.ofNat (nat_lit 403732855094)),(.ofNat (nat_lit 403732887337)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 214349395548468044016)),(.ofNat (nat_lit 214349395548468046738)),true⟩⟩

theorem page329 : Span 3290 3300 list329 total329 :=
  ⟨.link (by decide +kernel) Page329.sums3290 <|
    .link (by decide +kernel) Page329.sums3291 <|
    .link (by decide +kernel) Page329.sums3292 <|
    .link (by decide +kernel) Page329.sums3293 <|
    .link (by decide +kernel) Page329.sums3294 <|
    .link (by decide +kernel) Page329.sums3295 <|
    .link (by decide +kernel) Page329.sums3296 <|
    .link (by decide +kernel) Page329.sums3297 <|
    .link (by decide +kernel) Page329.sums3298 <|
    .link (by decide +kernel) Page329.sums3299 <| .nil 3300,
    by decide +kernel⟩

noncomputable def list333 : List Wide := [Page333.cells3330,Page333.cells3331,Page333.cells3332,Page333.cells3333,Page333.cells3334,Page333.cells3335,Page333.cells3336,Page333.cells3337,Page333.cells3338,Page333.cells3339]

noncomputable def total333 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 21667310601)),(.ofNat (nat_lit 21667342613)),true⟩,⟨(.ofNat (nat_lit 55639742487)),(.ofNat (nat_lit 55639774500)),true⟩,⟨(.ofNat (nat_lit 157464261771709)),(.ofNat (nat_lit 157464261803725)),true⟩,⟨(.ofNat (nat_lit 57742568718453)),(.ofNat (nat_lit 57742568750466)),true⟩,⟨(.ofNat (nat_lit 12598500792440)),(.ofNat (nat_lit 12598500824456)),true⟩,⟨(.ofNat (nat_lit 21828074189240)),(.ofNat (nat_lit 21828074221253)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1171459501993445)),(.ofNat (nat_lit 1171459502649149)),true⟩,⟨(.ofNat (nat_lit 436779960816544)),(.ofNat (nat_lit 436779961135520)),true⟩,⟨(.ofNat (nat_lit 96480810130233)),(.ofNat (nat_lit 96480810236870)),true⟩,⟨(.ofNat (nat_lit 165327913420651)),(.ofNat (nat_lit 165327913570433)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 29923)),(.ofNat (nat_lit 61933)),true⟩,⟨(.ofNat (nat_lit 120551)),(.ofNat (nat_lit 152561)),true⟩,⟨(.ofNat (nat_lit 1120522000)),(.ofNat (nat_lit 1120554010)),true⟩,⟨(.ofNat (nat_lit 539739970)),(.ofNat (nat_lit 539771980)),true⟩,⟨(.ofNat (nat_lit 119010581)),(.ofNat (nat_lit 119042591)),true⟩,⟨(.ofNat (nat_lit 242978495)),(.ofNat (nat_lit 243010505)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13001370680)),(.ofNat (nat_lit 13001402695)),true⟩,⟨(.ofNat (nat_lit 6051979626)),(.ofNat (nat_lit 6052011638)),true⟩,⟨(.ofNat (nat_lit 1306540610)),(.ofNat (nat_lit 1306572620)),true⟩,⟨(.ofNat (nat_lit 2632287826)),(.ofNat (nat_lit 2632319836)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 324450285097571376181)),(.ofNat (nat_lit 324450285097571378901)),true⟩⟩

theorem page333 : Span 3330 3340 list333 total333 :=
  ⟨.link (by decide +kernel) Page333.sums3330 <|
    .link (by decide +kernel) Page333.sums3331 <|
    .link (by decide +kernel) Page333.sums3332 <|
    .link (by decide +kernel) Page333.sums3333 <|
    .link (by decide +kernel) Page333.sums3334 <|
    .link (by decide +kernel) Page333.sums3335 <|
    .link (by decide +kernel) Page333.sums3336 <|
    .link (by decide +kernel) Page333.sums3337 <|
    .link (by decide +kernel) Page333.sums3338 <|
    .link (by decide +kernel) Page333.sums3339 <| .nil 3340,
    by decide +kernel⟩

noncomputable def list337 : List Wide := [Page337.cells3370,Page337.cells3371,Page337.cells3372,Page337.cells3373,Page337.cells3374,Page337.cells3375,Page337.cells3376,Page337.cells3377,Page337.cells3378,Page337.cells3379]

noncomputable def total337 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12261075906)),(.ofNat (nat_lit 12261107921)),true⟩,⟨(.ofNat (nat_lit 33049936796)),(.ofNat (nat_lit 33049968807)),true⟩,⟨(.ofNat (nat_lit 159014702303015)),(.ofNat (nat_lit 159014702335025)),true⟩,⟨(.ofNat (nat_lit 58817652245184)),(.ofNat (nat_lit 58817652277195)),true⟩,⟨(.ofNat (nat_lit 12500533812657)),(.ofNat (nat_lit 12500533844670)),true⟩,⟨(.ofNat (nat_lit 22798862046675)),(.ofNat (nat_lit 22798862078686)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1750659592387423)),(.ofNat (nat_lit 1750659593566831)),true⟩,⟨(.ofNat (nat_lit 643525728255797)),(.ofNat (nat_lit 643525728766180)),true⟩,⟨(.ofNat (nat_lit 138335738851234)),(.ofNat (nat_lit 138335738999005)),true⟩,⟨(.ofNat (nat_lit 243719536685506)),(.ofNat (nat_lit 243719536906983)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 241225254)),(.ofNat (nat_lit 241257265)),true⟩,⟨(.ofNat (nat_lit 585458487)),(.ofNat (nat_lit 585490497)),true⟩,⟨(.ofNat (nat_lit 909676717112)),(.ofNat (nat_lit 909676749122)),true⟩,⟨(.ofNat (nat_lit 455579132109)),(.ofNat (nat_lit 455579164119)),true⟩,⟨(.ofNat (nat_lit 82851122103)),(.ofNat (nat_lit 82851154113)),true⟩,⟨(.ofNat (nat_lit 200673159185)),(.ofNat (nat_lit 200673191195)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9730076477114)),(.ofNat (nat_lit 9730076515116)),true⟩,⟨(.ofNat (nat_lit 4659053628299)),(.ofNat (nat_lit 4659053663229)),true⟩,⟨(.ofNat (nat_lit 818969697193)),(.ofNat (nat_lit 818969729715)),true⟩,⟨(.ofNat (nat_lit 1954846728982)),(.ofNat (nat_lit 1954846762218)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 159916658204742640712)),(.ofNat (nat_lit 159916658204742643432)),true⟩⟩

theorem page337 : Span 3370 3380 list337 total337 :=
  ⟨.link (by decide +kernel) Page337.sums3370 <|
    .link (by decide +kernel) Page337.sums3371 <|
    .link (by decide +kernel) Page337.sums3372 <|
    .link (by decide +kernel) Page337.sums3373 <|
    .link (by decide +kernel) Page337.sums3374 <|
    .link (by decide +kernel) Page337.sums3375 <|
    .link (by decide +kernel) Page337.sums3376 <|
    .link (by decide +kernel) Page337.sums3377 <|
    .link (by decide +kernel) Page337.sums3378 <|
    .link (by decide +kernel) Page337.sums3379 <| .nil 3380,
    by decide +kernel⟩

noncomputable def list341 : List Wide := [Page341.cells3410,Page341.cells3411,Page341.cells3412,Page341.cells3413,Page341.cells3414,Page341.cells3415,Page341.cells3416,Page341.cells3417,Page341.cells3418,Page341.cells3419]

noncomputable def total341 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10739486642)),(.ofNat (nat_lit 10739518656)),true⟩,⟨(.ofNat (nat_lit 29310633577)),(.ofNat (nat_lit 29310665587)),true⟩,⟨(.ofNat (nat_lit 199195123390422)),(.ofNat (nat_lit 199195123422432)),true⟩,⟨(.ofNat (nat_lit 72871412868504)),(.ofNat (nat_lit 72871412900515)),true⟩,⟨(.ofNat (nat_lit 15422459308862)),(.ofNat (nat_lit 15422459340874)),true⟩,⟨(.ofNat (nat_lit 27794603896264)),(.ofNat (nat_lit 27794603928274)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2349931600296925)),(.ofNat (nat_lit 2349931601954207)),true⟩,⟨(.ofNat (nat_lit 854938243335315)),(.ofNat (nat_lit 854938244030848)),true⟩,⟨(.ofNat (nat_lit 183024913501448)),(.ofNat (nat_lit 183024913691726)),true⟩,⟨(.ofNat (nat_lit 319703343547671)),(.ofNat (nat_lit 319703343838752)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1056881158)),(.ofNat (nat_lit 1056913168)),true⟩,⟨(.ofNat (nat_lit 2554496753)),(.ofNat (nat_lit 2554528763)),true⟩,⟨(.ofNat (nat_lit 4216284289580)),(.ofNat (nat_lit 4216284321590)),true⟩,⟨(.ofNat (nat_lit 1975358461652)),(.ofNat (nat_lit 1975358493662)),true⟩,⟨(.ofNat (nat_lit 343247759667)),(.ofNat (nat_lit 343247791677)),true⟩,⟨(.ofNat (nat_lit 806527945904)),(.ofNat (nat_lit 806527977914)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 44228476462366)),(.ofNat (nat_lit 44228476529263)),true⟩,⟨(.ofNat (nat_lit 19759740148013)),(.ofNat (nat_lit 19759740195667)),true⟩,⟨(.ofNat (nat_lit 3260819113813)),(.ofNat (nat_lit 3260819148355)),true⟩,⟨(.ofNat (nat_lit 7632811186664)),(.ofNat (nat_lit 7632811224630)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 103485862304108884718)),(.ofNat (nat_lit 103485862304108887438)),true⟩⟩

theorem page341 : Span 3410 3420 list341 total341 :=
  ⟨.link (by decide +kernel) Page341.sums3410 <|
    .link (by decide +kernel) Page341.sums3411 <|
    .link (by decide +kernel) Page341.sums3412 <|
    .link (by decide +kernel) Page341.sums3413 <|
    .link (by decide +kernel) Page341.sums3414 <|
    .link (by decide +kernel) Page341.sums3415 <|
    .link (by decide +kernel) Page341.sums3416 <|
    .link (by decide +kernel) Page341.sums3417 <|
    .link (by decide +kernel) Page341.sums3418 <|
    .link (by decide +kernel) Page341.sums3419 <| .nil 3420,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

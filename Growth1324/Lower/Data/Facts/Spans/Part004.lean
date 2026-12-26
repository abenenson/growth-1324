module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part172
public import Growth1324.Lower.Data.Facts.Slope.Part176
public import Growth1324.Lower.Data.Facts.Slope.Part180
public import Growth1324.Lower.Data.Facts.Slope.Part184
public import Growth1324.Lower.Data.Facts.Slope.Part188
public import Growth1324.Lower.Data.Facts.Slope.Part192
public import Growth1324.Lower.Data.Facts.Slope.Part196
public import Growth1324.Lower.Data.Facts.Slope.Part200
public import Growth1324.Lower.Data.Facts.Slope.Part204
public import Growth1324.Lower.Data.Facts.Slope.Part208
public import Growth1324.Lower.Data.Facts.Slope.Part212
public import Growth1324.Lower.Data.Facts.Slope.Part216
public import Growth1324.Lower.Data.Facts.Slope.Part220
public import Growth1324.Lower.Data.Facts.Slope.Part224
public import Growth1324.Lower.Data.Facts.Slope.Part228
public import Growth1324.Lower.Data.Facts.Slope.Part232
public import Growth1324.Lower.Data.Facts.Slope.Part236
public import Growth1324.Lower.Data.Facts.Slope.Part240
public import Growth1324.Lower.Data.Facts.Slope.Part244
public import Growth1324.Lower.Data.Facts.Slope.Part248
public import Growth1324.Lower.Data.Facts.Slope.Part252
public import Growth1324.Lower.Data.Facts.Slope.Part256
public import Growth1324.Lower.Data.Facts.Slope.Part260
public import Growth1324.Lower.Data.Facts.Slope.Part264
public import Growth1324.Lower.Data.Facts.Slope.Part268
public import Growth1324.Lower.Data.Facts.Slope.Part272
public import Growth1324.Lower.Data.Facts.Slope.Part276
public import Growth1324.Lower.Data.Facts.Slope.Part280
public import Growth1324.Lower.Data.Facts.Slope.Part284
public import Growth1324.Lower.Data.Facts.Slope.Part288
public import Growth1324.Lower.Data.Facts.Slope.Part292
public import Growth1324.Lower.Data.Facts.Slope.Part296
public import Growth1324.Lower.Data.Facts.Slope.Part300
public import Growth1324.Lower.Data.Facts.Slope.Part304
public import Growth1324.Lower.Data.Facts.Slope.Part308
public import Growth1324.Lower.Data.Facts.Slope.Part312
public import Growth1324.Lower.Data.Facts.Slope.Part316
public import Growth1324.Lower.Data.Facts.Slope.Part320
public import Growth1324.Lower.Data.Facts.Slope.Part324
public import Growth1324.Lower.Data.Facts.Slope.Part328
public import Growth1324.Lower.Data.Facts.Slope.Part332
public import Growth1324.Lower.Data.Facts.Slope.Part336
public import Growth1324.Lower.Data.Facts.Slope.Part340

/-! # Spans of 43 pages, 172 to 340

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list172 : List Wide := [Page172.cells1720,Page172.cells1721,Page172.cells1722,Page172.cells1723,Page172.cells1724,Page172.cells1725,Page172.cells1726,Page172.cells1727,Page172.cells1728,Page172.cells1729]

noncomputable def total172 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 482660465140)),(.ofNat (nat_lit 482660497152)),true⟩,⟨(.ofNat (nat_lit 1146649167062)),(.ofNat (nat_lit 1146649199072)),true⟩,⟨(.ofNat (nat_lit 3950353793572424)),(.ofNat (nat_lit 3950353793604437)),true⟩,⟨(.ofNat (nat_lit 1405629668074471)),(.ofNat (nat_lit 1405629668106481)),true⟩,⟨(.ofNat (nat_lit 307802110365133)),(.ofNat (nat_lit 307802110397143)),true⟩,⟨(.ofNat (nat_lit 522580014492511)),(.ofNat (nat_lit 522580014524524)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 42385619265382702)),(.ofNat (nat_lit 42385619295725216)),true⟩,⟨(.ofNat (nat_lit 15146265518127560)),(.ofNat (nat_lit 15146265530400389)),true⟩,⟨(.ofNat (nat_lit 3313873451605416)),(.ofNat (nat_lit 3313873454607906)),true⟩,⟨(.ofNat (nat_lit 5571704774492955)),(.ofNat (nat_lit 5571704779256981)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 311462712956)),(.ofNat (nat_lit 311462744967)),true⟩,⟨(.ofNat (nat_lit 640338330535)),(.ofNat (nat_lit 640338362547)),true⟩,⟨(.ofNat (nat_lit 389916671704518)),(.ofNat (nat_lit 389916671736529)),true⟩,⟨(.ofNat (nat_lit 125214266816894)),(.ofNat (nat_lit 125214266848907)),true⟩,⟨(.ofNat (nat_lit 31195073956050)),(.ofNat (nat_lit 31195073988060)),true⟩,⟨(.ofNat (nat_lit 42713569703489)),(.ofNat (nat_lit 42713569735501)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3237253809422916)),(.ofNat (nat_lit 3237253812781432)),true⟩,⟨(.ofNat (nat_lit 955525890262052)),(.ofNat (nat_lit 955525891220068)),true⟩,⟨(.ofNat (nat_lit 218251587188758)),(.ofNat (nat_lit 218251587421235)),true⟩,⟨(.ofNat (nat_lit 294126794558766)),(.ofNat (nat_lit 294126794859870)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 107282562972156425802)),(.ofNat (nat_lit 107282562972156428522)),true⟩⟩

theorem page172 : Span 1720 1730 list172 total172 :=
  ⟨.link (by decide +kernel) Page172.sums1720 <|
    .link (by decide +kernel) Page172.sums1721 <|
    .link (by decide +kernel) Page172.sums1722 <|
    .link (by decide +kernel) Page172.sums1723 <|
    .link (by decide +kernel) Page172.sums1724 <|
    .link (by decide +kernel) Page172.sums1725 <|
    .link (by decide +kernel) Page172.sums1726 <|
    .link (by decide +kernel) Page172.sums1727 <|
    .link (by decide +kernel) Page172.sums1728 <|
    .link (by decide +kernel) Page172.sums1729 <| .nil 1730,
    by decide +kernel⟩

noncomputable def list176 : List Wide := [Page176.cells1760,Page176.cells1761,Page176.cells1762,Page176.cells1763,Page176.cells1764,Page176.cells1765,Page176.cells1766,Page176.cells1767,Page176.cells1768,Page176.cells1769]

noncomputable def total176 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 90558439055)),(.ofNat (nat_lit 90558471070)),true⟩,⟨(.ofNat (nat_lit 216772173640)),(.ofNat (nat_lit 216772205654)),true⟩,⟨(.ofNat (nat_lit 202800366591794)),(.ofNat (nat_lit 202800366623807)),true⟩,⟨(.ofNat (nat_lit 78829656984239)),(.ofNat (nat_lit 78829657016249)),true⟩,⟨(.ofNat (nat_lit 16260697565161)),(.ofNat (nat_lit 16260697597175)),true⟩,⟨(.ofNat (nat_lit 32508405479686)),(.ofNat (nat_lit 32508405511699)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1524176194706027)),(.ofNat (nat_lit 1524176195582119)),true⟩,⟨(.ofNat (nat_lit 591917725857968)),(.ofNat (nat_lit 591917726283052)),true⟩,⟨(.ofNat (nat_lit 124877865039117)),(.ofNat (nat_lit 124877865170533)),true⟩,⟨(.ofNat (nat_lit 237536391987944)),(.ofNat (nat_lit 237536392185323)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 718629816)),(.ofNat (nat_lit 718661826)),true⟩,⟨(.ofNat (nat_lit 1607168236)),(.ofNat (nat_lit 1607200246)),true⟩,⟨(.ofNat (nat_lit 580761248758)),(.ofNat (nat_lit 580761280768)),true⟩,⟨(.ofNat (nat_lit 321793676867)),(.ofNat (nat_lit 321793708877)),true⟩,⟨(.ofNat (nat_lit 52873119324)),(.ofNat (nat_lit 52873151334)),true⟩,⟨(.ofNat (nat_lit 160388556853)),(.ofNat (nat_lit 160388588863)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4981506708251)),(.ofNat (nat_lit 4981506742675)),true⟩,⟨(.ofNat (nat_lit 2608988741310)),(.ofNat (nat_lit 2608988774635)),true⟩,⟨(.ofNat (nat_lit 413986267533)),(.ofNat (nat_lit 413986299752)),true⟩,⟨(.ofNat (nat_lit 1228639968387)),(.ofNat (nat_lit 1228640001032)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 296203639644120858946)),(.ofNat (nat_lit 296203639644120861668)),true⟩⟩

theorem page176 : Span 1760 1770 list176 total176 :=
  ⟨.link (by decide +kernel) Page176.sums1760 <|
    .link (by decide +kernel) Page176.sums1761 <|
    .link (by decide +kernel) Page176.sums1762 <|
    .link (by decide +kernel) Page176.sums1763 <|
    .link (by decide +kernel) Page176.sums1764 <|
    .link (by decide +kernel) Page176.sums1765 <|
    .link (by decide +kernel) Page176.sums1766 <|
    .link (by decide +kernel) Page176.sums1767 <|
    .link (by decide +kernel) Page176.sums1768 <|
    .link (by decide +kernel) Page176.sums1769 <| .nil 1770,
    by decide +kernel⟩

noncomputable def list180 : List Wide := [Page180.cells1800,Page180.cells1801,Page180.cells1802,Page180.cells1803,Page180.cells1804,Page180.cells1805,Page180.cells1806,Page180.cells1807,Page180.cells1808,Page180.cells1809]

noncomputable def total180 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 98666415847)),(.ofNat (nat_lit 98666447861)),true⟩,⟨(.ofNat (nat_lit 237677223524)),(.ofNat (nat_lit 237677255536)),true⟩,⟨(.ofNat (nat_lit 275195880001284)),(.ofNat (nat_lit 275195880033297)),true⟩,⟨(.ofNat (nat_lit 105065946689967)),(.ofNat (nat_lit 105065946721982)),true⟩,⟨(.ofNat (nat_lit 22415399359683)),(.ofNat (nat_lit 22415399391696)),true⟩,⟨(.ofNat (nat_lit 42621443641968)),(.ofNat (nat_lit 42621443673980)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2213967979080412)),(.ofNat (nat_lit 2213967980376159)),true⟩,⟨(.ofNat (nat_lit 843695311919807)),(.ofNat (nat_lit 843695312525545)),true⟩,⟨(.ofNat (nat_lit 182837896741762)),(.ofNat (nat_lit 182837896919027)),true⟩,⟨(.ofNat (nat_lit 333128966757187)),(.ofNat (nat_lit 333128967027382)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1736556193)),(.ofNat (nat_lit 1736588203)),true⟩,⟨(.ofNat (nat_lit 3883281764)),(.ofNat (nat_lit 3883313774)),true⟩,⟨(.ofNat (nat_lit 1365389809096)),(.ofNat (nat_lit 1365389841106)),true⟩,⟨(.ofNat (nat_lit 723863449622)),(.ofNat (nat_lit 723863481632)),true⟩,⟨(.ofNat (nat_lit 135080806298)),(.ofNat (nat_lit 135080838309)),true⟩,⟨(.ofNat (nat_lit 354649232363)),(.ofNat (nat_lit 354649264373)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11357467355948)),(.ofNat (nat_lit 11357467393266)),true⟩,⟨(.ofNat (nat_lit 5666798591506)),(.ofNat (nat_lit 5666798626273)),true⟩,⟨(.ofNat (nat_lit 1030126020702)),(.ofNat (nat_lit 1030126053213)),true⟩,⟨(.ofNat (nat_lit 2612438266783)),(.ofNat (nat_lit 2612438300092)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 300250450330500410993)),(.ofNat (nat_lit 300250450330500413713)),true⟩⟩

theorem page180 : Span 1800 1810 list180 total180 :=
  ⟨.link (by decide +kernel) Page180.sums1800 <|
    .link (by decide +kernel) Page180.sums1801 <|
    .link (by decide +kernel) Page180.sums1802 <|
    .link (by decide +kernel) Page180.sums1803 <|
    .link (by decide +kernel) Page180.sums1804 <|
    .link (by decide +kernel) Page180.sums1805 <|
    .link (by decide +kernel) Page180.sums1806 <|
    .link (by decide +kernel) Page180.sums1807 <|
    .link (by decide +kernel) Page180.sums1808 <|
    .link (by decide +kernel) Page180.sums1809 <| .nil 1810,
    by decide +kernel⟩

noncomputable def list184 : List Wide := [Page184.cells1840,Page184.cells1841,Page184.cells1842,Page184.cells1843,Page184.cells1844,Page184.cells1845,Page184.cells1846,Page184.cells1847,Page184.cells1848,Page184.cells1849]

noncomputable def total184 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 100502201335)),(.ofNat (nat_lit 100502233346)),true⟩,⟨(.ofNat (nat_lit 241398409959)),(.ofNat (nat_lit 241398441974)),true⟩,⟨(.ofNat (nat_lit 259632835947439)),(.ofNat (nat_lit 259632835979453)),true⟩,⟨(.ofNat (nat_lit 99682360147640)),(.ofNat (nat_lit 99682360179653)),true⟩,⟨(.ofNat (nat_lit 20882211007262)),(.ofNat (nat_lit 20882211039274)),true⟩,⟨(.ofNat (nat_lit 40462828164241)),(.ofNat (nat_lit 40462828196251)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2018742631956957)),(.ofNat (nat_lit 2018742633126650)),true⟩,⟨(.ofNat (nat_lit 774948843314585)),(.ofNat (nat_lit 774948843868859)),true⟩,⟨(.ofNat (nat_lit 165391768430206)),(.ofNat (nat_lit 165391768594295)),true⟩,⟨(.ofNat (nat_lit 306763922611997)),(.ofNat (nat_lit 306763922861650)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1222532288)),(.ofNat (nat_lit 1222564298)),true⟩,⟨(.ofNat (nat_lit 2735778928)),(.ofNat (nat_lit 2735810938)),true⟩,⟨(.ofNat (nat_lit 869233477093)),(.ofNat (nat_lit 869233509103)),true⟩,⟨(.ofNat (nat_lit 472941962208)),(.ofNat (nat_lit 472941994218)),true⟩,⟨(.ofNat (nat_lit 82009685859)),(.ofNat (nat_lit 82009717869)),true⟩,⟨(.ofNat (nat_lit 232664343939)),(.ofNat (nat_lit 232664375950)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7040469111033)),(.ofNat (nat_lit 7040469146211)),true⟩,⟨(.ofNat (nat_lit 3612627658488)),(.ofNat (nat_lit 3612627692196)),true⟩,⟨(.ofNat (nat_lit 604545836731)),(.ofNat (nat_lit 604545869027)),true⟩,⟨(.ofNat (nat_lit 1673205626378)),(.ofNat (nat_lit 1673205659195)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 320822714570036452912)),(.ofNat (nat_lit 320822714570036455632)),true⟩⟩

theorem page184 : Span 1840 1850 list184 total184 :=
  ⟨.link (by decide +kernel) Page184.sums1840 <|
    .link (by decide +kernel) Page184.sums1841 <|
    .link (by decide +kernel) Page184.sums1842 <|
    .link (by decide +kernel) Page184.sums1843 <|
    .link (by decide +kernel) Page184.sums1844 <|
    .link (by decide +kernel) Page184.sums1845 <|
    .link (by decide +kernel) Page184.sums1846 <|
    .link (by decide +kernel) Page184.sums1847 <|
    .link (by decide +kernel) Page184.sums1848 <|
    .link (by decide +kernel) Page184.sums1849 <| .nil 1850,
    by decide +kernel⟩

noncomputable def list188 : List Wide := [Page188.cells1880,Page188.cells1881,Page188.cells1882,Page188.cells1883,Page188.cells1884,Page188.cells1885,Page188.cells1886,Page188.cells1887,Page188.cells1888,Page188.cells1889]

noncomputable def total188 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 66277407155)),(.ofNat (nat_lit 66277439167)),true⟩,⟨(.ofNat (nat_lit 162854537065)),(.ofNat (nat_lit 162854569076)),true⟩,⟨(.ofNat (nat_lit 331257763664229)),(.ofNat (nat_lit 331257763696240)),true⟩,⟨(.ofNat (nat_lit 123660187807552)),(.ofNat (nat_lit 123660187839563)),true⟩,⟨(.ofNat (nat_lit 26282774591372)),(.ofNat (nat_lit 26282774623382)),true⟩,⟨(.ofNat (nat_lit 48796667459390)),(.ofNat (nat_lit 48796667491402)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3324449733954495)),(.ofNat (nat_lit 3324449736146223)),true⟩,⟨(.ofNat (nat_lit 1232453677442166)),(.ofNat (nat_lit 1232453678389654)),true⟩,⟨(.ofNat (nat_lit 264799777881808)),(.ofNat (nat_lit 264799778136610)),true⟩,⟨(.ofNat (nat_lit 472442441854219)),(.ofNat (nat_lit 472442442252775)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9009557020)),(.ofNat (nat_lit 9009589030)),true⟩,⟨(.ofNat (nat_lit 20139716101)),(.ofNat (nat_lit 20139748111)),true⟩,⟨(.ofNat (nat_lit 13445580793714)),(.ofNat (nat_lit 13445580825725)),true⟩,⟨(.ofNat (nat_lit 6857089960163)),(.ofNat (nat_lit 6857089992174)),true⟩,⟨(.ofNat (nat_lit 1115064682649)),(.ofNat (nat_lit 1115064714661)),true⟩,⟨(.ofNat (nat_lit 3032092065116)),(.ofNat (nat_lit 3032092097127)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 125611089931500)),(.ofNat (nat_lit 125611090035349)),true⟩,⟨(.ofNat (nat_lit 60857513727761)),(.ofNat (nat_lit 60857513795235)),true⟩,⟨(.ofNat (nat_lit 9397688629892)),(.ofNat (nat_lit 9397688667294)),true⟩,⟨(.ofNat (nat_lit 25437434064527)),(.ofNat (nat_lit 25437434111329)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 181148533554270832070)),(.ofNat (nat_lit 181148533554270834790)),true⟩⟩

theorem page188 : Span 1880 1890 list188 total188 :=
  ⟨.link (by decide +kernel) Page188.sums1880 <|
    .link (by decide +kernel) Page188.sums1881 <|
    .link (by decide +kernel) Page188.sums1882 <|
    .link (by decide +kernel) Page188.sums1883 <|
    .link (by decide +kernel) Page188.sums1884 <|
    .link (by decide +kernel) Page188.sums1885 <|
    .link (by decide +kernel) Page188.sums1886 <|
    .link (by decide +kernel) Page188.sums1887 <|
    .link (by decide +kernel) Page188.sums1888 <|
    .link (by decide +kernel) Page188.sums1889 <| .nil 1890,
    by decide +kernel⟩

noncomputable def list192 : List Wide := [Page192.cells1920,Page192.cells1921,Page192.cells1922,Page192.cells1923,Page192.cells1924,Page192.cells1925,Page192.cells1926,Page192.cells1927,Page192.cells1928,Page192.cells1929]

noncomputable def total192 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 56768110690)),(.ofNat (nat_lit 56768142702)),true⟩,⟨(.ofNat (nat_lit 137074376180)),(.ofNat (nat_lit 137074408195)),true⟩,⟨(.ofNat (nat_lit 196837826107530)),(.ofNat (nat_lit 196837826139542)),true⟩,⟨(.ofNat (nat_lit 72390080052730)),(.ofNat (nat_lit 72390080084741)),true⟩,⟨(.ofNat (nat_lit 16235733694130)),(.ofNat (nat_lit 16235733726142)),true⟩,⟨(.ofNat (nat_lit 28423731765851)),(.ofNat (nat_lit 28423731797861)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1658530568658794)),(.ofNat (nat_lit 1658530569659167)),true⟩,⟨(.ofNat (nat_lit 613183852438119)),(.ofNat (nat_lit 613183852898354)),true⟩,⟨(.ofNat (nat_lit 137805901662537)),(.ofNat (nat_lit 137805901804073)),true⟩,⟨(.ofNat (nat_lit 235886529115152)),(.ofNat (nat_lit 235886529322140)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2510017010)),(.ofNat (nat_lit 2510049020)),true⟩,⟨(.ofNat (nat_lit 5609514157)),(.ofNat (nat_lit 5609546167)),true⟩,⟨(.ofNat (nat_lit 3022166443260)),(.ofNat (nat_lit 3022166475270)),true⟩,⟨(.ofNat (nat_lit 1473196797331)),(.ofNat (nat_lit 1473196829342)),true⟩,⟨(.ofNat (nat_lit 315510013955)),(.ofNat (nat_lit 315510045965)),true⟩,⟨(.ofNat (nat_lit 681729223511)),(.ofNat (nat_lit 681729255521)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 27121102434753)),(.ofNat (nat_lit 27121102480900)),true⟩,⟨(.ofNat (nat_lit 12540846724172)),(.ofNat (nat_lit 12540846762969)),true⟩,⟨(.ofNat (nat_lit 2600956594108)),(.ofNat (nat_lit 2600956627517)),true⟩,⟨(.ofNat (nat_lit 5478713304799)),(.ofNat (nat_lit 5478713339817)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 162939868397697504429)),(.ofNat (nat_lit 162939868397697507150)),true⟩⟩

theorem page192 : Span 1920 1930 list192 total192 :=
  ⟨.link (by decide +kernel) Page192.sums1920 <|
    .link (by decide +kernel) Page192.sums1921 <|
    .link (by decide +kernel) Page192.sums1922 <|
    .link (by decide +kernel) Page192.sums1923 <|
    .link (by decide +kernel) Page192.sums1924 <|
    .link (by decide +kernel) Page192.sums1925 <|
    .link (by decide +kernel) Page192.sums1926 <|
    .link (by decide +kernel) Page192.sums1927 <|
    .link (by decide +kernel) Page192.sums1928 <|
    .link (by decide +kernel) Page192.sums1929 <| .nil 1930,
    by decide +kernel⟩

noncomputable def list196 : List Wide := [Page196.cells1960,Page196.cells1961,Page196.cells1962,Page196.cells1963,Page196.cells1964,Page196.cells1965,Page196.cells1966,Page196.cells1967,Page196.cells1968,Page196.cells1969]

noncomputable def total196 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 73736976477)),(.ofNat (nat_lit 73737008489)),true⟩,⟨(.ofNat (nat_lit 180463105929)),(.ofNat (nat_lit 180463137945)),true⟩,⟨(.ofNat (nat_lit 312798962031827)),(.ofNat (nat_lit 312798962063837)),true⟩,⟨(.ofNat (nat_lit 116364582254720)),(.ofNat (nat_lit 116364582286731)),true⟩,⟨(.ofNat (nat_lit 25600808015376)),(.ofNat (nat_lit 25600808047388)),true⟩,⟨(.ofNat (nat_lit 45953395334992)),(.ofNat (nat_lit 45953395367002)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2856825863906502)),(.ofNat (nat_lit 2856825865665131)),true⟩,⟨(.ofNat (nat_lit 1060776310275748)),(.ofNat (nat_lit 1060776311059720)),true⟩,⟨(.ofNat (nat_lit 234840736659713)),(.ofNat (nat_lit 234840736880918)),true⟩,⟨(.ofNat (nat_lit 408407942267685)),(.ofNat (nat_lit 408407942604950)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5639727613)),(.ofNat (nat_lit 5639759623)),true⟩,⟨(.ofNat (nat_lit 12616327066)),(.ofNat (nat_lit 12616359076)),true⟩,⟨(.ofNat (nat_lit 6251445225763)),(.ofNat (nat_lit 6251445257773)),true⟩,⟨(.ofNat (nat_lit 3025616704382)),(.ofNat (nat_lit 3025616736392)),true⟩,⟨(.ofNat (nat_lit 679341250637)),(.ofNat (nat_lit 679341282647)),true⟩,⟨(.ofNat (nat_lit 1392193178478)),(.ofNat (nat_lit 1392193210488)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 54858755201697)),(.ofNat (nat_lit 54858755261274)),true⟩,⟨(.ofNat (nat_lit 25060912731768)),(.ofNat (nat_lit 25060912776828)),true⟩,⟨(.ofNat (nat_lit 5495988993654)),(.ofNat (nat_lit 5495989028533)),true⟩,⟨(.ofNat (nat_lit 10851006640580)),(.ofNat (nat_lit 10851006678326)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 183815317216572526932)),(.ofNat (nat_lit 183815317216572529652)),true⟩⟩

theorem page196 : Span 1960 1970 list196 total196 :=
  ⟨.link (by decide +kernel) Page196.sums1960 <|
    .link (by decide +kernel) Page196.sums1961 <|
    .link (by decide +kernel) Page196.sums1962 <|
    .link (by decide +kernel) Page196.sums1963 <|
    .link (by decide +kernel) Page196.sums1964 <|
    .link (by decide +kernel) Page196.sums1965 <|
    .link (by decide +kernel) Page196.sums1966 <|
    .link (by decide +kernel) Page196.sums1967 <|
    .link (by decide +kernel) Page196.sums1968 <|
    .link (by decide +kernel) Page196.sums1969 <| .nil 1970,
    by decide +kernel⟩

noncomputable def list200 : List Wide := [Page200.cells2000,Page200.cells2001,Page200.cells2002,Page200.cells2003,Page200.cells2004,Page200.cells2005,Page200.cells2006,Page200.cells2007,Page200.cells2008,Page200.cells2009]

noncomputable def total200 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 88649685380)),(.ofNat (nat_lit 88649717392)),true⟩,⟨(.ofNat (nat_lit 219075690124)),(.ofNat (nat_lit 219075722134)),true⟩,⟨(.ofNat (nat_lit 439229590017726)),(.ofNat (nat_lit 439229590049739)),true⟩,⟨(.ofNat (nat_lit 164485492306771)),(.ofNat (nat_lit 164485492338783)),true⟩,⟨(.ofNat (nat_lit 35345945691292)),(.ofNat (nat_lit 35345945723305)),true⟩,⟨(.ofNat (nat_lit 65086599064456)),(.ofNat (nat_lit 65086599096466)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4197902796615241)),(.ofNat (nat_lit 4197902799254346)),true⟩,⟨(.ofNat (nat_lit 1563677687169497)),(.ofNat (nat_lit 1563677688326620)),true⟩,⟨(.ofNat (nat_lit 339716113203792)),(.ofNat (nat_lit 339716113514291)),true⟩,⟨(.ofNat (nat_lit 602186622292796)),(.ofNat (nat_lit 602186622779461)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7856914911)),(.ofNat (nat_lit 7856946925)),true⟩,⟨(.ofNat (nat_lit 17578906039)),(.ofNat (nat_lit 17578938051)),true⟩,⟨(.ofNat (nat_lit 8105514480434)),(.ofNat (nat_lit 8105514512444)),true⟩,⟨(.ofNat (nat_lit 4121535838650)),(.ofNat (nat_lit 4121535870661)),true⟩,⟨(.ofNat (nat_lit 815582609045)),(.ofNat (nat_lit 815582641056)),true⟩,⟨(.ofNat (nat_lit 1915882202821)),(.ofNat (nat_lit 1915882234832)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 70303590382686)),(.ofNat (nat_lit 70303590450012)),true⟩,⟨(.ofNat (nat_lit 33755644002466)),(.ofNat (nat_lit 33755644051986)),true⟩,⟨(.ofNat (nat_lit 6490092388430)),(.ofNat (nat_lit 6490092423808)),true⟩,⟨(.ofNat (nat_lit 14776717037286)),(.ofNat (nat_lit 14776717077050)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 199782881137942111656)),(.ofNat (nat_lit 199782881137942114376)),true⟩⟩

theorem page200 : Span 2000 2010 list200 total200 :=
  ⟨.link (by decide +kernel) Page200.sums2000 <|
    .link (by decide +kernel) Page200.sums2001 <|
    .link (by decide +kernel) Page200.sums2002 <|
    .link (by decide +kernel) Page200.sums2003 <|
    .link (by decide +kernel) Page200.sums2004 <|
    .link (by decide +kernel) Page200.sums2005 <|
    .link (by decide +kernel) Page200.sums2006 <|
    .link (by decide +kernel) Page200.sums2007 <|
    .link (by decide +kernel) Page200.sums2008 <|
    .link (by decide +kernel) Page200.sums2009 <| .nil 2010,
    by decide +kernel⟩

noncomputable def list204 : List Wide := [Page204.cells2040,Page204.cells2041,Page204.cells2042,Page204.cells2043,Page204.cells2044,Page204.cells2045,Page204.cells2046,Page204.cells2047,Page204.cells2048,Page204.cells2049]

noncomputable def total204 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 87359811855)),(.ofNat (nat_lit 87359843866)),true⟩,⟨(.ofNat (nat_lit 208982454351)),(.ofNat (nat_lit 208982486363)),true⟩,⟨(.ofNat (nat_lit 235248034494083)),(.ofNat (nat_lit 235248034526096)),true⟩,⟨(.ofNat (nat_lit 88650074770656)),(.ofNat (nat_lit 88650074802668)),true⟩,⟨(.ofNat (nat_lit 19175795887572)),(.ofNat (nat_lit 19175795919585)),true⟩,⟨(.ofNat (nat_lit 35260883581074)),(.ofNat (nat_lit 35260883613085)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1773078814308020)),(.ofNat (nat_lit 1773078815323709)),true⟩,⟨(.ofNat (nat_lit 672180175863395)),(.ofNat (nat_lit 672180176347582)),true⟩,⟨(.ofNat (nat_lit 147218520612470)),(.ofNat (nat_lit 147218520760758)),true⟩,⟨(.ofNat (nat_lit 262417376464585)),(.ofNat (nat_lit 262417376684278)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1007071006)),(.ofNat (nat_lit 1007103016)),true⟩,⟨(.ofNat (nat_lit 2250318856)),(.ofNat (nat_lit 2250350866)),true⟩,⟨(.ofNat (nat_lit 856993880051)),(.ofNat (nat_lit 856993912061)),true⟩,⟨(.ofNat (nat_lit 437218639951)),(.ofNat (nat_lit 437218671961)),true⟩,⟨(.ofNat (nat_lit 88515796232)),(.ofNat (nat_lit 88515828243)),true⟩,⟨(.ofNat (nat_lit 206670815703)),(.ofNat (nat_lit 206670847713)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7079905942818)),(.ofNat (nat_lit 7079905978079)),true⟩,⟨(.ofNat (nat_lit 3411209629228)),(.ofNat (nat_lit 3411209662871)),true⟩,⟨(.ofNat (nat_lit 668895936322)),(.ofNat (nat_lit 668895968656)),true⟩,⟨(.ofNat (nat_lit 1516678101928)),(.ofNat (nat_lit 1516678134684)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 314259994512741646048)),(.ofNat (nat_lit 314259994512741648770)),true⟩⟩

theorem page204 : Span 2040 2050 list204 total204 :=
  ⟨.link (by decide +kernel) Page204.sums2040 <|
    .link (by decide +kernel) Page204.sums2041 <|
    .link (by decide +kernel) Page204.sums2042 <|
    .link (by decide +kernel) Page204.sums2043 <|
    .link (by decide +kernel) Page204.sums2044 <|
    .link (by decide +kernel) Page204.sums2045 <|
    .link (by decide +kernel) Page204.sums2046 <|
    .link (by decide +kernel) Page204.sums2047 <|
    .link (by decide +kernel) Page204.sums2048 <|
    .link (by decide +kernel) Page204.sums2049 <| .nil 2050,
    by decide +kernel⟩

noncomputable def list208 : List Wide := [Page208.cells2080,Page208.cells2081,Page208.cells2082,Page208.cells2083,Page208.cells2084,Page208.cells2085,Page208.cells2086,Page208.cells2087,Page208.cells2088,Page208.cells2089]

noncomputable def total208 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 103065810041)),(.ofNat (nat_lit 103065842055)),true⟩,⟨(.ofNat (nat_lit 243927057662)),(.ofNat (nat_lit 243927089673)),true⟩,⟨(.ofNat (nat_lit 263664813166783)),(.ofNat (nat_lit 263664813198799)),true⟩,⟨(.ofNat (nat_lit 98401557975516)),(.ofNat (nat_lit 98401558007529)),true⟩,⟨(.ofNat (nat_lit 21514423959198)),(.ofNat (nat_lit 21514423991213)),true⟩,⟨(.ofNat (nat_lit 38304740352863)),(.ofNat (nat_lit 38304740384876)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1714136915366834)),(.ofNat (nat_lit 1714136916284002)),true⟩,⟨(.ofNat (nat_lit 651264675763658)),(.ofNat (nat_lit 651264676219605)),true⟩,⟨(.ofNat (nat_lit 144317866823348)),(.ofNat (nat_lit 144317866967520)),true⟩,⟨(.ofNat (nat_lit 252098922730108)),(.ofNat (nat_lit 252098922939670)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 110228414)),(.ofNat (nat_lit 110260424)),true⟩,⟨(.ofNat (nat_lit 249656676)),(.ofNat (nat_lit 249688686)),true⟩,⟨(.ofNat (nat_lit 96388368870)),(.ofNat (nat_lit 96388400880)),true⟩,⟨(.ofNat (nat_lit 45369601283)),(.ofNat (nat_lit 45369633293)),true⟩,⟨(.ofNat (nat_lit 10019924870)),(.ofNat (nat_lit 10019956880)),true⟩,⟨(.ofNat (nat_lit 20378009545)),(.ofNat (nat_lit 20378041555)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 718646591372)),(.ofNat (nat_lit 718646623643)),true⟩,⟨(.ofNat (nat_lit 322835537550)),(.ofNat (nat_lit 322835569681)),true⟩,⟨(.ofNat (nat_lit 68726923052)),(.ofNat (nat_lit 68726955091)),true⟩,⟨(.ofNat (nat_lit 137349621240)),(.ofNat (nat_lit 137349653306)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 366887663835662628879)),(.ofNat (nat_lit 366887663835662631600)),true⟩⟩

theorem page208 : Span 2080 2090 list208 total208 :=
  ⟨.link (by decide +kernel) Page208.sums2080 <|
    .link (by decide +kernel) Page208.sums2081 <|
    .link (by decide +kernel) Page208.sums2082 <|
    .link (by decide +kernel) Page208.sums2083 <|
    .link (by decide +kernel) Page208.sums2084 <|
    .link (by decide +kernel) Page208.sums2085 <|
    .link (by decide +kernel) Page208.sums2086 <|
    .link (by decide +kernel) Page208.sums2087 <|
    .link (by decide +kernel) Page208.sums2088 <|
    .link (by decide +kernel) Page208.sums2089 <| .nil 2090,
    by decide +kernel⟩

noncomputable def list212 : List Wide := [Page212.cells2120,Page212.cells2121,Page212.cells2122,Page212.cells2123,Page212.cells2124,Page212.cells2125,Page212.cells2126,Page212.cells2127,Page212.cells2128,Page212.cells2129]

noncomputable def total212 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 100899325266)),(.ofNat (nat_lit 100899357279)),true⟩,⟨(.ofNat (nat_lit 247984027277)),(.ofNat (nat_lit 247984059292)),true⟩,⟨(.ofNat (nat_lit 466778610268780)),(.ofNat (nat_lit 466778610300795)),true⟩,⟨(.ofNat (nat_lit 174962033984196)),(.ofNat (nat_lit 174962034016211)),true⟩,⟨(.ofNat (nat_lit 37599251840275)),(.ofNat (nat_lit 37599251872288)),true⟩,⟨(.ofNat (nat_lit 68983729628388)),(.ofNat (nat_lit 68983729660403)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4339742329625108)),(.ofNat (nat_lit 4339742332318402)),true⟩,⟨(.ofNat (nat_lit 1619309753414864)),(.ofNat (nat_lit 1619309754602225)),true⟩,⟨(.ofNat (nat_lit 351673636167291)),(.ofNat (nat_lit 351673636486437)),true⟩,⟨(.ofNat (nat_lit 622329204466984)),(.ofNat (nat_lit 622329204966124)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4002379533)),(.ofNat (nat_lit 4002411543)),true⟩,⟨(.ofNat (nat_lit 8986244565)),(.ofNat (nat_lit 8986276577)),true⟩,⟨(.ofNat (nat_lit 5360895784882)),(.ofNat (nat_lit 5360895816894)),true⟩,⟨(.ofNat (nat_lit 2701686479557)),(.ofNat (nat_lit 2701686511568)),true⟩,⟨(.ofNat (nat_lit 539082565976)),(.ofNat (nat_lit 539082597987)),true⟩,⟨(.ofNat (nat_lit 1225174537227)),(.ofNat (nat_lit 1225174569237)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 48856406993075)),(.ofNat (nat_lit 48856407050612)),true⟩,⟨(.ofNat (nat_lit 23370786076148)),(.ofNat (nat_lit 23370786120747)),true⟩,⟨(.ofNat (nat_lit 4514454533862)),(.ofNat (nat_lit 4514454568322)),true⟩,⟨(.ofNat (nat_lit 10018989632338)),(.ofNat (nat_lit 10018989669809)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 260125132377638578118)),(.ofNat (nat_lit 260125132377638580839)),true⟩⟩

theorem page212 : Span 2120 2130 list212 total212 :=
  ⟨.link (by decide +kernel) Page212.sums2120 <|
    .link (by decide +kernel) Page212.sums2121 <|
    .link (by decide +kernel) Page212.sums2122 <|
    .link (by decide +kernel) Page212.sums2123 <|
    .link (by decide +kernel) Page212.sums2124 <|
    .link (by decide +kernel) Page212.sums2125 <|
    .link (by decide +kernel) Page212.sums2126 <|
    .link (by decide +kernel) Page212.sums2127 <|
    .link (by decide +kernel) Page212.sums2128 <|
    .link (by decide +kernel) Page212.sums2129 <| .nil 2130,
    by decide +kernel⟩

noncomputable def list216 : List Wide := [Page216.cells2160,Page216.cells2161,Page216.cells2162,Page216.cells2163,Page216.cells2164,Page216.cells2165,Page216.cells2166,Page216.cells2167,Page216.cells2168,Page216.cells2169]

noncomputable def total216 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 64256816449)),(.ofNat (nat_lit 64256848460)),true⟩,⟨(.ofNat (nat_lit 160959309061)),(.ofNat (nat_lit 160959341071)),true⟩,⟨(.ofNat (nat_lit 443153198814120)),(.ofNat (nat_lit 443153198846131)),true⟩,⟨(.ofNat (nat_lit 164408641288592)),(.ofNat (nat_lit 164408641320603)),true⟩,⟨(.ofNat (nat_lit 34673721654585)),(.ofNat (nat_lit 34673721686596)),true⟩,⟨(.ofNat (nat_lit 63834403567527)),(.ofNat (nat_lit 63834403599539)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4561899430748059)),(.ofNat (nat_lit 4561899433798973)),true⟩,⟨(.ofNat (nat_lit 1682019169575581)),(.ofNat (nat_lit 1682019170877906)),true⟩,⟨(.ofNat (nat_lit 359673618955983)),(.ofNat (nat_lit 359673619295434)),true⟩,⟨(.ofNat (nat_lit 637556004247722)),(.ofNat (nat_lit 637556004783956)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 15550494215)),(.ofNat (nat_lit 15550526226)),true⟩,⟨(.ofNat (nat_lit 34782143010)),(.ofNat (nat_lit 34782175023)),true⟩,⟨(.ofNat (nat_lit 21502401880896)),(.ofNat (nat_lit 21502401912907)),true⟩,⟨(.ofNat (nat_lit 10378935150330)),(.ofNat (nat_lit 10378935182340)),true⟩,⟨(.ofNat (nat_lit 1807186599146)),(.ofNat (nat_lit 1807186631157)),true⟩,⟨(.ofNat (nat_lit 4430228803205)),(.ofNat (nat_lit 4430228835215)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 193053113156866)),(.ofNat (nat_lit 193053113321987)),true⟩,⟨(.ofNat (nat_lit 88102358538946)),(.ofNat (nat_lit 88102358632142)),true⟩,⟨(.ofNat (nat_lit 14522668320790)),(.ofNat (nat_lit 14522668362726)),true⟩,⟨(.ofNat (nat_lit 35249294327489)),(.ofNat (nat_lit 35249294383702)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 132463870890836296905)),(.ofNat (nat_lit 132463870890836299625)),true⟩⟩

theorem page216 : Span 2160 2170 list216 total216 :=
  ⟨.link (by decide +kernel) Page216.sums2160 <|
    .link (by decide +kernel) Page216.sums2161 <|
    .link (by decide +kernel) Page216.sums2162 <|
    .link (by decide +kernel) Page216.sums2163 <|
    .link (by decide +kernel) Page216.sums2164 <|
    .link (by decide +kernel) Page216.sums2165 <|
    .link (by decide +kernel) Page216.sums2166 <|
    .link (by decide +kernel) Page216.sums2167 <|
    .link (by decide +kernel) Page216.sums2168 <|
    .link (by decide +kernel) Page216.sums2169 <| .nil 2170,
    by decide +kernel⟩

noncomputable def list220 : List Wide := [Page220.cells2200,Page220.cells2201,Page220.cells2202,Page220.cells2203,Page220.cells2204,Page220.cells2205,Page220.cells2206,Page220.cells2207,Page220.cells2208,Page220.cells2209]

noncomputable def total220 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 56902340778)),(.ofNat (nat_lit 56902372790)),true⟩,⟨(.ofNat (nat_lit 137120109370)),(.ofNat (nat_lit 137120141383)),true⟩,⟨(.ofNat (nat_lit 174100465240576)),(.ofNat (nat_lit 174100465272589)),true⟩,⟨(.ofNat (nat_lit 64037156225287)),(.ofNat (nat_lit 64037156257300)),true⟩,⟨(.ofNat (nat_lit 14290430642746)),(.ofNat (nat_lit 14290430674758)),true⟩,⟨(.ofNat (nat_lit 25317037588463)),(.ofNat (nat_lit 25317037620474)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1369306415961056)),(.ofNat (nat_lit 1369306416766909)),true⟩,⟨(.ofNat (nat_lit 508133659704285)),(.ofNat (nat_lit 508133660085242)),true⟩,⟨(.ofNat (nat_lit 114119986053080)),(.ofNat (nat_lit 114119986175303)),true⟩,⟨(.ofNat (nat_lit 197124862279494)),(.ofNat (nat_lit 197124862455602)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 493077003)),(.ofNat (nat_lit 493109013)),true⟩,⟨(.ofNat (nat_lit 1104077595)),(.ofNat (nat_lit 1104109605)),true⟩,⟨(.ofNat (nat_lit 421411895311)),(.ofNat (nat_lit 421411927322)),true⟩,⟨(.ofNat (nat_lit 202637254053)),(.ofNat (nat_lit 202637286063)),true⟩,⟨(.ofNat (nat_lit 45317373751)),(.ofNat (nat_lit 45317405761)),true⟩,⟨(.ofNat (nat_lit 97608437902)),(.ofNat (nat_lit 97608469912)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3498279351425)),(.ofNat (nat_lit 3498279385057)),true⟩,⟨(.ofNat (nat_lit 1587880622420)),(.ofNat (nat_lit 1587880655198)),true⟩,⟨(.ofNat (nat_lit 346195335683)),(.ofNat (nat_lit 346195367863)),true⟩,⟨(.ofNat (nat_lit 719340578449)),(.ofNat (nat_lit 719340610817)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 242290454422488806914)),(.ofNat (nat_lit 242290454422488809634)),true⟩⟩

theorem page220 : Span 2200 2210 list220 total220 :=
  ⟨.link (by decide +kernel) Page220.sums2200 <|
    .link (by decide +kernel) Page220.sums2201 <|
    .link (by decide +kernel) Page220.sums2202 <|
    .link (by decide +kernel) Page220.sums2203 <|
    .link (by decide +kernel) Page220.sums2204 <|
    .link (by decide +kernel) Page220.sums2205 <|
    .link (by decide +kernel) Page220.sums2206 <|
    .link (by decide +kernel) Page220.sums2207 <|
    .link (by decide +kernel) Page220.sums2208 <|
    .link (by decide +kernel) Page220.sums2209 <| .nil 2210,
    by decide +kernel⟩

noncomputable def list224 : List Wide := [Page224.cells2240,Page224.cells2241,Page224.cells2242,Page224.cells2243,Page224.cells2244,Page224.cells2245,Page224.cells2246,Page224.cells2247,Page224.cells2248,Page224.cells2249]

noncomputable def total224 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 101078748098)),(.ofNat (nat_lit 101078780111)),true⟩,⟨(.ofNat (nat_lit 243421115124)),(.ofNat (nat_lit 243421147136)),true⟩,⟨(.ofNat (nat_lit 331297903750578)),(.ofNat (nat_lit 331297903782592)),true⟩,⟨(.ofNat (nat_lit 122322504782338)),(.ofNat (nat_lit 122322504814352)),true⟩,⟨(.ofNat (nat_lit 27180652478773)),(.ofNat (nat_lit 27180652510787)),true⟩,⟨(.ofNat (nat_lit 48207754292786)),(.ofNat (nat_lit 48207754324798)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2592520744989216)),(.ofNat (nat_lit 2592520746484161)),true⟩,⟨(.ofNat (nat_lit 965211210387356)),(.ofNat (nat_lit 965211211080206)),true⟩,⟨(.ofNat (nat_lit 215973392171647)),(.ofNat (nat_lit 215973392374279)),true⟩,⟨(.ofNat (nat_lit 373842487880210)),(.ofNat (nat_lit 373842488184688)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1050928125)),(.ofNat (nat_lit 1050960135)),true⟩,⟨(.ofNat (nat_lit 2361706347)),(.ofNat (nat_lit 2361738358)),true⟩,⟨(.ofNat (nat_lit 1050773296805)),(.ofNat (nat_lit 1050773328816)),true⟩,⟨(.ofNat (nat_lit 500054630577)),(.ofNat (nat_lit 500054662587)),true⟩,⟨(.ofNat (nat_lit 114958006895)),(.ofNat (nat_lit 114958038905)),true⟩,⟨(.ofNat (nat_lit 237709403591)),(.ofNat (nat_lit 237709435601)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8969015750766)),(.ofNat (nat_lit 8969015786931)),true⟩,⟨(.ofNat (nat_lit 4035762759611)),(.ofNat (nat_lit 4035762793569)),true⟩,⟨(.ofNat (nat_lit 905812873853)),(.ofNat (nat_lit 905812906306)),true⟩,⟨(.ofNat (nat_lit 1807856189660)),(.ofNat (nat_lit 1807856222566)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 339326994551174968964)),(.ofNat (nat_lit 339326994551174971686)),true⟩⟩

theorem page224 : Span 2240 2250 list224 total224 :=
  ⟨.link (by decide +kernel) Page224.sums2240 <|
    .link (by decide +kernel) Page224.sums2241 <|
    .link (by decide +kernel) Page224.sums2242 <|
    .link (by decide +kernel) Page224.sums2243 <|
    .link (by decide +kernel) Page224.sums2244 <|
    .link (by decide +kernel) Page224.sums2245 <|
    .link (by decide +kernel) Page224.sums2246 <|
    .link (by decide +kernel) Page224.sums2247 <|
    .link (by decide +kernel) Page224.sums2248 <|
    .link (by decide +kernel) Page224.sums2249 <| .nil 2250,
    by decide +kernel⟩

noncomputable def list228 : List Wide := [Page228.cells2280,Page228.cells2281,Page228.cells2282,Page228.cells2283,Page228.cells2284,Page228.cells2285,Page228.cells2286,Page228.cells2287,Page228.cells2288,Page228.cells2289]

noncomputable def total228 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 66203043560)),(.ofNat (nat_lit 66203075574)),true⟩,⟨(.ofNat (nat_lit 158388734480)),(.ofNat (nat_lit 158388766493)),true⟩,⟨(.ofNat (nat_lit 208482480140189)),(.ofNat (nat_lit 208482480172200)),true⟩,⟨(.ofNat (nat_lit 75819481040260)),(.ofNat (nat_lit 75819481072273)),true⟩,⟨(.ofNat (nat_lit 17290676940568)),(.ofNat (nat_lit 17290676972580)),true⟩,⟨(.ofNat (nat_lit 29455115883569)),(.ofNat (nat_lit 29455115915583)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1576849984552854)),(.ofNat (nat_lit 1576849985454364)),true⟩,⟨(.ofNat (nat_lit 581068281577474)),(.ofNat (nat_lit 581068282004202)),true⟩,⟨(.ofNat (nat_lit 132904164601446)),(.ofNat (nat_lit 132904164736964)),true⟩,⟨(.ofNat (nat_lit 222825698613601)),(.ofNat (nat_lit 222825698808241)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 741492397)),(.ofNat (nat_lit 741524407)),true⟩,⟨(.ofNat (nat_lit 1660796022)),(.ofNat (nat_lit 1660828032)),true⟩,⟨(.ofNat (nat_lit 886427372266)),(.ofNat (nat_lit 886427404277)),true⟩,⟨(.ofNat (nat_lit 392869628423)),(.ofNat (nat_lit 392869660433)),true⟩,⟨(.ofNat (nat_lit 102326078077)),(.ofNat (nat_lit 102326110087)),true⟩,⟨(.ofNat (nat_lit 178347982919)),(.ofNat (nat_lit 178348014929)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7715105254557)),(.ofNat (nat_lit 7715105290220)),true⟩,⟨(.ofNat (nat_lit 3241907710655)),(.ofNat (nat_lit 3241907744263)),true⟩,⟨(.ofNat (nat_lit 824145793551)),(.ofNat (nat_lit 824145825974)),true⟩,⟨(.ofNat (nat_lit 1385049433900)),(.ofNat (nat_lit 1385049466612)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 247906863568906405871)),(.ofNat (nat_lit 247906863568906408591)),true⟩⟩

theorem page228 : Span 2280 2290 list228 total228 :=
  ⟨.link (by decide +kernel) Page228.sums2280 <|
    .link (by decide +kernel) Page228.sums2281 <|
    .link (by decide +kernel) Page228.sums2282 <|
    .link (by decide +kernel) Page228.sums2283 <|
    .link (by decide +kernel) Page228.sums2284 <|
    .link (by decide +kernel) Page228.sums2285 <|
    .link (by decide +kernel) Page228.sums2286 <|
    .link (by decide +kernel) Page228.sums2287 <|
    .link (by decide +kernel) Page228.sums2288 <|
    .link (by decide +kernel) Page228.sums2289 <| .nil 2290,
    by decide +kernel⟩

noncomputable def list232 : List Wide := [Page232.cells2320,Page232.cells2321,Page232.cells2322,Page232.cells2323,Page232.cells2324,Page232.cells2325,Page232.cells2326,Page232.cells2327,Page232.cells2328,Page232.cells2329]

noncomputable def total232 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 96103929053)),(.ofNat (nat_lit 96103961067)),true⟩,⟨(.ofNat (nat_lit 227754320297)),(.ofNat (nat_lit 227754352311)),true⟩,⟨(.ofNat (nat_lit 258393010091152)),(.ofNat (nat_lit 258393010123167)),true⟩,⟨(.ofNat (nat_lit 93875803752248)),(.ofNat (nat_lit 93875803784264)),true⟩,⟨(.ofNat (nat_lit 21281292030927)),(.ofNat (nat_lit 21281292062939)),true⟩,⟨(.ofNat (nat_lit 36342476839439)),(.ofNat (nat_lit 36342476871453)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1702117221450736)),(.ofNat (nat_lit 1702117222369111)),true⟩,⟨(.ofNat (nat_lit 631618993248918)),(.ofNat (nat_lit 631618993699478)),true⟩,⟨(.ofNat (nat_lit 144498176970825)),(.ofNat (nat_lit 144498177114704)),true⟩,⟨(.ofNat (nat_lit 243309648881995)),(.ofNat (nat_lit 243309649088825)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 120664261)),(.ofNat (nat_lit 120696271)),true⟩,⟨(.ofNat (nat_lit 271551020)),(.ofNat (nat_lit 271583030)),true⟩,⟨(.ofNat (nat_lit 94824430151)),(.ofNat (nat_lit 94824462161)),true⟩,⟨(.ofNat (nat_lit 41741793781)),(.ofNat (nat_lit 41741825791)),true⟩,⟨(.ofNat (nat_lit 10548783955)),(.ofNat (nat_lit 10548815965)),true⟩,⟨(.ofNat (nat_lit 19230235420)),(.ofNat (nat_lit 19230267430)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 704083595024)),(.ofNat (nat_lit 704083627288)),true⟩,⟨(.ofNat (nat_lit 293437440537)),(.ofNat (nat_lit 293437472657)),true⟩,⟨(.ofNat (nat_lit 72015166262)),(.ofNat (nat_lit 72015198299)),true⟩,⟨(.ofNat (nat_lit 126802769131)),(.ofNat (nat_lit 126802801192)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 365435102719522901982)),(.ofNat (nat_lit 365435102719522904704)),true⟩⟩

theorem page232 : Span 2320 2330 list232 total232 :=
  ⟨.link (by decide +kernel) Page232.sums2320 <|
    .link (by decide +kernel) Page232.sums2321 <|
    .link (by decide +kernel) Page232.sums2322 <|
    .link (by decide +kernel) Page232.sums2323 <|
    .link (by decide +kernel) Page232.sums2324 <|
    .link (by decide +kernel) Page232.sums2325 <|
    .link (by decide +kernel) Page232.sums2326 <|
    .link (by decide +kernel) Page232.sums2327 <|
    .link (by decide +kernel) Page232.sums2328 <|
    .link (by decide +kernel) Page232.sums2329 <| .nil 2330,
    by decide +kernel⟩

noncomputable def list236 : List Wide := [Page236.cells2360,Page236.cells2361,Page236.cells2362,Page236.cells2363,Page236.cells2364,Page236.cells2365,Page236.cells2366,Page236.cells2367,Page236.cells2368,Page236.cells2369]

noncomputable def total236 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 84552778662)),(.ofNat (nat_lit 84552810676)),true⟩,⟨(.ofNat (nat_lit 208364070669)),(.ofNat (nat_lit 208364102681)),true⟩,⟨(.ofNat (nat_lit 429556313019561)),(.ofNat (nat_lit 429556313051572)),true⟩,⟨(.ofNat (nat_lit 158788588110019)),(.ofNat (nat_lit 158788588142032)),true⟩,⟨(.ofNat (nat_lit 34971532319344)),(.ofNat (nat_lit 34971532351357)),true⟩,⟨(.ofNat (nat_lit 62108294711595)),(.ofNat (nat_lit 62108294743608)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4040886135683406)),(.ofNat (nat_lit 4040886138205866)),true⟩,⟨(.ofNat (nat_lit 1491470819953154)),(.ofNat (nat_lit 1491470821057774)),true⟩,⟨(.ofNat (nat_lit 329954988157835)),(.ofNat (nat_lit 329954988458506)),true⟩,⟨(.ofNat (nat_lit 569850788393353)),(.ofNat (nat_lit 569850788857534)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4190572334)),(.ofNat (nat_lit 4190604346)),true⟩,⟨(.ofNat (nat_lit 9402361679)),(.ofNat (nat_lit 9402393689)),true⟩,⟨(.ofNat (nat_lit 5692631221941)),(.ofNat (nat_lit 5692631253952)),true⟩,⟨(.ofNat (nat_lit 2695827539257)),(.ofNat (nat_lit 2695827571267)),true⟩,⟨(.ofNat (nat_lit 616308870386)),(.ofNat (nat_lit 616308902398)),true⟩,⟨(.ofNat (nat_lit 1219417575746)),(.ofNat (nat_lit 1219417607757)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 51563602437539)),(.ofNat (nat_lit 51563602496353)),true⟩,⟨(.ofNat (nat_lit 23115041309999)),(.ofNat (nat_lit 23115041354408)),true⟩,⟨(.ofNat (nat_lit 5154321856495)),(.ofNat (nat_lit 5154321891288)),true⟩,⟨(.ofNat (nat_lit 9863772279404)),(.ofNat (nat_lit 9863772316768)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 232768906902247446344)),(.ofNat (nat_lit 232768906902247449064)),true⟩⟩

theorem page236 : Span 2360 2370 list236 total236 :=
  ⟨.link (by decide +kernel) Page236.sums2360 <|
    .link (by decide +kernel) Page236.sums2361 <|
    .link (by decide +kernel) Page236.sums2362 <|
    .link (by decide +kernel) Page236.sums2363 <|
    .link (by decide +kernel) Page236.sums2364 <|
    .link (by decide +kernel) Page236.sums2365 <|
    .link (by decide +kernel) Page236.sums2366 <|
    .link (by decide +kernel) Page236.sums2367 <|
    .link (by decide +kernel) Page236.sums2368 <|
    .link (by decide +kernel) Page236.sums2369 <| .nil 2370,
    by decide +kernel⟩

noncomputable def list240 : List Wide := [Page240.cells2400,Page240.cells2401,Page240.cells2402,Page240.cells2403,Page240.cells2404,Page240.cells2405,Page240.cells2406,Page240.cells2407,Page240.cells2408,Page240.cells2409]

noncomputable def total240 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 71487674337)),(.ofNat (nat_lit 71487706348)),true⟩,⟨(.ofNat (nat_lit 170373531209)),(.ofNat (nat_lit 170373563222)),true⟩,⟨(.ofNat (nat_lit 214343801554514)),(.ofNat (nat_lit 214343801586527)),true⟩,⟨(.ofNat (nat_lit 77047968107364)),(.ofNat (nat_lit 77047968139377)),true⟩,⟨(.ofNat (nat_lit 17636505180783)),(.ofNat (nat_lit 17636505212797)),true⟩,⟨(.ofNat (nat_lit 29603049884472)),(.ofNat (nat_lit 29603049916484)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1511682434610469)),(.ofNat (nat_lit 1511682435455003)),true⟩,⟨(.ofNat (nat_lit 554194034136970)),(.ofNat (nat_lit 554194034543487)),true⟩,⟨(.ofNat (nat_lit 127509274174104)),(.ofNat (nat_lit 127509274305553)),true⟩,⟨(.ofNat (nat_lit 211565669588082)),(.ofNat (nat_lit 211565669775065)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21013956)),(.ofNat (nat_lit 21045966)),true⟩,⟨(.ofNat (nat_lit 47833120)),(.ofNat (nat_lit 47865130)),true⟩,⟨(.ofNat (nat_lit 29644536352)),(.ofNat (nat_lit 29644568362)),true⟩,⟨(.ofNat (nat_lit 12662372356)),(.ofNat (nat_lit 12662404366)),true⟩,⟨(.ofNat (nat_lit 3384243787)),(.ofNat (nat_lit 3384275797)),true⟩,⟨(.ofNat (nat_lit 5740332663)),(.ofNat (nat_lit 5740364673)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 260906636864)),(.ofNat (nat_lit 260906668990)),true⟩,⟨(.ofNat (nat_lit 106143841031)),(.ofNat (nat_lit 106143873090)),true⟩,⟨(.ofNat (nat_lit 27687612675)),(.ofNat (nat_lit 27687644698)),true⟩,⟨(.ofNat (nat_lit 45450810567)),(.ofNat (nat_lit 45450842599)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 282294627110760835418)),(.ofNat (nat_lit 282294627110760838140)),true⟩⟩

theorem page240 : Span 2400 2410 list240 total240 :=
  ⟨.link (by decide +kernel) Page240.sums2400 <|
    .link (by decide +kernel) Page240.sums2401 <|
    .link (by decide +kernel) Page240.sums2402 <|
    .link (by decide +kernel) Page240.sums2403 <|
    .link (by decide +kernel) Page240.sums2404 <|
    .link (by decide +kernel) Page240.sums2405 <|
    .link (by decide +kernel) Page240.sums2406 <|
    .link (by decide +kernel) Page240.sums2407 <|
    .link (by decide +kernel) Page240.sums2408 <|
    .link (by decide +kernel) Page240.sums2409 <| .nil 2410,
    by decide +kernel⟩

noncomputable def list244 : List Wide := [Page244.cells2440,Page244.cells2441,Page244.cells2442,Page244.cells2443,Page244.cells2444,Page244.cells2445,Page244.cells2446,Page244.cells2447,Page244.cells2448,Page244.cells2449]

noncomputable def total244 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 85396845745)),(.ofNat (nat_lit 85396877760)),true⟩,⟨(.ofNat (nat_lit 202786751899)),(.ofNat (nat_lit 202786783912)),true⟩,⟨(.ofNat (nat_lit 276227781973204)),(.ofNat (nat_lit 276227782005216)),true⟩,⟨(.ofNat (nat_lit 98803929661454)),(.ofNat (nat_lit 98803929693466)),true⟩,⟨(.ofNat (nat_lit 22645106906501)),(.ofNat (nat_lit 22645106938517)),true⟩,⟨(.ofNat (nat_lit 37540907387879)),(.ofNat (nat_lit 37540907419892)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1943718169609255)),(.ofNat (nat_lit 1943718170700685)),true⟩,⟨(.ofNat (nat_lit 710382610214806)),(.ofNat (nat_lit 710382610732143)),true⟩,⟨(.ofNat (nat_lit 163478099874916)),(.ofNat (nat_lit 163478100035403)),true⟩,⟨(.ofNat (nat_lit 269189191803058)),(.ofNat (nat_lit 269189192034782)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 550556788)),(.ofNat (nat_lit 550588798)),true⟩,⟨(.ofNat (nat_lit 1233737154)),(.ofNat (nat_lit 1233769165)),true⟩,⟨(.ofNat (nat_lit 796748338186)),(.ofNat (nat_lit 796748370196)),true⟩,⟨(.ofNat (nat_lit 347721726439)),(.ofNat (nat_lit 347721758449)),true⟩,⟨(.ofNat (nat_lit 92207033581)),(.ofNat (nat_lit 92207065591)),true⟩,⟨(.ofNat (nat_lit 154235605936)),(.ofNat (nat_lit 154235637946)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7143762959752)),(.ofNat (nat_lit 7143762995300)),true⟩,⟨(.ofNat (nat_lit 2961255272441)),(.ofNat (nat_lit 2961255305973)),true⟩,⟨(.ofNat (nat_lit 765885388427)),(.ofNat (nat_lit 765885420838)),true⟩,⟨(.ofNat (nat_lit 1239340034362)),(.ofNat (nat_lit 1239340067026)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 330221502996522572528)),(.ofNat (nat_lit 330221502996522575249)),true⟩⟩

theorem page244 : Span 2440 2450 list244 total244 :=
  ⟨.link (by decide +kernel) Page244.sums2440 <|
    .link (by decide +kernel) Page244.sums2441 <|
    .link (by decide +kernel) Page244.sums2442 <|
    .link (by decide +kernel) Page244.sums2443 <|
    .link (by decide +kernel) Page244.sums2444 <|
    .link (by decide +kernel) Page244.sums2445 <|
    .link (by decide +kernel) Page244.sums2446 <|
    .link (by decide +kernel) Page244.sums2447 <|
    .link (by decide +kernel) Page244.sums2448 <|
    .link (by decide +kernel) Page244.sums2449 <| .nil 2450,
    by decide +kernel⟩

noncomputable def list248 : List Wide := [Page248.cells2480,Page248.cells2481,Page248.cells2482,Page248.cells2483,Page248.cells2484,Page248.cells2485,Page248.cells2486,Page248.cells2487,Page248.cells2488,Page248.cells2489]

noncomputable def total248 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 87230400254)),(.ofNat (nat_lit 87230432266)),true⟩,⟨(.ofNat (nat_lit 207424944606)),(.ofNat (nat_lit 207424976620)),true⟩,⟨(.ofNat (nat_lit 297343675172039)),(.ofNat (nat_lit 297343675204052)),true⟩,⟨(.ofNat (nat_lit 105563489366399)),(.ofNat (nat_lit 105563489398412)),true⟩,⟨(.ofNat (nat_lit 24331970009206)),(.ofNat (nat_lit 24331970041222)),true⟩,⟨(.ofNat (nat_lit 39702561343784)),(.ofNat (nat_lit 39702561375797)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2025816220417866)),(.ofNat (nat_lit 2025816221521872)),true⟩,⟨(.ofNat (nat_lit 737038814240973)),(.ofNat (nat_lit 737038814769899)),true⟩,⟨(.ofNat (nat_lit 170787585998519)),(.ofNat (nat_lit 170787586163533)),true⟩,⟨(.ofNat (nat_lit 277551901638972)),(.ofNat (nat_lit 277551901876013)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 280333144)),(.ofNat (nat_lit 280365154)),true⟩,⟨(.ofNat (nat_lit 627550834)),(.ofNat (nat_lit 627582844)),true⟩,⟨(.ofNat (nat_lit 341684832342)),(.ofNat (nat_lit 341684864352)),true⟩,⟨(.ofNat (nat_lit 140896587222)),(.ofNat (nat_lit 140896619232)),true⟩,⟨(.ofNat (nat_lit 38960931912)),(.ofNat (nat_lit 38960963922)),true⟩,⟨(.ofNat (nat_lit 61473060288)),(.ofNat (nat_lit 61473092298)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2816215452180)),(.ofNat (nat_lit 2816215485419)),true⟩,⟨(.ofNat (nat_lit 1105824418729)),(.ofNat (nat_lit 1105824451243)),true⟩,⟨(.ofNat (nat_lit 297007825476)),(.ofNat (nat_lit 297007857624)),true⟩,⟨(.ofNat (nat_lit 454199263003)),(.ofNat (nat_lit 454199295227)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 322726463823950507098)),(.ofNat (nat_lit 322726463823950509819)),true⟩⟩

theorem page248 : Span 2480 2490 list248 total248 :=
  ⟨.link (by decide +kernel) Page248.sums2480 <|
    .link (by decide +kernel) Page248.sums2481 <|
    .link (by decide +kernel) Page248.sums2482 <|
    .link (by decide +kernel) Page248.sums2483 <|
    .link (by decide +kernel) Page248.sums2484 <|
    .link (by decide +kernel) Page248.sums2485 <|
    .link (by decide +kernel) Page248.sums2486 <|
    .link (by decide +kernel) Page248.sums2487 <|
    .link (by decide +kernel) Page248.sums2488 <|
    .link (by decide +kernel) Page248.sums2489 <| .nil 2490,
    by decide +kernel⟩

noncomputable def list252 : List Wide := [Page252.cells2520,Page252.cells2521,Page252.cells2522,Page252.cells2523,Page252.cells2524,Page252.cells2525,Page252.cells2526,Page252.cells2527,Page252.cells2528,Page252.cells2529]

noncomputable def total252 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 176353193130)),(.ofNat (nat_lit 176353225143)),true⟩,⟨(.ofNat (nat_lit 417884732386)),(.ofNat (nat_lit 417884764401)),true⟩,⟨(.ofNat (nat_lit 796235837716852)),(.ofNat (nat_lit 796235837748867)),true⟩,⟨(.ofNat (nat_lit 279454903206084)),(.ofNat (nat_lit 279454903238099)),true⟩,⟨(.ofNat (nat_lit 64439971873027)),(.ofNat (nat_lit 64439971905042)),true⟩,⟨(.ofNat (nat_lit 102558485761896)),(.ofNat (nat_lit 102558485793910)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5151093379945238)),(.ofNat (nat_lit 5151093382638484)),true⟩,⟨(.ofNat (nat_lit 1863233770984577)),(.ofNat (nat_lit 1863233772264336)),true⟩,⟨(.ofNat (nat_lit 433225589405471)),(.ofNat (nat_lit 433225589774231)),true⟩,⟨(.ofNat (nat_lit 691639803717743)),(.ofNat (nat_lit 691639804263649)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 670401858)),(.ofNat (nat_lit 670433868)),true⟩,⟨(.ofNat (nat_lit 1501162962)),(.ofNat (nat_lit 1501194973)),true⟩,⟨(.ofNat (nat_lit 857828217650)),(.ofNat (nat_lit 857828249660)),true⟩,⟨(.ofNat (nat_lit 335988294636)),(.ofNat (nat_lit 335988326646)),true⟩,⟨(.ofNat (nat_lit 94945031388)),(.ofNat (nat_lit 94945063398)),true⟩,⟨(.ofNat (nat_lit 138553722502)),(.ofNat (nat_lit 138553754512)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6638341697197)),(.ofNat (nat_lit 6638341731793)),true⟩,⟨(.ofNat (nat_lit 2490236407312)),(.ofNat (nat_lit 2490236440335)),true⟩,⟨(.ofNat (nat_lit 681023258786)),(.ofNat (nat_lit 681023291081)),true⟩,⟨(.ofNat (nat_lit 969823905119)),(.ofNat (nat_lit 969823937540)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 451309571056839503891)),(.ofNat (nat_lit 451309571056839506611)),true⟩⟩

theorem page252 : Span 2520 2530 list252 total252 :=
  ⟨.link (by decide +kernel) Page252.sums2520 <|
    .link (by decide +kernel) Page252.sums2521 <|
    .link (by decide +kernel) Page252.sums2522 <|
    .link (by decide +kernel) Page252.sums2523 <|
    .link (by decide +kernel) Page252.sums2524 <|
    .link (by decide +kernel) Page252.sums2525 <|
    .link (by decide +kernel) Page252.sums2526 <|
    .link (by decide +kernel) Page252.sums2527 <|
    .link (by decide +kernel) Page252.sums2528 <|
    .link (by decide +kernel) Page252.sums2529 <| .nil 2530,
    by decide +kernel⟩

noncomputable def list256 : List Wide := [Page256.cells2560,Page256.cells2561,Page256.cells2562,Page256.cells2563,Page256.cells2564,Page256.cells2565,Page256.cells2566,Page256.cells2567,Page256.cells2568,Page256.cells2569]

noncomputable def total256 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 94424973456)),(.ofNat (nat_lit 94425005469)),true⟩,⟨(.ofNat (nat_lit 233522174666)),(.ofNat (nat_lit 233522206680)),true⟩,⟨(.ofNat (nat_lit 551854049582959)),(.ofNat (nat_lit 551854049614970)),true⟩,⟨(.ofNat (nat_lit 203092454368780)),(.ofNat (nat_lit 203092454400792)),true⟩,⟨(.ofNat (nat_lit 45000974832619)),(.ofNat (nat_lit 45000974864632)),true⟩,⟨(.ofNat (nat_lit 78530206862393)),(.ofNat (nat_lit 78530206894403)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5244928076752375)),(.ofNat (nat_lit 5244928080041228)),true⟩,⟨(.ofNat (nat_lit 1928144145213503)),(.ofNat (nat_lit 1928144146640246)),true⟩,⟨(.ofNat (nat_lit 428028293694522)),(.ofNat (nat_lit 428028294075773)),true⟩,⟨(.ofNat (nat_lit 730441472649829)),(.ofNat (nat_lit 730441473240154)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7310234432)),(.ofNat (nat_lit 7310266442)),true⟩,⟨(.ofNat (nat_lit 16427685962)),(.ofNat (nat_lit 16427717974)),true⟩,⟨(.ofNat (nat_lit 10896402243252)),(.ofNat (nat_lit 10896402275263)),true⟩,⟨(.ofNat (nat_lit 5016697412377)),(.ofNat (nat_lit 5016697444387)),true⟩,⟨(.ofNat (nat_lit 1178670086143)),(.ofNat (nat_lit 1178670118155)),true⟩,⟨(.ofNat (nat_lit 2166330017614)),(.ofNat (nat_lit 2166330049625)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 97443934387314)),(.ofNat (nat_lit 97443934469960)),true⟩,⟨(.ofNat (nat_lit 42439025428075)),(.ofNat (nat_lit 42439025482692)),true⟩,⟨(.ofNat (nat_lit 9691967805220)),(.ofNat (nat_lit 9691967842404)),true⟩,⟨(.ofNat (nat_lit 17235380115572)),(.ofNat (nat_lit 17235380156798)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 214804481152278245977)),(.ofNat (nat_lit 214804481152278248698)),true⟩⟩

theorem page256 : Span 2560 2570 list256 total256 :=
  ⟨.link (by decide +kernel) Page256.sums2560 <|
    .link (by decide +kernel) Page256.sums2561 <|
    .link (by decide +kernel) Page256.sums2562 <|
    .link (by decide +kernel) Page256.sums2563 <|
    .link (by decide +kernel) Page256.sums2564 <|
    .link (by decide +kernel) Page256.sums2565 <|
    .link (by decide +kernel) Page256.sums2566 <|
    .link (by decide +kernel) Page256.sums2567 <|
    .link (by decide +kernel) Page256.sums2568 <|
    .link (by decide +kernel) Page256.sums2569 <| .nil 2570,
    by decide +kernel⟩

noncomputable def list260 : List Wide := [Page260.cells2600,Page260.cells2601,Page260.cells2602,Page260.cells2603,Page260.cells2604,Page260.cells2605,Page260.cells2606,Page260.cells2607,Page260.cells2608,Page260.cells2609]

noncomputable def total260 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 80054376805)),(.ofNat (nat_lit 80054408816)),true⟩,⟨(.ofNat (nat_lit 200010296599)),(.ofNat (nat_lit 200010328611)),true⟩,⟨(.ofNat (nat_lit 569804886828261)),(.ofNat (nat_lit 569804886860272)),true⟩,⟨(.ofNat (nat_lit 209653527352108)),(.ofNat (nat_lit 209653527384119)),true⟩,⟨(.ofNat (nat_lit 45369191211148)),(.ofNat (nat_lit 45369191243159)),true⟩,⟨(.ofNat (nat_lit 80810641373236)),(.ofNat (nat_lit 80810641405248)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5891655017185010)),(.ofNat (nat_lit 5891655021112837)),true⟩,⟨(.ofNat (nat_lit 2158489147760046)),(.ofNat (nat_lit 2158489149423910)),true⟩,⟨(.ofNat (nat_lit 470139125244403)),(.ofNat (nat_lit 470139125675465)),true⟩,⟨(.ofNat (nat_lit 813783401516990)),(.ofNat (nat_lit 813783402194835)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11363175700)),(.ofNat (nat_lit 11363207711)),true⟩,⟨(.ofNat (nat_lit 25469719290)),(.ofNat (nat_lit 25469751303)),true⟩,⟨(.ofNat (nat_lit 17518723818299)),(.ofNat (nat_lit 17518723850309)),true⟩,⟨(.ofNat (nat_lit 8110032777169)),(.ofNat (nat_lit 8110032809179)),true⟩,⟨(.ofNat (nat_lit 1678116749719)),(.ofNat (nat_lit 1678116781731)),true⟩,⟨(.ofNat (nat_lit 3412134101529)),(.ofNat (nat_lit 3412134133540)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 159701882760695)),(.ofNat (nat_lit 159701882901263)),true⟩,⟨(.ofNat (nat_lit 69832877996477)),(.ofNat (nat_lit 69832878076424)),true⟩,⟨(.ofNat (nat_lit 13893689967180)),(.ofNat (nat_lit 13893690008646)),true⟩,⟨(.ofNat (nat_lit 27528654488387)),(.ofNat (nat_lit 27528654539107)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 170391873336658764618)),(.ofNat (nat_lit 170391873336658767339)),true⟩⟩

theorem page260 : Span 2600 2610 list260 total260 :=
  ⟨.link (by decide +kernel) Page260.sums2600 <|
    .link (by decide +kernel) Page260.sums2601 <|
    .link (by decide +kernel) Page260.sums2602 <|
    .link (by decide +kernel) Page260.sums2603 <|
    .link (by decide +kernel) Page260.sums2604 <|
    .link (by decide +kernel) Page260.sums2605 <|
    .link (by decide +kernel) Page260.sums2606 <|
    .link (by decide +kernel) Page260.sums2607 <|
    .link (by decide +kernel) Page260.sums2608 <|
    .link (by decide +kernel) Page260.sums2609 <| .nil 2610,
    by decide +kernel⟩

noncomputable def list264 : List Wide := [Page264.cells2640,Page264.cells2641,Page264.cells2642,Page264.cells2643,Page264.cells2644,Page264.cells2645,Page264.cells2646,Page264.cells2647,Page264.cells2648,Page264.cells2649]

noncomputable def total264 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 43765542466)),(.ofNat (nat_lit 43765574476)),true⟩,⟨(.ofNat (nat_lit 109016721875)),(.ofNat (nat_lit 109016753887)),true⟩,⟨(.ofNat (nat_lit 245643052416181)),(.ofNat (nat_lit 245643052448192)),true⟩,⟨(.ofNat (nat_lit 90322433216906)),(.ofNat (nat_lit 90322433248917)),true⟩,⟨(.ofNat (nat_lit 19384827729654)),(.ofNat (nat_lit 19384827761666)),true⟩,⟨(.ofNat (nat_lit 34993911114950)),(.ofNat (nat_lit 34993911146962)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2292110982078829)),(.ofNat (nat_lit 2292110983555252)),true⟩,⟨(.ofNat (nat_lit 844444069669921)),(.ofNat (nat_lit 844444070323886)),true⟩,⟨(.ofNat (nat_lit 183194068043351)),(.ofNat (nat_lit 183194068229350)),true⟩,⟨(.ofNat (nat_lit 321057071048539)),(.ofNat (nat_lit 321057071330547)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3696653230)),(.ofNat (nat_lit 3696685240)),true⟩,⟨(.ofNat (nat_lit 8261134682)),(.ofNat (nat_lit 8261166692)),true⟩,⟨(.ofNat (nat_lit 3963311169625)),(.ofNat (nat_lit 3963311201635)),true⟩,⟨(.ofNat (nat_lit 1803542673299)),(.ofNat (nat_lit 1803542705309)),true⟩,⟨(.ofNat (nat_lit 353575203280)),(.ofNat (nat_lit 353575235291)),true⟩,⟨(.ofNat (nat_lit 792622983912)),(.ofNat (nat_lit 792623015922)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 33692877057582)),(.ofNat (nat_lit 33692877116349)),true⟩,⟨(.ofNat (nat_lit 14412904206872)),(.ofNat (nat_lit 14412904250286)),true⟩,⟨(.ofNat (nat_lit 2692511417686)),(.ofNat (nat_lit 2692511451802)),true⟩,⟨(.ofNat (nat_lit 5899785515573)),(.ofNat (nat_lit 5899785552217)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 120734154587113108756)),(.ofNat (nat_lit 120734154587113111476)),true⟩⟩

theorem page264 : Span 2640 2650 list264 total264 :=
  ⟨.link (by decide +kernel) Page264.sums2640 <|
    .link (by decide +kernel) Page264.sums2641 <|
    .link (by decide +kernel) Page264.sums2642 <|
    .link (by decide +kernel) Page264.sums2643 <|
    .link (by decide +kernel) Page264.sums2644 <|
    .link (by decide +kernel) Page264.sums2645 <|
    .link (by decide +kernel) Page264.sums2646 <|
    .link (by decide +kernel) Page264.sums2647 <|
    .link (by decide +kernel) Page264.sums2648 <|
    .link (by decide +kernel) Page264.sums2649 <| .nil 2650,
    by decide +kernel⟩

noncomputable def list268 : List Wide := [Page268.cells2680,Page268.cells2681,Page268.cells2682,Page268.cells2683,Page268.cells2684,Page268.cells2685,Page268.cells2686,Page268.cells2687,Page268.cells2688,Page268.cells2689]

noncomputable def total268 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 55324754716)),(.ofNat (nat_lit 55324786727)),true⟩,⟨(.ofNat (nat_lit 139226659448)),(.ofNat (nat_lit 139226691459)),true⟩,⟨(.ofNat (nat_lit 469376497623998)),(.ofNat (nat_lit 469376497656009)),true⟩,⟨(.ofNat (nat_lit 171260000961543)),(.ofNat (nat_lit 171260000993554)),true⟩,⟨(.ofNat (nat_lit 36874430798211)),(.ofNat (nat_lit 36874430830222)),true⟩,⟨(.ofNat (nat_lit 65407992484217)),(.ofNat (nat_lit 65407992516227)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4930623369424428)),(.ofNat (nat_lit 4930623372760635)),true⟩,⟨(.ofNat (nat_lit 1796738747449767)),(.ofNat (nat_lit 1796738748857971)),true⟩,⟨(.ofNat (nat_lit 389699263026611)),(.ofNat (nat_lit 389699263393581)),true⟩,⟨(.ofNat (nat_lit 673747290618641)),(.ofNat (nat_lit 673747291193232)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12523035093)),(.ofNat (nat_lit 12523067103)),true⟩,⟨(.ofNat (nat_lit 28003895500)),(.ofNat (nat_lit 28003927511)),true⟩,⟨(.ofNat (nat_lit 19143247823211)),(.ofNat (nat_lit 19143247855222)),true⟩,⟨(.ofNat (nat_lit 8401312498105)),(.ofNat (nat_lit 8401312530116)),true⟩,⟨(.ofNat (nat_lit 1703066108213)),(.ofNat (nat_lit 1703066140225)),true⟩,⟨(.ofNat (nat_lit 3455375135311)),(.ofNat (nat_lit 3455375167323)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 171363261939392)),(.ofNat (nat_lit 171363262117985)),true⟩,⟨(.ofNat (nat_lit 70867280608978)),(.ofNat (nat_lit 70867280701167)),true⟩,⟨(.ofNat (nat_lit 13616348436087)),(.ofNat (nat_lit 13616348479480)),true⟩,⟨(.ofNat (nat_lit 27187800620948)),(.ofNat (nat_lit 27187800675685)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 114738648416055016467)),(.ofNat (nat_lit 114738648416055019187)),true⟩⟩

theorem page268 : Span 2680 2690 list268 total268 :=
  ⟨.link (by decide +kernel) Page268.sums2680 <|
    .link (by decide +kernel) Page268.sums2681 <|
    .link (by decide +kernel) Page268.sums2682 <|
    .link (by decide +kernel) Page268.sums2683 <|
    .link (by decide +kernel) Page268.sums2684 <|
    .link (by decide +kernel) Page268.sums2685 <|
    .link (by decide +kernel) Page268.sums2686 <|
    .link (by decide +kernel) Page268.sums2687 <|
    .link (by decide +kernel) Page268.sums2688 <|
    .link (by decide +kernel) Page268.sums2689 <| .nil 2690,
    by decide +kernel⟩

noncomputable def list272 : List Wide := [Page272.cells2720,Page272.cells2721,Page272.cells2722,Page272.cells2723,Page272.cells2724,Page272.cells2725,Page272.cells2726,Page272.cells2727,Page272.cells2728,Page272.cells2729]

noncomputable def total272 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 46045576573)),(.ofNat (nat_lit 46045608584)),true⟩,⟨(.ofNat (nat_lit 115522796225)),(.ofNat (nat_lit 115522828235)),true⟩,⟨(.ofNat (nat_lit 331849487520764)),(.ofNat (nat_lit 331849487552774)),true⟩,⟨(.ofNat (nat_lit 121188732869424)),(.ofNat (nat_lit 121188732901434)),true⟩,⟨(.ofNat (nat_lit 26019134011438)),(.ofNat (nat_lit 26019134043449)),true⟩,⟨(.ofNat (nat_lit 46218592780924)),(.ofNat (nat_lit 46218592812935)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3214827716981139)),(.ofNat (nat_lit 3214827719098338)),true⟩,⟨(.ofNat (nat_lit 1175521615160994)),(.ofNat (nat_lit 1175521616075446)),true⟩,⟨(.ofNat (nat_lit 254730381301709)),(.ofNat (nat_lit 254730381550550)),true⟩,⟨(.ofNat (nat_lit 441270777956457)),(.ofNat (nat_lit 441270778338081)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8544928791)),(.ofNat (nat_lit 8544960801)),true⟩,⟨(.ofNat (nat_lit 19137969919)),(.ofNat (nat_lit 19138001931)),true⟩,⟨(.ofNat (nat_lit 11980969704106)),(.ofNat (nat_lit 11980969736118)),true⟩,⟨(.ofNat (nat_lit 5026082140860)),(.ofNat (nat_lit 5026082172871)),true⟩,⟨(.ofNat (nat_lit 1012975985247)),(.ofNat (nat_lit 1012976017257)),true⟩,⟨(.ofNat (nat_lit 1985736624268)),(.ofNat (nat_lit 1985736656279)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 101312563735434)),(.ofNat (nat_lit 101312563850315)),true⟩,⟨(.ofNat (nat_lit 39975467780788)),(.ofNat (nat_lit 39975467844962)),true⟩,⟨(.ofNat (nat_lit 7566462923055)),(.ofNat (nat_lit 7566462960984)),true⟩,⟨(.ofNat (nat_lit 14624623572530)),(.ofNat (nat_lit 14624623615979)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 104583257424746223805)),(.ofNat (nat_lit 104583257424746226527)),true⟩⟩

theorem page272 : Span 2720 2730 list272 total272 :=
  ⟨.link (by decide +kernel) Page272.sums2720 <|
    .link (by decide +kernel) Page272.sums2721 <|
    .link (by decide +kernel) Page272.sums2722 <|
    .link (by decide +kernel) Page272.sums2723 <|
    .link (by decide +kernel) Page272.sums2724 <|
    .link (by decide +kernel) Page272.sums2725 <|
    .link (by decide +kernel) Page272.sums2726 <|
    .link (by decide +kernel) Page272.sums2727 <|
    .link (by decide +kernel) Page272.sums2728 <|
    .link (by decide +kernel) Page272.sums2729 <| .nil 2730,
    by decide +kernel⟩

noncomputable def list276 : List Wide := [Page276.cells2760,Page276.cells2761,Page276.cells2762,Page276.cells2763,Page276.cells2764,Page276.cells2765,Page276.cells2766,Page276.cells2767,Page276.cells2768,Page276.cells2769]

noncomputable def total276 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 47086726180)),(.ofNat (nat_lit 47086758190)),true⟩,⟨(.ofNat (nat_lit 118657283403)),(.ofNat (nat_lit 118657315414)),true⟩,⟨(.ofNat (nat_lit 423448138961132)),(.ofNat (nat_lit 423448138993143)),true⟩,⟨(.ofNat (nat_lit 154155681593987)),(.ofNat (nat_lit 154155681626000)),true⟩,⟨(.ofNat (nat_lit 33057376542455)),(.ofNat (nat_lit 33057376574466)),true⟩,⟨(.ofNat (nat_lit 58284428601326)),(.ofNat (nat_lit 58284428633336)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4234026166114980)),(.ofNat (nat_lit 4234026168962570)),true⟩,⟨(.ofNat (nat_lit 1542154276580636)),(.ofNat (nat_lit 1542154277790335)),true⟩,⟨(.ofNat (nat_lit 333625681940283)),(.ofNat (nat_lit 333625682259670)),true⟩,⟨(.ofNat (nat_lit 575104094860238)),(.ofNat (nat_lit 575104095355032)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12605780606)),(.ofNat (nat_lit 12605812617)),true⟩,⟨(.ofNat (nat_lit 28295865804)),(.ofNat (nat_lit 28295897816)),true⟩,⟨(.ofNat (nat_lit 21681345980045)),(.ofNat (nat_lit 21681346012055)),true⟩,⟨(.ofNat (nat_lit 8821523439333)),(.ofNat (nat_lit 8821523471345)),true⟩,⟨(.ofNat (nat_lit 1765892921959)),(.ofNat (nat_lit 1765892953971)),true⟩,⟨(.ofNat (nat_lit 3290251362104)),(.ofNat (nat_lit 3290251394115)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 182509115042305)),(.ofNat (nat_lit 182509115225647)),true⟩,⟨(.ofNat (nat_lit 70043179838132)),(.ofNat (nat_lit 70043179927207)),true⟩,⟨(.ofNat (nat_lit 13080500278749)),(.ofNat (nat_lit 13080500321021)),true⟩,⟨(.ofNat (nat_lit 24263545832822)),(.ofNat (nat_lit 24263545883947)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 89642342377815364198)),(.ofNat (nat_lit 89642342377815366919)),true⟩⟩

theorem page276 : Span 2760 2770 list276 total276 :=
  ⟨.link (by decide +kernel) Page276.sums2760 <|
    .link (by decide +kernel) Page276.sums2761 <|
    .link (by decide +kernel) Page276.sums2762 <|
    .link (by decide +kernel) Page276.sums2763 <|
    .link (by decide +kernel) Page276.sums2764 <|
    .link (by decide +kernel) Page276.sums2765 <|
    .link (by decide +kernel) Page276.sums2766 <|
    .link (by decide +kernel) Page276.sums2767 <|
    .link (by decide +kernel) Page276.sums2768 <|
    .link (by decide +kernel) Page276.sums2769 <| .nil 2770,
    by decide +kernel⟩

noncomputable def list280 : List Wide := [Page280.cells2800,Page280.cells2801,Page280.cells2802,Page280.cells2803,Page280.cells2804,Page280.cells2805,Page280.cells2806,Page280.cells2807,Page280.cells2808,Page280.cells2809]

noncomputable def total280 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 51075520265)),(.ofNat (nat_lit 51075552277)),true⟩,⟨(.ofNat (nat_lit 129408847109)),(.ofNat (nat_lit 129408879120)),true⟩,⟨(.ofNat (nat_lit 516169304288704)),(.ofNat (nat_lit 516169304320714)),true⟩,⟨(.ofNat (nat_lit 184509521235215)),(.ofNat (nat_lit 184509521267227)),true⟩,⟨(.ofNat (nat_lit 40570549916290)),(.ofNat (nat_lit 40570549948302)),true⟩,⟨(.ofNat (nat_lit 69683125401993)),(.ofNat (nat_lit 69683125434003)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5443178868614140)),(.ofNat (nat_lit 5443178872305846)),true⟩,⟨(.ofNat (nat_lit 1957343400978449)),(.ofNat (nat_lit 1957343402520107)),true⟩,⟨(.ofNat (nat_lit 431020757471801)),(.ofNat (nat_lit 431020757875325)),true⟩,⟨(.ofNat (nat_lit 729667919469229)),(.ofNat (nat_lit 729667920095801)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17660761717)),(.ofNat (nat_lit 17660793728)),true⟩,⟨(.ofNat (nat_lit 39382750510)),(.ofNat (nat_lit 39382782521)),true⟩,⟨(.ofNat (nat_lit 24350833089864)),(.ofNat (nat_lit 24350833121875)),true⟩,⟨(.ofNat (nat_lit 9234480327494)),(.ofNat (nat_lit 9234480359505)),true⟩,⟨(.ofNat (nat_lit 2269799376583)),(.ofNat (nat_lit 2269799408597)),true⟩,⟨(.ofNat (nat_lit 3883686924545)),(.ofNat (nat_lit 3883686956557)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 209268591411905)),(.ofNat (nat_lit 209268591644658)),true⟩,⟨(.ofNat (nat_lit 74017611496313)),(.ofNat (nat_lit 74017611597125)),true⟩,⟨(.ofNat (nat_lit 17389156902812)),(.ofNat (nat_lit 17389156950742)),true⟩,⟨(.ofNat (nat_lit 28864334842587)),(.ofNat (nat_lit 28864334901133)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 93145318003888300342)),(.ofNat (nat_lit 93145318003888303063)),true⟩⟩

theorem page280 : Span 2800 2810 list280 total280 :=
  ⟨.link (by decide +kernel) Page280.sums2800 <|
    .link (by decide +kernel) Page280.sums2801 <|
    .link (by decide +kernel) Page280.sums2802 <|
    .link (by decide +kernel) Page280.sums2803 <|
    .link (by decide +kernel) Page280.sums2804 <|
    .link (by decide +kernel) Page280.sums2805 <|
    .link (by decide +kernel) Page280.sums2806 <|
    .link (by decide +kernel) Page280.sums2807 <|
    .link (by decide +kernel) Page280.sums2808 <|
    .link (by decide +kernel) Page280.sums2809 <| .nil 2810,
    by decide +kernel⟩

noncomputable def list284 : List Wide := [Page284.cells2840,Page284.cells2841,Page284.cells2842,Page284.cells2843,Page284.cells2844,Page284.cells2845,Page284.cells2846,Page284.cells2847,Page284.cells2848,Page284.cells2849]

noncomputable def total284 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 43709980779)),(.ofNat (nat_lit 43710012789)),true⟩,⟨(.ofNat (nat_lit 109840342475)),(.ofNat (nat_lit 109840374486)),true⟩,⟨(.ofNat (nat_lit 444132408895854)),(.ofNat (nat_lit 444132408927864)),true⟩,⟨(.ofNat (nat_lit 157647731237537)),(.ofNat (nat_lit 157647731269549)),true⟩,⟨(.ofNat (nat_lit 34973650023028)),(.ofNat (nat_lit 34973650055040)),true⟩,⟨(.ofNat (nat_lit 58803078030761)),(.ofNat (nat_lit 58803078062772)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4348686923235814)),(.ofNat (nat_lit 4348686926072962)),true⟩,⟨(.ofNat (nat_lit 1561221846264019)),(.ofNat (nat_lit 1561221847470518)),true⟩,⟨(.ofNat (nat_lit 346570971278116)),(.ofNat (nat_lit 346570971603885)),true⟩,⟨(.ofNat (nat_lit 579014225080907)),(.ofNat (nat_lit 579014225577136)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14676235617)),(.ofNat (nat_lit 14676267628)),true⟩,⟨(.ofNat (nat_lit 32729924449)),(.ofNat (nat_lit 32729956460)),true⟩,⟨(.ofNat (nat_lit 20527079559887)),(.ofNat (nat_lit 20527079591898)),true⟩,⟨(.ofNat (nat_lit 7410773595813)),(.ofNat (nat_lit 7410773627823)),true⟩,⟨(.ofNat (nat_lit 1960910172513)),(.ofNat (nat_lit 1960910204525)),true⟩,⟨(.ofNat (nat_lit 2982109111865)),(.ofNat (nat_lit 2982109143876)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 167025475432982)),(.ofNat (nat_lit 167025475612415)),true⟩,⟨(.ofNat (nat_lit 56608794738081)),(.ofNat (nat_lit 56608794818584)),true⟩,⟨(.ofNat (nat_lit 14313931422270)),(.ofNat (nat_lit 14313931466431)),true⟩,⟨(.ofNat (nat_lit 21145254703929)),(.ofNat (nat_lit 21145254753953)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 82171358835459626194)),(.ofNat (nat_lit 82171358835459628914)),true⟩⟩

theorem page284 : Span 2840 2850 list284 total284 :=
  ⟨.link (by decide +kernel) Page284.sums2840 <|
    .link (by decide +kernel) Page284.sums2841 <|
    .link (by decide +kernel) Page284.sums2842 <|
    .link (by decide +kernel) Page284.sums2843 <|
    .link (by decide +kernel) Page284.sums2844 <|
    .link (by decide +kernel) Page284.sums2845 <|
    .link (by decide +kernel) Page284.sums2846 <|
    .link (by decide +kernel) Page284.sums2847 <|
    .link (by decide +kernel) Page284.sums2848 <|
    .link (by decide +kernel) Page284.sums2849 <| .nil 2850,
    by decide +kernel⟩

noncomputable def list288 : List Wide := [Page288.cells2880,Page288.cells2881,Page288.cells2882,Page288.cells2883,Page288.cells2884,Page288.cells2885,Page288.cells2886,Page288.cells2887,Page288.cells2888,Page288.cells2889]

noncomputable def total288 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 55021548108)),(.ofNat (nat_lit 55021580118)),true⟩,⟨(.ofNat (nat_lit 140647510888)),(.ofNat (nat_lit 140647542898)),true⟩,⟨(.ofNat (nat_lit 736983315390296)),(.ofNat (nat_lit 736983315422307)),true⟩,⟨(.ofNat (nat_lit 263056591848619)),(.ofNat (nat_lit 263056591880631)),true⟩,⟨(.ofNat (nat_lit 57336038428645)),(.ofNat (nat_lit 57336038460656)),true⟩,⟨(.ofNat (nat_lit 98382824951997)),(.ofNat (nat_lit 98382824984008)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8437161715116814)),(.ofNat (nat_lit 8437161721175158)),true⟩,⟨(.ofNat (nat_lit 3018891465204521)),(.ofNat (nat_lit 3018891467661318)),true⟩,⟨(.ofNat (nat_lit 658844928447308)),(.ofNat (nat_lit 658844929064437)),true⟩,⟨(.ofNat (nat_lit 1114609425030524)),(.ofNat (nat_lit 1114609426000912)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 25462323256)),(.ofNat (nat_lit 25462355269)),true⟩,⟨(.ofNat (nat_lit 56899749589)),(.ofNat (nat_lit 56899781599)),true⟩,⟨(.ofNat (nat_lit 51639002677238)),(.ofNat (nat_lit 51639002709249)),true⟩,⟨(.ofNat (nat_lit 18240164285235)),(.ofNat (nat_lit 18240164317247)),true⟩,⟨(.ofNat (nat_lit 4297223628430)),(.ofNat (nat_lit 4297223660443)),true⟩,⟨(.ofNat (nat_lit 6798054443693)),(.ofNat (nat_lit 6798054475705)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 467943145802304)),(.ofNat (nat_lit 467943146334611)),true⟩,⟨(.ofNat (nat_lit 153418145509859)),(.ofNat (nat_lit 153418145698498)),true⟩,⟨(.ofNat (nat_lit 33950519196651)),(.ofNat (nat_lit 33950519262219)),true⟩,⟨(.ofNat (nat_lit 52661446100996)),(.ofNat (nat_lit 52661446184708)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 85910815454730170950)),(.ofNat (nat_lit 85910815454730173670)),true⟩⟩

theorem page288 : Span 2880 2890 list288 total288 :=
  ⟨.link (by decide +kernel) Page288.sums2880 <|
    .link (by decide +kernel) Page288.sums2881 <|
    .link (by decide +kernel) Page288.sums2882 <|
    .link (by decide +kernel) Page288.sums2883 <|
    .link (by decide +kernel) Page288.sums2884 <|
    .link (by decide +kernel) Page288.sums2885 <|
    .link (by decide +kernel) Page288.sums2886 <|
    .link (by decide +kernel) Page288.sums2887 <|
    .link (by decide +kernel) Page288.sums2888 <|
    .link (by decide +kernel) Page288.sums2889 <| .nil 2890,
    by decide +kernel⟩

noncomputable def list292 : List Wide := [Page292.cells2920,Page292.cells2921,Page292.cells2922,Page292.cells2923,Page292.cells2924,Page292.cells2925,Page292.cells2926,Page292.cells2927,Page292.cells2928,Page292.cells2929]

noncomputable def total292 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 50886385225)),(.ofNat (nat_lit 50886417236)),true⟩,⟨(.ofNat (nat_lit 129671357117)),(.ofNat (nat_lit 129671389128)),true⟩,⟨(.ofNat (nat_lit 574386112071008)),(.ofNat (nat_lit 574386112103020)),true⟩,⟨(.ofNat (nat_lit 204478382122568)),(.ofNat (nat_lit 204478382154578)),true⟩,⟨(.ofNat (nat_lit 44771770388108)),(.ofNat (nat_lit 44771770420120)),true⟩,⟨(.ofNat (nat_lit 76511253370911)),(.ofNat (nat_lit 76511253402922)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6099773116342446)),(.ofNat (nat_lit 6099773120546939)),true⟩,⟨(.ofNat (nat_lit 2184880436058519)),(.ofNat (nat_lit 2184880437795376)),true⟩,⟨(.ofNat (nat_lit 479101585417833)),(.ofNat (nat_lit 479101585866954)),true⟩,⟨(.ofNat (nat_lit 808693230282544)),(.ofNat (nat_lit 808693230979783)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 19256768046)),(.ofNat (nat_lit 19256800057)),true⟩,⟨(.ofNat (nat_lit 42982744393)),(.ofNat (nat_lit 42982776405)),true⟩,⟨(.ofNat (nat_lit 32400638681858)),(.ofNat (nat_lit 32400638713868)),true⟩,⟨(.ofNat (nat_lit 10957245628622)),(.ofNat (nat_lit 10957245660634)),true⟩,⟨(.ofNat (nat_lit 2711230135873)),(.ofNat (nat_lit 2711230167884)),true⟩,⟨(.ofNat (nat_lit 4120303139318)),(.ofNat (nat_lit 4120303171329)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 276623212314748)),(.ofNat (nat_lit 276623212623239)),true⟩,⟨(.ofNat (nat_lit 86634010740593)),(.ofNat (nat_lit 86634010854480)),true⟩,⟨(.ofNat (nat_lit 20112548603842)),(.ofNat (nat_lit 20112548654158)),true⟩,⟨(.ofNat (nat_lit 29766603101198)),(.ofNat (nat_lit 29766603160102)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 87070734004531152632)),(.ofNat (nat_lit 87070734004531155352)),true⟩⟩

theorem page292 : Span 2920 2930 list292 total292 :=
  ⟨.link (by decide +kernel) Page292.sums2920 <|
    .link (by decide +kernel) Page292.sums2921 <|
    .link (by decide +kernel) Page292.sums2922 <|
    .link (by decide +kernel) Page292.sums2923 <|
    .link (by decide +kernel) Page292.sums2924 <|
    .link (by decide +kernel) Page292.sums2925 <|
    .link (by decide +kernel) Page292.sums2926 <|
    .link (by decide +kernel) Page292.sums2927 <|
    .link (by decide +kernel) Page292.sums2928 <|
    .link (by decide +kernel) Page292.sums2929 <| .nil 2930,
    by decide +kernel⟩

noncomputable def list296 : List Wide := [Page296.cells2960,Page296.cells2961,Page296.cells2962,Page296.cells2963,Page296.cells2964,Page296.cells2965,Page296.cells2966,Page296.cells2967,Page296.cells2968,Page296.cells2969]

noncomputable def total296 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 52490695159)),(.ofNat (nat_lit 52490727171)),true⟩,⟨(.ofNat (nat_lit 133845808648)),(.ofNat (nat_lit 133845840660)),true⟩,⟨(.ofNat (nat_lit 615389911856465)),(.ofNat (nat_lit 615389911888476)),true⟩,⟨(.ofNat (nat_lit 219077295606550)),(.ofNat (nat_lit 219077295638562)),true⟩,⟨(.ofNat (nat_lit 47932480705825)),(.ofNat (nat_lit 47932480737836)),true⟩,⟨(.ofNat (nat_lit 81761282916399)),(.ofNat (nat_lit 81761282948411)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6538806698821800)),(.ofNat (nat_lit 6538806703356949)),true⟩,⟨(.ofNat (nat_lit 2341052673567697)),(.ofNat (nat_lit 2341052675435442)),true⟩,⟨(.ofNat (nat_lit 512850537501560)),(.ofNat (nat_lit 512850537981861)),true⟩,⟨(.ofNat (nat_lit 864721221059651)),(.ofNat (nat_lit 864721221805950)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21436137165)),(.ofNat (nat_lit 21436169177)),true⟩,⟨(.ofNat (nat_lit 47926665680)),(.ofNat (nat_lit 47926697692)),true⟩,⟨(.ofNat (nat_lit 39820227550693)),(.ofNat (nat_lit 39820227582706)),true⟩,⟨(.ofNat (nat_lit 13169681421815)),(.ofNat (nat_lit 13169681453827)),true⟩,⟨(.ofNat (nat_lit 3250584897877)),(.ofNat (nat_lit 3250584929887)),true⟩,⟨(.ofNat (nat_lit 4749869359358)),(.ofNat (nat_lit 4749869391373)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 339824560749346)),(.ofNat (nat_lit 339824561124637)),true⟩,⟨(.ofNat (nat_lit 104082929345155)),(.ofNat (nat_lit 104082929476387)),true⟩,⟨(.ofNat (nat_lit 23974658362141)),(.ofNat (nat_lit 23974658416014)),true⟩,⟨(.ofNat (nat_lit 34242661746342)),(.ofNat (nat_lit 34242661809318)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 85292192798069456776)),(.ofNat (nat_lit 85292192798069459497)),true⟩⟩

theorem page296 : Span 2960 2970 list296 total296 :=
  ⟨.link (by decide +kernel) Page296.sums2960 <|
    .link (by decide +kernel) Page296.sums2961 <|
    .link (by decide +kernel) Page296.sums2962 <|
    .link (by decide +kernel) Page296.sums2963 <|
    .link (by decide +kernel) Page296.sums2964 <|
    .link (by decide +kernel) Page296.sums2965 <|
    .link (by decide +kernel) Page296.sums2966 <|
    .link (by decide +kernel) Page296.sums2967 <|
    .link (by decide +kernel) Page296.sums2968 <|
    .link (by decide +kernel) Page296.sums2969 <| .nil 2970,
    by decide +kernel⟩

noncomputable def list300 : List Wide := [Page300.cells3000,Page300.cells3001,Page300.cells3002,Page300.cells3003,Page300.cells3004,Page300.cells3005,Page300.cells3006,Page300.cells3007,Page300.cells3008,Page300.cells3009]

noncomputable def total300 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 47175284119)),(.ofNat (nat_lit 47175316130)),true⟩,⟨(.ofNat (nat_lit 121165967792)),(.ofNat (nat_lit 121165999803)),true⟩,⟨(.ofNat (nat_lit 720960935884725)),(.ofNat (nat_lit 720960935916736)),true⟩,⟨(.ofNat (nat_lit 255549399826160)),(.ofNat (nat_lit 255549399858171)),true⟩,⟨(.ofNat (nat_lit 55816545683709)),(.ofNat (nat_lit 55816545715719)),true⟩,⟨(.ofNat (nat_lit 94631866039690)),(.ofNat (nat_lit 94631866071700)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8247719428285013)),(.ofNat (nat_lit 8247719434230756)),true⟩,⟨(.ofNat (nat_lit 2938235301285726)),(.ofNat (nat_lit 2938235303685588)),true⟩,⟨(.ofNat (nat_lit 641808103853112)),(.ofNat (nat_lit 641808104456502)),true⟩,⟨(.ofNat (nat_lit 1078500581261735)),(.ofNat (nat_lit 1078500582205862)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16788581723)),(.ofNat (nat_lit 16788613735)),true⟩,⟨(.ofNat (nat_lit 37522255685)),(.ofNat (nat_lit 37522287695)),true⟩,⟨(.ofNat (nat_lit 40806024490702)),(.ofNat (nat_lit 40806024522713)),true⟩,⟨(.ofNat (nat_lit 13028179990502)),(.ofNat (nat_lit 13028180022516)),true⟩,⟨(.ofNat (nat_lit 3213576288097)),(.ofNat (nat_lit 3213576320109)),true⟩,⟨(.ofNat (nat_lit 4463749027416)),(.ofNat (nat_lit 4463749059426)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 373197479290077)),(.ofNat (nat_lit 373197479730187)),true⟩,⟨(.ofNat (nat_lit 110420626936100)),(.ofNat (nat_lit 110420627082378)),true⟩,⟨(.ofNat (nat_lit 25248599416581)),(.ofNat (nat_lit 25248599473443)),true⟩,⟨(.ofNat (nat_lit 34484292728265)),(.ofNat (nat_lit 34484292794039)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 82498071222456173464)),(.ofNat (nat_lit 82498071222456176184)),true⟩⟩

theorem page300 : Span 3000 3010 list300 total300 :=
  ⟨.link (by decide +kernel) Page300.sums3000 <|
    .link (by decide +kernel) Page300.sums3001 <|
    .link (by decide +kernel) Page300.sums3002 <|
    .link (by decide +kernel) Page300.sums3003 <|
    .link (by decide +kernel) Page300.sums3004 <|
    .link (by decide +kernel) Page300.sums3005 <|
    .link (by decide +kernel) Page300.sums3006 <|
    .link (by decide +kernel) Page300.sums3007 <|
    .link (by decide +kernel) Page300.sums3008 <|
    .link (by decide +kernel) Page300.sums3009 <| .nil 3010,
    by decide +kernel⟩

noncomputable def list304 : List Wide := [Page304.cells3040,Page304.cells3041,Page304.cells3042,Page304.cells3043,Page304.cells3044,Page304.cells3045,Page304.cells3046,Page304.cells3047,Page304.cells3048,Page304.cells3049]

noncomputable def total304 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 63262179412)),(.ofNat (nat_lit 63262211423)),true⟩,⟨(.ofNat (nat_lit 163217252588)),(.ofNat (nat_lit 163217284598)),true⟩,⟨(.ofNat (nat_lit 1110310403566769)),(.ofNat (nat_lit 1110310403598780)),true⟩,⟨(.ofNat (nat_lit 393518317868847)),(.ofNat (nat_lit 393518317900858)),true⟩,⟨(.ofNat (nat_lit 85845593101773)),(.ofNat (nat_lit 85845593133786)),true⟩,⟨(.ofNat (nat_lit 145362853385985)),(.ofNat (nat_lit 145362853417996)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12943169468028472)),(.ofNat (nat_lit 12943169477460986)),true⟩,⟨(.ofNat (nat_lit 4606055297673867)),(.ofNat (nat_lit 4606055301451127)),true⟩,⟨(.ofNat (nat_lit 1004592426519258)),(.ofNat (nat_lit 1004592427451439)),true⟩,⟨(.ofNat (nat_lit 1686912613022373)),(.ofNat (nat_lit 1686912614491816)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 27246554383)),(.ofNat (nat_lit 27246586395)),true⟩,⟨(.ofNat (nat_lit 60934904102)),(.ofNat (nat_lit 60934936113)),true⟩,⟨(.ofNat (nat_lit 77298736526502)),(.ofNat (nat_lit 77298736558514)),true⟩,⟨(.ofNat (nat_lit 24220054967787)),(.ofNat (nat_lit 24220054999799)),true⟩,⟨(.ofNat (nat_lit 5917510478197)),(.ofNat (nat_lit 5917510510210)),true⟩,⟨(.ofNat (nat_lit 7930699124972)),(.ofNat (nat_lit 7930699156982)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 702983577908168)),(.ofNat (nat_lit 702983578712605)),true⟩,⟨(.ofNat (nat_lit 204406416105528)),(.ofNat (nat_lit 204406416350155)),true⟩,⟨(.ofNat (nat_lit 46103635651754)),(.ofNat (nat_lit 46103635729156)),true⟩,⟨(.ofNat (nat_lit 61182521910936)),(.ofNat (nat_lit 61182522003025)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 79560118408019842672)),(.ofNat (nat_lit 79560118408019845393)),true⟩⟩

theorem page304 : Span 3040 3050 list304 total304 :=
  ⟨.link (by decide +kernel) Page304.sums3040 <|
    .link (by decide +kernel) Page304.sums3041 <|
    .link (by decide +kernel) Page304.sums3042 <|
    .link (by decide +kernel) Page304.sums3043 <|
    .link (by decide +kernel) Page304.sums3044 <|
    .link (by decide +kernel) Page304.sums3045 <|
    .link (by decide +kernel) Page304.sums3046 <|
    .link (by decide +kernel) Page304.sums3047 <|
    .link (by decide +kernel) Page304.sums3048 <|
    .link (by decide +kernel) Page304.sums3049 <| .nil 3050,
    by decide +kernel⟩

noncomputable def list308 : List Wide := [Page308.cells3080,Page308.cells3081,Page308.cells3082,Page308.cells3083,Page308.cells3084,Page308.cells3085,Page308.cells3086,Page308.cells3087,Page308.cells3088,Page308.cells3089]

noncomputable def total308 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15747605375)),(.ofNat (nat_lit 15747637387)),true⟩,⟨(.ofNat (nat_lit 41967266990)),(.ofNat (nat_lit 41967299005)),true⟩,⟨(.ofNat (nat_lit 140347363307355)),(.ofNat (nat_lit 140347363339370)),true⟩,⟨(.ofNat (nat_lit 52633363841501)),(.ofNat (nat_lit 52633363873515)),true⟩,⟨(.ofNat (nat_lit 11027836835473)),(.ofNat (nat_lit 11027836867485)),true⟩,⟨(.ofNat (nat_lit 20945024805341)),(.ofNat (nat_lit 20945024837351)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1463567434040493)),(.ofNat (nat_lit 1463567435000077)),true⟩,⟨(.ofNat (nat_lit 544998685849538)),(.ofNat (nat_lit 544998686276259)),true⟩,⟨(.ofNat (nat_lit 116081268035159)),(.ofNat (nat_lit 116081268162957)),true⟩,⟨(.ofNat (nat_lit 210744119621680)),(.ofNat (nat_lit 210744119812864)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 305791482)),(.ofNat (nat_lit 305823492)),true⟩,⟨(.ofNat (nat_lit 738163641)),(.ofNat (nat_lit 738195650)),true⟩,⟨(.ofNat (nat_lit 682763279350)),(.ofNat (nat_lit 682763311359)),true⟩,⟨(.ofNat (nat_lit 368792925999)),(.ofNat (nat_lit 368792958008)),true⟩,⟨(.ofNat (nat_lit 57540173770)),(.ofNat (nat_lit 57540205779)),true⟩,⟨(.ofNat (nat_lit 175729770665)),(.ofNat (nat_lit 175729802674)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16008)),(.ofNat (nat_lit 16009)),true⟩,⟨(.negSucc (nat_lit 16008)),(.ofNat (nat_lit 16009)),true⟩,⟨(.ofNat (nat_lit 6755840807780)),(.ofNat (nat_lit 6755840843665)),true⟩,⟨(.ofNat (nat_lit 3478273161893)),(.ofNat (nat_lit 3478273195953)),true⟩,⟨(.ofNat (nat_lit 523127964617)),(.ofNat (nat_lit 523127996932)),true⟩,⟨(.ofNat (nat_lit 1577993652979)),(.ofNat (nat_lit 1577993685927)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 209850698986104785220)),(.ofNat (nat_lit 209850698986104787942)),true⟩⟩

theorem page308 : Span 3080 3090 list308 total308 :=
  ⟨.link (by decide +kernel) Page308.sums3080 <|
    .link (by decide +kernel) Page308.sums3081 <|
    .link (by decide +kernel) Page308.sums3082 <|
    .link (by decide +kernel) Page308.sums3083 <|
    .link (by decide +kernel) Page308.sums3084 <|
    .link (by decide +kernel) Page308.sums3085 <|
    .link (by decide +kernel) Page308.sums3086 <|
    .link (by decide +kernel) Page308.sums3087 <|
    .link (by decide +kernel) Page308.sums3088 <|
    .link (by decide +kernel) Page308.sums3089 <| .nil 3090,
    by decide +kernel⟩

noncomputable def list312 : List Wide := [Page312.cells3120,Page312.cells3121,Page312.cells3122,Page312.cells3123,Page312.cells3124,Page312.cells3125,Page312.cells3126,Page312.cells3127,Page312.cells3128,Page312.cells3129]

noncomputable def total312 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15729517670)),(.ofNat (nat_lit 15729549685)),true⟩,⟨(.ofNat (nat_lit 41804152905)),(.ofNat (nat_lit 41804184916)),true⟩,⟨(.ofNat (nat_lit 141518694181753)),(.ofNat (nat_lit 141518694213765)),true⟩,⟨(.ofNat (nat_lit 52900677438169)),(.ofNat (nat_lit 52900677470183)),true⟩,⟨(.ofNat (nat_lit 11170294142687)),(.ofNat (nat_lit 11170294174699)),true⟩,⟨(.ofNat (nat_lit 20901398970673)),(.ofNat (nat_lit 20901399002686)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1465283996323021)),(.ofNat (nat_lit 1465283997280149)),true⟩,⟨(.ofNat (nat_lit 544568410404942)),(.ofNat (nat_lit 544568410830602)),true⟩,⟨(.ofNat (nat_lit 116639327501724)),(.ofNat (nat_lit 116639327629688)),true⟩,⟨(.ofNat (nat_lit 209576570654460)),(.ofNat (nat_lit 209576570844861)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 306833124)),(.ofNat (nat_lit 306865134)),true⟩,⟨(.ofNat (nat_lit 741421022)),(.ofNat (nat_lit 741453032)),true⟩,⟨(.ofNat (nat_lit 752797592178)),(.ofNat (nat_lit 752797624188)),true⟩,⟨(.ofNat (nat_lit 396222170326)),(.ofNat (nat_lit 396222202336)),true⟩,⟨(.ofNat (nat_lit 68864895184)),(.ofNat (nat_lit 68864927194)),true⟩,⟨(.ofNat (nat_lit 185146820328)),(.ofNat (nat_lit 185146852339)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7517753734822)),(.ofNat (nat_lit 7517753771151)),true⟩,⟨(.ofNat (nat_lit 3771125262952)),(.ofNat (nat_lit 3771125297187)),true⟩,⟨(.ofNat (nat_lit 635609785670)),(.ofNat (nat_lit 635609818054)),true⟩,⟨(.ofNat (nat_lit 1676914419560)),(.ofNat (nat_lit 1676914452567)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 198922875258844625948)),(.ofNat (nat_lit 198922875258844628668)),true⟩⟩

theorem page312 : Span 3120 3130 list312 total312 :=
  ⟨.link (by decide +kernel) Page312.sums3120 <|
    .link (by decide +kernel) Page312.sums3121 <|
    .link (by decide +kernel) Page312.sums3122 <|
    .link (by decide +kernel) Page312.sums3123 <|
    .link (by decide +kernel) Page312.sums3124 <|
    .link (by decide +kernel) Page312.sums3125 <|
    .link (by decide +kernel) Page312.sums3126 <|
    .link (by decide +kernel) Page312.sums3127 <|
    .link (by decide +kernel) Page312.sums3128 <|
    .link (by decide +kernel) Page312.sums3129 <| .nil 3130,
    by decide +kernel⟩

noncomputable def list316 : List Wide := [Page316.cells3160,Page316.cells3161,Page316.cells3162,Page316.cells3163,Page316.cells3164,Page316.cells3165,Page316.cells3166,Page316.cells3167,Page316.cells3168,Page316.cells3169]

noncomputable def total316 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12896455934)),(.ofNat (nat_lit 12896487947)),true⟩,⟨(.ofNat (nat_lit 35021602427)),(.ofNat (nat_lit 35021634438)),true⟩,⟨(.ofNat (nat_lit 204303853941462)),(.ofNat (nat_lit 204303853973474)),true⟩,⟨(.ofNat (nat_lit 75418263488000)),(.ofNat (nat_lit 75418263520010)),true⟩,⟨(.ofNat (nat_lit 15846059458316)),(.ofNat (nat_lit 15846059490326)),true⟩,⟨(.ofNat (nat_lit 29218962120368)),(.ofNat (nat_lit 29218962152379)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2418444236685619)),(.ofNat (nat_lit 2418444238378713)),true⟩,⟨(.ofNat (nat_lit 885507688397432)),(.ofNat (nat_lit 885507689110246)),true⟩,⟨(.ofNat (nat_lit 188627485950165)),(.ofNat (nat_lit 188627486144260)),true⟩,⟨(.ofNat (nat_lit 334574697643220)),(.ofNat (nat_lit 334574697942903)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1245602833)),(.ofNat (nat_lit 1245634843)),true⟩,⟨(.ofNat (nat_lit 3008029489)),(.ofNat (nat_lit 3008061500)),true⟩,⟨(.ofNat (nat_lit 4150385612782)),(.ofNat (nat_lit 4150385644792)),true⟩,⟨(.ofNat (nat_lit 2116330999074)),(.ofNat (nat_lit 2116331031085)),true⟩,⟨(.ofNat (nat_lit 339103506313)),(.ofNat (nat_lit 339103538323)),true⟩,⟨(.ofNat (nat_lit 932167244214)),(.ofNat (nat_lit 932167276226)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 43661058874994)),(.ofNat (nat_lit 43661058934356)),true⟩,⟨(.ofNat (nat_lit 21269052474399)),(.ofNat (nat_lit 21269052519946)),true⟩,⟨(.ofNat (nat_lit 3261308091475)),(.ofNat (nat_lit 3261308125535)),true⟩,⟨(.ofNat (nat_lit 8915365447486)),(.ofNat (nat_lit 8915365485153)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 133597753276357319638)),(.ofNat (nat_lit 133597753276357322360)),true⟩⟩

theorem page316 : Span 3160 3170 list316 total316 :=
  ⟨.link (by decide +kernel) Page316.sums3160 <|
    .link (by decide +kernel) Page316.sums3161 <|
    .link (by decide +kernel) Page316.sums3162 <|
    .link (by decide +kernel) Page316.sums3163 <|
    .link (by decide +kernel) Page316.sums3164 <|
    .link (by decide +kernel) Page316.sums3165 <|
    .link (by decide +kernel) Page316.sums3166 <|
    .link (by decide +kernel) Page316.sums3167 <|
    .link (by decide +kernel) Page316.sums3168 <|
    .link (by decide +kernel) Page316.sums3169 <| .nil 3170,
    by decide +kernel⟩

noncomputable def list320 : List Wide := [Page320.cells3200,Page320.cells3201,Page320.cells3202,Page320.cells3203,Page320.cells3204,Page320.cells3205,Page320.cells3206,Page320.cells3207,Page320.cells3208,Page320.cells3209]

noncomputable def total320 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16057600567)),(.ofNat (nat_lit 16057632579)),true⟩,⟨(.ofNat (nat_lit 42066113524)),(.ofNat (nat_lit 42066145536)),true⟩,⟨(.ofNat (nat_lit 121870078336701)),(.ofNat (nat_lit 121870078368712)),true⟩,⟨(.ofNat (nat_lit 44820730727191)),(.ofNat (nat_lit 44820730759202)),true⟩,⟨(.ofNat (nat_lit 10002989944749)),(.ofNat (nat_lit 10002989976761)),true⟩,⟨(.ofNat (nat_lit 17467710402835)),(.ofNat (nat_lit 17467710434846)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1125963896841005)),(.ofNat (nat_lit 1125963897528174)),true⟩,⟨(.ofNat (nat_lit 415405222022003)),(.ofNat (nat_lit 415405222339879)),true⟩,⟨(.ofNat (nat_lit 93020725358081)),(.ofNat (nat_lit 93020725462716)),true⟩,⟨(.ofNat (nat_lit 158988382755784)),(.ofNat (nat_lit 158988382903854)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 52842637)),(.ofNat (nat_lit 52874647)),true⟩,⟨(.ofNat (nat_lit 128245274)),(.ofNat (nat_lit 128277284)),true⟩,⟨(.ofNat (nat_lit 185152144421)),(.ofNat (nat_lit 185152176431)),true⟩,⟨(.ofNat (nat_lit 84481497948)),(.ofNat (nat_lit 84481529958)),true⟩,⟨(.ofNat (nat_lit 21248274622)),(.ofNat (nat_lit 21248306632)),true⟩,⟨(.ofNat (nat_lit 38281624192)),(.ofNat (nat_lit 38281656202)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1919134744359)),(.ofNat (nat_lit 1919134777435)),true⟩,⟨(.ofNat (nat_lit 836023073006)),(.ofNat (nat_lit 836023105495)),true⟩,⟨(.ofNat (nat_lit 206491615992)),(.ofNat (nat_lit 206491648121)),true⟩,⟨(.ofNat (nat_lit 360793437043)),(.ofNat (nat_lit 360793469264)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 189677569342621909529)),(.ofNat (nat_lit 189677569342621912250)),true⟩⟩

theorem page320 : Span 3200 3210 list320 total320 :=
  ⟨.link (by decide +kernel) Page320.sums3200 <|
    .link (by decide +kernel) Page320.sums3201 <|
    .link (by decide +kernel) Page320.sums3202 <|
    .link (by decide +kernel) Page320.sums3203 <|
    .link (by decide +kernel) Page320.sums3204 <|
    .link (by decide +kernel) Page320.sums3205 <|
    .link (by decide +kernel) Page320.sums3206 <|
    .link (by decide +kernel) Page320.sums3207 <|
    .link (by decide +kernel) Page320.sums3208 <|
    .link (by decide +kernel) Page320.sums3209 <| .nil 3210,
    by decide +kernel⟩

noncomputable def list324 : List Wide := [Page324.cells3240,Page324.cells3241,Page324.cells3242,Page324.cells3243,Page324.cells3244,Page324.cells3245,Page324.cells3246,Page324.cells3247,Page324.cells3248,Page324.cells3249]

noncomputable def total324 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17331582036)),(.ofNat (nat_lit 17331614047)),true⟩,⟨(.ofNat (nat_lit 46576637821)),(.ofNat (nat_lit 46576669832)),true⟩,⟨(.ofNat (nat_lit 207841089663642)),(.ofNat (nat_lit 207841089695654)),true⟩,⟨(.ofNat (nat_lit 76841320312255)),(.ofNat (nat_lit 76841320344267)),true⟩,⟨(.ofNat (nat_lit 16557229445701)),(.ofNat (nat_lit 16557229477712)),true⟩,⟨(.ofNat (nat_lit 29969780846524)),(.ofNat (nat_lit 29969780878536)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2256969381389371)),(.ofNat (nat_lit 2256969382874927)),true⟩,⟨(.ofNat (nat_lit 830249032126580)),(.ofNat (nat_lit 830249032768226)),true⟩,⟨(.ofNat (nat_lit 180399838192645)),(.ofNat (nat_lit 180399838373490)),true⟩,⟨(.ofNat (nat_lit 316072887768671)),(.ofNat (nat_lit 316072888043653)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 173663009)),(.ofNat (nat_lit 173695019)),true⟩,⟨(.ofNat (nat_lit 422384856)),(.ofNat (nat_lit 422416867)),true⟩,⟨(.ofNat (nat_lit 676097965609)),(.ofNat (nat_lit 676097997619)),true⟩,⟨(.ofNat (nat_lit 342433628727)),(.ofNat (nat_lit 342433660737)),true⟩,⟨(.ofNat (nat_lit 68190830490)),(.ofNat (nat_lit 68190862500)),true⟩,⟨(.ofNat (nat_lit 157003147739)),(.ofNat (nat_lit 157003179749)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7349545923775)),(.ofNat (nat_lit 7349545960233)),true⟩,⟨(.ofNat (nat_lit 3560301332275)),(.ofNat (nat_lit 3560301366499)),true⟩,⟨(.ofNat (nat_lit 692857248900)),(.ofNat (nat_lit 692857281341)),true⟩,⟨(.ofNat (nat_lit 1560646833851)),(.ofNat (nat_lit 1560646866842)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 185083708683922066937)),(.ofNat (nat_lit 185083708683922069657)),true⟩⟩

theorem page324 : Span 3240 3250 list324 total324 :=
  ⟨.link (by decide +kernel) Page324.sums3240 <|
    .link (by decide +kernel) Page324.sums3241 <|
    .link (by decide +kernel) Page324.sums3242 <|
    .link (by decide +kernel) Page324.sums3243 <|
    .link (by decide +kernel) Page324.sums3244 <|
    .link (by decide +kernel) Page324.sums3245 <|
    .link (by decide +kernel) Page324.sums3246 <|
    .link (by decide +kernel) Page324.sums3247 <|
    .link (by decide +kernel) Page324.sums3248 <|
    .link (by decide +kernel) Page324.sums3249 <| .nil 3250,
    by decide +kernel⟩

noncomputable def list328 : List Wide := [Page328.cells3280,Page328.cells3281,Page328.cells3282,Page328.cells3283,Page328.cells3284,Page328.cells3285,Page328.cells3286,Page328.cells3287,Page328.cells3288,Page328.cells3289]

noncomputable def total328 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18117551478)),(.ofNat (nat_lit 18117583491)),true⟩,⟨(.ofNat (nat_lit 47252314744)),(.ofNat (nat_lit 47252346755)),true⟩,⟨(.ofNat (nat_lit 128859077836086)),(.ofNat (nat_lit 128859077868100)),true⟩,⟨(.ofNat (nat_lit 47782190975296)),(.ofNat (nat_lit 47782191007310)),true⟩,⟨(.ofNat (nat_lit 10339870475804)),(.ofNat (nat_lit 10339870507818)),true⟩,⟨(.ofNat (nat_lit 18600893092672)),(.ofNat (nat_lit 18600893124686)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1124075627724107)),(.ofNat (nat_lit 1124075628399386)),true⟩,⟨(.ofNat (nat_lit 419053669276121)),(.ofNat (nat_lit 419053669593337)),true⟩,⟨(.ofNat (nat_lit 91622579875324)),(.ofNat (nat_lit 91622579979486)),true⟩,⟨(.ofNat (nat_lit 160848553073230)),(.ofNat (nat_lit 160848553221601)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 948769)),(.ofNat (nat_lit 980779)),true⟩,⟨(.ofNat (nat_lit 2522036)),(.ofNat (nat_lit 2554046)),true⟩,⟨(.ofNat (nat_lit 9069364976)),(.ofNat (nat_lit 9069396986)),true⟩,⟨(.ofNat (nat_lit 4593593187)),(.ofNat (nat_lit 4593625197)),true⟩,⟨(.ofNat (nat_lit 921249677)),(.ofNat (nat_lit 921281687)),true⟩,⟨(.ofNat (nat_lit 2130322619)),(.ofNat (nat_lit 2130354629)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 104198150370)),(.ofNat (nat_lit 104198182441)),true⟩,⟨(.ofNat (nat_lit 50771921888)),(.ofNat (nat_lit 50771953928)),true⟩,⟨(.ofNat (nat_lit 9978910009)),(.ofNat (nat_lit 9978942025)),true⟩,⟨(.ofNat (nat_lit 22669194753)),(.ofNat (nat_lit 22669226777)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 269780635194349546029)),(.ofNat (nat_lit 269780635194349548749)),true⟩⟩

theorem page328 : Span 3280 3290 list328 total328 :=
  ⟨.link (by decide +kernel) Page328.sums3280 <|
    .link (by decide +kernel) Page328.sums3281 <|
    .link (by decide +kernel) Page328.sums3282 <|
    .link (by decide +kernel) Page328.sums3283 <|
    .link (by decide +kernel) Page328.sums3284 <|
    .link (by decide +kernel) Page328.sums3285 <|
    .link (by decide +kernel) Page328.sums3286 <|
    .link (by decide +kernel) Page328.sums3287 <|
    .link (by decide +kernel) Page328.sums3288 <|
    .link (by decide +kernel) Page328.sums3289 <| .nil 3290,
    by decide +kernel⟩

noncomputable def list332 : List Wide := [Page332.cells3320,Page332.cells3321,Page332.cells3322,Page332.cells3323,Page332.cells3324,Page332.cells3325,Page332.cells3326,Page332.cells3327,Page332.cells3328,Page332.cells3329]

noncomputable def total332 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19744552799)),(.ofNat (nat_lit 19744584813)),true⟩,⟨(.ofNat (nat_lit 51461262697)),(.ofNat (nat_lit 51461294710)),true⟩,⟨(.ofNat (nat_lit 157310856621197)),(.ofNat (nat_lit 157310856653212)),true⟩,⟨(.ofNat (nat_lit 57828121973353)),(.ofNat (nat_lit 57828122005366)),true⟩,⟨(.ofNat (nat_lit 12608169298488)),(.ofNat (nat_lit 12608169330500)),true⟩,⟨(.ofNat (nat_lit 22184992246740)),(.ofNat (nat_lit 22184992278753)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1381216946968479)),(.ofNat (nat_lit 1381216947797574)),true⟩,⟨(.ofNat (nat_lit 511461658350167)),(.ofNat (nat_lit 511461658733301)),true⟩,⟨(.ofNat (nat_lit 112424919452354)),(.ofNat (nat_lit 112424919573282)),true⟩,⟨(.ofNat (nat_lit 194259533634536)),(.ofNat (nat_lit 194259533808890)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 68928638)),(.ofNat (nat_lit 68960648)),true⟩,⟨(.ofNat (nat_lit 166207462)),(.ofNat (nat_lit 166239472)),true⟩,⟨(.ofNat (nat_lit 190299463615)),(.ofNat (nat_lit 190299495625)),true⟩,⟨(.ofNat (nat_lit 95100213141)),(.ofNat (nat_lit 95100245151)),true⟩,⟨(.ofNat (nat_lit 19814247354)),(.ofNat (nat_lit 19814279364)),true⟩,⟨(.ofNat (nat_lit 43675710377)),(.ofNat (nat_lit 43675742387)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1917434393134)),(.ofNat (nat_lit 1917434426210)),true⟩,⟨(.ofNat (nat_lit 915801315189)),(.ofNat (nat_lit 915801347725)),true⟩,⟨(.ofNat (nat_lit 185670854204)),(.ofNat (nat_lit 185670886322)),true⟩,⟨(.ofNat (nat_lit 400926738456)),(.ofNat (nat_lit 400926770700)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 281161856577587122733)),(.ofNat (nat_lit 281161856577587125453)),true⟩⟩

theorem page332 : Span 3320 3330 list332 total332 :=
  ⟨.link (by decide +kernel) Page332.sums3320 <|
    .link (by decide +kernel) Page332.sums3321 <|
    .link (by decide +kernel) Page332.sums3322 <|
    .link (by decide +kernel) Page332.sums3323 <|
    .link (by decide +kernel) Page332.sums3324 <|
    .link (by decide +kernel) Page332.sums3325 <|
    .link (by decide +kernel) Page332.sums3326 <|
    .link (by decide +kernel) Page332.sums3327 <|
    .link (by decide +kernel) Page332.sums3328 <|
    .link (by decide +kernel) Page332.sums3329 <| .nil 3330,
    by decide +kernel⟩

noncomputable def list336 : List Wide := [Page336.cells3360,Page336.cells3361,Page336.cells3362,Page336.cells3363,Page336.cells3364,Page336.cells3365,Page336.cells3366,Page336.cells3367,Page336.cells3368,Page336.cells3369]

noncomputable def total336 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12589661242)),(.ofNat (nat_lit 12589693255)),true⟩,⟨(.ofNat (nat_lit 33736743664)),(.ofNat (nat_lit 33736775676)),true⟩,⟨(.ofNat (nat_lit 127849152028187)),(.ofNat (nat_lit 127849152060201)),true⟩,⟨(.ofNat (nat_lit 47570032453573)),(.ofNat (nat_lit 47570032485588)),true⟩,⟨(.ofNat (nat_lit 10099151048131)),(.ofNat (nat_lit 10099151080142)),true⟩,⟨(.ofNat (nat_lit 18632500042514)),(.ofNat (nat_lit 18632500074526)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1323314781521042)),(.ofNat (nat_lit 1323314782384700)),true⟩,⟨(.ofNat (nat_lit 489921747242988)),(.ofNat (nat_lit 489921747628398)),true⟩,⟨(.ofNat (nat_lit 105353519964239)),(.ofNat (nat_lit 105353520082655)),true⟩,⟨(.ofNat (nat_lit 187284415096446)),(.ofNat (nat_lit 187284415270043)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 22169601)),(.ofNat (nat_lit 22201611)),true⟩,⟨(.ofNat (nat_lit 54485675)),(.ofNat (nat_lit 54517685)),true⟩,⟨(.ofNat (nat_lit 63058887017)),(.ofNat (nat_lit 63058919027)),true⟩,⟨(.ofNat (nat_lit 32102765044)),(.ofNat (nat_lit 32102797054)),true⟩,⟨(.ofNat (nat_lit 5881754641)),(.ofNat (nat_lit 5881786651)),true⟩,⟨(.ofNat (nat_lit 14640630792)),(.ofNat (nat_lit 14640662802)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 623231143465)),(.ofNat (nat_lit 623231175789)),true⟩,⟨(.ofNat (nat_lit 303046100395)),(.ofNat (nat_lit 303046132559)),true⟩,⟨(.ofNat (nat_lit 53909285837)),(.ofNat (nat_lit 53909317875)),true⟩,⟨(.ofNat (nat_lit 131711126968)),(.ofNat (nat_lit 131711159047)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 175257837927334082772)),(.ofNat (nat_lit 175257837927334085492)),true⟩⟩

theorem page336 : Span 3360 3370 list336 total336 :=
  ⟨.link (by decide +kernel) Page336.sums3360 <|
    .link (by decide +kernel) Page336.sums3361 <|
    .link (by decide +kernel) Page336.sums3362 <|
    .link (by decide +kernel) Page336.sums3363 <|
    .link (by decide +kernel) Page336.sums3364 <|
    .link (by decide +kernel) Page336.sums3365 <|
    .link (by decide +kernel) Page336.sums3366 <|
    .link (by decide +kernel) Page336.sums3367 <|
    .link (by decide +kernel) Page336.sums3368 <|
    .link (by decide +kernel) Page336.sums3369 <| .nil 3370,
    by decide +kernel⟩

noncomputable def list340 : List Wide := [Page340.cells3400,Page340.cells3401,Page340.cells3402,Page340.cells3403,Page340.cells3404,Page340.cells3405,Page340.cells3406,Page340.cells3407,Page340.cells3408,Page340.cells3409]

noncomputable def total340 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11736948947)),(.ofNat (nat_lit 11736980959)),true⟩,⟨(.ofNat (nat_lit 31973919983)),(.ofNat (nat_lit 31973951993)),true⟩,⟨(.ofNat (nat_lit 205981200423451)),(.ofNat (nat_lit 205981200455461)),true⟩,⟨(.ofNat (nat_lit 75433318478090)),(.ofNat (nat_lit 75433318510101)),true⟩,⟨(.ofNat (nat_lit 15961764347444)),(.ofNat (nat_lit 15961764379456)),true⟩,⟨(.ofNat (nat_lit 28860297146613)),(.ofNat (nat_lit 28860297178624)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2419906796448970)),(.ofNat (nat_lit 2419906798147014)),true⟩,⟨(.ofNat (nat_lit 881436005788661)),(.ofNat (nat_lit 881436006502392)),true⟩,⟨(.ofNat (nat_lit 188697044331436)),(.ofNat (nat_lit 188697044526211)),true⟩,⟨(.ofNat (nat_lit 330395713572128)),(.ofNat (nat_lit 330395713870962)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 987627929)),(.ofNat (nat_lit 987659939)),true⟩,⟨(.ofNat (nat_lit 2385493548)),(.ofNat (nat_lit 2385525558)),true⟩,⟨(.ofNat (nat_lit 3716174744405)),(.ofNat (nat_lit 3716174776415)),true⟩,⟨(.ofNat (nat_lit 1776870781181)),(.ofNat (nat_lit 1776870813191)),true⟩,⟨(.ofNat (nat_lit 306123627812)),(.ofNat (nat_lit 306123659824)),true⟩,⟨(.ofNat (nat_lit 744875093894)),(.ofNat (nat_lit 744875125906)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 39256575387960)),(.ofNat (nat_lit 39256575450970)),true⟩,⟨(.ofNat (nat_lit 17895343434566)),(.ofNat (nat_lit 17895343480788)),true⟩,⟨(.ofNat (nat_lit 2938537179893)),(.ofNat (nat_lit 2938537214200)),true⟩,⟨(.ofNat (nat_lit 7104159371517)),(.ofNat (nat_lit 7104159409105)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 113215665733779403451)),(.ofNat (nat_lit 113215665733779406171)),true⟩⟩

theorem page340 : Span 3400 3410 list340 total340 :=
  ⟨.link (by decide +kernel) Page340.sums3400 <|
    .link (by decide +kernel) Page340.sums3401 <|
    .link (by decide +kernel) Page340.sums3402 <|
    .link (by decide +kernel) Page340.sums3403 <|
    .link (by decide +kernel) Page340.sums3404 <|
    .link (by decide +kernel) Page340.sums3405 <|
    .link (by decide +kernel) Page340.sums3406 <|
    .link (by decide +kernel) Page340.sums3407 <|
    .link (by decide +kernel) Page340.sums3408 <|
    .link (by decide +kernel) Page340.sums3409 <| .nil 3410,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

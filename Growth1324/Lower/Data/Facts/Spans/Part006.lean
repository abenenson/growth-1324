module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part174
public import Growth1324.Lower.Data.Facts.Slope.Part178
public import Growth1324.Lower.Data.Facts.Slope.Part182
public import Growth1324.Lower.Data.Facts.Slope.Part186
public import Growth1324.Lower.Data.Facts.Slope.Part190
public import Growth1324.Lower.Data.Facts.Slope.Part194
public import Growth1324.Lower.Data.Facts.Slope.Part198
public import Growth1324.Lower.Data.Facts.Slope.Part202
public import Growth1324.Lower.Data.Facts.Slope.Part206
public import Growth1324.Lower.Data.Facts.Slope.Part210
public import Growth1324.Lower.Data.Facts.Slope.Part214
public import Growth1324.Lower.Data.Facts.Slope.Part218
public import Growth1324.Lower.Data.Facts.Slope.Part222
public import Growth1324.Lower.Data.Facts.Slope.Part226
public import Growth1324.Lower.Data.Facts.Slope.Part230
public import Growth1324.Lower.Data.Facts.Slope.Part234
public import Growth1324.Lower.Data.Facts.Slope.Part238
public import Growth1324.Lower.Data.Facts.Slope.Part242
public import Growth1324.Lower.Data.Facts.Slope.Part246
public import Growth1324.Lower.Data.Facts.Slope.Part250
public import Growth1324.Lower.Data.Facts.Slope.Part254
public import Growth1324.Lower.Data.Facts.Slope.Part258
public import Growth1324.Lower.Data.Facts.Slope.Part262
public import Growth1324.Lower.Data.Facts.Slope.Part266
public import Growth1324.Lower.Data.Facts.Slope.Part270
public import Growth1324.Lower.Data.Facts.Slope.Part274
public import Growth1324.Lower.Data.Facts.Slope.Part278
public import Growth1324.Lower.Data.Facts.Slope.Part282
public import Growth1324.Lower.Data.Facts.Slope.Part286
public import Growth1324.Lower.Data.Facts.Slope.Part290
public import Growth1324.Lower.Data.Facts.Slope.Part294
public import Growth1324.Lower.Data.Facts.Slope.Part298
public import Growth1324.Lower.Data.Facts.Slope.Part302
public import Growth1324.Lower.Data.Facts.Slope.Part306
public import Growth1324.Lower.Data.Facts.Slope.Part310
public import Growth1324.Lower.Data.Facts.Slope.Part314
public import Growth1324.Lower.Data.Facts.Slope.Part318
public import Growth1324.Lower.Data.Facts.Slope.Part322
public import Growth1324.Lower.Data.Facts.Slope.Part326
public import Growth1324.Lower.Data.Facts.Slope.Part330
public import Growth1324.Lower.Data.Facts.Slope.Part334
public import Growth1324.Lower.Data.Facts.Slope.Part338
public import Growth1324.Lower.Data.Facts.Slope.Part342

/-! # Spans of 43 pages, 174 to 342

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list174 : List Wide := [Page174.cells1740,Page174.cells1741,Page174.cells1742,Page174.cells1743,Page174.cells1744,Page174.cells1745,Page174.cells1746,Page174.cells1747,Page174.cells1748,Page174.cells1749]

noncomputable def total174 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 411678899643)),(.ofNat (nat_lit 411678931655)),true⟩,⟨(.ofNat (nat_lit 1006823225359)),(.ofNat (nat_lit 1006823257372)),true⟩,⟨(.ofNat (nat_lit 6654249465004710)),(.ofNat (nat_lit 6654249465036721)),true⟩,⟨(.ofNat (nat_lit 2356087120992135)),(.ofNat (nat_lit 2356087121024146)),true⟩,⟨(.ofNat (nat_lit 512261850817578)),(.ofNat (nat_lit 512261850849591)),true⟩,⟨(.ofNat (nat_lit 869056495995565)),(.ofNat (nat_lit 869056496027579)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 90463367949607075)),(.ofNat (nat_lit 90463368021864553)),true⟩,⟨(.ofNat (nat_lit 32009631510580692)),(.ofNat (nat_lit 32009631538525494)),true⟩,⟨(.ofNat (nat_lit 6942123938337655)),(.ofNat (nat_lit 6942123944925015)),true⟩,⟨(.ofNat (nat_lit 11659541640398603)),(.ofNat (nat_lit 11659541650979577)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 249306908153)),(.ofNat (nat_lit 249306940164)),true⟩,⟨(.ofNat (nat_lit 512269592553)),(.ofNat (nat_lit 512269624565)),true⟩,⟨(.ofNat (nat_lit 599047312215869)),(.ofNat (nat_lit 599047312247883)),true⟩,⟨(.ofNat (nat_lit 186655199116203)),(.ofNat (nat_lit 186655199148214)),true⟩,⟨(.ofNat (nat_lit 45099358127164)),(.ofNat (nat_lit 45099358159175)),true⟩,⟨(.ofNat (nat_lit 59342326808396)),(.ofNat (nat_lit 59342326840409)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6077202218537490)),(.ofNat (nat_lit 6077202226131640)),true⟩,⟨(.ofNat (nat_lit 1742665355160181)),(.ofNat (nat_lit 1742665357258389)),true⟩,⟨(.ofNat (nat_lit 384195203059097)),(.ofNat (nat_lit 384195203524395)),true⟩,⟨(.ofNat (nat_lit 503674707700308)),(.ofNat (nat_lit 503674708299822)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 192094516378029728930)),(.ofNat (nat_lit 192094516378029731650)),true⟩⟩

theorem page174 : Span 1740 1750 list174 total174 :=
  ⟨.link (by decide +kernel) Page174.sums1740 <|
    .link (by decide +kernel) Page174.sums1741 <|
    .link (by decide +kernel) Page174.sums1742 <|
    .link (by decide +kernel) Page174.sums1743 <|
    .link (by decide +kernel) Page174.sums1744 <|
    .link (by decide +kernel) Page174.sums1745 <|
    .link (by decide +kernel) Page174.sums1746 <|
    .link (by decide +kernel) Page174.sums1747 <|
    .link (by decide +kernel) Page174.sums1748 <|
    .link (by decide +kernel) Page174.sums1749 <| .nil 1750,
    by decide +kernel⟩

noncomputable def list178 : List Wide := [Page178.cells1780,Page178.cells1781,Page178.cells1782,Page178.cells1783,Page178.cells1784,Page178.cells1785,Page178.cells1786,Page178.cells1787,Page178.cells1788,Page178.cells1789]

noncomputable def total178 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 61441162442)),(.ofNat (nat_lit 61441194453)),true⟩,⟨(.ofNat (nat_lit 147880801642)),(.ofNat (nat_lit 147880833654)),true⟩,⟨(.ofNat (nat_lit 166057694321884)),(.ofNat (nat_lit 166057694353894)),true⟩,⟨(.ofNat (nat_lit 62166108823992)),(.ofNat (nat_lit 62166108856005)),true⟩,⟨(.ofNat (nat_lit 13774984685933)),(.ofNat (nat_lit 13774984717946)),true⟩,⟨(.ofNat (nat_lit 24974331940466)),(.ofNat (nat_lit 24974331972477)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1313684761113984)),(.ofNat (nat_lit 1313684761881322)),true⟩,⟨(.ofNat (nat_lit 493518933745719)),(.ofNat (nat_lit 493518934111841)),true⟩,⟨(.ofNat (nat_lit 110311532198019)),(.ofNat (nat_lit 110311532316178)),true⟩,⟨(.ofNat (nat_lit 193476999229386)),(.ofNat (nat_lit 193476999400189)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 940700044)),(.ofNat (nat_lit 940732054)),true⟩,⟨(.ofNat (nat_lit 2103551612)),(.ofNat (nat_lit 2103583622)),true⟩,⟨(.ofNat (nat_lit 719438885388)),(.ofNat (nat_lit 719438917398)),true⟩,⟨(.ofNat (nat_lit 355435874781)),(.ofNat (nat_lit 355435906791)),true⟩,⟨(.ofNat (nat_lit 78610362016)),(.ofNat (nat_lit 78610394026)),true⟩,⟨(.ofNat (nat_lit 173625491735)),(.ofNat (nat_lit 173625523745)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5885901350768)),(.ofNat (nat_lit 5885901385400)),true⟩,⟨(.ofNat (nat_lit 2744126690734)),(.ofNat (nat_lit 2744126724034)),true⟩,⟨(.ofNat (nat_lit 589512478954)),(.ofNat (nat_lit 589512511240)),true⟩,⟨(.ofNat (nat_lit 1259332812614)),(.ofNat (nat_lit 1259332845236)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 179794455186607175441)),(.ofNat (nat_lit 179794455186607178161)),true⟩⟩

theorem page178 : Span 1780 1790 list178 total178 :=
  ⟨.link (by decide +kernel) Page178.sums1780 <|
    .link (by decide +kernel) Page178.sums1781 <|
    .link (by decide +kernel) Page178.sums1782 <|
    .link (by decide +kernel) Page178.sums1783 <|
    .link (by decide +kernel) Page178.sums1784 <|
    .link (by decide +kernel) Page178.sums1785 <|
    .link (by decide +kernel) Page178.sums1786 <|
    .link (by decide +kernel) Page178.sums1787 <|
    .link (by decide +kernel) Page178.sums1788 <|
    .link (by decide +kernel) Page178.sums1789 <| .nil 1790,
    by decide +kernel⟩

noncomputable def list182 : List Wide := [Page182.cells1820,Page182.cells1821,Page182.cells1822,Page182.cells1823,Page182.cells1824,Page182.cells1825,Page182.cells1826,Page182.cells1827,Page182.cells1828,Page182.cells1829]

noncomputable def total182 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 79675712433)),(.ofNat (nat_lit 79675744445)),true⟩,⟨(.ofNat (nat_lit 191231917697)),(.ofNat (nat_lit 191231949709)),true⟩,⟨(.ofNat (nat_lit 201623936298720)),(.ofNat (nat_lit 201623936330732)),true⟩,⟨(.ofNat (nat_lit 77097458045317)),(.ofNat (nat_lit 77097458077330)),true⟩,⟨(.ofNat (nat_lit 16471170047766)),(.ofNat (nat_lit 16471170079777)),true⟩,⟨(.ofNat (nat_lit 31261121023976)),(.ofNat (nat_lit 31261121055989)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1563839896044605)),(.ofNat (nat_lit 1563839896946452)),true⟩,⟨(.ofNat (nat_lit 598241855998976)),(.ofNat (nat_lit 598241856430990)),true⟩,⟨(.ofNat (nat_lit 129780594668070)),(.ofNat (nat_lit 129780594802163)),true⟩,⟨(.ofNat (nat_lit 236435156397808)),(.ofNat (nat_lit 236435156596648)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1214229789)),(.ofNat (nat_lit 1214261799)),true⟩,⟨(.ofNat (nat_lit 2716209199)),(.ofNat (nat_lit 2716241210)),true⟩,⟨(.ofNat (nat_lit 1005726587350)),(.ofNat (nat_lit 1005726619360)),true⟩,⟨(.ofNat (nat_lit 524776834527)),(.ofNat (nat_lit 524776866537)),true⟩,⟨(.ofNat (nat_lit 102438727480)),(.ofNat (nat_lit 102438759490)),true⟩,⟨(.ofNat (nat_lit 252470388896)),(.ofNat (nat_lit 252470420906)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8425467255117)),(.ofNat (nat_lit 8425467291036)),true⟩,⟨(.ofNat (nat_lit 4148953235748)),(.ofNat (nat_lit 4148953269764)),true⟩,⟨(.ofNat (nat_lit 786261593930)),(.ofNat (nat_lit 786261626324)),true⟩,⟨(.ofNat (nat_lit 1878059502983)),(.ofNat (nat_lit 1878059535925)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 226298092796851131542)),(.ofNat (nat_lit 226298092796851134262)),true⟩⟩

theorem page182 : Span 1820 1830 list182 total182 :=
  ⟨.link (by decide +kernel) Page182.sums1820 <|
    .link (by decide +kernel) Page182.sums1821 <|
    .link (by decide +kernel) Page182.sums1822 <|
    .link (by decide +kernel) Page182.sums1823 <|
    .link (by decide +kernel) Page182.sums1824 <|
    .link (by decide +kernel) Page182.sums1825 <|
    .link (by decide +kernel) Page182.sums1826 <|
    .link (by decide +kernel) Page182.sums1827 <|
    .link (by decide +kernel) Page182.sums1828 <|
    .link (by decide +kernel) Page182.sums1829 <| .nil 1830,
    by decide +kernel⟩

noncomputable def list186 : List Wide := [Page186.cells1860,Page186.cells1861,Page186.cells1862,Page186.cells1863,Page186.cells1864,Page186.cells1865,Page186.cells1866,Page186.cells1867,Page186.cells1868,Page186.cells1869]

noncomputable def total186 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 133675391068)),(.ofNat (nat_lit 133675423081)),true⟩,⟨(.ofNat (nat_lit 322089352196)),(.ofNat (nat_lit 322089384210)),true⟩,⟨(.ofNat (nat_lit 405061201469925)),(.ofNat (nat_lit 405061201501936)),true⟩,⟨(.ofNat (nat_lit 154711893539498)),(.ofNat (nat_lit 154711893571512)),true⟩,⟨(.ofNat (nat_lit 32574238699993)),(.ofNat (nat_lit 32574238732007)),true⟩,⟨(.ofNat (nat_lit 62061106528506)),(.ofNat (nat_lit 62061106560521)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3180138397912979)),(.ofNat (nat_lit 3180138399737519)),true⟩,⟨(.ofNat (nat_lit 1215602079376140)),(.ofNat (nat_lit 1215602080227818)),true⟩,⟨(.ofNat (nat_lit 260396521884353)),(.ofNat (nat_lit 260396522123876)),true⟩,⟨(.ofNat (nat_lit 477130777197698)),(.ofNat (nat_lit 477130777569539)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1070401235)),(.ofNat (nat_lit 1070433245)),true⟩,⟨(.ofNat (nat_lit 2415544767)),(.ofNat (nat_lit 2415576777)),true⟩,⟨(.ofNat (nat_lit 944000254674)),(.ofNat (nat_lit 944000286684)),true⟩,⟨(.ofNat (nat_lit 507538628411)),(.ofNat (nat_lit 507538660423)),true⟩,⟨(.ofNat (nat_lit 89981934562)),(.ofNat (nat_lit 89981966573)),true⟩,⟨(.ofNat (nat_lit 245579152900)),(.ofNat (nat_lit 245579184911)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8038888762651)),(.ofNat (nat_lit 8038888798365)),true⟩,⟨(.ofNat (nat_lit 4089905960766)),(.ofNat (nat_lit 4089905994737)),true⟩,⟨(.ofNat (nat_lit 702444371040)),(.ofNat (nat_lit 702444403389)),true⟩,⟨(.ofNat (nat_lit 1868897303550)),(.ofNat (nat_lit 1868897336475)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 365294443278555311235)),(.ofNat (nat_lit 365294443278555313955)),true⟩⟩

theorem page186 : Span 1860 1870 list186 total186 :=
  ⟨.link (by decide +kernel) Page186.sums1860 <|
    .link (by decide +kernel) Page186.sums1861 <|
    .link (by decide +kernel) Page186.sums1862 <|
    .link (by decide +kernel) Page186.sums1863 <|
    .link (by decide +kernel) Page186.sums1864 <|
    .link (by decide +kernel) Page186.sums1865 <|
    .link (by decide +kernel) Page186.sums1866 <|
    .link (by decide +kernel) Page186.sums1867 <|
    .link (by decide +kernel) Page186.sums1868 <|
    .link (by decide +kernel) Page186.sums1869 <| .nil 1870,
    by decide +kernel⟩

noncomputable def list190 : List Wide := [Page190.cells1900,Page190.cells1901,Page190.cells1902,Page190.cells1903,Page190.cells1904,Page190.cells1905,Page190.cells1906,Page190.cells1907,Page190.cells1908,Page190.cells1909]

noncomputable def total190 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 65723785750)),(.ofNat (nat_lit 65723817763)),true⟩,⟨(.ofNat (nat_lit 158082818011)),(.ofNat (nat_lit 158082850023)),true⟩,⟨(.ofNat (nat_lit 185417469870351)),(.ofNat (nat_lit 185417469902363)),true⟩,⟨(.ofNat (nat_lit 69194117384566)),(.ofNat (nat_lit 69194117416580)),true⟩,⟨(.ofNat (nat_lit 15386136120035)),(.ofNat (nat_lit 15386136152046)),true⟩,⟨(.ofNat (nat_lit 27645034166624)),(.ofNat (nat_lit 27645034198636)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1458335210639676)),(.ofNat (nat_lit 1458335211485637)),true⟩,⟨(.ofNat (nat_lit 546678768116957)),(.ofNat (nat_lit 546678768518751)),true⟩,⟨(.ofNat (nat_lit 122499871132260)),(.ofNat (nat_lit 122499871259872)),true⟩,⟨(.ofNat (nat_lit 213523577493489)),(.ofNat (nat_lit 213523577678813)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1324643540)),(.ofNat (nat_lit 1324675551)),true⟩,⟨(.ofNat (nat_lit 2959031012)),(.ofNat (nat_lit 2959063023)),true⟩,⟨(.ofNat (nat_lit 1122554154655)),(.ofNat (nat_lit 1122554186665)),true⟩,⟨(.ofNat (nat_lit 544844849025)),(.ofNat (nat_lit 544844881035)),true⟩,⟨(.ofNat (nat_lit 123708048326)),(.ofNat (nat_lit 123708080336)),true⟩,⟨(.ofNat (nat_lit 260748299959)),(.ofNat (nat_lit 260748331969)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9285950966028)),(.ofNat (nat_lit 9285951002287)),true⟩,⟨(.ofNat (nat_lit 4243913144807)),(.ofNat (nat_lit 4243913178848)),true⟩,⟨(.ofNat (nat_lit 941699501554)),(.ofNat (nat_lit 941699534019)),true⟩,⟨(.ofNat (nat_lit 1907119656487)),(.ofNat (nat_lit 1907119689435)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 192537950651596460578)),(.ofNat (nat_lit 192537950651596463298)),true⟩⟩

theorem page190 : Span 1900 1910 list190 total190 :=
  ⟨.link (by decide +kernel) Page190.sums1900 <|
    .link (by decide +kernel) Page190.sums1901 <|
    .link (by decide +kernel) Page190.sums1902 <|
    .link (by decide +kernel) Page190.sums1903 <|
    .link (by decide +kernel) Page190.sums1904 <|
    .link (by decide +kernel) Page190.sums1905 <|
    .link (by decide +kernel) Page190.sums1906 <|
    .link (by decide +kernel) Page190.sums1907 <|
    .link (by decide +kernel) Page190.sums1908 <|
    .link (by decide +kernel) Page190.sums1909 <| .nil 1910,
    by decide +kernel⟩

noncomputable def list194 : List Wide := [Page194.cells1940,Page194.cells1941,Page194.cells1942,Page194.cells1943,Page194.cells1944,Page194.cells1945,Page194.cells1946,Page194.cells1947,Page194.cells1948,Page194.cells1949]

noncomputable def total194 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 72458080920)),(.ofNat (nat_lit 72458112931)),true⟩,⟨(.ofNat (nat_lit 173358847813)),(.ofNat (nat_lit 173358879826)),true⟩,⟨(.ofNat (nat_lit 216072113039586)),(.ofNat (nat_lit 216072113071597)),true⟩,⟨(.ofNat (nat_lit 79537738179135)),(.ofNat (nat_lit 79537738211146)),true⟩,⟨(.ofNat (nat_lit 18127747762605)),(.ofNat (nat_lit 18127747794617)),true⟩,⟨(.ofNat (nat_lit 31179578748667)),(.ofNat (nat_lit 31179578780679)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1661760225694228)),(.ofNat (nat_lit 1661760226637476)),true⟩,⟨(.ofNat (nat_lit 616859122546390)),(.ofNat (nat_lit 616859122992979)),true⟩,⟨(.ofNat (nat_lit 140988017668164)),(.ofNat (nat_lit 140988017808715)),true⟩,⟨(.ofNat (nat_lit 237688271931696)),(.ofNat (nat_lit 237688272134852)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2500381931)),(.ofNat (nat_lit 2500413941)),true⟩,⟨(.ofNat (nat_lit 5585612654)),(.ofNat (nat_lit 5585644664)),true⟩,⟨(.ofNat (nat_lit 2614864840423)),(.ofNat (nat_lit 2614864872433)),true⟩,⟨(.ofNat (nat_lit 1186866980198)),(.ofNat (nat_lit 1186867012208)),true⟩,⟨(.ofNat (nat_lit 303290036487)),(.ofNat (nat_lit 303290068497)),true⟩,⟨(.ofNat (nat_lit 543895162127)),(.ofNat (nat_lit 543895194137)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22027338112127)),(.ofNat (nat_lit 22027338154189)),true⟩,⟨(.ofNat (nat_lit 9442384055758)),(.ofNat (nat_lit 9442384092274)),true⟩,⟨(.ofNat (nat_lit 2357572366650)),(.ofNat (nat_lit 2357572399803)),true⟩,⟨(.ofNat (nat_lit 4062715631449)),(.ofNat (nat_lit 4062715665458)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 183992506484601798690)),(.ofNat (nat_lit 183992506484601801411)),true⟩⟩

theorem page194 : Span 1940 1950 list194 total194 :=
  ⟨.link (by decide +kernel) Page194.sums1940 <|
    .link (by decide +kernel) Page194.sums1941 <|
    .link (by decide +kernel) Page194.sums1942 <|
    .link (by decide +kernel) Page194.sums1943 <|
    .link (by decide +kernel) Page194.sums1944 <|
    .link (by decide +kernel) Page194.sums1945 <|
    .link (by decide +kernel) Page194.sums1946 <|
    .link (by decide +kernel) Page194.sums1947 <|
    .link (by decide +kernel) Page194.sums1948 <|
    .link (by decide +kernel) Page194.sums1949 <| .nil 1950,
    by decide +kernel⟩

noncomputable def list198 : List Wide := [Page198.cells1980,Page198.cells1981,Page198.cells1982,Page198.cells1983,Page198.cells1984,Page198.cells1985,Page198.cells1986,Page198.cells1987,Page198.cells1988,Page198.cells1989]

noncomputable def total198 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 103113240595)),(.ofNat (nat_lit 103113272608)),true⟩,⟨(.ofNat (nat_lit 247021653053)),(.ofNat (nat_lit 247021685067)),true⟩,⟨(.ofNat (nat_lit 287444806661152)),(.ofNat (nat_lit 287444806693165)),true⟩,⟨(.ofNat (nat_lit 108641148106200)),(.ofNat (nat_lit 108641148138212)),true⟩,⟨(.ofNat (nat_lit 23701396568894)),(.ofNat (nat_lit 23701396600909)),true⟩,⟨(.ofNat (nat_lit 43334655271344)),(.ofNat (nat_lit 43334655303357)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2207159722984810)),(.ofNat (nat_lit 2207159724247215)),true⟩,⟨(.ofNat (nat_lit 837320466079149)),(.ofNat (nat_lit 837320466674880)),true⟩,⟨(.ofNat (nat_lit 184687700026915)),(.ofNat (nat_lit 184687700203833)),true⟩,⟨(.ofNat (nat_lit 327391972396122)),(.ofNat (nat_lit 327391972662021)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1262885244)),(.ofNat (nat_lit 1262917254)),true⟩,⟨(.ofNat (nat_lit 2824898045)),(.ofNat (nat_lit 2824930055)),true⟩,⟨(.ofNat (nat_lit 957349669123)),(.ofNat (nat_lit 957349701134)),true⟩,⟨(.ofNat (nat_lit 496924458517)),(.ofNat (nat_lit 496924490527)),true⟩,⟨(.ofNat (nat_lit 100817236017)),(.ofNat (nat_lit 100817268027)),true⟩,⟨(.ofNat (nat_lit 240486305691)),(.ofNat (nat_lit 240486337702)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7734225702960)),(.ofNat (nat_lit 7734225738411)),true⟩,⟨(.ofNat (nat_lit 3776269337731)),(.ofNat (nat_lit 3776269371498)),true⟩,⟨(.ofNat (nat_lit 746988541086)),(.ofNat (nat_lit 746988573445)),true⟩,⟨(.ofNat (nat_lit 1717169906259)),(.ofNat (nat_lit 1717169939089)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 319566818330352664399)),(.ofNat (nat_lit 319566818330352667120)),true⟩⟩

theorem page198 : Span 1980 1990 list198 total198 :=
  ⟨.link (by decide +kernel) Page198.sums1980 <|
    .link (by decide +kernel) Page198.sums1981 <|
    .link (by decide +kernel) Page198.sums1982 <|
    .link (by decide +kernel) Page198.sums1983 <|
    .link (by decide +kernel) Page198.sums1984 <|
    .link (by decide +kernel) Page198.sums1985 <|
    .link (by decide +kernel) Page198.sums1986 <|
    .link (by decide +kernel) Page198.sums1987 <|
    .link (by decide +kernel) Page198.sums1988 <|
    .link (by decide +kernel) Page198.sums1989 <| .nil 1990,
    by decide +kernel⟩

noncomputable def list202 : List Wide := [Page202.cells2020,Page202.cells2021,Page202.cells2022,Page202.cells2023,Page202.cells2024,Page202.cells2025,Page202.cells2026,Page202.cells2027,Page202.cells2028,Page202.cells2029]

noncomputable def total202 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 78736400170)),(.ofNat (nat_lit 78736432181)),true⟩,⟨(.ofNat (nat_lit 188571214322)),(.ofNat (nat_lit 188571246333)),true⟩,⟨(.ofNat (nat_lit 194385361455505)),(.ofNat (nat_lit 194385361487516)),true⟩,⟨(.ofNat (nat_lit 73598054680260)),(.ofNat (nat_lit 73598054712274)),true⟩,⟨(.ofNat (nat_lit 15830268754336)),(.ofNat (nat_lit 15830268786348)),true⟩,⟨(.ofNat (nat_lit 29562357837571)),(.ofNat (nat_lit 29562357869582)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1432653853907838)),(.ofNat (nat_lit 1432653854722128)),true⟩,⟨(.ofNat (nat_lit 545980223592250)),(.ofNat (nat_lit 545980223987780)),true⟩,⟨(.ofNat (nat_lit 119144260792024)),(.ofNat (nat_lit 119144260917786)),true⟩,⟨(.ofNat (nat_lit 214961285078816)),(.ofNat (nat_lit 214961285262814)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 116326903)),(.ofNat (nat_lit 116358913)),true⟩,⟨(.ofNat (nat_lit 261530769)),(.ofNat (nat_lit 261562779)),true⟩,⟨(.ofNat (nat_lit 80725126298)),(.ofNat (nat_lit 80725158308)),true⟩,⟨(.ofNat (nat_lit 41095165917)),(.ofNat (nat_lit 41095197927)),true⟩,⟨(.ofNat (nat_lit 8385581260)),(.ofNat (nat_lit 8385613271)),true⟩,⟨(.ofNat (nat_lit 19972151095)),(.ofNat (nat_lit 19972183105)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 633871598240)),(.ofNat (nat_lit 633871630503)),true⟩,⟨(.ofNat (nat_lit 304646741399)),(.ofNat (nat_lit 304646773537)),true⟩,⟨(.ofNat (nat_lit 60213514661)),(.ofNat (nat_lit 60213546697)),true⟩,⟨(.ofNat (nat_lit 139089991933)),(.ofNat (nat_lit 139090024002)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 292949825735724713755)),(.ofNat (nat_lit 292949825735724716475)),true⟩⟩

theorem page202 : Span 2020 2030 list202 total202 :=
  ⟨.link (by decide +kernel) Page202.sums2020 <|
    .link (by decide +kernel) Page202.sums2021 <|
    .link (by decide +kernel) Page202.sums2022 <|
    .link (by decide +kernel) Page202.sums2023 <|
    .link (by decide +kernel) Page202.sums2024 <|
    .link (by decide +kernel) Page202.sums2025 <|
    .link (by decide +kernel) Page202.sums2026 <|
    .link (by decide +kernel) Page202.sums2027 <|
    .link (by decide +kernel) Page202.sums2028 <|
    .link (by decide +kernel) Page202.sums2029 <| .nil 2030,
    by decide +kernel⟩

noncomputable def list206 : List Wide := [Page206.cells2060,Page206.cells2061,Page206.cells2062,Page206.cells2063,Page206.cells2064,Page206.cells2065,Page206.cells2066,Page206.cells2067,Page206.cells2068,Page206.cells2069]

noncomputable def total206 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 92692993888)),(.ofNat (nat_lit 92693025902)),true⟩,⟨(.ofNat (nat_lit 227224461928)),(.ofNat (nat_lit 227224493944)),true⟩,⟨(.ofNat (nat_lit 388059866489738)),(.ofNat (nat_lit 388059866521752)),true⟩,⟨(.ofNat (nat_lit 145958139517135)),(.ofNat (nat_lit 145958139549148)),true⟩,⟨(.ofNat (nat_lit 31184336518841)),(.ofNat (nat_lit 31184336550855)),true⟩,⟨(.ofNat (nat_lit 57970262029931)),(.ofNat (nat_lit 57970262061942)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3546031261624273)),(.ofNat (nat_lit 3546031263818466)),true⟩,⟨(.ofNat (nat_lit 1327856835589878)),(.ofNat (nat_lit 1327856836565907)),true⟩,⟨(.ofNat (nat_lit 287205465858553)),(.ofNat (nat_lit 287205466125134)),true⟩,⟨(.ofNat (nat_lit 513371453310044)),(.ofNat (nat_lit 513371453725567)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5251221505)),(.ofNat (nat_lit 5251253515)),true⟩,⟨(.ofNat (nat_lit 11757418002)),(.ofNat (nat_lit 11757450013)),true⟩,⟨(.ofNat (nat_lit 5334294514376)),(.ofNat (nat_lit 5334294546386)),true⟩,⟨(.ofNat (nat_lit 2748907908113)),(.ofNat (nat_lit 2748907940124)),true⟩,⟨(.ofNat (nat_lit 520839100174)),(.ofNat (nat_lit 520839132184)),true⟩,⟨(.ofNat (nat_lit 1280061804780)),(.ofNat (nat_lit 1280061836791)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 46320028880141)),(.ofNat (nat_lit 46320028935410)),true⟩,⟨(.ofNat (nat_lit 22579588615314)),(.ofNat (nat_lit 22579588659040)),true⟩,⟨(.ofNat (nat_lit 4132771264196)),(.ofNat (nat_lit 4132771298358)),true⟩,⟨(.ofNat (nat_lit 9907537234544)),(.ofNat (nat_lit 9907537271763)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 264671034298700446644)),(.ofNat (nat_lit 264671034298700449364)),true⟩⟩

theorem page206 : Span 2060 2070 list206 total206 :=
  ⟨.link (by decide +kernel) Page206.sums2060 <|
    .link (by decide +kernel) Page206.sums2061 <|
    .link (by decide +kernel) Page206.sums2062 <|
    .link (by decide +kernel) Page206.sums2063 <|
    .link (by decide +kernel) Page206.sums2064 <|
    .link (by decide +kernel) Page206.sums2065 <|
    .link (by decide +kernel) Page206.sums2066 <|
    .link (by decide +kernel) Page206.sums2067 <|
    .link (by decide +kernel) Page206.sums2068 <|
    .link (by decide +kernel) Page206.sums2069 <| .nil 2070,
    by decide +kernel⟩

noncomputable def list210 : List Wide := [Page210.cells2100,Page210.cells2101,Page210.cells2102,Page210.cells2103,Page210.cells2104,Page210.cells2105,Page210.cells2106,Page210.cells2107,Page210.cells2108,Page210.cells2109]

noncomputable def total210 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 119764112742)),(.ofNat (nat_lit 119764144755)),true⟩,⟨(.ofNat (nat_lit 283270605219)),(.ofNat (nat_lit 283270637236)),true⟩,⟨(.ofNat (nat_lit 344707071202607)),(.ofNat (nat_lit 344707071234622)),true⟩,⟨(.ofNat (nat_lit 127938007105170)),(.ofNat (nat_lit 127938007137184)),true⟩,⟨(.ofNat (nat_lit 28019254173482)),(.ofNat (nat_lit 28019254205495)),true⟩,⟨(.ofNat (nat_lit 49166139617073)),(.ofNat (nat_lit 49166139649089)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2221089056726583)),(.ofNat (nat_lit 2221089057903717)),true⟩,⟨(.ofNat (nat_lit 841000848106853)),(.ofNat (nat_lit 841000848687161)),true⟩,⟨(.ofNat (nat_lit 186663797534419)),(.ofNat (nat_lit 186663797711733)),true⟩,⟨(.ofNat (nat_lit 322814240794191)),(.ofNat (nat_lit 322814241055049)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 228858970)),(.ofNat (nat_lit 228890980)),true⟩,⟨(.ofNat (nat_lit 514627384)),(.ofNat (nat_lit 514659394)),true⟩,⟨(.ofNat (nat_lit 242210990580)),(.ofNat (nat_lit 242211022590)),true⟩,⟨(.ofNat (nat_lit 115805904134)),(.ofNat (nat_lit 115805936144)),true⟩,⟨(.ofNat (nat_lit 25747212226)),(.ofNat (nat_lit 25747244236)),true⟩,⟨(.ofNat (nat_lit 52198524614)),(.ofNat (nat_lit 52198556624)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1982249495796)),(.ofNat (nat_lit 1982249528639)),true⟩,⟨(.ofNat (nat_lit 902060190602)),(.ofNat (nat_lit 902060223008)),true⟩,⟨(.ofNat (nat_lit 193719383160)),(.ofNat (nat_lit 193719415256)),true⟩,⟨(.ofNat (nat_lit 384490050613)),(.ofNat (nat_lit 384490082800)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 403932223471450905285)),(.ofNat (nat_lit 403932223471450908007)),true⟩⟩

theorem page210 : Span 2100 2110 list210 total210 :=
  ⟨.link (by decide +kernel) Page210.sums2100 <|
    .link (by decide +kernel) Page210.sums2101 <|
    .link (by decide +kernel) Page210.sums2102 <|
    .link (by decide +kernel) Page210.sums2103 <|
    .link (by decide +kernel) Page210.sums2104 <|
    .link (by decide +kernel) Page210.sums2105 <|
    .link (by decide +kernel) Page210.sums2106 <|
    .link (by decide +kernel) Page210.sums2107 <|
    .link (by decide +kernel) Page210.sums2108 <|
    .link (by decide +kernel) Page210.sums2109 <| .nil 2110,
    by decide +kernel⟩

noncomputable def list214 : List Wide := [Page214.cells2140,Page214.cells2141,Page214.cells2142,Page214.cells2143,Page214.cells2144,Page214.cells2145,Page214.cells2146,Page214.cells2147,Page214.cells2148,Page214.cells2149]

noncomputable def total214 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 89585695572)),(.ofNat (nat_lit 89585727587)),true⟩,⟨(.ofNat (nat_lit 223397434282)),(.ofNat (nat_lit 223397466293)),true⟩,⟨(.ofNat (nat_lit 588890439495639)),(.ofNat (nat_lit 588890439527652)),true⟩,⟨(.ofNat (nat_lit 219444600761229)),(.ofNat (nat_lit 219444600793242)),true⟩,⟨(.ofNat (nat_lit 46567793656521)),(.ofNat (nat_lit 46567793688531)),true⟩,⟨(.ofNat (nat_lit 85620886732166)),(.ofNat (nat_lit 85620886764179)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6049056052118957)),(.ofNat (nat_lit 6049056056106371)),true⟩,⟨(.ofNat (nat_lit 2237134292435087)),(.ofNat (nat_lit 2237134294135252)),true⟩,⟨(.ofNat (nat_lit 480519244678576)),(.ofNat (nat_lit 480519245116162)),true⟩,⟨(.ofNat (nat_lit 850735269622981)),(.ofNat (nat_lit 850735270318896)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12411682113)),(.ofNat (nat_lit 12411714125)),true⟩,⟨(.ofNat (nat_lit 27803386049)),(.ofNat (nat_lit 27803418060)),true⟩,⟨(.ofNat (nat_lit 18244724279997)),(.ofNat (nat_lit 18244724312009)),true⟩,⟨(.ofNat (nat_lit 9075715651370)),(.ofNat (nat_lit 9075715683381)),true⟩,⟨(.ofNat (nat_lit 1663322106787)),(.ofNat (nat_lit 1663322138800)),true⟩,⟨(.ofNat (nat_lit 3956531501977)),(.ofNat (nat_lit 3956531533990)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 167607071085725)),(.ofNat (nat_lit 167607071211317)),true⟩,⟨(.ofNat (nat_lit 79117187116887)),(.ofNat (nat_lit 79117187193945)),true⟩,⟨(.ofNat (nat_lit 13882274844562)),(.ofNat (nat_lit 13882274884421)),true⟩,⟨(.ofNat (nat_lit 32540429483320)),(.ofNat (nat_lit 32540429533843)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 189837128361673333104)),(.ofNat (nat_lit 189837128361673335825)),true⟩⟩

theorem page214 : Span 2140 2150 list214 total214 :=
  ⟨.link (by decide +kernel) Page214.sums2140 <|
    .link (by decide +kernel) Page214.sums2141 <|
    .link (by decide +kernel) Page214.sums2142 <|
    .link (by decide +kernel) Page214.sums2143 <|
    .link (by decide +kernel) Page214.sums2144 <|
    .link (by decide +kernel) Page214.sums2145 <|
    .link (by decide +kernel) Page214.sums2146 <|
    .link (by decide +kernel) Page214.sums2147 <|
    .link (by decide +kernel) Page214.sums2148 <|
    .link (by decide +kernel) Page214.sums2149 <| .nil 2150,
    by decide +kernel⟩

noncomputable def list218 : List Wide := [Page218.cells2180,Page218.cells2181,Page218.cells2182,Page218.cells2183,Page218.cells2184,Page218.cells2185,Page218.cells2186,Page218.cells2187,Page218.cells2188,Page218.cells2189]

noncomputable def total218 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 72265537208)),(.ofNat (nat_lit 72265569218)),true⟩,⟨(.ofNat (nat_lit 182726693628)),(.ofNat (nat_lit 182726725639)),true⟩,⟨(.ofNat (nat_lit 765578739068460)),(.ofNat (nat_lit 765578739100470)),true⟩,⟨(.ofNat (nat_lit 280817228419915)),(.ofNat (nat_lit 280817228451925)),true⟩,⟨(.ofNat (nat_lit 59467634801247)),(.ofNat (nat_lit 59467634833261)),true⟩,⟨(.ofNat (nat_lit 107319159920116)),(.ofNat (nat_lit 107319159952127)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8920863426884629)),(.ofNat (nat_lit 8920863433251056)),true⟩,⟨(.ofNat (nat_lit 3247870111267435)),(.ofNat (nat_lit 3247870113878672)),true⟩,⟨(.ofNat (nat_lit 695008485720978)),(.ofNat (nat_lit 695008486366323)),true⟩,⟨(.ofNat (nat_lit 1213938068572979)),(.ofNat (nat_lit 1213938069609898)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 28141851213)),(.ofNat (nat_lit 28141883225)),true⟩,⟨(.ofNat (nat_lit 62913161321)),(.ofNat (nat_lit 62913193333)),true⟩,⟨(.ofNat (nat_lit 56423551106718)),(.ofNat (nat_lit 56423551138730)),true⟩,⟨(.ofNat (nat_lit 26237547181571)),(.ofNat (nat_lit 26237547213582)),true⟩,⟨(.ofNat (nat_lit 4566564198643)),(.ofNat (nat_lit 4566564230655)),true⟩,⟨(.ofNat (nat_lit 10530219323074)),(.ofNat (nat_lit 10530219355086)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 539684140393937)),(.ofNat (nat_lit 539684140831765)),true⟩,⟨(.ofNat (nat_lit 238244074935234)),(.ofNat (nat_lit 238244075147167)),true⟩,⟨(.ofNat (nat_lit 38962800096411)),(.ofNat (nat_lit 38962800157155)),true⟩,⟨(.ofNat (nat_lit 89955731969266)),(.ofNat (nat_lit 89955732068195)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 128723033954238793179)),(.ofNat (nat_lit 128723033954238795899)),true⟩⟩

theorem page218 : Span 2180 2190 list218 total218 :=
  ⟨.link (by decide +kernel) Page218.sums2180 <|
    .link (by decide +kernel) Page218.sums2181 <|
    .link (by decide +kernel) Page218.sums2182 <|
    .link (by decide +kernel) Page218.sums2183 <|
    .link (by decide +kernel) Page218.sums2184 <|
    .link (by decide +kernel) Page218.sums2185 <|
    .link (by decide +kernel) Page218.sums2186 <|
    .link (by decide +kernel) Page218.sums2187 <|
    .link (by decide +kernel) Page218.sums2188 <|
    .link (by decide +kernel) Page218.sums2189 <| .nil 2190,
    by decide +kernel⟩

noncomputable def list222 : List Wide := [Page222.cells2220,Page222.cells2221,Page222.cells2222,Page222.cells2223,Page222.cells2224,Page222.cells2225,Page222.cells2226,Page222.cells2227,Page222.cells2228,Page222.cells2229]

noncomputable def total222 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 60930237275)),(.ofNat (nat_lit 60930269287)),true⟩,⟨(.ofNat (nat_lit 146298797710)),(.ofNat (nat_lit 146298829722)),true⟩,⟨(.ofNat (nat_lit 184368132073656)),(.ofNat (nat_lit 184368132105667)),true⟩,⟨(.ofNat (nat_lit 67651287119727)),(.ofNat (nat_lit 67651287151739)),true⟩,⟨(.ofNat (nat_lit 15179077388549)),(.ofNat (nat_lit 15179077420561)),true⟩,⟨(.ofNat (nat_lit 26618076095186)),(.ofNat (nat_lit 26618076127197)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1417904525749408)),(.ofNat (nat_lit 1417904526571452)),true⟩,⟨(.ofNat (nat_lit 525839714457696)),(.ofNat (nat_lit 525839714847961)),true⟩,⟨(.ofNat (nat_lit 118691116225916)),(.ofNat (nat_lit 118691116351117)),true⟩,⟨(.ofNat (nat_lit 203487482441952)),(.ofNat (nat_lit 203487482622016)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 471031052)),(.ofNat (nat_lit 471063062)),true⟩,⟨(.ofNat (nat_lit 1052226586)),(.ofNat (nat_lit 1052258596)),true⟩,⟨(.ofNat (nat_lit 516580085634)),(.ofNat (nat_lit 516580117644)),true⟩,⟨(.ofNat (nat_lit 241896395924)),(.ofNat (nat_lit 241896427934)),true⟩,⟨(.ofNat (nat_lit 57502011799)),(.ofNat (nat_lit 57502043809)),true⟩,⟨(.ofNat (nat_lit 113902549515)),(.ofNat (nat_lit 113902581525)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4552762763951)),(.ofNat (nat_lit 4552762798207)),true⟩,⟨(.ofNat (nat_lit 2016924730327)),(.ofNat (nat_lit 2016924763374)),true⟩,⟨(.ofNat (nat_lit 468853095963)),(.ofNat (nat_lit 468853128217)),true⟩,⟨(.ofNat (nat_lit 895010937885)),(.ofNat (nat_lit 895010970366)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 229534939795499713627)),(.ofNat (nat_lit 229534939795499716347)),true⟩⟩

theorem page222 : Span 2220 2230 list222 total222 :=
  ⟨.link (by decide +kernel) Page222.sums2220 <|
    .link (by decide +kernel) Page222.sums2221 <|
    .link (by decide +kernel) Page222.sums2222 <|
    .link (by decide +kernel) Page222.sums2223 <|
    .link (by decide +kernel) Page222.sums2224 <|
    .link (by decide +kernel) Page222.sums2225 <|
    .link (by decide +kernel) Page222.sums2226 <|
    .link (by decide +kernel) Page222.sums2227 <|
    .link (by decide +kernel) Page222.sums2228 <|
    .link (by decide +kernel) Page222.sums2229 <| .nil 2230,
    by decide +kernel⟩

noncomputable def list226 : List Wide := [Page226.cells2260,Page226.cells2261,Page226.cells2262,Page226.cells2263,Page226.cells2264,Page226.cells2265,Page226.cells2266,Page226.cells2267,Page226.cells2268,Page226.cells2269]

noncomputable def total226 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 58087198967)),(.ofNat (nat_lit 58087230980)),true⟩,⟨(.ofNat (nat_lit 139611836491)),(.ofNat (nat_lit 139611868504)),true⟩,⟨(.ofNat (nat_lit 190167652215373)),(.ofNat (nat_lit 190167652247385)),true⟩,⟨(.ofNat (nat_lit 69245246234787)),(.ofNat (nat_lit 69245246266798)),true⟩,⟨(.ofNat (nat_lit 15715899381790)),(.ofNat (nat_lit 15715899413803)),true⟩,⟨(.ofNat (nat_lit 26993092713428)),(.ofNat (nat_lit 26993092745442)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1476878972718220)),(.ofNat (nat_lit 1476878973575307)),true⟩,⟨(.ofNat (nat_lit 544164291470184)),(.ofNat (nat_lit 544164291874395)),true⟩,⟨(.ofNat (nat_lit 123890961028295)),(.ofNat (nat_lit 123890961157392)),true⟩,⟨(.ofNat (nat_lit 209037308171045)),(.ofNat (nat_lit 209037308356249)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 629697959)),(.ofNat (nat_lit 629729969)),true⟩,⟨(.ofNat (nat_lit 1410057953)),(.ofNat (nat_lit 1410089963)),true⟩,⟨(.ofNat (nat_lit 644921064025)),(.ofNat (nat_lit 644921096035)),true⟩,⟨(.ofNat (nat_lit 292847013324)),(.ofNat (nat_lit 292847045334)),true⟩,⟨(.ofNat (nat_lit 73371966389)),(.ofNat (nat_lit 73371998399)),true⟩,⟨(.ofNat (nat_lit 135824936777)),(.ofNat (nat_lit 135824968787)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5468824677135)),(.ofNat (nat_lit 5468824711687)),true⟩,⟨(.ofNat (nat_lit 2348095412572)),(.ofNat (nat_lit 2348095445723)),true⟩,⟨(.ofNat (nat_lit 574344630718)),(.ofNat (nat_lit 574344663011)),true⟩,⟨(.ofNat (nat_lit 1023409338957)),(.ofNat (nat_lit 1023409371477)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 234435945837272029112)),(.ofNat (nat_lit 234435945837272031832)),true⟩⟩

theorem page226 : Span 2260 2270 list226 total226 :=
  ⟨.link (by decide +kernel) Page226.sums2260 <|
    .link (by decide +kernel) Page226.sums2261 <|
    .link (by decide +kernel) Page226.sums2262 <|
    .link (by decide +kernel) Page226.sums2263 <|
    .link (by decide +kernel) Page226.sums2264 <|
    .link (by decide +kernel) Page226.sums2265 <|
    .link (by decide +kernel) Page226.sums2266 <|
    .link (by decide +kernel) Page226.sums2267 <|
    .link (by decide +kernel) Page226.sums2268 <|
    .link (by decide +kernel) Page226.sums2269 <| .nil 2270,
    by decide +kernel⟩

noncomputable def list230 : List Wide := [Page230.cells2300,Page230.cells2301,Page230.cells2302,Page230.cells2303,Page230.cells2304,Page230.cells2305,Page230.cells2306,Page230.cells2307,Page230.cells2308,Page230.cells2309]

noncomputable def total230 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 83604727623)),(.ofNat (nat_lit 83604759636)),true⟩,⟨(.ofNat (nat_lit 205145120415)),(.ofNat (nat_lit 205145152427)),true⟩,⟨(.ofNat (nat_lit 406382234449432)),(.ofNat (nat_lit 406382234481444)),true⟩,⟨(.ofNat (nat_lit 149320980419785)),(.ofNat (nat_lit 149320980451796)),true⟩,⟨(.ofNat (nat_lit 33297005152161)),(.ofNat (nat_lit 33297005184174)),true⟩,⟨(.ofNat (nat_lit 58252731855598)),(.ofNat (nat_lit 58252731887612)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3738530028559333)),(.ofNat (nat_lit 3738530030859771)),true⟩,⟨(.ofNat (nat_lit 1375634448825654)),(.ofNat (nat_lit 1375634449839173)),true⟩,⟨(.ofNat (nat_lit 307335876843515)),(.ofNat (nat_lit 307335877123484)),true⟩,⟨(.ofNat (nat_lit 525192723933117)),(.ofNat (nat_lit 525192724361635)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4367361525)),(.ofNat (nat_lit 4367393536)),true⟩,⟨(.ofNat (nat_lit 9789671590)),(.ofNat (nat_lit 9789703602)),true⟩,⟨(.ofNat (nat_lit 5354747787769)),(.ofNat (nat_lit 5354747819780)),true⟩,⟨(.ofNat (nat_lit 2492715623351)),(.ofNat (nat_lit 2492715655361)),true⟩,⟨(.ofNat (nat_lit 595348628831)),(.ofNat (nat_lit 595348660842)),true⟩,⟨(.ofNat (nat_lit 1131036607409)),(.ofNat (nat_lit 1131036639419)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 47328681218777)),(.ofNat (nat_lit 47328681274615)),true⟩,⟨(.ofNat (nat_lit 20836267947348)),(.ofNat (nat_lit 20836267990224)),true⟩,⟨(.ofNat (nat_lit 4853942451529)),(.ofNat (nat_lit 4853942486086)),true⟩,⟨(.ofNat (nat_lit 8900482012772)),(.ofNat (nat_lit 8900482049497)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 228185207957266841573)),(.ofNat (nat_lit 228185207957266844293)),true⟩⟩

theorem page230 : Span 2300 2310 list230 total230 :=
  ⟨.link (by decide +kernel) Page230.sums2300 <|
    .link (by decide +kernel) Page230.sums2301 <|
    .link (by decide +kernel) Page230.sums2302 <|
    .link (by decide +kernel) Page230.sums2303 <|
    .link (by decide +kernel) Page230.sums2304 <|
    .link (by decide +kernel) Page230.sums2305 <|
    .link (by decide +kernel) Page230.sums2306 <|
    .link (by decide +kernel) Page230.sums2307 <|
    .link (by decide +kernel) Page230.sums2308 <|
    .link (by decide +kernel) Page230.sums2309 <| .nil 2310,
    by decide +kernel⟩

noncomputable def list234 : List Wide := [Page234.cells2340,Page234.cells2341,Page234.cells2342,Page234.cells2343,Page234.cells2344,Page234.cells2345,Page234.cells2346,Page234.cells2347,Page234.cells2348,Page234.cells2349]

noncomputable def total234 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 121995775337)),(.ofNat (nat_lit 121995807350)),true⟩,⟨(.ofNat (nat_lit 288767000731)),(.ofNat (nat_lit 288767032745)),true⟩,⟨(.ofNat (nat_lit 375969306480741)),(.ofNat (nat_lit 375969306512755)),true⟩,⟨(.ofNat (nat_lit 135625590369373)),(.ofNat (nat_lit 135625590401386)),true⟩,⟨(.ofNat (nat_lit 30830279052407)),(.ofNat (nat_lit 30830279084423)),true⟩,⟨(.ofNat (nat_lit 51707592115122)),(.ofNat (nat_lit 51707592147136)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2428480730338367)),(.ofNat (nat_lit 2428480731627324)),true⟩,⟨(.ofNat (nat_lit 897571453146317)),(.ofNat (nat_lit 897571453773388)),true⟩,⟨(.ofNat (nat_lit 205952943869634)),(.ofNat (nat_lit 205952944061256)),true⟩,⟨(.ofNat (nat_lit 342478046711551)),(.ofNat (nat_lit 342478046991384)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 260777467)),(.ofNat (nat_lit 260809477)),true⟩,⟨(.ofNat (nat_lit 584619894)),(.ofNat (nat_lit 584651904)),true⟩,⟨(.ofNat (nat_lit 275648970267)),(.ofNat (nat_lit 275649002277)),true⟩,⟨(.ofNat (nat_lit 120702733542)),(.ofNat (nat_lit 120702765552)),true⟩,⟨(.ofNat (nat_lit 30874088914)),(.ofNat (nat_lit 30874120924)),true⟩,⟨(.ofNat (nat_lit 54628477049)),(.ofNat (nat_lit 54628509059)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2231158182106)),(.ofNat (nat_lit 2231158215050)),true⟩,⟨(.ofNat (nat_lit 929297488303)),(.ofNat (nat_lit 929297520720)),true⟩,⟨(.ofNat (nat_lit 230899369250)),(.ofNat (nat_lit 230899401363)),true⟩,⟨(.ofNat (nat_lit 396697472910)),(.ofNat (nat_lit 396697505099)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 421671445089606594424)),(.ofNat (nat_lit 421671445089606597144)),true⟩⟩

theorem page234 : Span 2340 2350 list234 total234 :=
  ⟨.link (by decide +kernel) Page234.sums2340 <|
    .link (by decide +kernel) Page234.sums2341 <|
    .link (by decide +kernel) Page234.sums2342 <|
    .link (by decide +kernel) Page234.sums2343 <|
    .link (by decide +kernel) Page234.sums2344 <|
    .link (by decide +kernel) Page234.sums2345 <|
    .link (by decide +kernel) Page234.sums2346 <|
    .link (by decide +kernel) Page234.sums2347 <|
    .link (by decide +kernel) Page234.sums2348 <|
    .link (by decide +kernel) Page234.sums2349 <| .nil 2350,
    by decide +kernel⟩

noncomputable def list238 : List Wide := [Page238.cells2380,Page238.cells2381,Page238.cells2382,Page238.cells2383,Page238.cells2384,Page238.cells2385,Page238.cells2386,Page238.cells2387,Page238.cells2388,Page238.cells2389]

noncomputable def total238 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 74017193423)),(.ofNat (nat_lit 74017225435)),true⟩,⟨(.ofNat (nat_lit 182983911895)),(.ofNat (nat_lit 182983943907)),true⟩,⟨(.ofNat (nat_lit 491446534749963)),(.ofNat (nat_lit 491446534781977)),true⟩,⟨(.ofNat (nat_lit 180039674323944)),(.ofNat (nat_lit 180039674355954)),true⟩,⟨(.ofNat (nat_lit 39432282440783)),(.ofNat (nat_lit 39432282472794)),true⟩,⟨(.ofNat (nat_lit 69418183130375)),(.ofNat (nat_lit 69418183162386)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5080352265368412)),(.ofNat (nat_lit 5080352268741421)),true⟩,⟨(.ofNat (nat_lit 1857093687668558)),(.ofNat (nat_lit 1857093689097850)),true⟩,⟨(.ofNat (nat_lit 407662343236088)),(.ofNat (nat_lit 407662343611158)),true⟩,⟨(.ofNat (nat_lit 700687104362286)),(.ofNat (nat_lit 700687104947956)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9372501623)),(.ofNat (nat_lit 9372533633)),true⟩,⟨(.ofNat (nat_lit 20972139874)),(.ofNat (nat_lit 20972171884)),true⟩,⟨(.ofNat (nat_lit 15931926067550)),(.ofNat (nat_lit 15931926099561)),true⟩,⟨(.ofNat (nat_lit 7483838733761)),(.ofNat (nat_lit 7483838765771)),true⟩,⟨(.ofNat (nat_lit 1609195670053)),(.ofNat (nat_lit 1609195702063)),true⟩,⟨(.ofNat (nat_lit 3214162153181)),(.ofNat (nat_lit 3214162185192)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 149141244293936)),(.ofNat (nat_lit 149141244410212)),true⟩,⟨(.ofNat (nat_lit 66427409516539)),(.ofNat (nat_lit 66427409586894)),true⟩,⟨(.ofNat (nat_lit 13815553495373)),(.ofNat (nat_lit 13815553535322)),true⟩,⟨(.ofNat (nat_lit 26923202510954)),(.ofNat (nat_lit 26923202558503)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 206055550371266862996)),(.ofNat (nat_lit 206055550371266865716)),true⟩⟩

theorem page238 : Span 2380 2390 list238 total238 :=
  ⟨.link (by decide +kernel) Page238.sums2380 <|
    .link (by decide +kernel) Page238.sums2381 <|
    .link (by decide +kernel) Page238.sums2382 <|
    .link (by decide +kernel) Page238.sums2383 <|
    .link (by decide +kernel) Page238.sums2384 <|
    .link (by decide +kernel) Page238.sums2385 <|
    .link (by decide +kernel) Page238.sums2386 <|
    .link (by decide +kernel) Page238.sums2387 <|
    .link (by decide +kernel) Page238.sums2388 <|
    .link (by decide +kernel) Page238.sums2389 <| .nil 2390,
    by decide +kernel⟩

noncomputable def list242 : List Wide := [Page242.cells2420,Page242.cells2421,Page242.cells2422,Page242.cells2423,Page242.cells2424,Page242.cells2425,Page242.cells2426,Page242.cells2427,Page242.cells2428,Page242.cells2429]

noncomputable def total242 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 61655561766)),(.ofNat (nat_lit 61655593781)),true⟩,⟨(.ofNat (nat_lit 146381239608)),(.ofNat (nat_lit 146381271622)),true⟩,⟨(.ofNat (nat_lit 199511152193199)),(.ofNat (nat_lit 199511152225211)),true⟩,⟨(.ofNat (nat_lit 70882587424392)),(.ofNat (nat_lit 70882587456405)),true⟩,⟨(.ofNat (nat_lit 16357705527593)),(.ofNat (nat_lit 16357705559607)),true⟩,⟨(.ofNat (nat_lit 26742906109222)),(.ofNat (nat_lit 26742906141236)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1343296626732921)),(.ofNat (nat_lit 1343296627466905)),true⟩,⟨(.ofNat (nat_lit 489156197337560)),(.ofNat (nat_lit 489156197696777)),true⟩,⟨(.ofNat (nat_lit 113540846833435)),(.ofNat (nat_lit 113540846953289)),true⟩,⟨(.ofNat (nat_lit 184629369951540)),(.ofNat (nat_lit 184629370118937)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 166364114)),(.ofNat (nat_lit 166396124)),true⟩,⟨(.ofNat (nat_lit 372215884)),(.ofNat (nat_lit 372247894)),true⟩,⟨(.ofNat (nat_lit 180354217438)),(.ofNat (nat_lit 180354249448)),true⟩,⟨(.ofNat (nat_lit 74837776323)),(.ofNat (nat_lit 74837808333)),true⟩,⟨(.ofNat (nat_lit 20509785547)),(.ofNat (nat_lit 20509817557)),true⟩,⟨(.ofNat (nat_lit 33086677074)),(.ofNat (nat_lit 33086709084)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1454341111922)),(.ofNat (nat_lit 1454341144551)),true⟩,⟨(.ofNat (nat_lit 574572482221)),(.ofNat (nat_lit 574572514488)),true⟩,⟨(.ofNat (nat_lit 152984578951)),(.ofNat (nat_lit 152984611032)),true⟩,⟨(.ofNat (nat_lit 238861356760)),(.ofNat (nat_lit 238861388881)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 235228628926982438792)),(.ofNat (nat_lit 235228628926982441513)),true⟩⟩

theorem page242 : Span 2420 2430 list242 total242 :=
  ⟨.link (by decide +kernel) Page242.sums2420 <|
    .link (by decide +kernel) Page242.sums2421 <|
    .link (by decide +kernel) Page242.sums2422 <|
    .link (by decide +kernel) Page242.sums2423 <|
    .link (by decide +kernel) Page242.sums2424 <|
    .link (by decide +kernel) Page242.sums2425 <|
    .link (by decide +kernel) Page242.sums2426 <|
    .link (by decide +kernel) Page242.sums2427 <|
    .link (by decide +kernel) Page242.sums2428 <|
    .link (by decide +kernel) Page242.sums2429 <| .nil 2430,
    by decide +kernel⟩

noncomputable def list246 : List Wide := [Page246.cells2460,Page246.cells2461,Page246.cells2462,Page246.cells2463,Page246.cells2464,Page246.cells2465,Page246.cells2466,Page246.cells2467,Page246.cells2468,Page246.cells2469]

noncomputable def total246 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 95563530455)),(.ofNat (nat_lit 95563562468)),true⟩,⟨(.ofNat (nat_lit 232927447633)),(.ofNat (nat_lit 232927479648)),true⟩,⟨(.ofNat (nat_lit 407610588203059)),(.ofNat (nat_lit 407610588235072)),true⟩,⟨(.ofNat (nat_lit 149257316096903)),(.ofNat (nat_lit 149257316128915)),true⟩,⟨(.ofNat (nat_lit 33695488044784)),(.ofNat (nat_lit 33695488076795)),true⟩,⟨(.ofNat (nat_lit 58008283912034)),(.ofNat (nat_lit 58008283944046)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3516262425456563)),(.ofNat (nat_lit 3516262427544975)),true⟩,⟨(.ofNat (nat_lit 1293694205101675)),(.ofNat (nat_lit 1293694206037694)),true⟩,⟨(.ofNat (nat_lit 292240041145145)),(.ofNat (nat_lit 292240041409036)),true⟩,⟨(.ofNat (nat_lit 493486157052434)),(.ofNat (nat_lit 493486157451680)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2375586743)),(.ofNat (nat_lit 2375618753)),true⟩,⟨(.ofNat (nat_lit 5344003160)),(.ofNat (nat_lit 5344035170)),true⟩,⟨(.ofNat (nat_lit 2900942595565)),(.ofNat (nat_lit 2900942627575)),true⟩,⟨(.ofNat (nat_lit 1294972498317)),(.ofNat (nat_lit 1294972530327)),true⟩,⟨(.ofNat (nat_lit 333649239852)),(.ofNat (nat_lit 333649271864)),true⟩,⟨(.ofNat (nat_lit 582887272568)),(.ofNat (nat_lit 582887304578)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 24828153960217)),(.ofNat (nat_lit 24828154003795)),true⟩,⟨(.ofNat (nat_lit 10491540619714)),(.ofNat (nat_lit 10491540656808)),true⟩,⟨(.ofNat (nat_lit 2635288143409)),(.ofNat (nat_lit 2635288176713)),true⟩,⟨(.ofNat (nat_lit 4441965399898)),(.ofNat (nat_lit 4441965434113)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 282820397429703670959)),(.ofNat (nat_lit 282820397429703673679)),true⟩⟩

theorem page246 : Span 2460 2470 list246 total246 :=
  ⟨.link (by decide +kernel) Page246.sums2460 <|
    .link (by decide +kernel) Page246.sums2461 <|
    .link (by decide +kernel) Page246.sums2462 <|
    .link (by decide +kernel) Page246.sums2463 <|
    .link (by decide +kernel) Page246.sums2464 <|
    .link (by decide +kernel) Page246.sums2465 <|
    .link (by decide +kernel) Page246.sums2466 <|
    .link (by decide +kernel) Page246.sums2467 <|
    .link (by decide +kernel) Page246.sums2468 <|
    .link (by decide +kernel) Page246.sums2469 <| .nil 2470,
    by decide +kernel⟩

noncomputable def list250 : List Wide := [Page250.cells2500,Page250.cells2501,Page250.cells2502,Page250.cells2503,Page250.cells2504,Page250.cells2505,Page250.cells2506,Page250.cells2507,Page250.cells2508,Page250.cells2509]

noncomputable def total250 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 143972720931)),(.ofNat (nat_lit 143972752945)),true⟩,⟨(.ofNat (nat_lit 344857734274)),(.ofNat (nat_lit 344857766289)),true⟩,⟨(.ofNat (nat_lit 605219132904820)),(.ofNat (nat_lit 605219132936835)),true⟩,⟨(.ofNat (nat_lit 216021466913017)),(.ofNat (nat_lit 216021466945030)),true⟩,⟨(.ofNat (nat_lit 49591142272680)),(.ofNat (nat_lit 49591142304694)),true⟩,⟨(.ofNat (nat_lit 81412145303473)),(.ofNat (nat_lit 81412145335486)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4542294990968959)),(.ofNat (nat_lit 4542294993515065)),true⟩,⟨(.ofNat (nat_lit 1653150446918075)),(.ofNat (nat_lit 1653150448084439)),true⟩,⟨(.ofNat (nat_lit 380067183904420)),(.ofNat (nat_lit 380067184234821)),true⟩,⟨(.ofNat (nat_lit 621745825447428)),(.ofNat (nat_lit 621745825942685)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2244057427)),(.ofNat (nat_lit 2244089438)),true⟩,⟨(.ofNat (nat_lit 5014338639)),(.ofNat (nat_lit 5014370649)),true⟩,⟨(.ofNat (nat_lit 2853521077117)),(.ofNat (nat_lit 2853521109127)),true⟩,⟨(.ofNat (nat_lit 1212963949639)),(.ofNat (nat_lit 1212963981649)),true⟩,⟨(.ofNat (nat_lit 330493481753)),(.ofNat (nat_lit 330493513763)),true⟩,⟨(.ofNat (nat_lit 529558076186)),(.ofNat (nat_lit 529558108196)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 24054080332360)),(.ofNat (nat_lit 24054080375369)),true⟩,⟨(.ofNat (nat_lit 9712711614194)),(.ofNat (nat_lit 9712711650829)),true⟩,⟨(.ofNat (nat_lit 2573280740933)),(.ofNat (nat_lit 2573280774194)),true⟩,⟨(.ofNat (nat_lit 3990239547798)),(.ofNat (nat_lit 3990239581765)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 398001066669602180478)),(.ofNat (nat_lit 398001066669602183198)),true⟩⟩

theorem page250 : Span 2500 2510 list250 total250 :=
  ⟨.link (by decide +kernel) Page250.sums2500 <|
    .link (by decide +kernel) Page250.sums2501 <|
    .link (by decide +kernel) Page250.sums2502 <|
    .link (by decide +kernel) Page250.sums2503 <|
    .link (by decide +kernel) Page250.sums2504 <|
    .link (by decide +kernel) Page250.sums2505 <|
    .link (by decide +kernel) Page250.sums2506 <|
    .link (by decide +kernel) Page250.sums2507 <|
    .link (by decide +kernel) Page250.sums2508 <|
    .link (by decide +kernel) Page250.sums2509 <| .nil 2510,
    by decide +kernel⟩

noncomputable def list254 : List Wide := [Page254.cells2540,Page254.cells2541,Page254.cells2542,Page254.cells2543,Page254.cells2544,Page254.cells2545,Page254.cells2546,Page254.cells2547,Page254.cells2548,Page254.cells2549]

noncomputable def total254 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 104049273509)),(.ofNat (nat_lit 104049305523)),true⟩,⟨(.ofNat (nat_lit 256091308693)),(.ofNat (nat_lit 256091340705)),true⟩,⟨(.ofNat (nat_lit 613189171526440)),(.ofNat (nat_lit 613189171558450)),true⟩,⟨(.ofNat (nat_lit 223601315270263)),(.ofNat (nat_lit 223601315302275)),true⟩,⟨(.ofNat (nat_lit 50257384936086)),(.ofNat (nat_lit 50257384968099)),true⟩,⟨(.ofNat (nat_lit 85924118896047)),(.ofNat (nat_lit 85924118928061)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5860634200348805)),(.ofNat (nat_lit 5860634203999993)),true⟩,⟨(.ofNat (nat_lit 2141159559861420)),(.ofNat (nat_lit 2141159561439215)),true⟩,⟨(.ofNat (nat_lit 480516029694289)),(.ofNat (nat_lit 480516030115919)),true⟩,⟨(.ofNat (nat_lit 807977159391887)),(.ofNat (nat_lit 807977160042304)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6967810945)),(.ofNat (nat_lit 6967842958)),true⟩,⟨(.ofNat (nat_lit 15577391855)),(.ofNat (nat_lit 15577423865)),true⟩,⟨(.ofNat (nat_lit 10166452100291)),(.ofNat (nat_lit 10166452132301)),true⟩,⟨(.ofNat (nat_lit 4511234018532)),(.ofNat (nat_lit 4511234050542)),true⟩,⟨(.ofNat (nat_lit 1170794057965)),(.ofNat (nat_lit 1170794089975)),true⟩,⟨(.ofNat (nat_lit 1955969744688)),(.ofNat (nat_lit 1955969776699)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 90037517827702)),(.ofNat (nat_lit 90037517905013)),true⟩,⟨(.ofNat (nat_lit 37853167373315)),(.ofNat (nat_lit 37853167425023)),true⟩,⟨(.ofNat (nat_lit 9568720596374)),(.ofNat (nat_lit 9568720633425)),true⟩,⟨(.ofNat (nat_lit 15451462986803)),(.ofNat (nat_lit 15451463026980)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 258020126854156866158)),(.ofNat (nat_lit 258020126854156868878)),true⟩⟩

theorem page254 : Span 2540 2550 list254 total254 :=
  ⟨.link (by decide +kernel) Page254.sums2540 <|
    .link (by decide +kernel) Page254.sums2541 <|
    .link (by decide +kernel) Page254.sums2542 <|
    .link (by decide +kernel) Page254.sums2543 <|
    .link (by decide +kernel) Page254.sums2544 <|
    .link (by decide +kernel) Page254.sums2545 <|
    .link (by decide +kernel) Page254.sums2546 <|
    .link (by decide +kernel) Page254.sums2547 <|
    .link (by decide +kernel) Page254.sums2548 <|
    .link (by decide +kernel) Page254.sums2549 <| .nil 2550,
    by decide +kernel⟩

noncomputable def list258 : List Wide := [Page258.cells2580,Page258.cells2581,Page258.cells2582,Page258.cells2583,Page258.cells2584,Page258.cells2585,Page258.cells2586,Page258.cells2587,Page258.cells2588,Page258.cells2589]

noncomputable def total258 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 63921848153)),(.ofNat (nat_lit 63921880164)),true⟩,⟨(.ofNat (nat_lit 158090061271)),(.ofNat (nat_lit 158090093284)),true⟩,⟨(.ofNat (nat_lit 327787953663399)),(.ofNat (nat_lit 327787953695409)),true⟩,⟨(.ofNat (nat_lit 121493795706824)),(.ofNat (nat_lit 121493795738837)),true⟩,⟨(.ofNat (nat_lit 26329790558513)),(.ofNat (nat_lit 26329790590524)),true⟩,⟨(.ofNat (nat_lit 47398992776385)),(.ofNat (nat_lit 47398992808397)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3052586158972700)),(.ofNat (nat_lit 3052586160900545)),true⟩,⟨(.ofNat (nat_lit 1129830122320246)),(.ofNat (nat_lit 1129830123171282)),true⟩,⟨(.ofNat (nat_lit 246980347595946)),(.ofNat (nat_lit 246980347831865)),true⟩,⟨(.ofNat (nat_lit 431149080692355)),(.ofNat (nat_lit 431149081054093)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4101174144)),(.ofNat (nat_lit 4101206155)),true⟩,⟨(.ofNat (nat_lit 9181555524)),(.ofNat (nat_lit 9181587534)),true⟩,⟨(.ofNat (nat_lit 4847747321588)),(.ofNat (nat_lit 4847747353598)),true⟩,⟨(.ofNat (nat_lit 2301453055453)),(.ofNat (nat_lit 2301453087463)),true⟩,⟨(.ofNat (nat_lit 475541859073)),(.ofNat (nat_lit 475541891083)),true⟩,⟨(.ofNat (nat_lit 1015395789445)),(.ofNat (nat_lit 1015395821456)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 42384497463568)),(.ofNat (nat_lit 42384497522423)),true⟩,⟨(.ofNat (nat_lit 18959042208284)),(.ofNat (nat_lit 18959042252466)),true⟩,⟨(.ofNat (nat_lit 3784616644367)),(.ofNat (nat_lit 3784616678797)),true⟩,⟨(.ofNat (nat_lit 7825387215538)),(.ofNat (nat_lit 7825387252554)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 174089349338507345746)),(.ofNat (nat_lit 174089349338507348466)),true⟩⟩

theorem page258 : Span 2580 2590 list258 total258 :=
  ⟨.link (by decide +kernel) Page258.sums2580 <|
    .link (by decide +kernel) Page258.sums2581 <|
    .link (by decide +kernel) Page258.sums2582 <|
    .link (by decide +kernel) Page258.sums2583 <|
    .link (by decide +kernel) Page258.sums2584 <|
    .link (by decide +kernel) Page258.sums2585 <|
    .link (by decide +kernel) Page258.sums2586 <|
    .link (by decide +kernel) Page258.sums2587 <|
    .link (by decide +kernel) Page258.sums2588 <|
    .link (by decide +kernel) Page258.sums2589 <| .nil 2590,
    by decide +kernel⟩

noncomputable def list262 : List Wide := [Page262.cells2620,Page262.cells2621,Page262.cells2622,Page262.cells2623,Page262.cells2624,Page262.cells2625,Page262.cells2626,Page262.cells2627,Page262.cells2628,Page262.cells2629]

noncomputable def total262 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 78419695268)),(.ofNat (nat_lit 78419727280)),true⟩,⟨(.ofNat (nat_lit 196563650315)),(.ofNat (nat_lit 196563682328)),true⟩,⟨(.ofNat (nat_lit 608914697478025)),(.ofNat (nat_lit 608914697510037)),true⟩,⟨(.ofNat (nat_lit 223469046916211)),(.ofNat (nat_lit 223469046948221)),true⟩,⟨(.ofNat (nat_lit 48438010493623)),(.ofNat (nat_lit 48438010525634)),true⟩,⟨(.ofNat (nat_lit 85631438381414)),(.ofNat (nat_lit 85631438413427)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6300900397001374)),(.ofNat (nat_lit 6300900401206317)),true⟩,⟨(.ofNat (nat_lit 2304066406483230)),(.ofNat (nat_lit 2304066408259905)),true⟩,⟨(.ofNat (nat_lit 502233277943549)),(.ofNat (nat_lit 502233278402253)),true⟩,⟨(.ofNat (nat_lit 865331348201912)),(.ofNat (nat_lit 865331348922457)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12756307717)),(.ofNat (nat_lit 12756339728)),true⟩,⟨(.ofNat (nat_lit 28626966554)),(.ofNat (nat_lit 28626998566)),true⟩,⟨(.ofNat (nat_lit 21106272401669)),(.ofNat (nat_lit 21106272433680)),true⟩,⟨(.ofNat (nat_lit 9531439147153)),(.ofNat (nat_lit 9531439179165)),true⟩,⟨(.ofNat (nat_lit 2002033570604)),(.ofNat (nat_lit 2002033602615)),true⟩,⟨(.ofNat (nat_lit 3884282296007)),(.ofNat (nat_lit 3884282328019)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 190793511973959)),(.ofNat (nat_lit 190793512135228)),true⟩,⟨(.ofNat (nat_lit 81477668550772)),(.ofNat (nat_lit 81477668638394)),true⟩,⟨(.ofNat (nat_lit 16385911910124)),(.ofNat (nat_lit 16385911953178)),true⟩,⟨(.ofNat (nat_lit 31094817292573)),(.ofNat (nat_lit 31094817345521)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 152060570207685285705)),(.ofNat (nat_lit 152060570207685288426)),true⟩⟩

theorem page262 : Span 2620 2630 list262 total262 :=
  ⟨.link (by decide +kernel) Page262.sums2620 <|
    .link (by decide +kernel) Page262.sums2621 <|
    .link (by decide +kernel) Page262.sums2622 <|
    .link (by decide +kernel) Page262.sums2623 <|
    .link (by decide +kernel) Page262.sums2624 <|
    .link (by decide +kernel) Page262.sums2625 <|
    .link (by decide +kernel) Page262.sums2626 <|
    .link (by decide +kernel) Page262.sums2627 <|
    .link (by decide +kernel) Page262.sums2628 <|
    .link (by decide +kernel) Page262.sums2629 <| .nil 2630,
    by decide +kernel⟩

noncomputable def list266 : List Wide := [Page266.cells2660,Page266.cells2661,Page266.cells2662,Page266.cells2663,Page266.cells2664,Page266.cells2665,Page266.cells2666,Page266.cells2667,Page266.cells2668,Page266.cells2669]

noncomputable def total266 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 49900737966)),(.ofNat (nat_lit 49900769978)),true⟩,⟨(.ofNat (nat_lit 125487897596)),(.ofNat (nat_lit 125487929607)),true⟩,⟨(.ofNat (nat_lit 393151989241186)),(.ofNat (nat_lit 393151989273198)),true⟩,⟨(.ofNat (nat_lit 143754864351002)),(.ofNat (nat_lit 143754864383014)),true⟩,⟨(.ofNat (nat_lit 30815980151994)),(.ofNat (nat_lit 30815980184006)),true⟩,⟨(.ofNat (nat_lit 55132992834190)),(.ofNat (nat_lit 55132992866203)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4095997497983532)),(.ofNat (nat_lit 4095997500764932)),true⟩,⟨(.ofNat (nat_lit 1495150608918533)),(.ofNat (nat_lit 1495150610097726)),true⟩,⟨(.ofNat (nat_lit 323352919904786)),(.ofNat (nat_lit 323352920215578)),true⟩,⟨(.ofNat (nat_lit 562255838070329)),(.ofNat (nat_lit 562255838555504)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9479872390)),(.ofNat (nat_lit 9479904401)),true⟩,⟨(.ofNat (nat_lit 21184690466)),(.ofNat (nat_lit 21184722476)),true⟩,⟨(.ofNat (nat_lit 14087987057399)),(.ofNat (nat_lit 14087987089409)),true⟩,⟨(.ofNat (nat_lit 6265224338044)),(.ofNat (nat_lit 6265224370054)),true⟩,⟨(.ofNat (nat_lit 1209023174303)),(.ofNat (nat_lit 1209023206314)),true⟩,⟨(.ofNat (nat_lit 2611544352598)),(.ofNat (nat_lit 2611544384608)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 127339218564721)),(.ofNat (nat_lit 127339218708161)),true⟩,⟨(.ofNat (nat_lit 53246254592897)),(.ofNat (nat_lit 53246254671091)),true⟩,⟨(.ofNat (nat_lit 9736441191738)),(.ofNat (nat_lit 9736441232048)),true⟩,⟨(.ofNat (nat_lit 20676271628233)),(.ofNat (nat_lit 20676271677857)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 123940739651368548285)),(.ofNat (nat_lit 123940739651368551005)),true⟩⟩

theorem page266 : Span 2660 2670 list266 total266 :=
  ⟨.link (by decide +kernel) Page266.sums2660 <|
    .link (by decide +kernel) Page266.sums2661 <|
    .link (by decide +kernel) Page266.sums2662 <|
    .link (by decide +kernel) Page266.sums2663 <|
    .link (by decide +kernel) Page266.sums2664 <|
    .link (by decide +kernel) Page266.sums2665 <|
    .link (by decide +kernel) Page266.sums2666 <|
    .link (by decide +kernel) Page266.sums2667 <|
    .link (by decide +kernel) Page266.sums2668 <|
    .link (by decide +kernel) Page266.sums2669 <| .nil 2670,
    by decide +kernel⟩

noncomputable def list270 : List Wide := [Page270.cells2700,Page270.cells2701,Page270.cells2702,Page270.cells2703,Page270.cells2704,Page270.cells2705,Page270.cells2706,Page270.cells2707,Page270.cells2708,Page270.cells2709]

noncomputable def total270 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 59019100442)),(.ofNat (nat_lit 59019132452)),true⟩,⟨(.ofNat (nat_lit 149398155980)),(.ofNat (nat_lit 149398187990)),true⟩,⟨(.ofNat (nat_lit 550669281570960)),(.ofNat (nat_lit 550669281602972)),true⟩,⟨(.ofNat (nat_lit 200984813887587)),(.ofNat (nat_lit 200984813919599)),true⟩,⟨(.ofNat (nat_lit 43035702494033)),(.ofNat (nat_lit 43035702526043)),true⟩,⟨(.ofNat (nat_lit 76595981107332)),(.ofNat (nat_lit 76595981139343)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5884408066102449)),(.ofNat (nat_lit 5884408070155022)),true⟩,⟨(.ofNat (nat_lit 2141400117693943)),(.ofNat (nat_lit 2141400119388650)),true⟩,⟨(.ofNat (nat_lit 462452426354837)),(.ofNat (nat_lit 462452426788857)),true⟩,⟨(.ofNat (nat_lit 800831453784580)),(.ofNat (nat_lit 800831454468634)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16134591346)),(.ofNat (nat_lit 16134623357)),true⟩,⟨(.ofNat (nat_lit 36153499698)),(.ofNat (nat_lit 36153531710)),true⟩,⟨(.ofNat (nat_lit 26902050786855)),(.ofNat (nat_lit 26902050818868)),true⟩,⟨(.ofNat (nat_lit 11567202877965)),(.ofNat (nat_lit 11567202909979)),true⟩,⟨(.ofNat (nat_lit 2253521471229)),(.ofNat (nat_lit 2253521503241)),true⟩,⟨(.ofNat (nat_lit 4578400657067)),(.ofNat (nat_lit 4578400689079)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 238752670733189)),(.ofNat (nat_lit 238752670973075)),true⟩,⟨(.ofNat (nat_lit 96592149116172)),(.ofNat (nat_lit 96592149231218)),true⟩,⟨(.ofNat (nat_lit 17706757336493)),(.ofNat (nat_lit 17706757383359)),true⟩,⟨(.ofNat (nat_lit 35573225373193)),(.ofNat (nat_lit 35573225435018)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 110014037423700040305)),(.ofNat (nat_lit 110014037423700043029)),true⟩⟩

theorem page270 : Span 2700 2710 list270 total270 :=
  ⟨.link (by decide +kernel) Page270.sums2700 <|
    .link (by decide +kernel) Page270.sums2701 <|
    .link (by decide +kernel) Page270.sums2702 <|
    .link (by decide +kernel) Page270.sums2703 <|
    .link (by decide +kernel) Page270.sums2704 <|
    .link (by decide +kernel) Page270.sums2705 <|
    .link (by decide +kernel) Page270.sums2706 <|
    .link (by decide +kernel) Page270.sums2707 <|
    .link (by decide +kernel) Page270.sums2708 <|
    .link (by decide +kernel) Page270.sums2709 <| .nil 2710,
    by decide +kernel⟩

noncomputable def list274 : List Wide := [Page274.cells2740,Page274.cells2741,Page274.cells2742,Page274.cells2743,Page274.cells2744,Page274.cells2745,Page274.cells2746,Page274.cells2747,Page274.cells2748,Page274.cells2749]

noncomputable def total274 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 54339109996)),(.ofNat (nat_lit 54339142006)),true⟩,⟨(.ofNat (nat_lit 137052082461)),(.ofNat (nat_lit 137052114472)),true⟩,⟨(.ofNat (nat_lit 482637303931230)),(.ofNat (nat_lit 482637303963240)),true⟩,⟨(.ofNat (nat_lit 175615454979857)),(.ofNat (nat_lit 175615455011868)),true⟩,⟨(.ofNat (nat_lit 37730268627471)),(.ofNat (nat_lit 37730268659482)),true⟩,⟨(.ofNat (nat_lit 66594140493312)),(.ofNat (nat_lit 66594140525322)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4994592352372214)),(.ofNat (nat_lit 4994592355754629)),true⟩,⟨(.ofNat (nat_lit 1816622398711882)),(.ofNat (nat_lit 1816622400137531)),true⟩,⟨(.ofNat (nat_lit 393343225761689)),(.ofNat (nat_lit 393343226132808)),true⟩,⟨(.ofNat (nat_lit 678029794245126)),(.ofNat (nat_lit 678029794824382)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13078057174)),(.ofNat (nat_lit 13078089185)),true⟩,⟨(.ofNat (nat_lit 29302805667)),(.ofNat (nat_lit 29302837679)),true⟩,⟨(.ofNat (nat_lit 21863343491454)),(.ofNat (nat_lit 21863343523466)),true⟩,⟨(.ofNat (nat_lit 9071105709447)),(.ofNat (nat_lit 9071105741458)),true⟩,⟨(.ofNat (nat_lit 1831845419419)),(.ofNat (nat_lit 1831845451430)),true⟩,⟨(.ofNat (nat_lit 3496867862275)),(.ofNat (nat_lit 3496867894286)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 190969615325605)),(.ofNat (nat_lit 190969615520317)),true⟩,⟨(.ofNat (nat_lit 74651135984731)),(.ofNat (nat_lit 74651136079321)),true⟩,⟨(.ofNat (nat_lit 14129648405235)),(.ofNat (nat_lit 14129648448738)),true⟩,⟨(.ofNat (nat_lit 26710721719563)),(.ofNat (nat_lit 26710721773312)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 105422080351881883852)),(.ofNat (nat_lit 105422080351881886573)),true⟩⟩

theorem page274 : Span 2740 2750 list274 total274 :=
  ⟨.link (by decide +kernel) Page274.sums2740 <|
    .link (by decide +kernel) Page274.sums2741 <|
    .link (by decide +kernel) Page274.sums2742 <|
    .link (by decide +kernel) Page274.sums2743 <|
    .link (by decide +kernel) Page274.sums2744 <|
    .link (by decide +kernel) Page274.sums2745 <|
    .link (by decide +kernel) Page274.sums2746 <|
    .link (by decide +kernel) Page274.sums2747 <|
    .link (by decide +kernel) Page274.sums2748 <|
    .link (by decide +kernel) Page274.sums2749 <| .nil 2750,
    by decide +kernel⟩

noncomputable def list278 : List Wide := [Page278.cells2780,Page278.cells2781,Page278.cells2782,Page278.cells2783,Page278.cells2784,Page278.cells2785,Page278.cells2786,Page278.cells2787,Page278.cells2788,Page278.cells2789]

noncomputable def total278 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 99685633460)),(.ofNat (nat_lit 99685665472)),true⟩,⟨(.ofNat (nat_lit 258303083656)),(.ofNat (nat_lit 258303115666)),true⟩,⟨(.ofNat (nat_lit 1987690513383570)),(.ofNat (nat_lit 1987690513415581)),true⟩,⟨(.ofNat (nat_lit 714265030153350)),(.ofNat (nat_lit 714265030185361)),true⟩,⟨(.ofNat (nat_lit 153174639347240)),(.ofNat (nat_lit 153174639379250)),true⟩,⟨(.ofNat (nat_lit 266478517560856)),(.ofNat (nat_lit 266478517592866)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 26067417738793292)),(.ofNat (nat_lit 26067417758692707)),true⟩,⟨(.ofNat (nat_lit 9330066454702224)),(.ofNat (nat_lit 9330066462567887)),true⟩,⟨(.ofNat (nat_lit 2009270112607209)),(.ofNat (nat_lit 2009270114480722)),true⟩,⟨(.ofNat (nat_lit 3427375872330467)),(.ofNat (nat_lit 3427375875353998)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 44030823328)),(.ofNat (nat_lit 44030855340)),true⟩,⟨(.ofNat (nat_lit 98393052817)),(.ofNat (nat_lit 98393084829)),true⟩,⟨(.ofNat (nat_lit 131977815436332)),(.ofNat (nat_lit 131977815468343)),true⟩,⟨(.ofNat (nat_lit 52790094137849)),(.ofNat (nat_lit 52790094169862)),true⟩,⟨(.ofNat (nat_lit 10320076813446)),(.ofNat (nat_lit 10320076845458)),true⟩,⟨(.ofNat (nat_lit 18836045042602)),(.ofNat (nat_lit 18836045074612)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1332436361752117)),(.ofNat (nat_lit 1332436363141482)),true⟩,⟨(.ofNat (nat_lit 503489167391054)),(.ofNat (nat_lit 503489167928366)),true⟩,⟨(.ofNat (nat_lit 91397151959070)),(.ofNat (nat_lit 91397152079568)),true⟩,⟨(.ofNat (nat_lit 167449290174385)),(.ofNat (nat_lit 167449290369449)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 104187938369338491690)),(.ofNat (nat_lit 104187938369338494410)),true⟩⟩

theorem page278 : Span 2780 2790 list278 total278 :=
  ⟨.link (by decide +kernel) Page278.sums2780 <|
    .link (by decide +kernel) Page278.sums2781 <|
    .link (by decide +kernel) Page278.sums2782 <|
    .link (by decide +kernel) Page278.sums2783 <|
    .link (by decide +kernel) Page278.sums2784 <|
    .link (by decide +kernel) Page278.sums2785 <|
    .link (by decide +kernel) Page278.sums2786 <|
    .link (by decide +kernel) Page278.sums2787 <|
    .link (by decide +kernel) Page278.sums2788 <|
    .link (by decide +kernel) Page278.sums2789 <| .nil 2790,
    by decide +kernel⟩

noncomputable def list282 : List Wide := [Page282.cells2820,Page282.cells2821,Page282.cells2822,Page282.cells2823,Page282.cells2824,Page282.cells2825,Page282.cells2826,Page282.cells2827,Page282.cells2828,Page282.cells2829]

noncomputable def total282 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 59425757405)),(.ofNat (nat_lit 59425789415)),true⟩,⟨(.ofNat (nat_lit 152018551468)),(.ofNat (nat_lit 152018583479)),true⟩,⟨(.ofNat (nat_lit 798150724503599)),(.ofNat (nat_lit 798150724535611)),true⟩,⟨(.ofNat (nat_lit 285088534746576)),(.ofNat (nat_lit 285088534778587)),true⟩,⟨(.ofNat (nat_lit 62196527601898)),(.ofNat (nat_lit 62196527633908)),true⟩,⟨(.ofNat (nat_lit 107087086260551)),(.ofNat (nat_lit 107087086292561)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9287513047856459)),(.ofNat (nat_lit 9287513054539089)),true⟩,⟨(.ofNat (nat_lit 3324488629309319)),(.ofNat (nat_lit 3324488632016689)),true⟩,⟨(.ofNat (nat_lit 726019165176405)),(.ofNat (nat_lit 726019165853545)),true⟩,⟨(.ofNat (nat_lit 1230666738366343)),(.ofNat (nat_lit 1230666739436219)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 25217698245)),(.ofNat (nat_lit 25217730256)),true⟩,⟨(.ofNat (nat_lit 56289504965)),(.ofNat (nat_lit 56289536977)),true⟩,⟨(.ofNat (nat_lit 49264492737994)),(.ofNat (nat_lit 49264492770005)),true⟩,⟨(.ofNat (nat_lit 18297807379978)),(.ofNat (nat_lit 18297807411989)),true⟩,⟨(.ofNat (nat_lit 4218633818850)),(.ofNat (nat_lit 4218633850862)),true⟩,⟨(.ofNat (nat_lit 7212751980087)),(.ofNat (nat_lit 7212752012099)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 456136302801949)),(.ofNat (nat_lit 456136303326517)),true⟩,⟨(.ofNat (nat_lit 157336821768606)),(.ofNat (nat_lit 157336821964062)),true⟩,⟨(.ofNat (nat_lit 34319147412971)),(.ofNat (nat_lit 34319147479772)),true⟩,⟨(.ofNat (nat_lit 57424339134033)),(.ofNat (nat_lit 57424339224050)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 100245707764148101196)),(.ofNat (nat_lit 100245707764148103916)),true⟩⟩

theorem page282 : Span 2820 2830 list282 total282 :=
  ⟨.link (by decide +kernel) Page282.sums2820 <|
    .link (by decide +kernel) Page282.sums2821 <|
    .link (by decide +kernel) Page282.sums2822 <|
    .link (by decide +kernel) Page282.sums2823 <|
    .link (by decide +kernel) Page282.sums2824 <|
    .link (by decide +kernel) Page282.sums2825 <|
    .link (by decide +kernel) Page282.sums2826 <|
    .link (by decide +kernel) Page282.sums2827 <|
    .link (by decide +kernel) Page282.sums2828 <|
    .link (by decide +kernel) Page282.sums2829 <| .nil 2830,
    by decide +kernel⟩

noncomputable def list286 : List Wide := [Page286.cells2860,Page286.cells2861,Page286.cells2862,Page286.cells2863,Page286.cells2864,Page286.cells2865,Page286.cells2866,Page286.cells2867,Page286.cells2868,Page286.cells2869]

noncomputable def total286 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 60745957417)),(.ofNat (nat_lit 60745989427)),true⟩,⟨(.ofNat (nat_lit 155539015364)),(.ofNat (nat_lit 155539047376)),true⟩,⟨(.ofNat (nat_lit 836486571586642)),(.ofNat (nat_lit 836486571618653)),true⟩,⟨(.ofNat (nat_lit 298443947542348)),(.ofNat (nat_lit 298443947574358)),true⟩,⟨(.ofNat (nat_lit 65228855620353)),(.ofNat (nat_lit 65228855652363)),true⟩,⟨(.ofNat (nat_lit 111815415513893)),(.ofNat (nat_lit 111815415545903)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9780788657323188)),(.ofNat (nat_lit 9780788664364341)),true⟩,⟨(.ofNat (nat_lit 3497595875478846)),(.ofNat (nat_lit 3497595878325475)),true⟩,⟨(.ofNat (nat_lit 764695496340206)),(.ofNat (nat_lit 764695497051304)),true⟩,⟨(.ofNat (nat_lit 1292378977403588)),(.ofNat (nat_lit 1292378978525453)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 26286789102)),(.ofNat (nat_lit 26286821116)),true⟩,⟨(.ofNat (nat_lit 58684356817)),(.ofNat (nat_lit 58684388829)),true⟩,⟨(.ofNat (nat_lit 52666395945148)),(.ofNat (nat_lit 52666395977160)),true⟩,⟨(.ofNat (nat_lit 19104571735996)),(.ofNat (nat_lit 19104571768007)),true⟩,⟨(.ofNat (nat_lit 4597989022082)),(.ofNat (nat_lit 4597989054093)),true⟩,⟨(.ofNat (nat_lit 7390039891907)),(.ofNat (nat_lit 7390039923918)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 488135435533203)),(.ofNat (nat_lit 488135436091567)),true⟩,⟨(.ofNat (nat_lit 164549744721246)),(.ofNat (nat_lit 164549744923760)),true⟩,⟨(.ofNat (nat_lit 37527607156329)),(.ofNat (nat_lit 37527607226346)),true⟩,⟨(.ofNat (nat_lit 58814345490904)),(.ofNat (nat_lit 58814345582056)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 96088315842522391947)),(.ofNat (nat_lit 96088315842522394668)),true⟩⟩

theorem page286 : Span 2860 2870 list286 total286 :=
  ⟨.link (by decide +kernel) Page286.sums2860 <|
    .link (by decide +kernel) Page286.sums2861 <|
    .link (by decide +kernel) Page286.sums2862 <|
    .link (by decide +kernel) Page286.sums2863 <|
    .link (by decide +kernel) Page286.sums2864 <|
    .link (by decide +kernel) Page286.sums2865 <|
    .link (by decide +kernel) Page286.sums2866 <|
    .link (by decide +kernel) Page286.sums2867 <|
    .link (by decide +kernel) Page286.sums2868 <|
    .link (by decide +kernel) Page286.sums2869 <| .nil 2870,
    by decide +kernel⟩

noncomputable def list290 : List Wide := [Page290.cells2900,Page290.cells2901,Page290.cells2902,Page290.cells2903,Page290.cells2904,Page290.cells2905,Page290.cells2906,Page290.cells2907,Page290.cells2908,Page290.cells2909]

noncomputable def total290 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 71949038764)),(.ofNat (nat_lit 71949070775)),true⟩,⟨(.ofNat (nat_lit 186064131479)),(.ofNat (nat_lit 186064163490)),true⟩,⟨(.ofNat (nat_lit 1392949585811630)),(.ofNat (nat_lit 1392949585843641)),true⟩,⟨(.ofNat (nat_lit 494550929497565)),(.ofNat (nat_lit 494550929529578)),true⟩,⟨(.ofNat (nat_lit 107567584137921)),(.ofNat (nat_lit 107567584169932)),true⟩,⟨(.ofNat (nat_lit 183634323445067)),(.ofNat (nat_lit 183634323477078)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18185492297443917)),(.ofNat (nat_lit 18185492311397805)),true⟩,⟨(.ofNat (nat_lit 6460011472751492)),(.ofNat (nat_lit 6460011478234916)),true⟩,⟨(.ofNat (nat_lit 1403994296985492)),(.ofNat (nat_lit 1403994298308393)),true⟩,⟨(.ofNat (nat_lit 2367075395735644)),(.ofNat (nat_lit 2367075397846993)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 32696529754)),(.ofNat (nat_lit 32696561764)),true⟩,⟨(.ofNat (nat_lit 72995233471)),(.ofNat (nat_lit 72995265484)),true⟩,⟨(.ofNat (nat_lit 97486854068548)),(.ofNat (nat_lit 97486854100559)),true⟩,⟨(.ofNat (nat_lit 33608383270008)),(.ofNat (nat_lit 33608383302021)),true⟩,⟨(.ofNat (nat_lit 7840745884569)),(.ofNat (nat_lit 7840745916581)),true⟩,⟨(.ofNat (nat_lit 11978279300243)),(.ofNat (nat_lit 11978279332255)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 982902704348228)),(.ofNat (nat_lit 982902705556822)),true⟩,⟨(.ofNat (nat_lit 314292179919940)),(.ofNat (nat_lit 314292180312581)),true⟩,⟨(.ofNat (nat_lit 68556969786578)),(.ofNat (nat_lit 68556969894579)),true⟩,⟨(.ofNat (nat_lit 103240102939750)),(.ofNat (nat_lit 103240103085614)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 95302794278427446760)),(.ofNat (nat_lit 95302794278427449481)),true⟩⟩

theorem page290 : Span 2900 2910 list290 total290 :=
  ⟨.link (by decide +kernel) Page290.sums2900 <|
    .link (by decide +kernel) Page290.sums2901 <|
    .link (by decide +kernel) Page290.sums2902 <|
    .link (by decide +kernel) Page290.sums2903 <|
    .link (by decide +kernel) Page290.sums2904 <|
    .link (by decide +kernel) Page290.sums2905 <|
    .link (by decide +kernel) Page290.sums2906 <|
    .link (by decide +kernel) Page290.sums2907 <|
    .link (by decide +kernel) Page290.sums2908 <|
    .link (by decide +kernel) Page290.sums2909 <| .nil 2910,
    by decide +kernel⟩

noncomputable def list294 : List Wide := [Page294.cells2940,Page294.cells2941,Page294.cells2942,Page294.cells2943,Page294.cells2944,Page294.cells2945,Page294.cells2946,Page294.cells2947,Page294.cells2948,Page294.cells2949]

noncomputable def total294 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 37577591328)),(.ofNat (nat_lit 37577623339)),true⟩,⟨(.ofNat (nat_lit 95253071043)),(.ofNat (nat_lit 95253103053)),true⟩,⟨(.ofNat (nat_lit 465515037716505)),(.ofNat (nat_lit 465515037748516)),true⟩,⟨(.ofNat (nat_lit 164904706071670)),(.ofNat (nat_lit 164904706103683)),true⟩,⟨(.ofNat (nat_lit 36233739485440)),(.ofNat (nat_lit 36233739517450)),true⟩,⟨(.ofNat (nat_lit 61110336161424)),(.ofNat (nat_lit 61110336193436)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4733768910714707)),(.ofNat (nat_lit 4733768913899803)),true⟩,⟨(.ofNat (nat_lit 1694217402871606)),(.ofNat (nat_lit 1694217404203756)),true⟩,⟨(.ofNat (nat_lit 372894772576126)),(.ofNat (nat_lit 372894772929069)),true⟩,⟨(.ofNat (nat_lit 624955113571023)),(.ofNat (nat_lit 624955114111661)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11622825717)),(.ofNat (nat_lit 11622857729)),true⟩,⟨(.ofNat (nat_lit 25928597982)),(.ofNat (nat_lit 25928629993)),true⟩,⟨(.ofNat (nat_lit 21304347768316)),(.ofNat (nat_lit 21304347800326)),true⟩,⟨(.ofNat (nat_lit 7037679173636)),(.ofNat (nat_lit 7037679205646)),true⟩,⟨(.ofNat (nat_lit 1803581667732)),(.ofNat (nat_lit 1803581699743)),true⟩,⟨(.ofNat (nat_lit 2575080566103)),(.ofNat (nat_lit 2575080598114)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 178770554826989)),(.ofNat (nat_lit 178770555030830)),true⟩,⟨(.ofNat (nat_lit 55174337832257)),(.ofNat (nat_lit 55174337914596)),true⟩,⟨(.ofNat (nat_lit 13286125145623)),(.ofNat (nat_lit 13286125189315)),true⟩,⟨(.ofNat (nat_lit 18586156700712)),(.ofNat (nat_lit 18586156749057)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74006379468680195785)),(.ofNat (nat_lit 74006379468680198505)),true⟩⟩

theorem page294 : Span 2940 2950 list294 total294 :=
  ⟨.link (by decide +kernel) Page294.sums2940 <|
    .link (by decide +kernel) Page294.sums2941 <|
    .link (by decide +kernel) Page294.sums2942 <|
    .link (by decide +kernel) Page294.sums2943 <|
    .link (by decide +kernel) Page294.sums2944 <|
    .link (by decide +kernel) Page294.sums2945 <|
    .link (by decide +kernel) Page294.sums2946 <|
    .link (by decide +kernel) Page294.sums2947 <|
    .link (by decide +kernel) Page294.sums2948 <|
    .link (by decide +kernel) Page294.sums2949 <| .nil 2950,
    by decide +kernel⟩

noncomputable def list298 : List Wide := [Page298.cells2980,Page298.cells2981,Page298.cells2982,Page298.cells2983,Page298.cells2984,Page298.cells2985,Page298.cells2986,Page298.cells2987,Page298.cells2988,Page298.cells2989]

noncomputable def total298 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 65910508638)),(.ofNat (nat_lit 65910540649)),true⟩,⟨(.ofNat (nat_lit 171175762111)),(.ofNat (nat_lit 171175794122)),true⟩,⟨(.ofNat (nat_lit 1406271166891038)),(.ofNat (nat_lit 1406271166923048)),true⟩,⟨(.ofNat (nat_lit 497424168011386)),(.ofNat (nat_lit 497424168043399)),true⟩,⟨(.ofNat (nat_lit 108309762702071)),(.ofNat (nat_lit 108309762734081)),true⟩,⟨(.ofNat (nat_lit 183756333867871)),(.ofNat (nat_lit 183756333899881)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18574605444659963)),(.ofNat (nat_lit 18574605459008426)),true⟩,⟨(.ofNat (nat_lit 6580783508535599)),(.ofNat (nat_lit 6580783514148107)),true⟩,⟨(.ofNat (nat_lit 1430589057688484)),(.ofNat (nat_lit 1430589059040359)),true⟩,⟨(.ofNat (nat_lit 2403677898198472)),(.ofNat (nat_lit 2403677900352020)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 27346292554)),(.ofNat (nat_lit 27346324568)),true⟩,⟨(.ofNat (nat_lit 61065967901)),(.ofNat (nat_lit 61065999911)),true⟩,⟨(.ofNat (nat_lit 88291998979150)),(.ofNat (nat_lit 88291999011162)),true⟩,⟨(.ofNat (nat_lit 28513884564249)),(.ofNat (nat_lit 28513884596259)),true⟩,⟨(.ofNat (nat_lit 6909331253546)),(.ofNat (nat_lit 6909331285556)),true⟩,⟨(.ofNat (nat_lit 9724531707252)),(.ofNat (nat_lit 9724531739263)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 896905206571931)),(.ofNat (nat_lit 896905207691043)),true⟩,⟨(.ofNat (nat_lit 267871682981353)),(.ofNat (nat_lit 267871683322468)),true⟩,⟨(.ofNat (nat_lit 60240744487724)),(.ofNat (nat_lit 60240744586316)),true⟩,⟨(.ofNat (nat_lit 83548344059155)),(.ofNat (nat_lit 83548344182957)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 89148988791039180073)),(.ofNat (nat_lit 89148988791039182793)),true⟩⟩

theorem page298 : Span 2980 2990 list298 total298 :=
  ⟨.link (by decide +kernel) Page298.sums2980 <|
    .link (by decide +kernel) Page298.sums2981 <|
    .link (by decide +kernel) Page298.sums2982 <|
    .link (by decide +kernel) Page298.sums2983 <|
    .link (by decide +kernel) Page298.sums2984 <|
    .link (by decide +kernel) Page298.sums2985 <|
    .link (by decide +kernel) Page298.sums2986 <|
    .link (by decide +kernel) Page298.sums2987 <|
    .link (by decide +kernel) Page298.sums2988 <|
    .link (by decide +kernel) Page298.sums2989 <| .nil 2990,
    by decide +kernel⟩

noncomputable def list302 : List Wide := [Page302.cells3020,Page302.cells3021,Page302.cells3022,Page302.cells3023,Page302.cells3024,Page302.cells3025,Page302.cells3026,Page302.cells3027,Page302.cells3028,Page302.cells3029]

noncomputable def total302 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 83656048560)),(.ofNat (nat_lit 83656080572)),true⟩,⟨(.ofNat (nat_lit 217543571000)),(.ofNat (nat_lit 217543603010)),true⟩,⟨(.ofNat (nat_lit 1802676608357302)),(.ofNat (nat_lit 1802676608389313)),true⟩,⟨(.ofNat (nat_lit 637658593231804)),(.ofNat (nat_lit 637658593263814)),true⟩,⟨(.ofNat (nat_lit 138896054547860)),(.ofNat (nat_lit 138896054579871)),true⟩,⟨(.ofNat (nat_lit 235310288373643)),(.ofNat (nat_lit 235310288405653)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 23362654345355706)),(.ofNat (nat_lit 23362654363244986)),true⟩,⟨(.ofNat (nat_lit 8279166197365751)),(.ofNat (nat_lit 8279166204375629)),true⟩,⟨(.ofNat (nat_lit 1800327303179795)),(.ofNat (nat_lit 1800327304865541)),true⟩,⟨(.ofNat (nat_lit 3022602453797694)),(.ofNat (nat_lit 3022602456483680)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 40089393310)),(.ofNat (nat_lit 40089425322)),true⟩,⟨(.ofNat (nat_lit 89575987279)),(.ofNat (nat_lit 89576019291)),true⟩,⟨(.ofNat (nat_lit 126715501187171)),(.ofNat (nat_lit 126715501219181)),true⟩,⟨(.ofNat (nat_lit 40029168533633)),(.ofNat (nat_lit 40029168565644)),true⟩,⟨(.ofNat (nat_lit 9748381620673)),(.ofNat (nat_lit 9748381652684)),true⟩,⟨(.ofNat (nat_lit 13270415712975)),(.ofNat (nat_lit 13270415744988)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1245454125384683)),(.ofNat (nat_lit 1245454126891493)),true⟩,⟨(.ofNat (nat_lit 363825134300921)),(.ofNat (nat_lit 363825134742009)),true⟩,⟨(.ofNat (nat_lit 81791197569180)),(.ofNat (nat_lit 81791197688699)),true⟩,⟨(.ofNat (nat_lit 109961067774947)),(.ofNat (nat_lit 109961067924007)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 90618035001216770058)),(.ofNat (nat_lit 90618035001216772780)),true⟩⟩

theorem page302 : Span 3020 3030 list302 total302 :=
  ⟨.link (by decide +kernel) Page302.sums3020 <|
    .link (by decide +kernel) Page302.sums3021 <|
    .link (by decide +kernel) Page302.sums3022 <|
    .link (by decide +kernel) Page302.sums3023 <|
    .link (by decide +kernel) Page302.sums3024 <|
    .link (by decide +kernel) Page302.sums3025 <|
    .link (by decide +kernel) Page302.sums3026 <|
    .link (by decide +kernel) Page302.sums3027 <|
    .link (by decide +kernel) Page302.sums3028 <|
    .link (by decide +kernel) Page302.sums3029 <| .nil 3030,
    by decide +kernel⟩

noncomputable def list306 : List Wide := [Page306.cells3060,Page306.cells3061,Page306.cells3062,Page306.cells3063,Page306.cells3064,Page306.cells3065,Page306.cells3066,Page306.cells3067,Page306.cells3068,Page306.cells3069]

noncomputable def total306 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 108346598234)),(.ofNat (nat_lit 108346630247)),true⟩,⟨(.ofNat (nat_lit 287263093118)),(.ofNat (nat_lit 287263125128)),true⟩,⟨(.ofNat (nat_lit 4039865669354168)),(.ofNat (nat_lit 4039865669386179)),true⟩,⟨(.ofNat (nat_lit 1423419576642448)),(.ofNat (nat_lit 1423419576674459)),true⟩,⟨(.ofNat (nat_lit 308746797108168)),(.ofNat (nat_lit 308746797140182)),true⟩,⟨(.ofNat (nat_lit 521738166456932)),(.ofNat (nat_lit 521738166488942)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 60020852731096047)),(.ofNat (nat_lit 60020852780286489)),true⟩,⟨(.ofNat (nat_lit 21149728618776185)),(.ofNat (nat_lit 21149728637575072)),true⟩,⟨(.ofNat (nat_lit 4576598991868776)),(.ofNat (nat_lit 4576598996269022)),true⟩,⟨(.ofNat (nat_lit 7673057439224427)),(.ofNat (nat_lit 7673057446302460)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 55654630277)),(.ofNat (nat_lit 55654662290)),true⟩,⟨(.ofNat (nat_lit 124274569810)),(.ofNat (nat_lit 124274601821)),true⟩,⟨(.ofNat (nat_lit 284068089744144)),(.ofNat (nat_lit 284068089776154)),true⟩,⟨(.ofNat (nat_lit 87687057240499)),(.ofNat (nat_lit 87687057272513)),true⟩,⟨(.ofNat (nat_lit 20947606496527)),(.ofNat (nat_lit 20947606528539)),true⟩,⟨(.ofNat (nat_lit 27516275475236)),(.ofNat (nat_lit 27516275507247)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3116177483064265)),(.ofNat (nat_lit 3116177487169400)),true⟩,⟨(.ofNat (nat_lit 890756509769426)),(.ofNat (nat_lit 890756510913964)),true⟩,⟨(.ofNat (nat_lit 195710186048430)),(.ofNat (nat_lit 195710186313461)),true⟩,⟨(.ofNat (nat_lit 256383274771195)),(.ofNat (nat_lit 256383275108230)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 124660639800813947586)),(.ofNat (nat_lit 124660639800813950306)),true⟩⟩

theorem page306 : Span 3060 3070 list306 total306 :=
  ⟨.link (by decide +kernel) Page306.sums3060 <|
    .link (by decide +kernel) Page306.sums3061 <|
    .link (by decide +kernel) Page306.sums3062 <|
    .link (by decide +kernel) Page306.sums3063 <|
    .link (by decide +kernel) Page306.sums3064 <|
    .link (by decide +kernel) Page306.sums3065 <|
    .link (by decide +kernel) Page306.sums3066 <|
    .link (by decide +kernel) Page306.sums3067 <|
    .link (by decide +kernel) Page306.sums3068 <|
    .link (by decide +kernel) Page306.sums3069 <| .nil 3070,
    by decide +kernel⟩

noncomputable def list310 : List Wide := [Page310.cells3100,Page310.cells3101,Page310.cells3102,Page310.cells3103,Page310.cells3104,Page310.cells3105,Page310.cells3106,Page310.cells3107,Page310.cells3108,Page310.cells3109]

noncomputable def total310 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16182803528)),(.ofNat (nat_lit 16182835540)),true⟩,⟨(.ofNat (nat_lit 43086035452)),(.ofNat (nat_lit 43086067464)),true⟩,⟨(.ofNat (nat_lit 150851683003730)),(.ofNat (nat_lit 150851683035742)),true⟩,⟨(.ofNat (nat_lit 56212538238548)),(.ofNat (nat_lit 56212538270560)),true⟩,⟨(.ofNat (nat_lit 11995575702537)),(.ofNat (nat_lit 11995575734549)),true⟩,⟨(.ofNat (nat_lit 22205101724762)),(.ofNat (nat_lit 22205101756772)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1571565108932330)),(.ofNat (nat_lit 1571565109956322)),true⟩,⟨(.ofNat (nat_lit 582469052457878)),(.ofNat (nat_lit 582469052911161)),true⟩,⟨(.ofNat (nat_lit 125770518654116)),(.ofNat (nat_lit 125770518789159)),true⟩,⟨(.ofNat (nat_lit 224065799466107)),(.ofNat (nat_lit 224065799667581)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 311670054)),(.ofNat (nat_lit 311702064)),true⟩,⟨(.ofNat (nat_lit 752850557)),(.ofNat (nat_lit 752882567)),true⟩,⟨(.ofNat (nat_lit 754487852799)),(.ofNat (nat_lit 754487884809)),true⟩,⟨(.ofNat (nat_lit 390528031337)),(.ofNat (nat_lit 390528063347)),true⟩,⟨(.ofNat (nat_lit 71619436738)),(.ofNat (nat_lit 71619468749)),true⟩,⟨(.ofNat (nat_lit 183183493643)),(.ofNat (nat_lit 183183525654)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7497707300953)),(.ofNat (nat_lit 7497707337248)),true⟩,⟨(.ofNat (nat_lit 3693153426603)),(.ofNat (nat_lit 3693153460786)),true⟩,⟨(.ofNat (nat_lit 660154001106)),(.ofNat (nat_lit 660154033503)),true⟩,⟨(.ofNat (nat_lit 1647955645323)),(.ofNat (nat_lit 1647955678310)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 198734049801736151084)),(.ofNat (nat_lit 198734049801736153804)),true⟩⟩

theorem page310 : Span 3100 3110 list310 total310 :=
  ⟨.link (by decide +kernel) Page310.sums3100 <|
    .link (by decide +kernel) Page310.sums3101 <|
    .link (by decide +kernel) Page310.sums3102 <|
    .link (by decide +kernel) Page310.sums3103 <|
    .link (by decide +kernel) Page310.sums3104 <|
    .link (by decide +kernel) Page310.sums3105 <|
    .link (by decide +kernel) Page310.sums3106 <|
    .link (by decide +kernel) Page310.sums3107 <|
    .link (by decide +kernel) Page310.sums3108 <|
    .link (by decide +kernel) Page310.sums3109 <| .nil 3110,
    by decide +kernel⟩

noncomputable def list314 : List Wide := [Page314.cells3140,Page314.cells3141,Page314.cells3142,Page314.cells3143,Page314.cells3144,Page314.cells3145,Page314.cells3146,Page314.cells3147,Page314.cells3148,Page314.cells3149]

noncomputable def total314 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 23268796652)),(.ofNat (nat_lit 23268828667)),true⟩,⟨(.ofNat (nat_lit 61007005711)),(.ofNat (nat_lit 61007037724)),true⟩,⟨(.ofNat (nat_lit 174512442723409)),(.ofNat (nat_lit 174512442755424)),true⟩,⟨(.ofNat (nat_lit 65541527218231)),(.ofNat (nat_lit 65541527250244)),true⟩,⟨(.ofNat (nat_lit 13877275544285)),(.ofNat (nat_lit 13877275576296)),true⟩,⟨(.ofNat (nat_lit 25822402777871)),(.ofNat (nat_lit 25822402809884)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1605721473739059)),(.ofNat (nat_lit 1605721474718207)),true⟩,⟨(.ofNat (nat_lit 602318376912477)),(.ofNat (nat_lit 602318377360163)),true⟩,⟨(.ofNat (nat_lit 129406886950495)),(.ofNat (nat_lit 129406887085873)),true⟩,⟨(.ofNat (nat_lit 232600576979981)),(.ofNat (nat_lit 232600577181170)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 157273719)),(.ofNat (nat_lit 157305729)),true⟩,⟨(.ofNat (nat_lit 379110866)),(.ofNat (nat_lit 379142876)),true⟩,⟨(.ofNat (nat_lit 246649662903)),(.ofNat (nat_lit 246649694913)),true⟩,⟨(.ofNat (nat_lit 132424655392)),(.ofNat (nat_lit 132424687402)),true⟩,⟨(.ofNat (nat_lit 23748763944)),(.ofNat (nat_lit 23748795954)),true⟩,⟨(.ofNat (nat_lit 63876091791)),(.ofNat (nat_lit 63876123801)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2226828912145)),(.ofNat (nat_lit 2226828945252)),true⟩,⟨(.ofNat (nat_lit 1135002424469)),(.ofNat (nat_lit 1135002457058)),true⟩,⟨(.ofNat (nat_lit 197336550479)),(.ofNat (nat_lit 197336582590)),true⟩,⟨(.ofNat (nat_lit 518945500974)),(.ofNat (nat_lit 518945533255)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 299410013965207905076)),(.ofNat (nat_lit 299410013965207907796)),true⟩⟩

theorem page314 : Span 3140 3150 list314 total314 :=
  ⟨.link (by decide +kernel) Page314.sums3140 <|
    .link (by decide +kernel) Page314.sums3141 <|
    .link (by decide +kernel) Page314.sums3142 <|
    .link (by decide +kernel) Page314.sums3143 <|
    .link (by decide +kernel) Page314.sums3144 <|
    .link (by decide +kernel) Page314.sums3145 <|
    .link (by decide +kernel) Page314.sums3146 <|
    .link (by decide +kernel) Page314.sums3147 <|
    .link (by decide +kernel) Page314.sums3148 <|
    .link (by decide +kernel) Page314.sums3149 <| .nil 3150,
    by decide +kernel⟩

noncomputable def list318 : List Wide := [Page318.cells3180,Page318.cells3181,Page318.cells3182,Page318.cells3183,Page318.cells3184,Page318.cells3185,Page318.cells3186,Page318.cells3187,Page318.cells3188,Page318.cells3189]

noncomputable def total318 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15045969622)),(.ofNat (nat_lit 15046001635)),true⟩,⟨(.ofNat (nat_lit 40028689975)),(.ofNat (nat_lit 40028721985)),true⟩,⟨(.ofNat (nat_lit 148637653713906)),(.ofNat (nat_lit 148637653745919)),true⟩,⟨(.ofNat (nat_lit 54883508040747)),(.ofNat (nat_lit 54883508072759)),true⟩,⟨(.ofNat (nat_lit 11931812057912)),(.ofNat (nat_lit 11931812089923)),true⟩,⟨(.ofNat (nat_lit 21489939415508)),(.ofNat (nat_lit 21489939447519)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1544866073092985)),(.ofNat (nat_lit 1544866074096761)),true⟩,⟨(.ofNat (nat_lit 568868695195267)),(.ofNat (nat_lit 568868695638805)),true⟩,⟨(.ofNat (nat_lit 124505218395231)),(.ofNat (nat_lit 124505218528678)),true⟩,⟨(.ofNat (nat_lit 217534213325721)),(.ofNat (nat_lit 217534213522821)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 270409906)),(.ofNat (nat_lit 270441917)),true⟩,⟨(.ofNat (nat_lit 653081124)),(.ofNat (nat_lit 653113134)),true⟩,⟨(.ofNat (nat_lit 715833300875)),(.ofNat (nat_lit 715833332885)),true⟩,⟨(.ofNat (nat_lit 355941416166)),(.ofNat (nat_lit 355941448177)),true⟩,⟨(.ofNat (nat_lit 72550161222)),(.ofNat (nat_lit 72550193232)),true⟩,⟨(.ofNat (nat_lit 164484226258)),(.ofNat (nat_lit 164484258268)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7171448477655)),(.ofNat (nat_lit 7171448513782)),true⟩,⟨(.ofNat (nat_lit 3393529760390)),(.ofNat (nat_lit 3393529794408)),true⟩,⟨(.ofNat (nat_lit 675986716655)),(.ofNat (nat_lit 675986749063)),true⟩,⟨(.ofNat (nat_lit 1491358183824)),(.ofNat (nat_lit 1491358216724)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 193759553974370407178)),(.ofNat (nat_lit 193759553974370409898)),true⟩⟩

theorem page318 : Span 3180 3190 list318 total318 :=
  ⟨.link (by decide +kernel) Page318.sums3180 <|
    .link (by decide +kernel) Page318.sums3181 <|
    .link (by decide +kernel) Page318.sums3182 <|
    .link (by decide +kernel) Page318.sums3183 <|
    .link (by decide +kernel) Page318.sums3184 <|
    .link (by decide +kernel) Page318.sums3185 <|
    .link (by decide +kernel) Page318.sums3186 <|
    .link (by decide +kernel) Page318.sums3187 <|
    .link (by decide +kernel) Page318.sums3188 <|
    .link (by decide +kernel) Page318.sums3189 <| .nil 3190,
    by decide +kernel⟩

noncomputable def list322 : List Wide := [Page322.cells3220,Page322.cells3221,Page322.cells3222,Page322.cells3223,Page322.cells3224,Page322.cells3225,Page322.cells3226,Page322.cells3227,Page322.cells3228,Page322.cells3229]

noncomputable def total322 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17724408479)),(.ofNat (nat_lit 17724440491)),true⟩,⟨(.ofNat (nat_lit 46544075870)),(.ofNat (nat_lit 46544107882)),true⟩,⟨(.ofNat (nat_lit 131023267215928)),(.ofNat (nat_lit 131023267247939)),true⟩,⟨(.ofNat (nat_lit 48789523404367)),(.ofNat (nat_lit 48789523436378)),true⟩,⟨(.ofNat (nat_lit 10608712913757)),(.ofNat (nat_lit 10608712945770)),true⟩,⟨(.ofNat (nat_lit 19188364947251)),(.ofNat (nat_lit 19188364979262)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1216849653191172)),(.ofNat (nat_lit 1216849653939459)),true⟩,⟨(.ofNat (nat_lit 453328511509742)),(.ofNat (nat_lit 453328511855075)),true⟩,⟨(.ofNat (nat_lit 99439005708833)),(.ofNat (nat_lit 99439005819476)),true⟩,⟨(.ofNat (nat_lit 174723089985369)),(.ofNat (nat_lit 174723090144885)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10009894)),(.ofNat (nat_lit 10041904)),true⟩,⟨(.ofNat (nat_lit 24614416)),(.ofNat (nat_lit 24646426)),true⟩,⟨(.ofNat (nat_lit 28074065980)),(.ofNat (nat_lit 28074097990)),true⟩,⟨(.ofNat (nat_lit 14492434448)),(.ofNat (nat_lit 14492466458)),true⟩,⟨(.ofNat (nat_lit 2946578051)),(.ofNat (nat_lit 2946610061)),true⟩,⟨(.ofNat (nat_lit 6951152494)),(.ofNat (nat_lit 6951184504)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 285290600111)),(.ofNat (nat_lit 285290632274)),true⟩,⟨(.ofNat (nat_lit 140621584539)),(.ofNat (nat_lit 140621616626)),true⟩,⟨(.ofNat (nat_lit 28011907743)),(.ofNat (nat_lit 28011939769)),true⟩,⟨(.ofNat (nat_lit 64436974280)),(.ofNat (nat_lit 64437006327)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 230404423806525243248)),(.ofNat (nat_lit 230404423806525245969)),true⟩⟩

theorem page322 : Span 3220 3230 list322 total322 :=
  ⟨.link (by decide +kernel) Page322.sums3220 <|
    .link (by decide +kernel) Page322.sums3221 <|
    .link (by decide +kernel) Page322.sums3222 <|
    .link (by decide +kernel) Page322.sums3223 <|
    .link (by decide +kernel) Page322.sums3224 <|
    .link (by decide +kernel) Page322.sums3225 <|
    .link (by decide +kernel) Page322.sums3226 <|
    .link (by decide +kernel) Page322.sums3227 <|
    .link (by decide +kernel) Page322.sums3228 <|
    .link (by decide +kernel) Page322.sums3229 <| .nil 3230,
    by decide +kernel⟩

noncomputable def list326 : List Wide := [Page326.cells3260,Page326.cells3261,Page326.cells3262,Page326.cells3263,Page326.cells3264,Page326.cells3265,Page326.cells3266,Page326.cells3267,Page326.cells3268,Page326.cells3269]

noncomputable def total326 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13711695170)),(.ofNat (nat_lit 13711727181)),true⟩,⟨(.ofNat (nat_lit 36397313442)),(.ofNat (nat_lit 36397345453)),true⟩,⟨(.ofNat (nat_lit 138911029194208)),(.ofNat (nat_lit 138911029226223)),true⟩,⟨(.ofNat (nat_lit 51226797672741)),(.ofNat (nat_lit 51226797704753)),true⟩,⟨(.ofNat (nat_lit 10995504336087)),(.ofNat (nat_lit 10995504368099)),true⟩,⟨(.ofNat (nat_lit 19937478917394)),(.ofNat (nat_lit 19937478949405)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1515231544155298)),(.ofNat (nat_lit 1515231545184009)),true⟩,⟨(.ofNat (nat_lit 556159222680620)),(.ofNat (nat_lit 556159223127826)),true⟩,⟨(.ofNat (nat_lit 120404520695998)),(.ofNat (nat_lit 120404520828873)),true⟩,⟨(.ofNat (nat_lit 211226741363086)),(.ofNat (nat_lit 211226741559936)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 388958675)),(.ofNat (nat_lit 388990685)),true⟩,⟨(.ofNat (nat_lit 939194552)),(.ofNat (nat_lit 939226562)),true⟩,⟨(.ofNat (nat_lit 2012347561327)),(.ofNat (nat_lit 2012347593337)),true⟩,⟨(.ofNat (nat_lit 974696038815)),(.ofNat (nat_lit 974696070825)),true⟩,⟨(.ofNat (nat_lit 186718148324)),(.ofNat (nat_lit 186718180334)),true⟩,⟨(.ofNat (nat_lit 417248049130)),(.ofNat (nat_lit 417248081140)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22816190273910)),(.ofNat (nat_lit 22816190321134)),true⟩,⟨(.ofNat (nat_lit 10577774457234)),(.ofNat (nat_lit 10577774496418)),true⟩,⟨(.ofNat (nat_lit 1963946034311)),(.ofNat (nat_lit 1963946067639)),true⟩,⟨(.ofNat (nat_lit 4322946825951)),(.ofNat (nat_lit 4322946860890)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 201057019944113962724)),(.ofNat (nat_lit 201057019944113965444)),true⟩⟩

theorem page326 : Span 3260 3270 list326 total326 :=
  ⟨.link (by decide +kernel) Page326.sums3260 <|
    .link (by decide +kernel) Page326.sums3261 <|
    .link (by decide +kernel) Page326.sums3262 <|
    .link (by decide +kernel) Page326.sums3263 <|
    .link (by decide +kernel) Page326.sums3264 <|
    .link (by decide +kernel) Page326.sums3265 <|
    .link (by decide +kernel) Page326.sums3266 <|
    .link (by decide +kernel) Page326.sums3267 <|
    .link (by decide +kernel) Page326.sums3268 <|
    .link (by decide +kernel) Page326.sums3269 <| .nil 3270,
    by decide +kernel⟩

noncomputable def list330 : List Wide := [Page330.cells3300,Page330.cells3301,Page330.cells3302,Page330.cells3303,Page330.cells3304,Page330.cells3305,Page330.cells3306,Page330.cells3307,Page330.cells3308,Page330.cells3309]

noncomputable def total330 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13861651143)),(.ofNat (nat_lit 13861683154)),true⟩,⟨(.ofNat (nat_lit 36614427099)),(.ofNat (nat_lit 36614459110)),true⟩,⟨(.ofNat (nat_lit 131281504173847)),(.ofNat (nat_lit 131281504205859)),true⟩,⟨(.ofNat (nat_lit 48359379800727)),(.ofNat (nat_lit 48359379832740)),true⟩,⟨(.ofNat (nat_lit 10449708162722)),(.ofNat (nat_lit 10449708194736)),true⟩,⟨(.ofNat (nat_lit 18716933281718)),(.ofNat (nat_lit 18716933313728)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1318437453363608)),(.ofNat (nat_lit 1318437454218064)),true⟩,⟨(.ofNat (nat_lit 485726063991251)),(.ofNat (nat_lit 485726064373299)),true⟩,⟨(.ofNat (nat_lit 105738676017214)),(.ofNat (nat_lit 105738676135598)),true⟩,⟨(.ofNat (nat_lit 184558276880526)),(.ofNat (nat_lit 184558277052717)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 120483822)),(.ofNat (nat_lit 120515832)),true⟩,⟨(.ofNat (nat_lit 291745118)),(.ofNat (nat_lit 291777128)),true⟩,⟨(.ofNat (nat_lit 455872942459)),(.ofNat (nat_lit 455872974469)),true⟩,⟨(.ofNat (nat_lit 231298960751)),(.ofNat (nat_lit 231298992761)),true⟩,⟨(.ofNat (nat_lit 43791102766)),(.ofNat (nat_lit 43791134776)),true⟩,⟨(.ofNat (nat_lit 104930651226)),(.ofNat (nat_lit 104930683236)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4956761989985)),(.ofNat (nat_lit 4956762025047)),true⟩,⟨(.ofNat (nat_lit 2412559201038)),(.ofNat (nat_lit 2412559234573)),true⟩,⟨(.ofNat (nat_lit 442527782448)),(.ofNat (nat_lit 442527814737)),true⟩,⟨(.ofNat (nat_lit 1046929513097)),(.ofNat (nat_lit 1046929545774)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 205332497476765612509)),(.ofNat (nat_lit 205332497476765615229)),true⟩⟩

theorem page330 : Span 3300 3310 list330 total330 :=
  ⟨.link (by decide +kernel) Page330.sums3300 <|
    .link (by decide +kernel) Page330.sums3301 <|
    .link (by decide +kernel) Page330.sums3302 <|
    .link (by decide +kernel) Page330.sums3303 <|
    .link (by decide +kernel) Page330.sums3304 <|
    .link (by decide +kernel) Page330.sums3305 <|
    .link (by decide +kernel) Page330.sums3306 <|
    .link (by decide +kernel) Page330.sums3307 <|
    .link (by decide +kernel) Page330.sums3308 <|
    .link (by decide +kernel) Page330.sums3309 <| .nil 3310,
    by decide +kernel⟩

noncomputable def list334 : List Wide := [Page334.cells3340,Page334.cells3341,Page334.cells3342,Page334.cells3343,Page334.cells3344,Page334.cells3345,Page334.cells3346,Page334.cells3347,Page334.cells3348,Page334.cells3349]

noncomputable def total334 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 25175870470)),(.ofNat (nat_lit 25175902483)),true⟩,⟨(.ofNat (nat_lit 66350451289)),(.ofNat (nat_lit 66350483301)),true⟩,⟨(.ofNat (nat_lit 241581331154118)),(.ofNat (nat_lit 241581331186130)),true⟩,⟨(.ofNat (nat_lit 88866410338252)),(.ofNat (nat_lit 88866410370264)),true⟩,⟨(.ofNat (nat_lit 19399380603147)),(.ofNat (nat_lit 19399380635161)),true⟩,⟨(.ofNat (nat_lit 34192101027257)),(.ofNat (nat_lit 34192101059270)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2300967088854200)),(.ofNat (nat_lit 2300967090252565)),true⟩,⟨(.ofNat (nat_lit 848966924198236)),(.ofNat (nat_lit 848966924821606)),true⟩,⟨(.ofNat (nat_lit 186497961266489)),(.ofNat (nat_lit 186497961446775)),true⟩,⟨(.ofNat (nat_lit 321924785284823)),(.ofNat (nat_lit 321924785554923)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 182838695)),(.ofNat (nat_lit 182870705)),true⟩,⟨(.ofNat (nat_lit 441013090)),(.ofNat (nat_lit 441045100)),true⟩,⟨(.ofNat (nat_lit 352019587855)),(.ofNat (nat_lit 352019619865)),true⟩,⟨(.ofNat (nat_lit 173903683468)),(.ofNat (nat_lit 173903715478)),true⟩,⟨(.ofNat (nat_lit 37363981100)),(.ofNat (nat_lit 37364013110)),true⟩,⟨(.ofNat (nat_lit 79357638753)),(.ofNat (nat_lit 79357670763)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3189337960400)),(.ofNat (nat_lit 3189337993949)),true⟩,⟨(.ofNat (nat_lit 1498858315034)),(.ofNat (nat_lit 1498858347792)),true⟩,⟨(.ofNat (nat_lit 312629789776)),(.ofNat (nat_lit 312629821946)),true⟩,⟨(.ofNat (nat_lit 647784788908)),(.ofNat (nat_lit 647784821250)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 292839687586717323245)),(.ofNat (nat_lit 292839687586717325966)),true⟩⟩

theorem page334 : Span 3340 3350 list334 total334 :=
  ⟨.link (by decide +kernel) Page334.sums3340 <|
    .link (by decide +kernel) Page334.sums3341 <|
    .link (by decide +kernel) Page334.sums3342 <|
    .link (by decide +kernel) Page334.sums3343 <|
    .link (by decide +kernel) Page334.sums3344 <|
    .link (by decide +kernel) Page334.sums3345 <|
    .link (by decide +kernel) Page334.sums3346 <|
    .link (by decide +kernel) Page334.sums3347 <|
    .link (by decide +kernel) Page334.sums3348 <|
    .link (by decide +kernel) Page334.sums3349 <| .nil 3350,
    by decide +kernel⟩

noncomputable def list338 : List Wide := [Page338.cells3380,Page338.cells3381,Page338.cells3382,Page338.cells3383,Page338.cells3384,Page338.cells3385,Page338.cells3386,Page338.cells3387,Page338.cells3388,Page338.cells3389]

noncomputable def total338 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15201844505)),(.ofNat (nat_lit 15201876517)),true⟩,⟨(.ofNat (nat_lit 41347030443)),(.ofNat (nat_lit 41347062454)),true⟩,⟨(.ofNat (nat_lit 263032802598413)),(.ofNat (nat_lit 263032802630426)),true⟩,⟨(.ofNat (nat_lit 96638062875330)),(.ofNat (nat_lit 96638062907340)),true⟩,⟨(.ofNat (nat_lit 20527855105797)),(.ofNat (nat_lit 20527855137808)),true⟩,⟨(.ofNat (nat_lit 37153185448321)),(.ofNat (nat_lit 37153185480332)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3123678473926950)),(.ofNat (nat_lit 3123678476107326)),true⟩,⟨(.ofNat (nat_lit 1139727923652052)),(.ofNat (nat_lit 1139727924562329)),true⟩,⟨(.ofNat (nat_lit 244638872413152)),(.ofNat (nat_lit 244638872655141)),true⟩,⟨(.ofNat (nat_lit 428378560610212)),(.ofNat (nat_lit 428378560986449)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 731816757)),(.ofNat (nat_lit 731848769)),true⟩,⟨(.ofNat (nat_lit 1775060581)),(.ofNat (nat_lit 1775092593)),true⟩,⟨(.ofNat (nat_lit 3229994617804)),(.ofNat (nat_lit 3229994649814)),true⟩,⟨(.ofNat (nat_lit 1594036566908)),(.ofNat (nat_lit 1594036598918)),true⟩,⟨(.ofNat (nat_lit 288598058972)),(.ofNat (nat_lit 288598090982)),true⟩,⟨(.ofNat (nat_lit 684035290379)),(.ofNat (nat_lit 684035322390)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 35224297474341)),(.ofNat (nat_lit 35224297529105)),true⟩,⟨(.ofNat (nat_lit 16640886348688)),(.ofNat (nat_lit 16640886391617)),true⟩,⟨(.ofNat (nat_lit 2906187163339)),(.ofNat (nat_lit 2906187197242)),true⟩,⟨(.ofNat (nat_lit 6807853008929)),(.ofNat (nat_lit 6807853045397)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 150649085005639397161)),(.ofNat (nat_lit 150649085005639399881)),true⟩⟩

theorem page338 : Span 3380 3390 list338 total338 :=
  ⟨.link (by decide +kernel) Page338.sums3380 <|
    .link (by decide +kernel) Page338.sums3381 <|
    .link (by decide +kernel) Page338.sums3382 <|
    .link (by decide +kernel) Page338.sums3383 <|
    .link (by decide +kernel) Page338.sums3384 <|
    .link (by decide +kernel) Page338.sums3385 <|
    .link (by decide +kernel) Page338.sums3386 <|
    .link (by decide +kernel) Page338.sums3387 <|
    .link (by decide +kernel) Page338.sums3388 <|
    .link (by decide +kernel) Page338.sums3389 <| .nil 3390,
    by decide +kernel⟩

noncomputable def list342 : List Wide := [Page342.cells3420,Page342.cells3421,Page342.cells3422,Page342.cells3423,Page342.cells3424,Page342.cells3425,Page342.cells3426,Page342.cells3427,Page342.cells3428,Page342.cells3429]

noncomputable def total342 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11372959588)),(.ofNat (nat_lit 11372991600)),true⟩,⟨(.ofNat (nat_lit 31178832744)),(.ofNat (nat_lit 31178864756)),true⟩,⟨(.ofNat (nat_lit 245024672750615)),(.ofNat (nat_lit 245024672782625)),true⟩,⟨(.ofNat (nat_lit 89450983872664)),(.ofNat (nat_lit 89450983904674)),true⟩,⟨(.ofNat (nat_lit 18932152626932)),(.ofNat (nat_lit 18932152658943)),true⟩,⟨(.ofNat (nat_lit 33986489848129)),(.ofNat (nat_lit 33986489880139)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2977282147156483)),(.ofNat (nat_lit 2977282149289987)),true⟩,⟨(.ofNat (nat_lit 1080095562219064)),(.ofNat (nat_lit 1080095563102132)),true⟩,⟨(.ofNat (nat_lit 231121348022277)),(.ofNat (nat_lit 231121348256315)),true⟩,⟨(.ofNat (nat_lit 402434053259028)),(.ofNat (nat_lit 402434053621669)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1522235674)),(.ofNat (nat_lit 1522267685)),true⟩,⟨(.ofNat (nat_lit 3689847320)),(.ofNat (nat_lit 3689879330)),true⟩,⟨(.ofNat (nat_lit 7009846271435)),(.ofNat (nat_lit 7009846303446)),true⟩,⟨(.ofNat (nat_lit 3246960823031)),(.ofNat (nat_lit 3246960855043)),true⟩,⟨(.ofNat (nat_lit 560571355228)),(.ofNat (nat_lit 560571387238)),true⟩,⟨(.ofNat (nat_lit 1295999882574)),(.ofNat (nat_lit 1295999914585)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 73709205511832)),(.ofNat (nat_lit 73709205602469)),true⟩,⟨(.ofNat (nat_lit 32600951765363)),(.ofNat (nat_lit 32600951823392)),true⟩,⟨(.ofNat (nat_lit 5335096101865)),(.ofNat (nat_lit 5335096138038)),true⟩,⟨(.ofNat (nat_lit 12336389651745)),(.ofNat (nat_lit 12336389693455)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 93288417813561973672)),(.ofNat (nat_lit 93288417813561976393)),true⟩⟩

theorem page342 : Span 3420 3430 list342 total342 :=
  ⟨.link (by decide +kernel) Page342.sums3420 <|
    .link (by decide +kernel) Page342.sums3421 <|
    .link (by decide +kernel) Page342.sums3422 <|
    .link (by decide +kernel) Page342.sums3423 <|
    .link (by decide +kernel) Page342.sums3424 <|
    .link (by decide +kernel) Page342.sums3425 <|
    .link (by decide +kernel) Page342.sums3426 <|
    .link (by decide +kernel) Page342.sums3427 <|
    .link (by decide +kernel) Page342.sums3428 <|
    .link (by decide +kernel) Page342.sums3429 <| .nil 3430,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

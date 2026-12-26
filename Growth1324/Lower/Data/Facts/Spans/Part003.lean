module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part003
public import Growth1324.Lower.Data.Facts.Slope.Part007
public import Growth1324.Lower.Data.Facts.Slope.Part011
public import Growth1324.Lower.Data.Facts.Slope.Part015
public import Growth1324.Lower.Data.Facts.Slope.Part019
public import Growth1324.Lower.Data.Facts.Slope.Part023
public import Growth1324.Lower.Data.Facts.Slope.Part027
public import Growth1324.Lower.Data.Facts.Slope.Part031
public import Growth1324.Lower.Data.Facts.Slope.Part035
public import Growth1324.Lower.Data.Facts.Slope.Part039
public import Growth1324.Lower.Data.Facts.Slope.Part043
public import Growth1324.Lower.Data.Facts.Slope.Part047
public import Growth1324.Lower.Data.Facts.Slope.Part051
public import Growth1324.Lower.Data.Facts.Slope.Part055
public import Growth1324.Lower.Data.Facts.Slope.Part059
public import Growth1324.Lower.Data.Facts.Slope.Part063
public import Growth1324.Lower.Data.Facts.Slope.Part067
public import Growth1324.Lower.Data.Facts.Slope.Part071
public import Growth1324.Lower.Data.Facts.Slope.Part075
public import Growth1324.Lower.Data.Facts.Slope.Part079
public import Growth1324.Lower.Data.Facts.Slope.Part083
public import Growth1324.Lower.Data.Facts.Slope.Part087
public import Growth1324.Lower.Data.Facts.Slope.Part091
public import Growth1324.Lower.Data.Facts.Slope.Part095
public import Growth1324.Lower.Data.Facts.Slope.Part099
public import Growth1324.Lower.Data.Facts.Slope.Part103
public import Growth1324.Lower.Data.Facts.Slope.Part107
public import Growth1324.Lower.Data.Facts.Slope.Part111
public import Growth1324.Lower.Data.Facts.Slope.Part115
public import Growth1324.Lower.Data.Facts.Slope.Part119
public import Growth1324.Lower.Data.Facts.Slope.Part123
public import Growth1324.Lower.Data.Facts.Slope.Part127
public import Growth1324.Lower.Data.Facts.Slope.Part131
public import Growth1324.Lower.Data.Facts.Slope.Part135
public import Growth1324.Lower.Data.Facts.Slope.Part139
public import Growth1324.Lower.Data.Facts.Slope.Part143
public import Growth1324.Lower.Data.Facts.Slope.Part147
public import Growth1324.Lower.Data.Facts.Slope.Part151
public import Growth1324.Lower.Data.Facts.Slope.Part155
public import Growth1324.Lower.Data.Facts.Slope.Part159
public import Growth1324.Lower.Data.Facts.Slope.Part163
public import Growth1324.Lower.Data.Facts.Slope.Part167
public import Growth1324.Lower.Data.Facts.Slope.Part171

/-! # Spans of 43 pages, 3 to 171

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list003 : List Wide := [Page003.cells30,Page003.cells31,Page003.cells32,Page003.cells33,Page003.cells34,Page003.cells35,Page003.cells36,Page003.cells37,Page003.cells38,Page003.cells39]

noncomputable def total003 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 226727866286649)),(.ofNat (nat_lit 226727866318666)),true⟩,⟨(.ofNat (nat_lit 372746904939468)),(.ofNat (nat_lit 372746904971482)),true⟩,⟨(.ofNat (nat_lit 58145970497722821)),(.ofNat (nat_lit 58145970497754836)),true⟩,⟨(.ofNat (nat_lit 22488007388194704)),(.ofNat (nat_lit 22488007388226718)),true⟩,⟨(.ofNat (nat_lit 4869457108727918)),(.ofNat (nat_lit 4869457108759936)),true⟩,⟨(.ofNat (nat_lit 9147128140209427)),(.ofNat (nat_lit 9147128140241441)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 301111761080081920)),(.ofNat (nat_lit 301111761258330786)),true⟩,⟨(.ofNat (nat_lit 118062274608421004)),(.ofNat (nat_lit 118062274696330235)),true⟩,⟨(.ofNat (nat_lit 25995161102091505)),(.ofNat (nat_lit 25995161125374582)),true⟩,⟨(.ofNat (nat_lit 47069006393824761)),(.ofNat (nat_lit 47069006431386753)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 52758112058264)),(.ofNat (nat_lit 52758112090275)),true⟩,⟨(.ofNat (nat_lit 80064084753571)),(.ofNat (nat_lit 80064084785583)),true⟩,⟨(.ofNat (nat_lit 4052322620268208)),(.ofNat (nat_lit 4052322620300219)),true⟩,⟨(.ofNat (nat_lit 2007763970160995)),(.ofNat (nat_lit 2007763970193008)),true⟩,⟨(.ofNat (nat_lit 391167891206825)),(.ofNat (nat_lit 391167891238835)),true⟩,⟨(.ofNat (nat_lit 904372960830510)),(.ofNat (nat_lit 904372960862520)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 23243796278046425)),(.ofNat (nat_lit 23243796288545734)),true⟩,⟨(.ofNat (nat_lit 10487170852675020)),(.ofNat (nat_lit 10487170857624767)),true⟩,⟨(.ofNat (nat_lit 1901778602865271)),(.ofNat (nat_lit 1901778603804585)),true⟩,⟨(.ofNat (nat_lit 4262030942008176)),(.ofNat (nat_lit 4262030944115640)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 532283038386778740284)),(.ofNat (nat_lit 532283038386778743006)),true⟩⟩

theorem page003 : Span 30 40 list003 total003 :=
  ⟨.link (by decide +kernel) Page003.sums30 <|
    .link (by decide +kernel) Page003.sums31 <|
    .link (by decide +kernel) Page003.sums32 <|
    .link (by decide +kernel) Page003.sums33 <|
    .link (by decide +kernel) Page003.sums34 <|
    .link (by decide +kernel) Page003.sums35 <|
    .link (by decide +kernel) Page003.sums36 <|
    .link (by decide +kernel) Page003.sums37 <|
    .link (by decide +kernel) Page003.sums38 <|
    .link (by decide +kernel) Page003.sums39 <| .nil 40,
    by decide +kernel⟩

noncomputable def list007 : List Wide := [Page007.cells70,Page007.cells71,Page007.cells72,Page007.cells73,Page007.cells74,Page007.cells75,Page007.cells76,Page007.cells77,Page007.cells78,Page007.cells79]

noncomputable def total007 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18176635596439)),(.ofNat (nat_lit 18176635628454)),true⟩,⟨(.ofNat (nat_lit 32845758644888)),(.ofNat (nat_lit 32845758676901)),true⟩,⟨(.ofNat (nat_lit 5143104259701343)),(.ofNat (nat_lit 5143104259733355)),true⟩,⟨(.ofNat (nat_lit 2046454341179437)),(.ofNat (nat_lit 2046454341211450)),true⟩,⟨(.ofNat (nat_lit 429146080485857)),(.ofNat (nat_lit 429146080517870)),true⟩,⟨(.ofNat (nat_lit 868026687987526)),(.ofNat (nat_lit 868026688019541)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 24785479887335515)),(.ofNat (nat_lit 24785479900917251)),true⟩,⟨(.ofNat (nat_lit 10034752279016980)),(.ofNat (nat_lit 10034752286061637)),true⟩,⟨(.ofNat (nat_lit 2162154836554644)),(.ofNat (nat_lit 2162154838458966)),true⟩,⟨(.ofNat (nat_lit 4165179637991815)),(.ofNat (nat_lit 4165179641106229)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3287056567416)),(.ofNat (nat_lit 3287056599426)),true⟩,⟨(.ofNat (nat_lit 5567503520554)),(.ofNat (nat_lit 5567503552566)),true⟩,⟨(.ofNat (nat_lit 268298100788524)),(.ofNat (nat_lit 268298100820536)),true⟩,⟨(.ofNat (nat_lit 143968335265518)),(.ofNat (nat_lit 143968335297532)),true⟩,⟨(.ofNat (nat_lit 26388305151751)),(.ofNat (nat_lit 26388305183763)),true⟩,⟨(.ofNat (nat_lit 72126980611741)),(.ofNat (nat_lit 72126980643752)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1438453141614118)),(.ofNat (nat_lit 1438453142134422)),true⟩,⟨(.ofNat (nat_lit 704107341112080)),(.ofNat (nat_lit 704107341404057)),true⟩,⟨(.ofNat (nat_lit 123577681284880)),(.ofNat (nat_lit 123577681364266)),true⟩,⟨(.ofNat (nat_lit 321960410842317)),(.ofNat (nat_lit 321960411003544)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 322544608973857619789)),(.ofNat (nat_lit 322544608973857622510)),true⟩⟩

theorem page007 : Span 70 80 list007 total007 :=
  ⟨.link (by decide +kernel) Page007.sums70 <|
    .link (by decide +kernel) Page007.sums71 <|
    .link (by decide +kernel) Page007.sums72 <|
    .link (by decide +kernel) Page007.sums73 <|
    .link (by decide +kernel) Page007.sums74 <|
    .link (by decide +kernel) Page007.sums75 <|
    .link (by decide +kernel) Page007.sums76 <|
    .link (by decide +kernel) Page007.sums77 <|
    .link (by decide +kernel) Page007.sums78 <|
    .link (by decide +kernel) Page007.sums79 <| .nil 80,
    by decide +kernel⟩

noncomputable def list011 : List Wide := [Page011.cells110,Page011.cells111,Page011.cells112,Page011.cells113,Page011.cells114,Page011.cells115,Page011.cells116,Page011.cells117,Page011.cells118,Page011.cells119]

noncomputable def total011 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 34924865968006)),(.ofNat (nat_lit 34924866000022)),true⟩,⟨(.ofNat (nat_lit 64643494426143)),(.ofNat (nat_lit 64643494458157)),true⟩,⟨(.ofNat (nat_lit 20089477018710589)),(.ofNat (nat_lit 20089477018742603)),true⟩,⟨(.ofNat (nat_lit 7713458939043587)),(.ofNat (nat_lit 7713458939075599)),true⟩,⟨(.ofNat (nat_lit 1642718778049742)),(.ofNat (nat_lit 1642718778081758)),true⟩,⟨(.ofNat (nat_lit 3097551721514810)),(.ofNat (nat_lit 3097551721546824)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 130795161092189528)),(.ofNat (nat_lit 130795161171314001)),true⟩,⟨(.ofNat (nat_lit 50353675094787812)),(.ofNat (nat_lit 50353675131683963)),true⟩,⟨(.ofNat (nat_lit 10875265553711751)),(.ofNat (nat_lit 10875265563170443)),true⟩,⟨(.ofNat (nat_lit 19725108079031466)),(.ofNat (nat_lit 19725108094395989)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12037652336249)),(.ofNat (nat_lit 12037652368261)),true⟩,⟨(.ofNat (nat_lit 20410018283059)),(.ofNat (nat_lit 20410018315071)),true⟩,⟨(.ofNat (nat_lit 1728379841416609)),(.ofNat (nat_lit 1728379841448621)),true⟩,⟨(.ofNat (nat_lit 855290448029492)),(.ofNat (nat_lit 855290448061504)),true⟩,⟨(.ofNat (nat_lit 158181107538700)),(.ofNat (nat_lit 158181107570712)),true⟩,⟨(.ofNat (nat_lit 379316174394564)),(.ofNat (nat_lit 379316174426576)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11048592555847435)),(.ofNat (nat_lit 11048592561467663)),true⟩,⟨(.ofNat (nat_lit 5023809182446388)),(.ofNat (nat_lit 5023809185071631)),true⟩,⟨(.ofNat (nat_lit 861669340637277)),(.ofNat (nat_lit 861669341114063)),true⟩,⟨(.ofNat (nat_lit 2021032363898412)),(.ofNat (nat_lit 2021032364983180)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 441516154620756680548)),(.ofNat (nat_lit 441516154620756683268)),true⟩⟩

theorem page011 : Span 110 120 list011 total011 :=
  ⟨.link (by decide +kernel) Page011.sums110 <|
    .link (by decide +kernel) Page011.sums111 <|
    .link (by decide +kernel) Page011.sums112 <|
    .link (by decide +kernel) Page011.sums113 <|
    .link (by decide +kernel) Page011.sums114 <|
    .link (by decide +kernel) Page011.sums115 <|
    .link (by decide +kernel) Page011.sums116 <|
    .link (by decide +kernel) Page011.sums117 <|
    .link (by decide +kernel) Page011.sums118 <|
    .link (by decide +kernel) Page011.sums119 <| .nil 120,
    by decide +kernel⟩

noncomputable def list015 : List Wide := [Page015.cells150,Page015.cells151,Page015.cells152,Page015.cells153,Page015.cells154,Page015.cells155,Page015.cells156,Page015.cells157,Page015.cells158,Page015.cells159]

noncomputable def total015 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17479123671937)),(.ofNat (nat_lit 17479123703950)),true⟩,⟨(.ofNat (nat_lit 33202387085651)),(.ofNat (nat_lit 33202387117662)),true⟩,⟨(.ofNat (nat_lit 14538923024403984)),(.ofNat (nat_lit 14538923024435996)),true⟩,⟨(.ofNat (nat_lit 5447427883775812)),(.ofNat (nat_lit 5447427883807823)),true⟩,⟨(.ofNat (nat_lit 1167341660318281)),(.ofNat (nat_lit 1167341660350294)),true⟩,⟨(.ofNat (nat_lit 2137724820377912)),(.ofNat (nat_lit 2137724820409928)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 103685831870208385)),(.ofNat (nat_lit 103685831936765941)),true⟩,⟨(.ofNat (nat_lit 38961953850286930)),(.ofNat (nat_lit 38961953880257372)),true⟩,⟨(.ofNat (nat_lit 8451514185469337)),(.ofNat (nat_lit 8451514193066291)),true⟩,⟨(.ofNat (nat_lit 14954274328043555)),(.ofNat (nat_lit 14954274340288197)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12789442354664)),(.ofNat (nat_lit 12789442386678)),true⟩,⟨(.ofNat (nat_lit 21683894910854)),(.ofNat (nat_lit 21683894942867)),true⟩,⟨(.ofNat (nat_lit 1920272360297754)),(.ofNat (nat_lit 1920272360329767)),true⟩,⟨(.ofNat (nat_lit 861531055172872)),(.ofNat (nat_lit 861531055204884)),true⟩,⟨(.ofNat (nat_lit 175723391134137)),(.ofNat (nat_lit 175723391166153)),true⟩,⟨(.ofNat (nat_lit 365531335533870)),(.ofNat (nat_lit 365531335565884)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11821777177320722)),(.ofNat (nat_lit 11821777185140046)),true⟩,⟨(.ofNat (nat_lit 4827434367787825)),(.ofNat (nat_lit 4827434370990177)),true⟩,⟨(.ofNat (nat_lit 905877748572272)),(.ofNat (nat_lit 905877749198972)),true⟩,⟨(.ofNat (nat_lit 1834128390239155)),(.ofNat (nat_lit 1834128391480941)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 221504637873527911244)),(.ofNat (nat_lit 221504637873527913964)),true⟩⟩

theorem page015 : Span 150 160 list015 total015 :=
  ⟨.link (by decide +kernel) Page015.sums150 <|
    .link (by decide +kernel) Page015.sums151 <|
    .link (by decide +kernel) Page015.sums152 <|
    .link (by decide +kernel) Page015.sums153 <|
    .link (by decide +kernel) Page015.sums154 <|
    .link (by decide +kernel) Page015.sums155 <|
    .link (by decide +kernel) Page015.sums156 <|
    .link (by decide +kernel) Page015.sums157 <|
    .link (by decide +kernel) Page015.sums158 <|
    .link (by decide +kernel) Page015.sums159 <| .nil 160,
    by decide +kernel⟩

noncomputable def list019 : List Wide := [Page019.cells190,Page019.cells191,Page019.cells192,Page019.cells193,Page019.cells194,Page019.cells195,Page019.cells196,Page019.cells197,Page019.cells198,Page019.cells199]

noncomputable def total019 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 20168332426410)),(.ofNat (nat_lit 20168332458420)),true⟩,⟨(.ofNat (nat_lit 39253166061826)),(.ofNat (nat_lit 39253166093839)),true⟩,⟨(.ofNat (nat_lit 28888641824344898)),(.ofNat (nat_lit 28888641824376909)),true⟩,⟨(.ofNat (nat_lit 10433138305093038)),(.ofNat (nat_lit 10433138305125053)),true⟩,⟨(.ofNat (nat_lit 2300965293452142)),(.ofNat (nat_lit 2300965293484155)),true⟩,⟨(.ofNat (nat_lit 3966006335700351)),(.ofNat (nat_lit 3966006335732362)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 236437494433007585)),(.ofNat (nat_lit 236437494594532427)),true⟩,⟨(.ofNat (nat_lit 85929400805811959)),(.ofNat (nat_lit 85929400874552883)),true⟩,⟨(.ofNat (nat_lit 18966523232687337)),(.ofNat (nat_lit 18966523249937902)),true⟩,⟨(.ofNat (nat_lit 32164383406143548)),(.ofNat (nat_lit 32164383433471067)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17547761538634)),(.ofNat (nat_lit 17547761570648)),true⟩,⟨(.ofNat (nat_lit 29766689601412)),(.ofNat (nat_lit 29766689633424)),true⟩,⟨(.ofNat (nat_lit 4119685401958819)),(.ofNat (nat_lit 4119685401990831)),true⟩,⟨(.ofNat (nat_lit 1470740482227111)),(.ofNat (nat_lit 1470740482259123)),true⟩,⟨(.ofNat (nat_lit 368443255353793)),(.ofNat (nat_lit 368443255385805)),true⟩,⟨(.ofNat (nat_lit 566044971852638)),(.ofNat (nat_lit 566044971884652)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 27678974014229040)),(.ofNat (nat_lit 27678974038534726)),true⟩,⟨(.ofNat (nat_lit 8879539252578743)),(.ofNat (nat_lit 8879539260002257)),true⟩,⟨(.ofNat (nat_lit 2025881786409072)),(.ofNat (nat_lit 2025881788078412)),true⟩,⟨(.ofNat (nat_lit 3020655402315888)),(.ofNat (nat_lit 3020655404795861)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 184694598305378756990)),(.ofNat (nat_lit 184694598305378759710)),true⟩⟩

theorem page019 : Span 190 200 list019 total019 :=
  ⟨.link (by decide +kernel) Page019.sums190 <|
    .link (by decide +kernel) Page019.sums191 <|
    .link (by decide +kernel) Page019.sums192 <|
    .link (by decide +kernel) Page019.sums193 <|
    .link (by decide +kernel) Page019.sums194 <|
    .link (by decide +kernel) Page019.sums195 <|
    .link (by decide +kernel) Page019.sums196 <|
    .link (by decide +kernel) Page019.sums197 <|
    .link (by decide +kernel) Page019.sums198 <|
    .link (by decide +kernel) Page019.sums199 <| .nil 200,
    by decide +kernel⟩

noncomputable def list023 : List Wide := [Page023.cells230,Page023.cells231,Page023.cells232,Page023.cells233,Page023.cells234,Page023.cells235,Page023.cells236,Page023.cells237,Page023.cells238,Page023.cells239]

noncomputable def total023 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3050317304423)),(.ofNat (nat_lit 3050317336437)),true⟩,⟨(.ofNat (nat_lit 6085107170350)),(.ofNat (nat_lit 6085107202366)),true⟩,⟨(.ofNat (nat_lit 1466064884533826)),(.ofNat (nat_lit 1466064884565840)),true⟩,⟨(.ofNat (nat_lit 588401603796429)),(.ofNat (nat_lit 588401603828441)),true⟩,⟨(.ofNat (nat_lit 119595499731155)),(.ofNat (nat_lit 119595499763167)),true⟩,⟨(.ofNat (nat_lit 250994228759202)),(.ofNat (nat_lit 250994228791217)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7934776651208302)),(.ofNat (nat_lit 7934776655470981)),true⟩,⟨(.ofNat (nat_lit 3219137977499853)),(.ofNat (nat_lit 3219137979682171)),true⟩,⟨(.ofNat (nat_lit 672744046215411)),(.ofNat (nat_lit 672744046810364)),true⟩,⟨(.ofNat (nat_lit 1338357019864899)),(.ofNat (nat_lit 1338357020835975)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 289268416535)),(.ofNat (nat_lit 289268448546)),true⟩,⟨(.ofNat (nat_lit 545415292153)),(.ofNat (nat_lit 545415324164)),true⟩,⟨(.ofNat (nat_lit 41681989969388)),(.ofNat (nat_lit 41681990001398)),true⟩,⟨(.ofNat (nat_lit 23228048901858)),(.ofNat (nat_lit 23228048933869)),true⟩,⟨(.ofNat (nat_lit 3929346686561)),(.ofNat (nat_lit 3929346718573)),true⟩,⟨(.ofNat (nat_lit 11864979032405)),(.ofNat (nat_lit 11864979064415)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 250795200045819)),(.ofNat (nat_lit 250795200164098)),true⟩,⟨(.ofNat (nat_lit 128735846212574)),(.ofNat (nat_lit 128735846292068)),true⟩,⟨(.ofNat (nat_lit 20955755533707)),(.ofNat (nat_lit 20955755573695)),true⟩,⟨(.ofNat (nat_lit 60603226686569)),(.ofNat (nat_lit 60603226742375)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 334144849415001301373)),(.ofNat (nat_lit 334144849415001304093)),true⟩⟩

theorem page023 : Span 230 240 list023 total023 :=
  ⟨.link (by decide +kernel) Page023.sums230 <|
    .link (by decide +kernel) Page023.sums231 <|
    .link (by decide +kernel) Page023.sums232 <|
    .link (by decide +kernel) Page023.sums233 <|
    .link (by decide +kernel) Page023.sums234 <|
    .link (by decide +kernel) Page023.sums235 <|
    .link (by decide +kernel) Page023.sums236 <|
    .link (by decide +kernel) Page023.sums237 <|
    .link (by decide +kernel) Page023.sums238 <|
    .link (by decide +kernel) Page023.sums239 <| .nil 240,
    by decide +kernel⟩

noncomputable def list027 : List Wide := [Page027.cells270,Page027.cells271,Page027.cells272,Page027.cells273,Page027.cells274,Page027.cells275,Page027.cells276,Page027.cells277,Page027.cells278,Page027.cells279]

noncomputable def total027 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2243767740571)),(.ofNat (nat_lit 2243767772585)),true⟩,⟨(.ofNat (nat_lit 4468070709582)),(.ofNat (nat_lit 4468070741594)),true⟩,⟨(.ofNat (nat_lit 1169835452745988)),(.ofNat (nat_lit 1169835452778001)),true⟩,⟨(.ofNat (nat_lit 458652975806548)),(.ofNat (nat_lit 458652975838559)),true⟩,⟨(.ofNat (nat_lit 97847950603616)),(.ofNat (nat_lit 97847950635630)),true⟩,⟨(.ofNat (nat_lit 190835545549609)),(.ofNat (nat_lit 190835545581621)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6212887830476142)),(.ofNat (nat_lit 6212887833768539)),true⟩,⟨(.ofNat (nat_lit 2474652720701010)),(.ofNat (nat_lit 2474652722389538)),true⟩,⟨(.ofNat (nat_lit 539309270734538)),(.ofNat (nat_lit 539309271208945)),true⟩,⟨(.ofNat (nat_lit 1008981423498677)),(.ofNat (nat_lit 1008981424249839)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 238359992951)),(.ofNat (nat_lit 238360024961)),true⟩,⟨(.ofNat (nat_lit 447946960532)),(.ofNat (nat_lit 447946992542)),true⟩,⟨(.ofNat (nat_lit 36650681326988)),(.ofNat (nat_lit 36650681358998)),true⟩,⟨(.ofNat (nat_lit 19192414062404)),(.ofNat (nat_lit 19192414094415)),true⟩,⟨(.ofNat (nat_lit 3777119277699)),(.ofNat (nat_lit 3777119309710)),true⟩,⟨(.ofNat (nat_lit 9461307781473)),(.ofNat (nat_lit 9461307813483)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 216106975873719)),(.ofNat (nat_lit 216106975978259)),true⟩,⟨(.ofNat (nat_lit 104423077922508)),(.ofNat (nat_lit 104423077992259)),true⟩,⟨(.ofNat (nat_lit 19750551528069)),(.ofNat (nat_lit 19750551567458)),true⟩,⟨(.ofNat (nat_lit 47329998666034)),(.ofNat (nat_lit 47329998716415)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 236787540128169707250)),(.ofNat (nat_lit 236787540128169709971)),true⟩⟩

theorem page027 : Span 270 280 list027 total027 :=
  ⟨.link (by decide +kernel) Page027.sums270 <|
    .link (by decide +kernel) Page027.sums271 <|
    .link (by decide +kernel) Page027.sums272 <|
    .link (by decide +kernel) Page027.sums273 <|
    .link (by decide +kernel) Page027.sums274 <|
    .link (by decide +kernel) Page027.sums275 <|
    .link (by decide +kernel) Page027.sums276 <|
    .link (by decide +kernel) Page027.sums277 <|
    .link (by decide +kernel) Page027.sums278 <|
    .link (by decide +kernel) Page027.sums279 <| .nil 280,
    by decide +kernel⟩

noncomputable def list031 : List Wide := [Page031.cells310,Page031.cells311,Page031.cells312,Page031.cells313,Page031.cells314,Page031.cells315,Page031.cells316,Page031.cells317,Page031.cells318,Page031.cells319]

noncomputable def total031 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2063717623959)),(.ofNat (nat_lit 2063717655969)),true⟩,⟨(.ofNat (nat_lit 4113335928531)),(.ofNat (nat_lit 4113335960543)),true⟩,⟨(.ofNat (nat_lit 1219751937639267)),(.ofNat (nat_lit 1219751937671281)),true⟩,⟨(.ofNat (nat_lit 462621236135137)),(.ofNat (nat_lit 462621236167147)),true⟩,⟨(.ofNat (nat_lit 104366053929663)),(.ofNat (nat_lit 104366053961673)),true⟩,⟨(.ofNat (nat_lit 188894345865988)),(.ofNat (nat_lit 188894345898002)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6633588693057753)),(.ofNat (nat_lit 6633588696587401)),true⟩,⟨(.ofNat (nat_lit 2559305037387375)),(.ofNat (nat_lit 2559305039162588)),true⟩,⟨(.ofNat (nat_lit 586769144442227)),(.ofNat (nat_lit 586769144947024)),true⟩,⟨(.ofNat (nat_lit 1026360440635940)),(.ofNat (nat_lit 1026360441418253)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 239267317493)),(.ofNat (nat_lit 239267349503)),true⟩,⟨(.ofNat (nat_lit 448942636913)),(.ofNat (nat_lit 448942668923)),true⟩,⟨(.ofNat (nat_lit 42179600012437)),(.ofNat (nat_lit 42179600044447)),true⟩,⟨(.ofNat (nat_lit 20182809235039)),(.ofNat (nat_lit 20182809267050)),true⟩,⟨(.ofNat (nat_lit 4755036676588)),(.ofNat (nat_lit 4755036708598)),true⟩,⟨(.ofNat (nat_lit 9784671508710)),(.ofNat (nat_lit 9784671540723)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 255583952005161)),(.ofNat (nat_lit 255583952126360)),true⟩,⟨(.ofNat (nat_lit 112869038712651)),(.ofNat (nat_lit 112869038787028)),true⟩,⟨(.ofNat (nat_lit 25813621160052)),(.ofNat (nat_lit 25813621201990)),true⟩,⟨(.ofNat (nat_lit 50233703395155)),(.ofNat (nat_lit 50233703447338)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 228794866183256697159)),(.ofNat (nat_lit 228794866183256699879)),true⟩⟩

theorem page031 : Span 310 320 list031 total031 :=
  ⟨.link (by decide +kernel) Page031.sums310 <|
    .link (by decide +kernel) Page031.sums311 <|
    .link (by decide +kernel) Page031.sums312 <|
    .link (by decide +kernel) Page031.sums313 <|
    .link (by decide +kernel) Page031.sums314 <|
    .link (by decide +kernel) Page031.sums315 <|
    .link (by decide +kernel) Page031.sums316 <|
    .link (by decide +kernel) Page031.sums317 <|
    .link (by decide +kernel) Page031.sums318 <|
    .link (by decide +kernel) Page031.sums319 <| .nil 320,
    by decide +kernel⟩

noncomputable def list035 : List Wide := [Page035.cells350,Page035.cells351,Page035.cells352,Page035.cells353,Page035.cells354,Page035.cells355,Page035.cells356,Page035.cells357,Page035.cells358,Page035.cells359]

noncomputable def total035 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2420655830552)),(.ofNat (nat_lit 2420655862564)),true⟩,⟨(.ofNat (nat_lit 4888520888961)),(.ofNat (nat_lit 4888520920975)),true⟩,⟨(.ofNat (nat_lit 1947812857249986)),(.ofNat (nat_lit 1947812857281999)),true⟩,⟨(.ofNat (nat_lit 747571497782405)),(.ofNat (nat_lit 747571497814419)),true⟩,⟨(.ofNat (nat_lit 159758038421292)),(.ofNat (nat_lit 159758038453305)),true⟩,⟨(.ofNat (nat_lit 303234853650192)),(.ofNat (nat_lit 303234853682203)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13486938274363906)),(.ofNat (nat_lit 13486938282407018)),true⟩,⟨(.ofNat (nat_lit 5171742977655404)),(.ofNat (nat_lit 5171742981382537)),true⟩,⟨(.ofNat (nat_lit 1122878682540016)),(.ofNat (nat_lit 1122878683516001)),true⟩,⟨(.ofNat (nat_lit 2036196882522661)),(.ofNat (nat_lit 2036196884090763)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 685392157633)),(.ofNat (nat_lit 685392189643)),true⟩,⟨(.ofNat (nat_lit 1286031510304)),(.ofNat (nat_lit 1286031542314)),true⟩,⟨(.ofNat (nat_lit 169850772072734)),(.ofNat (nat_lit 169850772104744)),true⟩,⟨(.ofNat (nat_lit 84989753155767)),(.ofNat (nat_lit 84989753187780)),true⟩,⟨(.ofNat (nat_lit 16674785005623)),(.ofNat (nat_lit 16674785037634)),true⟩,⟨(.ofNat (nat_lit 38815598759197)),(.ofNat (nat_lit 38815598791207)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1171714378105208)),(.ofNat (nat_lit 1171714378647340)),true⟩,⟨(.ofNat (nat_lit 543229967924775)),(.ofNat (nat_lit 543229968201275)),true⟩,⟨(.ofNat (nat_lit 101738591330354)),(.ofNat (nat_lit 101738591408277)),true⟩,⟨(.ofNat (nat_lit 228026072103024)),(.ofNat (nat_lit 228026072239083)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 310049593546731602476)),(.ofNat (nat_lit 310049593546731605196)),true⟩⟩

theorem page035 : Span 350 360 list035 total035 :=
  ⟨.link (by decide +kernel) Page035.sums350 <|
    .link (by decide +kernel) Page035.sums351 <|
    .link (by decide +kernel) Page035.sums352 <|
    .link (by decide +kernel) Page035.sums353 <|
    .link (by decide +kernel) Page035.sums354 <|
    .link (by decide +kernel) Page035.sums355 <|
    .link (by decide +kernel) Page035.sums356 <|
    .link (by decide +kernel) Page035.sums357 <|
    .link (by decide +kernel) Page035.sums358 <|
    .link (by decide +kernel) Page035.sums359 <| .nil 360,
    by decide +kernel⟩

noncomputable def list039 : List Wide := [Page039.cells390,Page039.cells391,Page039.cells392,Page039.cells393,Page039.cells394,Page039.cells395,Page039.cells396,Page039.cells397,Page039.cells398,Page039.cells399]

noncomputable def total039 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2757777652100)),(.ofNat (nat_lit 2757777684114)),true⟩,⟨(.ofNat (nat_lit 5751013289009)),(.ofNat (nat_lit 5751013321024)),true⟩,⟨(.ofNat (nat_lit 4465007335144831)),(.ofNat (nat_lit 4465007335176845)),true⟩,⟨(.ofNat (nat_lit 1680137505672513)),(.ofNat (nat_lit 1680137505704525)),true⟩,⟨(.ofNat (nat_lit 354508778972362)),(.ofNat (nat_lit 354508779004374)),true⟩,⟨(.ofNat (nat_lit 661388320032296)),(.ofNat (nat_lit 661388320064306)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 38467456814015938)),(.ofNat (nat_lit 38467456839202145)),true⟩,⟨(.ofNat (nat_lit 14388729616444274)),(.ofNat (nat_lit 14388729627402048)),true⟩,⟨(.ofNat (nat_lit 3076930613389610)),(.ofNat (nat_lit 3076930616104955)),true⟩,⟨(.ofNat (nat_lit 5507488796689341)),(.ofNat (nat_lit 5507488801116251)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1798181867013)),(.ofNat (nat_lit 1798181899025)),true⟩,⟨(.ofNat (nat_lit 3372701883073)),(.ofNat (nat_lit 3372701915087)),true⟩,⟨(.ofNat (nat_lit 582656406432010)),(.ofNat (nat_lit 582656406464024)),true⟩,⟨(.ofNat (nat_lit 279825846034133)),(.ofNat (nat_lit 279825846066146)),true⟩,⟨(.ofNat (nat_lit 50085311047772)),(.ofNat (nat_lit 50085311079784)),true⟩,⟨(.ofNat (nat_lit 118871029235878)),(.ofNat (nat_lit 118871029267890)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4242130318024303)),(.ofNat (nat_lit 4242130320597937)),true⟩,⟨(.ofNat (nat_lit 1894526957444033)),(.ofNat (nat_lit 1894526958621902)),true⟩,⟨(.ofNat (nat_lit 313787195344629)),(.ofNat (nat_lit 313787195563703)),true⟩,⟨(.ofNat (nat_lit 737788131257389)),(.ofNat (nat_lit 737788131731866)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 248130953721350817913)),(.ofNat (nat_lit 248130953721350820633)),true⟩⟩

theorem page039 : Span 390 400 list039 total039 :=
  ⟨.link (by decide +kernel) Page039.sums390 <|
    .link (by decide +kernel) Page039.sums391 <|
    .link (by decide +kernel) Page039.sums392 <|
    .link (by decide +kernel) Page039.sums393 <|
    .link (by decide +kernel) Page039.sums394 <|
    .link (by decide +kernel) Page039.sums395 <|
    .link (by decide +kernel) Page039.sums396 <|
    .link (by decide +kernel) Page039.sums397 <|
    .link (by decide +kernel) Page039.sums398 <|
    .link (by decide +kernel) Page039.sums399 <| .nil 400,
    by decide +kernel⟩

noncomputable def list043 : List Wide := [Page043.cells430,Page043.cells431,Page043.cells432,Page043.cells433,Page043.cells434,Page043.cells435,Page043.cells436,Page043.cells437,Page043.cells438,Page043.cells439]

noncomputable def total043 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3548132330972)),(.ofNat (nat_lit 3548132362986)),true⟩,⟨(.ofNat (nat_lit 7094469729001)),(.ofNat (nat_lit 7094469761016)),true⟩,⟨(.ofNat (nat_lit 2723199021056039)),(.ofNat (nat_lit 2723199021088055)),true⟩,⟨(.ofNat (nat_lit 1005407028631351)),(.ofNat (nat_lit 1005407028663366)),true⟩,⟨(.ofNat (nat_lit 231415506357768)),(.ofNat (nat_lit 231415506389780)),true⟩,⟨(.ofNat (nat_lit 397896328061288)),(.ofNat (nat_lit 397896328093303)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15267260461848272)),(.ofNat (nat_lit 15267260470012351)),true⟩,⟨(.ofNat (nat_lit 5758769260808838)),(.ofNat (nat_lit 5758769264818106)),true⟩,⟨(.ofNat (nat_lit 1340068066225720)),(.ofNat (nat_lit 1340068067339848)),true⟩,⟨(.ofNat (nat_lit 2254747576659284)),(.ofNat (nat_lit 2254747578380490)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 303697957400)),(.ofNat (nat_lit 303697989410)),true⟩,⟨(.ofNat (nat_lit 569444610734)),(.ofNat (nat_lit 569444642745)),true⟩,⟨(.ofNat (nat_lit 63323865645473)),(.ofNat (nat_lit 63323865677484)),true⟩,⟨(.ofNat (nat_lit 28565411815931)),(.ofNat (nat_lit 28565411847941)),true⟩,⟨(.ofNat (nat_lit 7279505331079)),(.ofNat (nat_lit 7279505363090)),true⟩,⟨(.ofNat (nat_lit 13311817100267)),(.ofNat (nat_lit 13311817132278)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 389105996804675)),(.ofNat (nat_lit 389105996972866)),true⟩,⟨(.ofNat (nat_lit 162638001157864)),(.ofNat (nat_lit 162638001250684)),true⟩,⟨(.ofNat (nat_lit 40143854224282)),(.ofNat (nat_lit 40143854271753)),true⟩,⟨(.ofNat (nat_lit 69572816455048)),(.ofNat (nat_lit 69572816514764)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 376075389971532436606)),(.ofNat (nat_lit 376075389971532439326)),true⟩⟩

theorem page043 : Span 430 440 list043 total043 :=
  ⟨.link (by decide +kernel) Page043.sums430 <|
    .link (by decide +kernel) Page043.sums431 <|
    .link (by decide +kernel) Page043.sums432 <|
    .link (by decide +kernel) Page043.sums433 <|
    .link (by decide +kernel) Page043.sums434 <|
    .link (by decide +kernel) Page043.sums435 <|
    .link (by decide +kernel) Page043.sums436 <|
    .link (by decide +kernel) Page043.sums437 <|
    .link (by decide +kernel) Page043.sums438 <|
    .link (by decide +kernel) Page043.sums439 <| .nil 440,
    by decide +kernel⟩

noncomputable def list047 : List Wide := [Page047.cells470,Page047.cells471,Page047.cells472,Page047.cells473,Page047.cells474,Page047.cells475,Page047.cells476,Page047.cells477,Page047.cells478,Page047.cells479]

noncomputable def total047 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8062494097252)),(.ofNat (nat_lit 8062494129266)),true⟩,⟨(.ofNat (nat_lit 16224386896199)),(.ofNat (nat_lit 16224386928213)),true⟩,⟨(.ofNat (nat_lit 9127439737653354)),(.ofNat (nat_lit 9127439737685370)),true⟩,⟨(.ofNat (nat_lit 3300902967738781)),(.ofNat (nat_lit 3300902967770795)),true⟩,⟨(.ofNat (nat_lit 765898185963266)),(.ofNat (nat_lit 765898185995281)),true⟩,⟨(.ofNat (nat_lit 1262174384542234)),(.ofNat (nat_lit 1262174384574249)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 55725901393605305)),(.ofNat (nat_lit 55725901424322925)),true⟩,⟨(.ofNat (nat_lit 20619909551794125)),(.ofNat (nat_lit 20619909566323121)),true⟩,⟨(.ofNat (nat_lit 4805854957146369)),(.ofNat (nat_lit 4805854961080847)),true⟩,⟨(.ofNat (nat_lit 7856978594346318)),(.ofNat (nat_lit 7856978600410957)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 709359454603)),(.ofNat (nat_lit 709359486615)),true⟩,⟨(.ofNat (nat_lit 1329929636960)),(.ofNat (nat_lit 1329929668971)),true⟩,⟨(.ofNat (nat_lit 193245463180417)),(.ofNat (nat_lit 193245463212427)),true⟩,⟨(.ofNat (nat_lit 84375242505280)),(.ofNat (nat_lit 84375242537291)),true⟩,⟨(.ofNat (nat_lit 22323824657434)),(.ofNat (nat_lit 22323824689445)),true⟩,⟨(.ofNat (nat_lit 37214136146696)),(.ofNat (nat_lit 37214136178706)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1259021007554453)),(.ofNat (nat_lit 1259021008062240)),true⟩,⟨(.ofNat (nat_lit 513144798784098)),(.ofNat (nat_lit 513144799021118)),true⟩,⟨(.ofNat (nat_lit 130792705218260)),(.ofNat (nat_lit 130792705303847)),true⟩,⟨(.ofNat (nat_lit 208441256227302)),(.ofNat (nat_lit 208441256346443)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 581469598534108526378)),(.ofNat (nat_lit 581469598534108529099)),true⟩⟩

theorem page047 : Span 470 480 list047 total047 :=
  ⟨.link (by decide +kernel) Page047.sums470 <|
    .link (by decide +kernel) Page047.sums471 <|
    .link (by decide +kernel) Page047.sums472 <|
    .link (by decide +kernel) Page047.sums473 <|
    .link (by decide +kernel) Page047.sums474 <|
    .link (by decide +kernel) Page047.sums475 <|
    .link (by decide +kernel) Page047.sums476 <|
    .link (by decide +kernel) Page047.sums477 <|
    .link (by decide +kernel) Page047.sums478 <|
    .link (by decide +kernel) Page047.sums479 <| .nil 480,
    by decide +kernel⟩

noncomputable def list051 : List Wide := [Page051.cells510,Page051.cells511,Page051.cells512,Page051.cells513,Page051.cells514,Page051.cells515,Page051.cells516,Page051.cells517,Page051.cells518,Page051.cells519]

noncomputable def total051 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1762239017004)),(.ofNat (nat_lit 1762239049017)),true⟩,⟨(.ofNat (nat_lit 3656634027794)),(.ofNat (nat_lit 3656634059805)),true⟩,⟨(.ofNat (nat_lit 2393098923719573)),(.ofNat (nat_lit 2393098923751583)),true⟩,⟨(.ofNat (nat_lit 893063749263662)),(.ofNat (nat_lit 893063749295672)),true⟩,⟨(.ofNat (nat_lit 191742678397124)),(.ofNat (nat_lit 191742678429136)),true⟩,⟨(.ofNat (nat_lit 349529497424134)),(.ofNat (nat_lit 349529497456148)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17384382849693745)),(.ofNat (nat_lit 17384382860499067)),true⟩,⟨(.ofNat (nat_lit 6525726928528337)),(.ofNat (nat_lit 6525726933428130)),true⟩,⟨(.ofNat (nat_lit 1418907798603199)),(.ofNat (nat_lit 1418907799870085)),true⟩,⟨(.ofNat (nat_lit 2508003690533018)),(.ofNat (nat_lit 2508003692556666)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 930415531384)),(.ofNat (nat_lit 930415563395)),true⟩,⟨(.ofNat (nat_lit 1746168530799)),(.ofNat (nat_lit 1746168562810)),true⟩,⟨(.ofNat (nat_lit 232362924860753)),(.ofNat (nat_lit 232362924892766)),true⟩,⟨(.ofNat (nat_lit 105220914960374)),(.ofNat (nat_lit 105220914992385)),true⟩,⟨(.ofNat (nat_lit 21449793351201)),(.ofNat (nat_lit 21449793383216)),true⟩,⟨(.ofNat (nat_lit 45562603936865)),(.ofNat (nat_lit 45562603968878)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1491182457282098)),(.ofNat (nat_lit 1491182458262592)),true⟩,⟨(.ofNat (nat_lit 622829450742957)),(.ofNat (nat_lit 622829451171517)),true⟩,⟨(.ofNat (nat_lit 118383730467924)),(.ofNat (nat_lit 118383730575055)),true⟩,⟨(.ofNat (nat_lit 245446339978632)),(.ofNat (nat_lit 245446340167853)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 167274599316719008847)),(.ofNat (nat_lit 167274599316719011568)),true⟩⟩

theorem page051 : Span 510 520 list051 total051 :=
  ⟨.link (by decide +kernel) Page051.sums510 <|
    .link (by decide +kernel) Page051.sums511 <|
    .link (by decide +kernel) Page051.sums512 <|
    .link (by decide +kernel) Page051.sums513 <|
    .link (by decide +kernel) Page051.sums514 <|
    .link (by decide +kernel) Page051.sums515 <|
    .link (by decide +kernel) Page051.sums516 <|
    .link (by decide +kernel) Page051.sums517 <|
    .link (by decide +kernel) Page051.sums518 <|
    .link (by decide +kernel) Page051.sums519 <| .nil 520,
    by decide +kernel⟩

noncomputable def list055 : List Wide := [Page055.cells550,Page055.cells551,Page055.cells552,Page055.cells553,Page055.cells554,Page055.cells555,Page055.cells556,Page055.cells557,Page055.cells558,Page055.cells559]

noncomputable def total055 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1615304989214)),(.ofNat (nat_lit 1615305021226)),true⟩,⟨(.ofNat (nat_lit 3354783779051)),(.ofNat (nat_lit 3354783811063)),true⟩,⟨(.ofNat (nat_lit 2009363825289941)),(.ofNat (nat_lit 2009363825321953)),true⟩,⟨(.ofNat (nat_lit 735125712172584)),(.ofNat (nat_lit 735125712204596)),true⟩,⟨(.ofNat (nat_lit 161718080900638)),(.ofNat (nat_lit 161718080932650)),true⟩,⟨(.ofNat (nat_lit 287795251376831)),(.ofNat (nat_lit 287795251408842)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13783609350783350)),(.ofNat (nat_lit 13783609359312736)),true⟩,⟨(.ofNat (nat_lit 5108369831774135)),(.ofNat (nat_lit 5108369835658019)),true⟩,⟨(.ofNat (nat_lit 1135398253810542)),(.ofNat (nat_lit 1135398254839894)),true⟩,⟨(.ofNat (nat_lit 1967961209724095)),(.ofNat (nat_lit 1967961211344821)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 762563647240)),(.ofNat (nat_lit 762563679252)),true⟩,⟨(.ofNat (nat_lit 1433351628612)),(.ofNat (nat_lit 1433351660624)),true⟩,⟨(.ofNat (nat_lit 173761610613387)),(.ofNat (nat_lit 173761610645399)),true⟩,⟨(.ofNat (nat_lit 70330592748437)),(.ofNat (nat_lit 70330592780449)),true⟩,⟨(.ofNat (nat_lit 16650547820428)),(.ofNat (nat_lit 16650547852440)),true⟩,⟨(.ofNat (nat_lit 31706093554315)),(.ofNat (nat_lit 31706093586328)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1071915022125465)),(.ofNat (nat_lit 1071915022917270)),true⟩,⟨(.ofNat (nat_lit 394148685308154)),(.ofNat (nat_lit 394148685611221)),true⟩,⟨(.ofNat (nat_lit 88374769005987)),(.ofNat (nat_lit 88374769098907)),true⟩,⟨(.ofNat (nat_lit 160647472042137)),(.ofNat (nat_lit 160647472186801)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 147523989148155813033)),(.ofNat (nat_lit 147523989148155815756)),true⟩⟩

theorem page055 : Span 550 560 list055 total055 :=
  ⟨.link (by decide +kernel) Page055.sums550 <|
    .link (by decide +kernel) Page055.sums551 <|
    .link (by decide +kernel) Page055.sums552 <|
    .link (by decide +kernel) Page055.sums553 <|
    .link (by decide +kernel) Page055.sums554 <|
    .link (by decide +kernel) Page055.sums555 <|
    .link (by decide +kernel) Page055.sums556 <|
    .link (by decide +kernel) Page055.sums557 <|
    .link (by decide +kernel) Page055.sums558 <|
    .link (by decide +kernel) Page055.sums559 <| .nil 560,
    by decide +kernel⟩

noncomputable def list059 : List Wide := [Page059.cells590,Page059.cells591,Page059.cells592,Page059.cells593,Page059.cells594,Page059.cells595,Page059.cells596,Page059.cells597,Page059.cells598,Page059.cells599]

noncomputable def total059 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1094266121628)),(.ofNat (nat_lit 1094266153638)),true⟩,⟨(.ofNat (nat_lit 2260548270529)),(.ofNat (nat_lit 2260548302539)),true⟩,⟨(.ofNat (nat_lit 1467583203062959)),(.ofNat (nat_lit 1467583203094971)),true⟩,⟨(.ofNat (nat_lit 527666278712755)),(.ofNat (nat_lit 527666278744768)),true⟩,⟨(.ofNat (nat_lit 118252739181208)),(.ofNat (nat_lit 118252739213219)),true⟩,⟨(.ofNat (nat_lit 201708101420377)),(.ofNat (nat_lit 201708101452388)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9266528520122983)),(.ofNat (nat_lit 9266528525703462)),true⟩,⟨(.ofNat (nat_lit 3408591840022996)),(.ofNat (nat_lit 3408591842612288)),true⟩,⟨(.ofNat (nat_lit 770591061681166)),(.ofNat (nat_lit 770591062389445)),true⟩,⟨(.ofNat (nat_lit 1297686466766042)),(.ofNat (nat_lit 1297686467854668)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 361019896451)),(.ofNat (nat_lit 361019928464)),true⟩,⟨(.ofNat (nat_lit 678256278322)),(.ofNat (nat_lit 678256310334)),true⟩,⟨(.ofNat (nat_lit 91245222847914)),(.ofNat (nat_lit 91245222879926)),true⟩,⟨(.ofNat (nat_lit 34267190614780)),(.ofNat (nat_lit 34267190646791)),true⟩,⟨(.ofNat (nat_lit 9012944166800)),(.ofNat (nat_lit 9012944198813)),true⟩,⟨(.ofNat (nat_lit 14644203357934)),(.ofNat (nat_lit 14644203389944)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 540450378846064)),(.ofNat (nat_lit 540450379237505)),true⟩,⟨(.ofNat (nat_lit 186310530708001)),(.ofNat (nat_lit 186310530861120)),true⟩,⟨(.ofNat (nat_lit 46321351280010)),(.ofNat (nat_lit 46321351342287)),true⟩,⟨(.ofNat (nat_lit 72115552626512)),(.ofNat (nat_lit 72115552707048)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 141884936349974575436)),(.ofNat (nat_lit 141884936349974578157)),true⟩⟩

theorem page059 : Span 590 600 list059 total059 :=
  ⟨.link (by decide +kernel) Page059.sums590 <|
    .link (by decide +kernel) Page059.sums591 <|
    .link (by decide +kernel) Page059.sums592 <|
    .link (by decide +kernel) Page059.sums593 <|
    .link (by decide +kernel) Page059.sums594 <|
    .link (by decide +kernel) Page059.sums595 <|
    .link (by decide +kernel) Page059.sums596 <|
    .link (by decide +kernel) Page059.sums597 <|
    .link (by decide +kernel) Page059.sums598 <|
    .link (by decide +kernel) Page059.sums599 <| .nil 600,
    by decide +kernel⟩

noncomputable def list063 : List Wide := [Page063.cells630,Page063.cells631,Page063.cells632,Page063.cells633,Page063.cells634,Page063.cells635,Page063.cells636,Page063.cells637,Page063.cells638,Page063.cells639]

noncomputable def total063 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2179247993905)),(.ofNat (nat_lit 2179248025916)),true⟩,⟨(.ofNat (nat_lit 4644205148872)),(.ofNat (nat_lit 4644205180883)),true⟩,⟨(.ofNat (nat_lit 5952165682413808)),(.ofNat (nat_lit 5952165682445819)),true⟩,⟨(.ofNat (nat_lit 2138756108935792)),(.ofNat (nat_lit 2138756108967802)),true⟩,⟨(.ofNat (nat_lit 469078953770625)),(.ofNat (nat_lit 469078953802635)),true⟩,⟨(.ofNat (nat_lit 808393616630865)),(.ofNat (nat_lit 808393616662878)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 57601821997929229)),(.ofNat (nat_lit 57601822039014590)),true⟩,⟨(.ofNat (nat_lit 20756592030401395)),(.ofNat (nat_lit 20756592047313905)),true⟩,⟨(.ofNat (nat_lit 4551489391643520)),(.ofNat (nat_lit 4551489395808857)),true⟩,⟨(.ofNat (nat_lit 7712887700005818)),(.ofNat (nat_lit 7712887706637395)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1371767569978)),(.ofNat (nat_lit 1371767601990)),true⟩,⟨(.ofNat (nat_lit 2580415184738)),(.ofNat (nat_lit 2580415216751)),true⟩,⟨(.ofNat (nat_lit 684107434369927)),(.ofNat (nat_lit 684107434401938)),true⟩,⟨(.ofNat (nat_lit 241350523148906)),(.ofNat (nat_lit 241350523180917)),true⟩,⟨(.ofNat (nat_lit 58564315745789)),(.ofNat (nat_lit 58564315777802)),true⟩,⟨(.ofNat (nat_lit 90733536731708)),(.ofNat (nat_lit 90733536763721)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5387980159630482)),(.ofNat (nat_lit 5387980165033690)),true⟩,⟨(.ofNat (nat_lit 1732463909719154)),(.ofNat (nat_lit 1732463911396391)),true⟩,⟨(.ofNat (nat_lit 385832471164328)),(.ofNat (nat_lit 385832471549023)),true⟩,⟨(.ofNat (nat_lit 582687511261094)),(.ofNat (nat_lit 582687511824364)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 150061602128021052469)),(.ofNat (nat_lit 150061602128021055191)),true⟩⟩

theorem page063 : Span 630 640 list063 total063 :=
  ⟨.link (by decide +kernel) Page063.sums630 <|
    .link (by decide +kernel) Page063.sums631 <|
    .link (by decide +kernel) Page063.sums632 <|
    .link (by decide +kernel) Page063.sums633 <|
    .link (by decide +kernel) Page063.sums634 <|
    .link (by decide +kernel) Page063.sums635 <|
    .link (by decide +kernel) Page063.sums636 <|
    .link (by decide +kernel) Page063.sums637 <|
    .link (by decide +kernel) Page063.sums638 <|
    .link (by decide +kernel) Page063.sums639 <| .nil 640,
    by decide +kernel⟩

noncomputable def list067 : List Wide := [Page067.cells670,Page067.cells671,Page067.cells672,Page067.cells673,Page067.cells674,Page067.cells675,Page067.cells676,Page067.cells677,Page067.cells678,Page067.cells679]

noncomputable def total067 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2526728507384)),(.ofNat (nat_lit 2526728539395)),true⟩,⟨(.ofNat (nat_lit 5612789240943)),(.ofNat (nat_lit 5612789272954)),true⟩,⟨(.ofNat (nat_lit 15889649962014563)),(.ofNat (nat_lit 15889649962046574)),true⟩,⟨(.ofNat (nat_lit 5656311203152099)),(.ofNat (nat_lit 5656311203184111)),true⟩,⟨(.ofNat (nat_lit 1235655898771275)),(.ofNat (nat_lit 1235655898803286)),true⟩,⟨(.ofNat (nat_lit 2100525480353829)),(.ofNat (nat_lit 2100525480385841)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 186940885832678990)),(.ofNat (nat_lit 186940885975827289)),true⟩,⟨(.ofNat (nat_lit 66545239414927016)),(.ofNat (nat_lit 66545239471475160)),true⟩,⟨(.ofNat (nat_lit 14494676111940502)),(.ofNat (nat_lit 14494676125458814)),true⟩,⟨(.ofNat (nat_lit 24368889198611042)),(.ofNat (nat_lit 24368889220234741)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1949852348377)),(.ofNat (nat_lit 1949852380388)),true⟩,⟨(.ofNat (nat_lit 3659601633592)),(.ofNat (nat_lit 3659601665605)),true⟩,⟨(.ofNat (nat_lit 1858704542880471)),(.ofNat (nat_lit 1858704542912485)),true⟩,⟨(.ofNat (nat_lit 589287789188662)),(.ofNat (nat_lit 589287789220672)),true⟩,⟨(.ofNat (nat_lit 145325062870069)),(.ofNat (nat_lit 145325062902081)),true⟩,⟨(.ofNat (nat_lit 193000705497366)),(.ofNat (nat_lit 193000705529377)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 16537501206080692)),(.ofNat (nat_lit 16537501224882000)),true⟩,⟨(.ofNat (nat_lit 4779452460817107)),(.ofNat (nat_lit 4779452465990278)),true⟩,⟨(.ofNat (nat_lit 1064251503628886)),(.ofNat (nat_lit 1064251504746462)),true⟩,⟨(.ofNat (nat_lit 1401602056660767)),(.ofNat (nat_lit 1401602058120223)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 215192751916679234377)),(.ofNat (nat_lit 215192751916679237098)),true⟩⟩

theorem page067 : Span 670 680 list067 total067 :=
  ⟨.link (by decide +kernel) Page067.sums670 <|
    .link (by decide +kernel) Page067.sums671 <|
    .link (by decide +kernel) Page067.sums672 <|
    .link (by decide +kernel) Page067.sums673 <|
    .link (by decide +kernel) Page067.sums674 <|
    .link (by decide +kernel) Page067.sums675 <|
    .link (by decide +kernel) Page067.sums676 <|
    .link (by decide +kernel) Page067.sums677 <|
    .link (by decide +kernel) Page067.sums678 <|
    .link (by decide +kernel) Page067.sums679 <| .nil 680,
    by decide +kernel⟩

noncomputable def list071 : List Wide := [Page071.cells710,Page071.cells711,Page071.cells712,Page071.cells713,Page071.cells714,Page071.cells715,Page071.cells716,Page071.cells717,Page071.cells718,Page071.cells719]

noncomputable def total071 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 419398755558)),(.ofNat (nat_lit 419398787570)),true⟩,⟨(.ofNat (nat_lit 922170304585)),(.ofNat (nat_lit 922170336599)),true⟩,⟨(.ofNat (nat_lit 432261259264189)),(.ofNat (nat_lit 432261259296203)),true⟩,⟨(.ofNat (nat_lit 170381313327410)),(.ofNat (nat_lit 170381313359422)),true⟩,⟨(.ofNat (nat_lit 35060071056461)),(.ofNat (nat_lit 35060071088474)),true⟩,⟨(.ofNat (nat_lit 71605920189964)),(.ofNat (nat_lit 71605920221976)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2880361199248790)),(.ofNat (nat_lit 2880361200857329)),true⟩,⟨(.ofNat (nat_lit 1136072356659616)),(.ofNat (nat_lit 1136072357448443)),true⟩,⟨(.ofNat (nat_lit 239575159246003)),(.ofNat (nat_lit 239575159471797)),true⟩,⟨(.ofNat (nat_lit 462901254259002)),(.ofNat (nat_lit 462901254614069)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17406783597)),(.ofNat (nat_lit 17406815607)),true⟩,⟨(.ofNat (nat_lit 36011048955)),(.ofNat (nat_lit 36011080965)),true⟩,⟨(.ofNat (nat_lit 5627800988309)),(.ofNat (nat_lit 5627801020319)),true⟩,⟨(.ofNat (nat_lit 3118981459649)),(.ofNat (nat_lit 3118981491659)),true⟩,⟨(.ofNat (nat_lit 524951834390)),(.ofNat (nat_lit 524951866400)),true⟩,⟨(.ofNat (nat_lit 1575820991154)),(.ofNat (nat_lit 1575821023164)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 40543968113406)),(.ofNat (nat_lit 40543968161798)),true⟩,⟨(.ofNat (nat_lit 20971123767826)),(.ofNat (nat_lit 20971123808755)),true⟩,⟨(.ofNat (nat_lit 3406583630561)),(.ofNat (nat_lit 3406583664037)),true⟩,⟨(.ofNat (nat_lit 9876979609413)),(.ofNat (nat_lit 9876979645774)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 256738157697818633946)),(.ofNat (nat_lit 256738157697818636666)),true⟩⟩

theorem page071 : Span 710 720 list071 total071 :=
  ⟨.link (by decide +kernel) Page071.sums710 <|
    .link (by decide +kernel) Page071.sums711 <|
    .link (by decide +kernel) Page071.sums712 <|
    .link (by decide +kernel) Page071.sums713 <|
    .link (by decide +kernel) Page071.sums714 <|
    .link (by decide +kernel) Page071.sums715 <|
    .link (by decide +kernel) Page071.sums716 <|
    .link (by decide +kernel) Page071.sums717 <|
    .link (by decide +kernel) Page071.sums718 <|
    .link (by decide +kernel) Page071.sums719 <| .nil 720,
    by decide +kernel⟩

noncomputable def list075 : List Wide := [Page075.cells750,Page075.cells751,Page075.cells752,Page075.cells753,Page075.cells754,Page075.cells755,Page075.cells756,Page075.cells757,Page075.cells758,Page075.cells759]

noncomputable def total075 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 349770795037)),(.ofNat (nat_lit 349770827048)),true⟩,⟨(.ofNat (nat_lit 765855932335)),(.ofNat (nat_lit 765855964347)),true⟩,⟨(.ofNat (nat_lit 386091435384200)),(.ofNat (nat_lit 386091435416213)),true⟩,⟨(.ofNat (nat_lit 146778359578690)),(.ofNat (nat_lit 146778359610703)),true⟩,⟨(.ofNat (nat_lit 32716432327076)),(.ofNat (nat_lit 32716432359090)),true⟩,⟨(.ofNat (nat_lit 59956769635277)),(.ofNat (nat_lit 59956769667288)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2484785704046924)),(.ofNat (nat_lit 2484785705400898)),true⟩,⟨(.ofNat (nat_lit 952538825083949)),(.ofNat (nat_lit 952538825750200)),true⟩,⟨(.ofNat (nat_lit 215180514029992)),(.ofNat (nat_lit 215180514230070)),true⟩,⟨(.ofNat (nat_lit 379967366608866)),(.ofNat (nat_lit 379967366910211)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16535766341)),(.ofNat (nat_lit 16535798351)),true⟩,⟨(.ofNat (nat_lit 34102957956)),(.ofNat (nat_lit 34102989966)),true⟩,⟨(.ofNat (nat_lit 6279507145569)),(.ofNat (nat_lit 6279507177580)),true⟩,⟨(.ofNat (nat_lit 3109780500993)),(.ofNat (nat_lit 3109780533004)),true⟩,⟨(.ofNat (nat_lit 697030179933)),(.ofNat (nat_lit 697030211943)),true⟩,⟨(.ofNat (nat_lit 1517947808574)),(.ofNat (nat_lit 1517947840584)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 45495137406843)),(.ofNat (nat_lit 45495137457023)),true⟩,⟨(.ofNat (nat_lit 21011872922728)),(.ofNat (nat_lit 21011872963628)),true⟩,⟨(.ofNat (nat_lit 4600143578917)),(.ofNat (nat_lit 4600143612886)),true⟩,⟨(.ofNat (nat_lit 9538289281188)),(.ofNat (nat_lit 9538289317405)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 201156616861427232434)),(.ofNat (nat_lit 201156616861427235154)),true⟩⟩

theorem page075 : Span 750 760 list075 total075 :=
  ⟨.link (by decide +kernel) Page075.sums750 <|
    .link (by decide +kernel) Page075.sums751 <|
    .link (by decide +kernel) Page075.sums752 <|
    .link (by decide +kernel) Page075.sums753 <|
    .link (by decide +kernel) Page075.sums754 <|
    .link (by decide +kernel) Page075.sums755 <|
    .link (by decide +kernel) Page075.sums756 <|
    .link (by decide +kernel) Page075.sums757 <|
    .link (by decide +kernel) Page075.sums758 <|
    .link (by decide +kernel) Page075.sums759 <| .nil 760,
    by decide +kernel⟩

noncomputable def list079 : List Wide := [Page079.cells790,Page079.cells791,Page079.cells792,Page079.cells793,Page079.cells794,Page079.cells795,Page079.cells796,Page079.cells797,Page079.cells798,Page079.cells799]

noncomputable def total079 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 370473417842)),(.ofNat (nat_lit 370473449853)),true⟩,⟨(.ofNat (nat_lit 811130391571)),(.ofNat (nat_lit 811130423583)),true⟩,⟨(.ofNat (nat_lit 410388537311272)),(.ofNat (nat_lit 410388537343286)),true⟩,⟨(.ofNat (nat_lit 158511252564521)),(.ofNat (nat_lit 158511252596533)),true⟩,⟨(.ofNat (nat_lit 34079525496914)),(.ofNat (nat_lit 34079525528925)),true⟩,⟨(.ofNat (nat_lit 64882542751077)),(.ofNat (nat_lit 64882542783090)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2628773274680736)),(.ofNat (nat_lit 2628773276110933)),true⟩,⟨(.ofNat (nat_lit 1023138727603880)),(.ofNat (nat_lit 1023138728311349)),true⟩,⟨(.ofNat (nat_lit 223684454366163)),(.ofNat (nat_lit 223684454575140)),true⟩,⟨(.ofNat (nat_lit 409288191394987)),(.ofNat (nat_lit 409288191714064)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 15213568620)),(.ofNat (nat_lit 15213600630)),true⟩,⟨(.ofNat (nat_lit 31407632793)),(.ofNat (nat_lit 31407664803)),true⟩,⟨(.ofNat (nat_lit 6063507512276)),(.ofNat (nat_lit 6063507544286)),true⟩,⟨(.ofNat (nat_lit 3149539709904)),(.ofNat (nat_lit 3149539741914)),true⟩,⟨(.ofNat (nat_lit 626996877882)),(.ofNat (nat_lit 626996909892)),true⟩,⟨(.ofNat (nat_lit 1522347036350)),(.ofNat (nat_lit 1522347068360)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 44569219818315)),(.ofNat (nat_lit 44569219868379)),true⟩,⟨(.ofNat (nat_lit 21679362225160)),(.ofNat (nat_lit 21679362266419)),true⟩,⟨(.ofNat (nat_lit 4173124848948)),(.ofNat (nat_lit 4173124882770)),true⟩,⟨(.ofNat (nat_lit 9774666665389)),(.ofNat (nat_lit 9774666701730)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 215357924428518620746)),(.ofNat (nat_lit 215357924428518623466)),true⟩⟩

theorem page079 : Span 790 800 list079 total079 :=
  ⟨.link (by decide +kernel) Page079.sums790 <|
    .link (by decide +kernel) Page079.sums791 <|
    .link (by decide +kernel) Page079.sums792 <|
    .link (by decide +kernel) Page079.sums793 <|
    .link (by decide +kernel) Page079.sums794 <|
    .link (by decide +kernel) Page079.sums795 <|
    .link (by decide +kernel) Page079.sums796 <|
    .link (by decide +kernel) Page079.sums797 <|
    .link (by decide +kernel) Page079.sums798 <|
    .link (by decide +kernel) Page079.sums799 <| .nil 800,
    by decide +kernel⟩

noncomputable def list083 : List Wide := [Page083.cells830,Page083.cells831,Page083.cells832,Page083.cells833,Page083.cells834,Page083.cells835,Page083.cells836,Page083.cells837,Page083.cells838,Page083.cells839]

noncomputable def total083 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 475367674307)),(.ofNat (nat_lit 475367706317)),true⟩,⟨(.ofNat (nat_lit 1068633894481)),(.ofNat (nat_lit 1068633926493)),true⟩,⟨(.ofNat (nat_lit 847632103858520)),(.ofNat (nat_lit 847632103890535)),true⟩,⟨(.ofNat (nat_lit 326884016234952)),(.ofNat (nat_lit 326884016266963)),true⟩,⟨(.ofNat (nat_lit 67834852733894)),(.ofNat (nat_lit 67834852765906)),true⟩,⟨(.ofNat (nat_lit 133184072400188)),(.ofNat (nat_lit 133184072432201)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6741989302787325)),(.ofNat (nat_lit 6741989306810724)),true⟩,⟨(.ofNat (nat_lit 2584981158524486)),(.ofNat (nat_lit 2584981160365636)),true⟩,⟨(.ofNat (nat_lit 547769271770626)),(.ofNat (nat_lit 547769272254756)),true⟩,⟨(.ofNat (nat_lit 1020480435188049)),(.ofNat (nat_lit 1020480435968925)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 57001280593)),(.ofNat (nat_lit 57001312603)),true⟩,⟨(.ofNat (nat_lit 117699768481)),(.ofNat (nat_lit 117699800491)),true⟩,⟨(.ofNat (nat_lit 24084687663573)),(.ofNat (nat_lit 24084687695584)),true⟩,⟨(.ofNat (nat_lit 12905675890413)),(.ofNat (nat_lit 12905675922425)),true⟩,⟨(.ofNat (nat_lit 2186649176069)),(.ofNat (nat_lit 2186649208081)),true⟩,⟨(.ofNat (nat_lit 6175449287562)),(.ofNat (nat_lit 6175449319572)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 181854698845815)),(.ofNat (nat_lit 181854698958207)),true⟩,⟨(.ofNat (nat_lit 91388309311751)),(.ofNat (nat_lit 91388309385684)),true⟩,⟨(.ofNat (nat_lit 14815341918768)),(.ofNat (nat_lit 14815341957627)),true⟩,⟨(.ofNat (nat_lit 40840990880552)),(.ofNat (nat_lit 40840990931648)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 250079900955486315438)),(.ofNat (nat_lit 250079900955486318158)),true⟩⟩

theorem page083 : Span 830 840 list083 total083 :=
  ⟨.link (by decide +kernel) Page083.sums830 <|
    .link (by decide +kernel) Page083.sums831 <|
    .link (by decide +kernel) Page083.sums832 <|
    .link (by decide +kernel) Page083.sums833 <|
    .link (by decide +kernel) Page083.sums834 <|
    .link (by decide +kernel) Page083.sums835 <|
    .link (by decide +kernel) Page083.sums836 <|
    .link (by decide +kernel) Page083.sums837 <|
    .link (by decide +kernel) Page083.sums838 <|
    .link (by decide +kernel) Page083.sums839 <| .nil 840,
    by decide +kernel⟩

noncomputable def list087 : List Wide := [Page087.cells870,Page087.cells871,Page087.cells872,Page087.cells873,Page087.cells874,Page087.cells875,Page087.cells876,Page087.cells877,Page087.cells878,Page087.cells879]

noncomputable def total087 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 324907145820)),(.ofNat (nat_lit 324907177834)),true⟩,⟨(.ofNat (nat_lit 711711776935)),(.ofNat (nat_lit 711711808948)),true⟩,⟨(.ofNat (nat_lit 386711818725255)),(.ofNat (nat_lit 386711818757265)),true⟩,⟨(.ofNat (nat_lit 145404616984570)),(.ofNat (nat_lit 145404617016581)),true⟩,⟨(.ofNat (nat_lit 32679294321241)),(.ofNat (nat_lit 32679294353253)),true⟩,⟨(.ofNat (nat_lit 58755363872182)),(.ofNat (nat_lit 58755363904194)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2472705666041776)),(.ofNat (nat_lit 2472705667387138)),true⟩,⟨(.ofNat (nat_lit 940525412113838)),(.ofNat (nat_lit 940525412774609)),true⟩,⟨(.ofNat (nat_lit 213797508633397)),(.ofNat (nat_lit 213797508832766)),true⟩,⟨(.ofNat (nat_lit 372539295234998)),(.ofNat (nat_lit 372539295533264)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12218949388)),(.ofNat (nat_lit 12218981398)),true⟩,⟨(.ofNat (nat_lit 25275574558)),(.ofNat (nat_lit 25275606568)),true⟩,⟨(.ofNat (nat_lit 4885942217712)),(.ofNat (nat_lit 4885942249723)),true⟩,⟨(.ofNat (nat_lit 2336988600399)),(.ofNat (nat_lit 2336988632410)),true⟩,⟨(.ofNat (nat_lit 549536696860)),(.ofNat (nat_lit 549536728870)),true⟩,⟨(.ofNat (nat_lit 1128352038754)),(.ofNat (nat_lit 1128352070764)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 35396962746661)),(.ofNat (nat_lit 35396962792657)),true⟩,⟨(.ofNat (nat_lit 15815651097217)),(.ofNat (nat_lit 15815651135840)),true⟩,⟨(.ofNat (nat_lit 3627784974948)),(.ofNat (nat_lit 3627785008497)),true⟩,⟨(.ofNat (nat_lit 7100612150280)),(.ofNat (nat_lit 7100612185391)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 203697498939471165243)),(.ofNat (nat_lit 203697498939471167963)),true⟩⟩

theorem page087 : Span 870 880 list087 total087 :=
  ⟨.link (by decide +kernel) Page087.sums870 <|
    .link (by decide +kernel) Page087.sums871 <|
    .link (by decide +kernel) Page087.sums872 <|
    .link (by decide +kernel) Page087.sums873 <|
    .link (by decide +kernel) Page087.sums874 <|
    .link (by decide +kernel) Page087.sums875 <|
    .link (by decide +kernel) Page087.sums876 <|
    .link (by decide +kernel) Page087.sums877 <|
    .link (by decide +kernel) Page087.sums878 <|
    .link (by decide +kernel) Page087.sums879 <| .nil 880,
    by decide +kernel⟩

noncomputable def list091 : List Wide := [Page091.cells910,Page091.cells911,Page091.cells912,Page091.cells913,Page091.cells914,Page091.cells915,Page091.cells916,Page091.cells917,Page091.cells918,Page091.cells919]

noncomputable def total091 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 306555540830)),(.ofNat (nat_lit 306555572841)),true⟩,⟨(.ofNat (nat_lit 667192614855)),(.ofNat (nat_lit 667192646866)),true⟩,⟨(.ofNat (nat_lit 395307970069645)),(.ofNat (nat_lit 395307970101655)),true⟩,⟨(.ofNat (nat_lit 144617552752391)),(.ofNat (nat_lit 144617552784401)),true⟩,⟨(.ofNat (nat_lit 33641824196098)),(.ofNat (nat_lit 33641824228110)),true⟩,⟨(.ofNat (nat_lit 56484950409108)),(.ofNat (nat_lit 56484950441121)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2328971754266009)),(.ofNat (nat_lit 2328971755477601)),true⟩,⟨(.ofNat (nat_lit 870379299116435)),(.ofNat (nat_lit 870379299723798)),true⟩,⟨(.ofNat (nat_lit 204384311153130)),(.ofNat (nat_lit 204384311342430)),true⟩,⟨(.ofNat (nat_lit 337111438400261)),(.ofNat (nat_lit 337111438675633)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11240134055)),(.ofNat (nat_lit 11240166065)),true⟩,⟨(.ofNat (nat_lit 23151627796)),(.ofNat (nat_lit 23151659806)),true⟩,⟨(.ofNat (nat_lit 4730406500147)),(.ofNat (nat_lit 4730406532157)),true⟩,⟨(.ofNat (nat_lit 2013980159661)),(.ofNat (nat_lit 2013980191671)),true⟩,⟨(.ofNat (nat_lit 548588953522)),(.ofNat (nat_lit 548588985532)),true⟩,⟨(.ofNat (nat_lit 904131783517)),(.ofNat (nat_lit 904131815528)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 31717557621393)),(.ofNat (nat_lit 31717557664377)),true⟩,⟨(.ofNat (nat_lit 12667436408049)),(.ofNat (nat_lit 12667436444711)),true⟩,⟨(.ofNat (nat_lit 3342051636760)),(.ofNat (nat_lit 3342051670035)),true⟩,⟨(.ofNat (nat_lit 5266202922320)),(.ofNat (nat_lit 5266202956388)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 162737447890172898211)),(.ofNat (nat_lit 162737447890172900931)),true⟩⟩

theorem page091 : Span 910 920 list091 total091 :=
  ⟨.link (by decide +kernel) Page091.sums910 <|
    .link (by decide +kernel) Page091.sums911 <|
    .link (by decide +kernel) Page091.sums912 <|
    .link (by decide +kernel) Page091.sums913 <|
    .link (by decide +kernel) Page091.sums914 <|
    .link (by decide +kernel) Page091.sums915 <|
    .link (by decide +kernel) Page091.sums916 <|
    .link (by decide +kernel) Page091.sums917 <|
    .link (by decide +kernel) Page091.sums918 <|
    .link (by decide +kernel) Page091.sums919 <| .nil 920,
    by decide +kernel⟩

noncomputable def list095 : List Wide := [Page095.cells950,Page095.cells951,Page095.cells952,Page095.cells953,Page095.cells954,Page095.cells955,Page095.cells956,Page095.cells957,Page095.cells958,Page095.cells959]

noncomputable def total095 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 813849516242)),(.ofNat (nat_lit 813849548253)),true⟩,⟨(.ofNat (nat_lit 1802202935958)),(.ofNat (nat_lit 1802202967971)),true⟩,⟨(.ofNat (nat_lit 1332222126413302)),(.ofNat (nat_lit 1332222126445315)),true⟩,⟨(.ofNat (nat_lit 507427783313179)),(.ofNat (nat_lit 507427783345194)),true⟩,⟨(.ofNat (nat_lit 110378220665683)),(.ofNat (nat_lit 110378220697697)),true⟩,⟨(.ofNat (nat_lit 203668113795066)),(.ofNat (nat_lit 203668113827080)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9682838460796131)),(.ofNat (nat_lit 9682838466314068)),true⟩,⟨(.ofNat (nat_lit 3697114045239946)),(.ofNat (nat_lit 3697114047806302)),true⟩,⟨(.ofNat (nat_lit 813896629070168)),(.ofNat (nat_lit 813896629754615)),true⟩,⟨(.ofNat (nat_lit 1450766087694005)),(.ofNat (nat_lit 1450766088780296)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 42452314884)),(.ofNat (nat_lit 42452346894)),true⟩,⟨(.ofNat (nat_lit 87520725734)),(.ofNat (nat_lit 87520757745)),true⟩,⟨(.ofNat (nat_lit 21144300191513)),(.ofNat (nat_lit 21144300223524)),true⟩,⟨(.ofNat (nat_lit 10818260422701)),(.ofNat (nat_lit 10818260454711)),true⟩,⟨(.ofNat (nat_lit 2199647761556)),(.ofNat (nat_lit 2199647793566)),true⟩,⟨(.ofNat (nat_lit 5095275038479)),(.ofNat (nat_lit 5095275070489)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 164690229194221)),(.ofNat (nat_lit 164690229300208)),true⟩,⟨(.ofNat (nat_lit 79048062575223)),(.ofNat (nat_lit 79048062644245)),true⟩,⟨(.ofNat (nat_lit 15559953277627)),(.ofNat (nat_lit 15559953316956)),true⟩,⟨(.ofNat (nat_lit 34820708306417)),(.ofNat (nat_lit 34820708355091)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 375336450415200563344)),(.ofNat (nat_lit 375336450415200566064)),true⟩⟩

theorem page095 : Span 950 960 list095 total095 :=
  ⟨.link (by decide +kernel) Page095.sums950 <|
    .link (by decide +kernel) Page095.sums951 <|
    .link (by decide +kernel) Page095.sums952 <|
    .link (by decide +kernel) Page095.sums953 <|
    .link (by decide +kernel) Page095.sums954 <|
    .link (by decide +kernel) Page095.sums955 <|
    .link (by decide +kernel) Page095.sums956 <|
    .link (by decide +kernel) Page095.sums957 <|
    .link (by decide +kernel) Page095.sums958 <|
    .link (by decide +kernel) Page095.sums959 <| .nil 960,
    by decide +kernel⟩

noncomputable def list099 : List Wide := [Page099.cells990,Page099.cells991,Page099.cells992,Page099.cells993,Page099.cells994,Page099.cells995,Page099.cells996,Page099.cells997,Page099.cells998,Page099.cells999]

noncomputable def total099 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 351592975370)),(.ofNat (nat_lit 351593007387)),true⟩,⟨(.ofNat (nat_lit 765379281825)),(.ofNat (nat_lit 765379313837)),true⟩,⟨(.ofNat (nat_lit 384008415358270)),(.ofNat (nat_lit 384008415390283)),true⟩,⟨(.ofNat (nat_lit 146101100627324)),(.ofNat (nat_lit 146101100659336)),true⟩,⟨(.ofNat (nat_lit 31866678422037)),(.ofNat (nat_lit 31866678454051)),true⟩,⟨(.ofNat (nat_lit 58587334141080)),(.ofNat (nat_lit 58587334173094)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2230900014482309)),(.ofNat (nat_lit 2230900015658777)),true⟩,⟨(.ofNat (nat_lit 864481338078441)),(.ofNat (nat_lit 864481338676891)),true⟩,⟨(.ofNat (nat_lit 191540381849128)),(.ofNat (nat_lit 191540382032626)),true⟩,⟨(.ofNat (nat_lit 342381993232948)),(.ofNat (nat_lit 342381993506535)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4938249437)),(.ofNat (nat_lit 4938281448)),true⟩,⟨(.ofNat (nat_lit 10257425004)),(.ofNat (nat_lit 10257457014)),true⟩,⟨(.ofNat (nat_lit 1882584267743)),(.ofNat (nat_lit 1882584299753)),true⟩,⟨(.ofNat (nat_lit 930447561338)),(.ofNat (nat_lit 930447593348)),true⟩,⟨(.ofNat (nat_lit 199694215904)),(.ofNat (nat_lit 199694247914)),true⟩,⟨(.ofNat (nat_lit 439719089253)),(.ofNat (nat_lit 439719121263)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13037778805650)),(.ofNat (nat_lit 13037778842419)),true⟩,⟨(.ofNat (nat_lit 6050117158737)),(.ofNat (nat_lit 6050117193088)),true⟩,⟨(.ofNat (nat_lit 1251312392471)),(.ofNat (nat_lit 1251312424979)),true⟩,⟨(.ofNat (nat_lit 2664391119485)),(.ofNat (nat_lit 2664391152582)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 293044516016011870050)),(.ofNat (nat_lit 293044516016011872771)),true⟩⟩

theorem page099 : Span 990 1000 list099 total099 :=
  ⟨.link (by decide +kernel) Page099.sums990 <|
    .link (by decide +kernel) Page099.sums991 <|
    .link (by decide +kernel) Page099.sums992 <|
    .link (by decide +kernel) Page099.sums993 <|
    .link (by decide +kernel) Page099.sums994 <|
    .link (by decide +kernel) Page099.sums995 <|
    .link (by decide +kernel) Page099.sums996 <|
    .link (by decide +kernel) Page099.sums997 <|
    .link (by decide +kernel) Page099.sums998 <|
    .link (by decide +kernel) Page099.sums999 <| .nil 1000,
    by decide +kernel⟩

noncomputable def list103 : List Wide := [Page103.cells1030,Page103.cells1031,Page103.cells1032,Page103.cells1033,Page103.cells1034,Page103.cells1035,Page103.cells1036,Page103.cells1037,Page103.cells1038,Page103.cells1039]

noncomputable def total103 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 969784606817)),(.ofNat (nat_lit 969784638830)),true⟩,⟨(.ofNat (nat_lit 2123653261508)),(.ofNat (nat_lit 2123653293522)),true⟩,⟨(.ofNat (nat_lit 1545322968829975)),(.ofNat (nat_lit 1545322968861991)),true⟩,⟨(.ofNat (nat_lit 579875100966949)),(.ofNat (nat_lit 579875100998964)),true⟩,⟨(.ofNat (nat_lit 127104445033280)),(.ofNat (nat_lit 127104445065295)),true⟩,⟨(.ofNat (nat_lit 226433748192830)),(.ofNat (nat_lit 226433748224846)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9655366465008435)),(.ofNat (nat_lit 9655366470147398)),true⟩,⟨(.ofNat (nat_lit 3686947937132094)),(.ofNat (nat_lit 3686947939621305)),true⟩,⟨(.ofNat (nat_lit 818445773333221)),(.ofNat (nat_lit 818445774016042)),true⟩,⟨(.ofNat (nat_lit 1429850377310009)),(.ofNat (nat_lit 1429850378372915)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 19262935996)),(.ofNat (nat_lit 19262968007)),true⟩,⟨(.ofNat (nat_lit 39697977006)),(.ofNat (nat_lit 39698009017)),true⟩,⟨(.ofNat (nat_lit 8900146305826)),(.ofNat (nat_lit 8900146337836)),true⟩,⟨(.ofNat (nat_lit 4356469839884)),(.ofNat (nat_lit 4356469871894)),true⟩,⟨(.ofNat (nat_lit 942812403846)),(.ofNat (nat_lit 942812435857)),true⟩,⟨(.ofNat (nat_lit 1997832738219)),(.ofNat (nat_lit 1997832770229)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 64037299216590)),(.ofNat (nat_lit 64037299273440)),true⟩,⟨(.ofNat (nat_lit 29545236662088)),(.ofNat (nat_lit 29545236706168)),true⟩,⟨(.ofNat (nat_lit 6142552706811)),(.ofNat (nat_lit 6142552741397)),true⟩,⟨(.ofNat (nat_lit 12681502644861)),(.ofNat (nat_lit 12681502682275)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 498777180914991044588)),(.ofNat (nat_lit 498777180914991047310)),true⟩⟩

theorem page103 : Span 1030 1040 list103 total103 :=
  ⟨.link (by decide +kernel) Page103.sums1030 <|
    .link (by decide +kernel) Page103.sums1031 <|
    .link (by decide +kernel) Page103.sums1032 <|
    .link (by decide +kernel) Page103.sums1033 <|
    .link (by decide +kernel) Page103.sums1034 <|
    .link (by decide +kernel) Page103.sums1035 <|
    .link (by decide +kernel) Page103.sums1036 <|
    .link (by decide +kernel) Page103.sums1037 <|
    .link (by decide +kernel) Page103.sums1038 <|
    .link (by decide +kernel) Page103.sums1039 <| .nil 1040,
    by decide +kernel⟩

noncomputable def list107 : List Wide := [Page107.cells1070,Page107.cells1071,Page107.cells1072,Page107.cells1073,Page107.cells1074,Page107.cells1075,Page107.cells1076,Page107.cells1077,Page107.cells1078,Page107.cells1079]

noncomputable def total107 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 322895925489)),(.ofNat (nat_lit 322895957501)),true⟩,⟨(.ofNat (nat_lit 736140319025)),(.ofNat (nat_lit 736140351036)),true⟩,⟨(.ofNat (nat_lit 881601658007004)),(.ofNat (nat_lit 881601658039016)),true⟩,⟨(.ofNat (nat_lit 331698004283306)),(.ofNat (nat_lit 331698004315318)),true⟩,⟨(.ofNat (nat_lit 69731478964566)),(.ofNat (nat_lit 69731478996577)),true⟩,⟨(.ofNat (nat_lit 130675007490542)),(.ofNat (nat_lit 130675007522552)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7764976022743953)),(.ofNat (nat_lit 7764976027713372)),true⟩,⟨(.ofNat (nat_lit 2905938852286519)),(.ofNat (nat_lit 2905938854469135)),true⟩,⟨(.ofNat (nat_lit 620735923388587)),(.ofNat (nat_lit 620735923949945)),true⟩,⟨(.ofNat (nat_lit 1115189195194322)),(.ofNat (nat_lit 1115189196093924)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 115790284084)),(.ofNat (nat_lit 115790316095)),true⟩,⟨(.ofNat (nat_lit 238679080171)),(.ofNat (nat_lit 238679112183)),true⟩,⟨(.ofNat (nat_lit 67081813805384)),(.ofNat (nat_lit 67081813837395)),true⟩,⟨(.ofNat (nat_lit 32798898173426)),(.ofNat (nat_lit 32798898205437)),true⟩,⟨(.ofNat (nat_lit 5804469903634)),(.ofNat (nat_lit 5804469935647)),true⟩,⟨(.ofNat (nat_lit 14307818046862)),(.ofNat (nat_lit 14307818078874)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 523946579888203)),(.ofNat (nat_lit 523946580238131)),true⟩,⟨(.ofNat (nat_lit 240118114475301)),(.ofNat (nat_lit 240118114654632)),true⟩,⟨(.ofNat (nat_lit 39959923752240)),(.ofNat (nat_lit 39959923808483)),true⟩,⟨(.ofNat (nat_lit 97192566370980)),(.ofNat (nat_lit 97192566462234)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 148627251621082081430)),(.ofNat (nat_lit 148627251621082084151)),true⟩⟩

theorem page107 : Span 1070 1080 list107 total107 :=
  ⟨.link (by decide +kernel) Page107.sums1070 <|
    .link (by decide +kernel) Page107.sums1071 <|
    .link (by decide +kernel) Page107.sums1072 <|
    .link (by decide +kernel) Page107.sums1073 <|
    .link (by decide +kernel) Page107.sums1074 <|
    .link (by decide +kernel) Page107.sums1075 <|
    .link (by decide +kernel) Page107.sums1076 <|
    .link (by decide +kernel) Page107.sums1077 <|
    .link (by decide +kernel) Page107.sums1078 <|
    .link (by decide +kernel) Page107.sums1079 <| .nil 1080,
    by decide +kernel⟩

noncomputable def list111 : List Wide := [Page111.cells1110,Page111.cells1111,Page111.cells1112,Page111.cells1113,Page111.cells1114,Page111.cells1115,Page111.cells1116,Page111.cells1117,Page111.cells1118,Page111.cells1119]

noncomputable def total111 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 313045101129)),(.ofNat (nat_lit 313045133143)),true⟩,⟨(.ofNat (nat_lit 686614944979)),(.ofNat (nat_lit 686614976991)),true⟩,⟨(.ofNat (nat_lit 375027688831585)),(.ofNat (nat_lit 375027688863603)),true⟩,⟨(.ofNat (nat_lit 139904739835240)),(.ofNat (nat_lit 139904739867253)),true⟩,⟨(.ofNat (nat_lit 31270323452911)),(.ofNat (nat_lit 31270323484924)),true⟩,⟨(.ofNat (nat_lit 56480025354293)),(.ofNat (nat_lit 56480025386305)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2394330694971952)),(.ofNat (nat_lit 2394330696296210)),true⟩,⟨(.ofNat (nat_lit 905784423196508)),(.ofNat (nat_lit 905784423843478)),true⟩,⟨(.ofNat (nat_lit 204834170220730)),(.ofNat (nat_lit 204834170415831)),true⟩,⟨(.ofNat (nat_lit 358811764390918)),(.ofNat (nat_lit 358811764683003)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4878499978)),(.ofNat (nat_lit 4878531988)),true⟩,⟨(.ofNat (nat_lit 10122377303)),(.ofNat (nat_lit 10122409314)),true⟩,⟨(.ofNat (nat_lit 2270352241372)),(.ofNat (nat_lit 2270352273382)),true⟩,⟨(.ofNat (nat_lit 1091710410148)),(.ofNat (nat_lit 1091710442158)),true⟩,⟨(.ofNat (nat_lit 245326014982)),(.ofNat (nat_lit 245326046992)),true⟩,⟨(.ofNat (nat_lit 531280681334)),(.ofNat (nat_lit 531280713344)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17305120728480)),(.ofNat (nat_lit 17305120767850)),true⟩,⟨(.ofNat (nat_lit 7813337371179)),(.ofNat (nat_lit 7813337406683)),true⟩,⟨(.ofNat (nat_lit 1708371383584)),(.ofNat (nat_lit 1708371416366)),true⟩,⟨(.ofNat (nat_lit 3554717221876)),(.ofNat (nat_lit 3554717255533)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 307363379806027296640)),(.ofNat (nat_lit 307363379806027299361)),true⟩⟩

theorem page111 : Span 1110 1120 list111 total111 :=
  ⟨.link (by decide +kernel) Page111.sums1110 <|
    .link (by decide +kernel) Page111.sums1111 <|
    .link (by decide +kernel) Page111.sums1112 <|
    .link (by decide +kernel) Page111.sums1113 <|
    .link (by decide +kernel) Page111.sums1114 <|
    .link (by decide +kernel) Page111.sums1115 <|
    .link (by decide +kernel) Page111.sums1116 <|
    .link (by decide +kernel) Page111.sums1117 <|
    .link (by decide +kernel) Page111.sums1118 <|
    .link (by decide +kernel) Page111.sums1119 <| .nil 1120,
    by decide +kernel⟩

noncomputable def list115 : List Wide := [Page115.cells1150,Page115.cells1151,Page115.cells1152,Page115.cells1153,Page115.cells1154,Page115.cells1155,Page115.cells1156,Page115.cells1157,Page115.cells1158,Page115.cells1159]

noncomputable def total115 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 582568478022)),(.ofNat (nat_lit 582568510036)),true⟩,⟨(.ofNat (nat_lit 1282274313589)),(.ofNat (nat_lit 1282274345602)),true⟩,⟨(.ofNat (nat_lit 836475633843104)),(.ofNat (nat_lit 836475633875116)),true⟩,⟨(.ofNat (nat_lit 312035415484050)),(.ofNat (nat_lit 312035415516063)),true⟩,⟨(.ofNat (nat_lit 69565837104386)),(.ofNat (nat_lit 69565837136398)),true⟩,⟨(.ofNat (nat_lit 124707247761636)),(.ofNat (nat_lit 124707247793651)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5535761214904910)),(.ofNat (nat_lit 5535761217960760)),true⟩,⟨(.ofNat (nat_lit 2091013983763530)),(.ofNat (nat_lit 2091013985219847)),true⟩,⟨(.ofNat (nat_lit 471023153935091)),(.ofNat (nat_lit 471023154342615)),true⟩,⟨(.ofNat (nat_lit 821423141675857)),(.ofNat (nat_lit 821423142305696)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17849310439)),(.ofNat (nat_lit 17849342450)),true⟩,⟨(.ofNat (nat_lit 36933997879)),(.ofNat (nat_lit 36934029889)),true⟩,⟨(.ofNat (nat_lit 8228078018518)),(.ofNat (nat_lit 8228078050528)),true⟩,⟨(.ofNat (nat_lit 3942266943274)),(.ofNat (nat_lit 3942266975284)),true⟩,⟨(.ofNat (nat_lit 898540360475)),(.ofNat (nat_lit 898540392485)),true⟩,⟨(.ofNat (nat_lit 1880975087283)),(.ofNat (nat_lit 1880975119293)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 61108770438787)),(.ofNat (nat_lit 61108770495966)),true⟩,⟨(.ofNat (nat_lit 27432010835856)),(.ofNat (nat_lit 27432010879728)),true⟩,⟨(.ofNat (nat_lit 6074855317726)),(.ofNat (nat_lit 6074855352400)),true⟩,⟨(.ofNat (nat_lit 12212335169636)),(.ofNat (nat_lit 12212335207102)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 387687289775474795750)),(.ofNat (nat_lit 387687289775474798470)),true⟩⟩

theorem page115 : Span 1150 1160 list115 total115 :=
  ⟨.link (by decide +kernel) Page115.sums1150 <|
    .link (by decide +kernel) Page115.sums1151 <|
    .link (by decide +kernel) Page115.sums1152 <|
    .link (by decide +kernel) Page115.sums1153 <|
    .link (by decide +kernel) Page115.sums1154 <|
    .link (by decide +kernel) Page115.sums1155 <|
    .link (by decide +kernel) Page115.sums1156 <|
    .link (by decide +kernel) Page115.sums1157 <|
    .link (by decide +kernel) Page115.sums1158 <|
    .link (by decide +kernel) Page115.sums1159 <| .nil 1160,
    by decide +kernel⟩

noncomputable def list119 : List Wide := [Page119.cells1190,Page119.cells1191,Page119.cells1192,Page119.cells1193,Page119.cells1194,Page119.cells1195,Page119.cells1196,Page119.cells1197,Page119.cells1198,Page119.cells1199]

noncomputable def total119 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 536787585473)),(.ofNat (nat_lit 536787617490)),true⟩,⟨(.ofNat (nat_lit 1171086299168)),(.ofNat (nat_lit 1171086331179)),true⟩,⟨(.ofNat (nat_lit 736275471844304)),(.ofNat (nat_lit 736275471876320)),true⟩,⟨(.ofNat (nat_lit 269995053839620)),(.ofNat (nat_lit 269995053871635)),true⟩,⟨(.ofNat (nat_lit 61962216739535)),(.ofNat (nat_lit 61962216771548)),true⟩,⟨(.ofNat (nat_lit 106067838768470)),(.ofNat (nat_lit 106067838800482)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4479121576830013)),(.ofNat (nat_lit 4479121579209299)),true⟩,⟨(.ofNat (nat_lit 1676351958277329)),(.ofNat (nat_lit 1676351959437397)),true⟩,⟨(.ofNat (nat_lit 388317327550924)),(.ofNat (nat_lit 388317327887504)),true⟩,⟨(.ofNat (nat_lit 652368590806284)),(.ofNat (nat_lit 652368591313698)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12427525729)),(.ofNat (nat_lit 12427557740)),true⟩,⟨(.ofNat (nat_lit 25608357445)),(.ofNat (nat_lit 25608389456)),true⟩,⟨(.ofNat (nat_lit 6105410003860)),(.ofNat (nat_lit 6105410035870)),true⟩,⟨(.ofNat (nat_lit 2721831762168)),(.ofNat (nat_lit 2721831794178)),true⟩,⟨(.ofNat (nat_lit 706077222462)),(.ofNat (nat_lit 706077254472)),true⟩,⟨(.ofNat (nat_lit 1251472957869)),(.ofNat (nat_lit 1251472989879)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 44891217651733)),(.ofNat (nat_lit 44891217701796)),true⟩,⟨(.ofNat (nat_lit 18775803689173)),(.ofNat (nat_lit 18775803729131)),true⟩,⟨(.ofNat (nat_lit 4737420559110)),(.ofNat (nat_lit 4737420593166)),true⟩,⟨(.ofNat (nat_lit 8029267944797)),(.ofNat (nat_lit 8029267980345)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 367574883970782661464)),(.ofNat (nat_lit 367574883970782664184)),true⟩⟩

theorem page119 : Span 1190 1200 list119 total119 :=
  ⟨.link (by decide +kernel) Page119.sums1190 <|
    .link (by decide +kernel) Page119.sums1191 <|
    .link (by decide +kernel) Page119.sums1192 <|
    .link (by decide +kernel) Page119.sums1193 <|
    .link (by decide +kernel) Page119.sums1194 <|
    .link (by decide +kernel) Page119.sums1195 <|
    .link (by decide +kernel) Page119.sums1196 <|
    .link (by decide +kernel) Page119.sums1197 <|
    .link (by decide +kernel) Page119.sums1198 <|
    .link (by decide +kernel) Page119.sums1199 <| .nil 1200,
    by decide +kernel⟩

noncomputable def list123 : List Wide := [Page123.cells1230,Page123.cells1231,Page123.cells1232,Page123.cells1233,Page123.cells1234,Page123.cells1235,Page123.cells1236,Page123.cells1237,Page123.cells1238,Page123.cells1239]

noncomputable def total123 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 500905248662)),(.ofNat (nat_lit 500905280674)),true⟩,⟨(.ofNat (nat_lit 1125635441215)),(.ofNat (nat_lit 1125635473227)),true⟩,⟨(.ofNat (nat_lit 1085429250662681)),(.ofNat (nat_lit 1085429250694696)),true⟩,⟨(.ofNat (nat_lit 404962941054831)),(.ofNat (nat_lit 404962941086844)),true⟩,⟨(.ofNat (nat_lit 89739830881911)),(.ofNat (nat_lit 89739830913924)),true⟩,⟨(.ofNat (nat_lit 160281525369894)),(.ofNat (nat_lit 160281525401909)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8824429005263050)),(.ofNat (nat_lit 8824429010531163)),true⟩,⟨(.ofNat (nat_lit 3293998963591498)),(.ofNat (nat_lit 3293998965955337)),true⟩,⟨(.ofNat (nat_lit 734480640064938)),(.ofNat (nat_lit 734480640692802)),true⟩,⟨(.ofNat (nat_lit 1272013097915889)),(.ofNat (nat_lit 1272013098901999)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 57039277207)),(.ofNat (nat_lit 57039309218)),true⟩,⟨(.ofNat (nat_lit 117718877594)),(.ofNat (nat_lit 117718909605)),true⟩,⟨(.ofNat (nat_lit 30082446354281)),(.ofNat (nat_lit 30082446386292)),true⟩,⟨(.ofNat (nat_lit 14253322178833)),(.ofNat (nat_lit 14253322210843)),true⟩,⟨(.ofNat (nat_lit 3315897263819)),(.ofNat (nat_lit 3315897295831)),true⟩,⟨(.ofNat (nat_lit 6544937994309)),(.ofNat (nat_lit 6544938026319)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 229478615670489)),(.ofNat (nat_lit 229478615803232)),true⟩,⟨(.ofNat (nat_lit 101854744916482)),(.ofNat (nat_lit 101854744995057)),true⟩,⟨(.ofNat (nat_lit 22992051765667)),(.ofNat (nat_lit 22992051808318)),true⟩,⟨(.ofNat (nat_lit 43577444958639)),(.ofNat (nat_lit 43577445011016)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 277549125089327730612)),(.ofNat (nat_lit 277549125089327733333)),true⟩⟩

theorem page123 : Span 1230 1240 list123 total123 :=
  ⟨.link (by decide +kernel) Page123.sums1230 <|
    .link (by decide +kernel) Page123.sums1231 <|
    .link (by decide +kernel) Page123.sums1232 <|
    .link (by decide +kernel) Page123.sums1233 <|
    .link (by decide +kernel) Page123.sums1234 <|
    .link (by decide +kernel) Page123.sums1235 <|
    .link (by decide +kernel) Page123.sums1236 <|
    .link (by decide +kernel) Page123.sums1237 <|
    .link (by decide +kernel) Page123.sums1238 <|
    .link (by decide +kernel) Page123.sums1239 <| .nil 1240,
    by decide +kernel⟩

noncomputable def list127 : List Wide := [Page127.cells1270,Page127.cells1271,Page127.cells1272,Page127.cells1273,Page127.cells1274,Page127.cells1275,Page127.cells1276,Page127.cells1277,Page127.cells1278,Page127.cells1279]

noncomputable def total127 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 402429006742)),(.ofNat (nat_lit 402429038757)),true⟩,⟨(.ofNat (nat_lit 883661021509)),(.ofNat (nat_lit 883661053522)),true⟩,⟨(.ofNat (nat_lit 672915879105388)),(.ofNat (nat_lit 672915879137399)),true⟩,⟨(.ofNat (nat_lit 242966891682863)),(.ofNat (nat_lit 242966891714876)),true⟩,⟨(.ofNat (nat_lit 56035491160927)),(.ofNat (nat_lit 56035491192941)),true⟩,⟨(.ofNat (nat_lit 93605194746015)),(.ofNat (nat_lit 93605194778027)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4343986979424380)),(.ofNat (nat_lit 4343986981800639)),true⟩,⟨(.ofNat (nat_lit 1602557811411230)),(.ofNat (nat_lit 1602557812543183)),true⟩,⟨(.ofNat (nat_lit 371539998273561)),(.ofNat (nat_lit 371539998600312)),true⟩,⟨(.ofNat (nat_lit 613654681851547)),(.ofNat (nat_lit 613654682341607)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13715115727)),(.ofNat (nat_lit 13715147737)),true⟩,⟨(.ofNat (nat_lit 28221138691)),(.ofNat (nat_lit 28221170701)),true⟩,⟨(.ofNat (nat_lit 6845976303529)),(.ofNat (nat_lit 6845976335539)),true⟩,⟨(.ofNat (nat_lit 3028140474611)),(.ofNat (nat_lit 3028140506622)),true⟩,⟨(.ofNat (nat_lit 785851686632)),(.ofNat (nat_lit 785851718642)),true⟩,⟨(.ofNat (nat_lit 1385650981212)),(.ofNat (nat_lit 1385651013222)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 50380716320352)),(.ofNat (nat_lit 50380716373011)),true⟩,⟨(.ofNat (nat_lit 20922206932476)),(.ofNat (nat_lit 20922206973501)),true⟩,⟨(.ofNat (nat_lit 5272541603458)),(.ofNat (nat_lit 5272541637788)),true⟩,⟨(.ofNat (nat_lit 8908149847324)),(.ofNat (nat_lit 8908149883325)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 310311564005708625001)),(.ofNat (nat_lit 310311564005708627721)),true⟩⟩

theorem page127 : Span 1270 1280 list127 total127 :=
  ⟨.link (by decide +kernel) Page127.sums1270 <|
    .link (by decide +kernel) Page127.sums1271 <|
    .link (by decide +kernel) Page127.sums1272 <|
    .link (by decide +kernel) Page127.sums1273 <|
    .link (by decide +kernel) Page127.sums1274 <|
    .link (by decide +kernel) Page127.sums1275 <|
    .link (by decide +kernel) Page127.sums1276 <|
    .link (by decide +kernel) Page127.sums1277 <|
    .link (by decide +kernel) Page127.sums1278 <|
    .link (by decide +kernel) Page127.sums1279 <| .nil 1280,
    by decide +kernel⟩

noncomputable def list131 : List Wide := [Page131.cells1310,Page131.cells1311,Page131.cells1312,Page131.cells1313,Page131.cells1314,Page131.cells1315,Page131.cells1316,Page131.cells1317,Page131.cells1318,Page131.cells1319]

noncomputable def total131 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1006081059468)),(.ofNat (nat_lit 1006081091482)),true⟩,⟨(.ofNat (nat_lit 2197281675382)),(.ofNat (nat_lit 2197281707401)),true⟩,⟨(.ofNat (nat_lit 1940614812891516)),(.ofNat (nat_lit 1940614812923530)),true⟩,⟨(.ofNat (nat_lit 690993827531266)),(.ofNat (nat_lit 690993827563282)),true⟩,⟨(.ofNat (nat_lit 160472485315340)),(.ofNat (nat_lit 160472485347355)),true⟩,⟨(.ofNat (nat_lit 259929961166460)),(.ofNat (nat_lit 259929961198475)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11776305381807051)),(.ofNat (nat_lit 11776305388042980)),true⟩,⟨(.ofNat (nat_lit 4312701660961410)),(.ofNat (nat_lit 4312701663942906)),true⟩,⟨(.ofNat (nat_lit 1008769286381293)),(.ofNat (nat_lit 1008769287213291)),true⟩,⟨(.ofNat (nat_lit 1628410365347586)),(.ofNat (nat_lit 1628410366606661)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 22354157729)),(.ofNat (nat_lit 22354189739)),true⟩,⟨(.ofNat (nat_lit 45918555905)),(.ofNat (nat_lit 45918587915)),true⟩,⟨(.ofNat (nat_lit 12386587674473)),(.ofNat (nat_lit 12386587706484)),true⟩,⟨(.ofNat (nat_lit 5163546813924)),(.ofNat (nat_lit 5163546845934)),true⟩,⟨(.ofNat (nat_lit 1420734180518)),(.ofNat (nat_lit 1420734212528)),true⟩,⟨(.ofNat (nat_lit 2243209469071)),(.ofNat (nat_lit 2243209501081)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 88373471026322)),(.ofNat (nat_lit 88373471092647)),true⟩,⟨(.ofNat (nat_lit 34833010813723)),(.ofNat (nat_lit 34833010859967)),true⟩,⟨(.ofNat (nat_lit 9263041888455)),(.ofNat (nat_lit 9263041924356)),true⟩,⟨(.ofNat (nat_lit 14110305881968)),(.ofNat (nat_lit 14110305920007)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 501965104637157945440)),(.ofNat (nat_lit 501965104637157948160)),true⟩⟩

theorem page131 : Span 1310 1320 list131 total131 :=
  ⟨.link (by decide +kernel) Page131.sums1310 <|
    .link (by decide +kernel) Page131.sums1311 <|
    .link (by decide +kernel) Page131.sums1312 <|
    .link (by decide +kernel) Page131.sums1313 <|
    .link (by decide +kernel) Page131.sums1314 <|
    .link (by decide +kernel) Page131.sums1315 <|
    .link (by decide +kernel) Page131.sums1316 <|
    .link (by decide +kernel) Page131.sums1317 <|
    .link (by decide +kernel) Page131.sums1318 <|
    .link (by decide +kernel) Page131.sums1319 <| .nil 1320,
    by decide +kernel⟩

noncomputable def list135 : List Wide := [Page135.cells1350,Page135.cells1351,Page135.cells1352,Page135.cells1353,Page135.cells1354,Page135.cells1355,Page135.cells1356,Page135.cells1357,Page135.cells1358,Page135.cells1359]

noncomputable def total135 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 324214271889)),(.ofNat (nat_lit 324214303902)),true⟩,⟨(.ofNat (nat_lit 728229355581)),(.ofNat (nat_lit 728229387592)),true⟩,⟨(.ofNat (nat_lit 636941020213693)),(.ofNat (nat_lit 636941020245704)),true⟩,⟨(.ofNat (nat_lit 239546896330912)),(.ofNat (nat_lit 239546896362923)),true⟩,⟨(.ofNat (nat_lit 51978746330387)),(.ofNat (nat_lit 51978746362399)),true⟩,⟨(.ofNat (nat_lit 94858236818215)),(.ofNat (nat_lit 94858236850228)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4873179549042868)),(.ofNat (nat_lit 4873179551955585)),true⟩,⟨(.ofNat (nat_lit 1835974367516951)),(.ofNat (nat_lit 1835974368852542)),true⟩,⟨(.ofNat (nat_lit 403007608287532)),(.ofNat (nat_lit 403007608651982)),true⟩,⟨(.ofNat (nat_lit 710808977219662)),(.ofNat (nat_lit 710808977787074)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 35736753790)),(.ofNat (nat_lit 35736785800)),true⟩,⟨(.ofNat (nat_lit 74192372604)),(.ofNat (nat_lit 74192404617)),true⟩,⟨(.ofNat (nat_lit 18459539755130)),(.ofNat (nat_lit 18459539787141)),true⟩,⟨(.ofNat (nat_lit 8818334657188)),(.ofNat (nat_lit 8818334689200)),true⟩,⟨(.ofNat (nat_lit 1846549710507)),(.ofNat (nat_lit 1846549742517)),true⟩,⟨(.ofNat (nat_lit 3948851916552)),(.ofNat (nat_lit 3948851948563)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 139225403244196)),(.ofNat (nat_lit 139225403351431)),true⟩,⟨(.ofNat (nat_lit 62143078633220)),(.ofNat (nat_lit 62143078699450)),true⟩,⟨(.ofNat (nat_lit 12510147825137)),(.ofNat (nat_lit 12510147864035)),true⟩,⟨(.ofNat (nat_lit 25780497523279)),(.ofNat (nat_lit 25780497569550)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 191020656766858458712)),(.ofNat (nat_lit 191020656766858461433)),true⟩⟩

theorem page135 : Span 1350 1360 list135 total135 :=
  ⟨.link (by decide +kernel) Page135.sums1350 <|
    .link (by decide +kernel) Page135.sums1351 <|
    .link (by decide +kernel) Page135.sums1352 <|
    .link (by decide +kernel) Page135.sums1353 <|
    .link (by decide +kernel) Page135.sums1354 <|
    .link (by decide +kernel) Page135.sums1355 <|
    .link (by decide +kernel) Page135.sums1356 <|
    .link (by decide +kernel) Page135.sums1357 <|
    .link (by decide +kernel) Page135.sums1358 <|
    .link (by decide +kernel) Page135.sums1359 <| .nil 1360,
    by decide +kernel⟩

noncomputable def list139 : List Wide := [Page139.cells1390,Page139.cells1391,Page139.cells1392,Page139.cells1393,Page139.cells1394,Page139.cells1395,Page139.cells1396,Page139.cells1397,Page139.cells1398,Page139.cells1399]

noncomputable def total139 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 224038456824)),(.ofNat (nat_lit 224038488835)),true⟩,⟨(.ofNat (nat_lit 506183734466)),(.ofNat (nat_lit 506183766480)),true⟩,⟨(.ofNat (nat_lit 453191676632014)),(.ofNat (nat_lit 453191676664024)),true⟩,⟨(.ofNat (nat_lit 169111462159282)),(.ofNat (nat_lit 169111462191295)),true⟩,⟨(.ofNat (nat_lit 36177134392935)),(.ofNat (nat_lit 36177134424947)),true⟩,⟨(.ofNat (nat_lit 66622263956943)),(.ofNat (nat_lit 66622263988954)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3428449983140120)),(.ofNat (nat_lit 3428449985239486)),true⟩,⟨(.ofNat (nat_lit 1286395268726524)),(.ofNat (nat_lit 1286395269692441)),true⟩,⟨(.ofNat (nat_lit 279202259623024)),(.ofNat (nat_lit 279202259891743)),true⟩,⟨(.ofNat (nat_lit 496850430838751)),(.ofNat (nat_lit 496850431254115)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 30759414952)),(.ofNat (nat_lit 30759446963)),true⟩,⟨(.ofNat (nat_lit 63993269352)),(.ofNat (nat_lit 63993301362)),true⟩,⟨(.ofNat (nat_lit 15030889795867)),(.ofNat (nat_lit 15030889827878)),true⟩,⟨(.ofNat (nat_lit 6902394342502)),(.ofNat (nat_lit 6902394374512)),true⟩,⟨(.ofNat (nat_lit 1361474070597)),(.ofNat (nat_lit 1361474102608)),true⟩,⟨(.ofNat (nat_lit 3076954722391)),(.ofNat (nat_lit 3076954754401)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 110908592660915)),(.ofNat (nat_lit 110908592768855)),true⟩,⟨(.ofNat (nat_lit 47473028547608)),(.ofNat (nat_lit 47473028612072)),true⟩,⟨(.ofNat (nat_lit 8881490072568)),(.ofNat (nat_lit 8881490110612)),true⟩,⟨(.ofNat (nat_lit 19509258051438)),(.ofNat (nat_lit 19509258096787)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 146090529367776026749)),(.ofNat (nat_lit 146090529367776029469)),true⟩⟩

theorem page139 : Span 1390 1400 list139 total139 :=
  ⟨.link (by decide +kernel) Page139.sums1390 <|
    .link (by decide +kernel) Page139.sums1391 <|
    .link (by decide +kernel) Page139.sums1392 <|
    .link (by decide +kernel) Page139.sums1393 <|
    .link (by decide +kernel) Page139.sums1394 <|
    .link (by decide +kernel) Page139.sums1395 <|
    .link (by decide +kernel) Page139.sums1396 <|
    .link (by decide +kernel) Page139.sums1397 <|
    .link (by decide +kernel) Page139.sums1398 <|
    .link (by decide +kernel) Page139.sums1399 <| .nil 1400,
    by decide +kernel⟩

noncomputable def list143 : List Wide := [Page143.cells1430,Page143.cells1431,Page143.cells1432,Page143.cells1433,Page143.cells1434,Page143.cells1435,Page143.cells1436,Page143.cells1437,Page143.cells1438,Page143.cells1439]

noncomputable def total143 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 288453143602)),(.ofNat (nat_lit 288453175615)),true⟩,⟨(.ofNat (nat_lit 661035240479)),(.ofNat (nat_lit 661035272490)),true⟩,⟨(.ofNat (nat_lit 991729551045651)),(.ofNat (nat_lit 991729551077665)),true⟩,⟨(.ofNat (nat_lit 365271898303138)),(.ofNat (nat_lit 365271898335150)),true⟩,⟨(.ofNat (nat_lit 78739933599841)),(.ofNat (nat_lit 78739933631853)),true⟩,⟨(.ofNat (nat_lit 140730931353730)),(.ofNat (nat_lit 140730931385741)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8764509230138124)),(.ofNat (nat_lit 8764509235783444)),true⟩,⟨(.ofNat (nat_lit 3233583313996445)),(.ofNat (nat_lit 3233583316453515)),true⟩,⟨(.ofNat (nat_lit 703451115577159)),(.ofNat (nat_lit 703451116211718)),true⟩,⟨(.ofNat (nat_lit 1223975761449896)),(.ofNat (nat_lit 1223975762453655)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 107007372109)),(.ofNat (nat_lit 107007404120)),true⟩,⟨(.ofNat (nat_lit 220351927532)),(.ofNat (nat_lit 220351959544)),true⟩,⟨(.ofNat (nat_lit 68333693569940)),(.ofNat (nat_lit 68333693601951)),true⟩,⟨(.ofNat (nat_lit 30185756434121)),(.ofNat (nat_lit 30185756466133)),true⟩,⟨(.ofNat (nat_lit 6225112914866)),(.ofNat (nat_lit 6225112946878)),true⟩,⟨(.ofNat (nat_lit 12587291140090)),(.ofNat (nat_lit 12587291172102)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 523749237736805)),(.ofNat (nat_lit 523749238157048)),true⟩,⟨(.ofNat (nat_lit 216348715698226)),(.ofNat (nat_lit 216348715889825)),true⟩,⟨(.ofNat (nat_lit 41961946121901)),(.ofNat (nat_lit 41961946184466)),true⟩,⟨(.ofNat (nat_lit 83298011244435)),(.ofNat (nat_lit 83298011337258)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 126616336549286736544)),(.ofNat (nat_lit 126616336549286739265)),true⟩⟩

theorem page143 : Span 1430 1440 list143 total143 :=
  ⟨.link (by decide +kernel) Page143.sums1430 <|
    .link (by decide +kernel) Page143.sums1431 <|
    .link (by decide +kernel) Page143.sums1432 <|
    .link (by decide +kernel) Page143.sums1433 <|
    .link (by decide +kernel) Page143.sums1434 <|
    .link (by decide +kernel) Page143.sums1435 <|
    .link (by decide +kernel) Page143.sums1436 <|
    .link (by decide +kernel) Page143.sums1437 <|
    .link (by decide +kernel) Page143.sums1438 <|
    .link (by decide +kernel) Page143.sums1439 <| .nil 1440,
    by decide +kernel⟩

noncomputable def list147 : List Wide := [Page147.cells1470,Page147.cells1471,Page147.cells1472,Page147.cells1473,Page147.cells1474,Page147.cells1475,Page147.cells1476,Page147.cells1477,Page147.cells1478,Page147.cells1479]

noncomputable def total147 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 346279672358)),(.ofNat (nat_lit 346279704371)),true⟩,⟨(.ofNat (nat_lit 801245340597)),(.ofNat (nat_lit 801245372608)),true⟩,⟨(.ofNat (nat_lit 1436764122838866)),(.ofNat (nat_lit 1436764122870876)),true⟩,⟨(.ofNat (nat_lit 526802557950984)),(.ofNat (nat_lit 526802557982997)),true⟩,⟨(.ofNat (nat_lit 113201719568916)),(.ofNat (nat_lit 113201719600928)),true⟩,⟨(.ofNat (nat_lit 201132657559123)),(.ofNat (nat_lit 201132657591136)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13073996268022601)),(.ofNat (nat_lit 13073996276598025)),true⟩,⟨(.ofNat (nat_lit 4798844429654934)),(.ofNat (nat_lit 4798844433332752)),true⟩,⟨(.ofNat (nat_lit 1040357027351683)),(.ofNat (nat_lit 1040357028283086)),true⟩,⟨(.ofNat (nat_lit 1802833425273946)),(.ofNat (nat_lit 1802833426753420)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 176601413963)),(.ofNat (nat_lit 176601445975)),true⟩,⟨(.ofNat (nat_lit 363453286859)),(.ofNat (nat_lit 363453318873)),true⟩,⟨(.ofNat (nat_lit 124856963755518)),(.ofNat (nat_lit 124856963787531)),true⟩,⟨(.ofNat (nat_lit 52260109109185)),(.ofNat (nat_lit 52260109141198)),true⟩,⟨(.ofNat (nat_lit 10690170875170)),(.ofNat (nat_lit 10690170907182)),true⟩,⟨(.ofNat (nat_lit 20407572837206)),(.ofNat (nat_lit 20407572869218)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 937480460367211)),(.ofNat (nat_lit 937480461102667)),true⟩,⟨(.ofNat (nat_lit 366374771726259)),(.ofNat (nat_lit 366374772028725)),true⟩,⟨(.ofNat (nat_lit 69514797071509)),(.ofNat (nat_lit 69514797153293)),true⟩,⟨(.ofNat (nat_lit 131238193767019)),(.ofNat (nat_lit 131238193893249)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 125259827842377668964)),(.ofNat (nat_lit 125259827842377671684)),true⟩⟩

theorem page147 : Span 1470 1480 list147 total147 :=
  ⟨.link (by decide +kernel) Page147.sums1470 <|
    .link (by decide +kernel) Page147.sums1471 <|
    .link (by decide +kernel) Page147.sums1472 <|
    .link (by decide +kernel) Page147.sums1473 <|
    .link (by decide +kernel) Page147.sums1474 <|
    .link (by decide +kernel) Page147.sums1475 <|
    .link (by decide +kernel) Page147.sums1476 <|
    .link (by decide +kernel) Page147.sums1477 <|
    .link (by decide +kernel) Page147.sums1478 <|
    .link (by decide +kernel) Page147.sums1479 <| .nil 1480,
    by decide +kernel⟩

noncomputable def list151 : List Wide := [Page151.cells1510,Page151.cells1511,Page151.cells1512,Page151.cells1513,Page151.cells1514,Page151.cells1515,Page151.cells1516,Page151.cells1517,Page151.cells1518,Page151.cells1519]

noncomputable def total151 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 263673353254)),(.ofNat (nat_lit 263673385266)),true⟩,⟨(.ofNat (nat_lit 605686691231)),(.ofNat (nat_lit 605686723243)),true⟩,⟨(.ofNat (nat_lit 899917206857158)),(.ofNat (nat_lit 899917206889170)),true⟩,⟨(.ofNat (nat_lit 324077352678413)),(.ofNat (nat_lit 324077352710424)),true⟩,⟨(.ofNat (nat_lit 71547617867380)),(.ofNat (nat_lit 71547617899390)),true⟩,⟨(.ofNat (nat_lit 123935811579308)),(.ofNat (nat_lit 123935811611318)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7663657239558119)),(.ofNat (nat_lit 7663657244489242)),true⟩,⟨(.ofNat (nat_lit 2787881208978464)),(.ofNat (nat_lit 2787881211120089)),true⟩,⟨(.ofNat (nat_lit 617976248192706)),(.ofNat (nat_lit 617976248757433)),true⟩,⟨(.ofNat (nat_lit 1052234919496260)),(.ofNat (nat_lit 1052234920376435)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 91872509316)),(.ofNat (nat_lit 91872541329)),true⟩,⟨(.ofNat (nat_lit 188985885807)),(.ofNat (nat_lit 188985917819)),true⟩,⟨(.ofNat (nat_lit 53330135678872)),(.ofNat (nat_lit 53330135710883)),true⟩,⟨(.ofNat (nat_lit 20674926257821)),(.ofNat (nat_lit 20674926289832)),true⟩,⟨(.ofNat (nat_lit 4944698082729)),(.ofNat (nat_lit 4944698114740)),true⟩,⟨(.ofNat (nat_lit 8903801798414)),(.ofNat (nat_lit 8903801830426)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 399087469443534)),(.ofNat (nat_lit 399087469816928)),true⟩,⟨(.ofNat (nat_lit 142851287909142)),(.ofNat (nat_lit 142851288059462)),true⟩,⟨(.ofNat (nat_lit 32380403587802)),(.ofNat (nat_lit 32380403646187)),true⟩,⟨(.ofNat (nat_lit 56382671979989)),(.ofNat (nat_lit 56382672058406)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 131609713054453042167)),(.ofNat (nat_lit 131609713054453044889)),true⟩⟩

theorem page151 : Span 1510 1520 list151 total151 :=
  ⟨.link (by decide +kernel) Page151.sums1510 <|
    .link (by decide +kernel) Page151.sums1511 <|
    .link (by decide +kernel) Page151.sums1512 <|
    .link (by decide +kernel) Page151.sums1513 <|
    .link (by decide +kernel) Page151.sums1514 <|
    .link (by decide +kernel) Page151.sums1515 <|
    .link (by decide +kernel) Page151.sums1516 <|
    .link (by decide +kernel) Page151.sums1517 <|
    .link (by decide +kernel) Page151.sums1518 <|
    .link (by decide +kernel) Page151.sums1519 <| .nil 1520,
    by decide +kernel⟩

noncomputable def list155 : List Wide := [Page155.cells1550,Page155.cells1551,Page155.cells1552,Page155.cells1553,Page155.cells1554,Page155.cells1555,Page155.cells1556,Page155.cells1557,Page155.cells1558,Page155.cells1559]

noncomputable def total155 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 213997638666)),(.ofNat (nat_lit 213997670678)),true⟩,⟨(.ofNat (nat_lit 488836153551)),(.ofNat (nat_lit 488836185562)),true⟩,⟨(.ofNat (nat_lit 704674276461967)),(.ofNat (nat_lit 704674276493978)),true⟩,⟨(.ofNat (nat_lit 252097516322317)),(.ofNat (nat_lit 252097516354329)),true⟩,⟨(.ofNat (nat_lit 56195677097258)),(.ofNat (nat_lit 56195677129269)),true⟩,⟨(.ofNat (nat_lit 95560702632469)),(.ofNat (nat_lit 95560702664479)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5548464615677218)),(.ofNat (nat_lit 5548464619110213)),true⟩,⟨(.ofNat (nat_lit 2016810005184975)),(.ofNat (nat_lit 2016810006710840)),true⟩,⟨(.ofNat (nat_lit 451561886653689)),(.ofNat (nat_lit 451561887070104)),true⟩,⟨(.ofNat (nat_lit 759320525323684)),(.ofNat (nat_lit 759320525960480)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 53933388748)),(.ofNat (nat_lit 53933420759)),true⟩,⟨(.ofNat (nat_lit 110987734882)),(.ofNat (nat_lit 110987766893)),true⟩,⟨(.ofNat (nat_lit 30102134913644)),(.ofNat (nat_lit 30102134945655)),true⟩,⟨(.ofNat (nat_lit 11190587826357)),(.ofNat (nat_lit 11190587858367)),true⟩,⟨(.ofNat (nat_lit 2918292252623)),(.ofNat (nat_lit 2918292284635)),true⟩,⟨(.ofNat (nat_lit 4731230911093)),(.ofNat (nat_lit 4731230943103)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 212103946349330)),(.ofNat (nat_lit 212103946543721)),true⟩,⟨(.ofNat (nat_lit 73264170442762)),(.ofNat (nat_lit 73264170529330)),true⟩,⟨(.ofNat (nat_lit 18192078225476)),(.ofNat (nat_lit 18192078270961)),true⟩,⟨(.ofNat (nat_lit 28417047128820)),(.ofNat (nat_lit 28417047182180)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 126562311836743314691)),(.ofNat (nat_lit 126562311836743317412)),true⟩⟩

theorem page155 : Span 1550 1560 list155 total155 :=
  ⟨.link (by decide +kernel) Page155.sums1550 <|
    .link (by decide +kernel) Page155.sums1551 <|
    .link (by decide +kernel) Page155.sums1552 <|
    .link (by decide +kernel) Page155.sums1553 <|
    .link (by decide +kernel) Page155.sums1554 <|
    .link (by decide +kernel) Page155.sums1555 <|
    .link (by decide +kernel) Page155.sums1556 <|
    .link (by decide +kernel) Page155.sums1557 <|
    .link (by decide +kernel) Page155.sums1558 <|
    .link (by decide +kernel) Page155.sums1559 <| .nil 1560,
    by decide +kernel⟩

noncomputable def list159 : List Wide := [Page159.cells1590,Page159.cells1591,Page159.cells1592,Page159.cells1593,Page159.cells1594,Page159.cells1595,Page159.cells1596,Page159.cells1597,Page159.cells1598,Page159.cells1599]

noncomputable def total159 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 332907912597)),(.ofNat (nat_lit 332907944610)),true⟩,⟨(.ofNat (nat_lit 776723966070)),(.ofNat (nat_lit 776723998081)),true⟩,⟨(.ofNat (nat_lit 1746945237985671)),(.ofNat (nat_lit 1746945238017684)),true⟩,⟨(.ofNat (nat_lit 627662716547879)),(.ofNat (nat_lit 627662716579890)),true⟩,⟨(.ofNat (nat_lit 137867355158629)),(.ofNat (nat_lit 137867355190641)),true⟩,⟨(.ofNat (nat_lit 237460368910681)),(.ofNat (nat_lit 237460368942691)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17685615628815879)),(.ofNat (nat_lit 17685615641083343)),true⟩,⟨(.ofNat (nat_lit 6373707071175996)),(.ofNat (nat_lit 6373707076249093)),true⟩,⟨(.ofNat (nat_lit 1401022314086494)),(.ofNat (nat_lit 1401022315356040)),true⟩,⟨(.ofNat (nat_lit 2373147517771308)),(.ofNat (nat_lit 2373147519780241)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 192983556797)),(.ofNat (nat_lit 192983588808)),true⟩,⟨(.ofNat (nat_lit 397011561067)),(.ofNat (nat_lit 397011593082)),true⟩,⟨(.ofNat (nat_lit 159392713310953)),(.ofNat (nat_lit 159392713342966)),true⟩,⟨(.ofNat (nat_lit 58752957741844)),(.ofNat (nat_lit 58752957773856)),true⟩,⟨(.ofNat (nat_lit 14378973593781)),(.ofNat (nat_lit 14378973625793)),true⟩,⟨(.ofNat (nat_lit 23196037579059)),(.ofNat (nat_lit 23196037611071)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1286551149415412)),(.ofNat (nat_lit 1286551150685213)),true⟩,⟨(.ofNat (nat_lit 436981706995637)),(.ofNat (nat_lit 436981707430858)),true⟩,⟨(.ofNat (nat_lit 100747016785855)),(.ofNat (nat_lit 100747016908845)),true⟩,⟨(.ofNat (nat_lit 157561770832340)),(.ofNat (nat_lit 157561771005754)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 122395184084386990083)),(.ofNat (nat_lit 122395184084386992803)),true⟩⟩

theorem page159 : Span 1590 1600 list159 total159 :=
  ⟨.link (by decide +kernel) Page159.sums1590 <|
    .link (by decide +kernel) Page159.sums1591 <|
    .link (by decide +kernel) Page159.sums1592 <|
    .link (by decide +kernel) Page159.sums1593 <|
    .link (by decide +kernel) Page159.sums1594 <|
    .link (by decide +kernel) Page159.sums1595 <|
    .link (by decide +kernel) Page159.sums1596 <|
    .link (by decide +kernel) Page159.sums1597 <|
    .link (by decide +kernel) Page159.sums1598 <|
    .link (by decide +kernel) Page159.sums1599 <| .nil 1600,
    by decide +kernel⟩

noncomputable def list163 : List Wide := [Page163.cells1630,Page163.cells1631,Page163.cells1632,Page163.cells1633,Page163.cells1634,Page163.cells1635,Page163.cells1636,Page163.cells1637,Page163.cells1638,Page163.cells1639]

noncomputable def total163 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 263256537996)),(.ofNat (nat_lit 263256570007)),true⟩,⟨(.ofNat (nat_lit 605914468253)),(.ofNat (nat_lit 605914500264)),true⟩,⟨(.ofNat (nat_lit 837571412969303)),(.ofNat (nat_lit 837571413001314)),true⟩,⟨(.ofNat (nat_lit 300647168409735)),(.ofNat (nat_lit 300647168441746)),true⟩,⟨(.ofNat (nat_lit 66219512918404)),(.ofNat (nat_lit 66219512950415)),true⟩,⟨(.ofNat (nat_lit 114247228762315)),(.ofNat (nat_lit 114247228794326)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6717583381684099)),(.ofNat (nat_lit 6717583385943501)),true⟩,⟨(.ofNat (nat_lit 2441635712253157)),(.ofNat (nat_lit 2441635714119279)),true⟩,⟨(.ofNat (nat_lit 540736089208723)),(.ofNat (nat_lit 540736089706965)),true⟩,⟨(.ofNat (nat_lit 918200193463835)),(.ofNat (nat_lit 918200194232402)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 71890906092)),(.ofNat (nat_lit 71890938104)),true⟩,⟨(.ofNat (nat_lit 148714663493)),(.ofNat (nat_lit 148714695505)),true⟩,⟨(.ofNat (nat_lit 43880096523143)),(.ofNat (nat_lit 43880096555153)),true⟩,⟨(.ofNat (nat_lit 15262975172552)),(.ofNat (nat_lit 15262975204563)),true⟩,⟨(.ofNat (nat_lit 3847279639118)),(.ofNat (nat_lit 3847279671128)),true⟩,⟨(.ofNat (nat_lit 6086144511398)),(.ofNat (nat_lit 6086144543408)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 311977220179554)),(.ofNat (nat_lit 311977220465846)),true⟩,⟨(.ofNat (nat_lit 99862624866331)),(.ofNat (nat_lit 99862624975039)),true⟩,⟨(.ofNat (nat_lit 23605943690218)),(.ofNat (nat_lit 23605943739777)),true⟩,⟨(.ofNat (nat_lit 35990218854283)),(.ofNat (nat_lit 35990218913109)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 121042524882004965654)),(.ofNat (nat_lit 121042524882004968376)),true⟩⟩

theorem page163 : Span 1630 1640 list163 total163 :=
  ⟨.link (by decide +kernel) Page163.sums1630 <|
    .link (by decide +kernel) Page163.sums1631 <|
    .link (by decide +kernel) Page163.sums1632 <|
    .link (by decide +kernel) Page163.sums1633 <|
    .link (by decide +kernel) Page163.sums1634 <|
    .link (by decide +kernel) Page163.sums1635 <|
    .link (by decide +kernel) Page163.sums1636 <|
    .link (by decide +kernel) Page163.sums1637 <|
    .link (by decide +kernel) Page163.sums1638 <|
    .link (by decide +kernel) Page163.sums1639 <| .nil 1640,
    by decide +kernel⟩

noncomputable def list167 : List Wide := [Page167.cells1670,Page167.cells1671,Page167.cells1672,Page167.cells1673,Page167.cells1674,Page167.cells1675,Page167.cells1676,Page167.cells1677,Page167.cells1678,Page167.cells1679]

noncomputable def total167 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 227878167831)),(.ofNat (nat_lit 227878199843)),true⟩,⟨(.ofNat (nat_lit 526322270639)),(.ofNat (nat_lit 526322302650)),true⟩,⟨(.ofNat (nat_lit 1049629326992064)),(.ofNat (nat_lit 1049629327024077)),true⟩,⟨(.ofNat (nat_lit 373958736350775)),(.ofNat (nat_lit 373958736382786)),true⟩,⟨(.ofNat (nat_lit 82557967984885)),(.ofNat (nat_lit 82557968016897)),true⟩,⟨(.ofNat (nat_lit 139743035439381)),(.ofNat (nat_lit 139743035471393)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8824652566612444)),(.ofNat (nat_lit 8824652572287201)),true⟩,⟨(.ofNat (nat_lit 3187775837233760)),(.ofNat (nat_lit 3187775839680157)),true⟩,⟨(.ofNat (nat_lit 706221237605875)),(.ofNat (nat_lit 706221238248021)),true⟩,⟨(.ofNat (nat_lit 1186014449347867)),(.ofNat (nat_lit 1186014450340169)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 84282797559)),(.ofNat (nat_lit 84282829569)),true⟩,⟨(.ofNat (nat_lit 173784658836)),(.ofNat (nat_lit 173784690847)),true⟩,⟨(.ofNat (nat_lit 67927165731803)),(.ofNat (nat_lit 67927165763814)),true⟩,⟨(.ofNat (nat_lit 22776543883426)),(.ofNat (nat_lit 22776543915436)),true⟩,⟨(.ofNat (nat_lit 5891743633081)),(.ofNat (nat_lit 5891743665092)),true⟩,⟨(.ofNat (nat_lit 8503919181810)),(.ofNat (nat_lit 8503919213821)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 493098007184630)),(.ofNat (nat_lit 493098007631167)),true⟩,⟨(.ofNat (nat_lit 153230846793921)),(.ofNat (nat_lit 153230846947673)),true⟩,⟨(.ofNat (nat_lit 37004081365593)),(.ofNat (nat_lit 37004081425953)),true⟩,⟨(.ofNat (nat_lit 52087779810549)),(.ofNat (nat_lit 52087779882598)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 97465469756746351569)),(.ofNat (nat_lit 97465469756746354289)),true⟩⟩

theorem page167 : Span 1670 1680 list167 total167 :=
  ⟨.link (by decide +kernel) Page167.sums1670 <|
    .link (by decide +kernel) Page167.sums1671 <|
    .link (by decide +kernel) Page167.sums1672 <|
    .link (by decide +kernel) Page167.sums1673 <|
    .link (by decide +kernel) Page167.sums1674 <|
    .link (by decide +kernel) Page167.sums1675 <|
    .link (by decide +kernel) Page167.sums1676 <|
    .link (by decide +kernel) Page167.sums1677 <|
    .link (by decide +kernel) Page167.sums1678 <|
    .link (by decide +kernel) Page167.sums1679 <| .nil 1680,
    by decide +kernel⟩

noncomputable def list171 : List Wide := [Page171.cells1710,Page171.cells1711,Page171.cells1712,Page171.cells1713,Page171.cells1714,Page171.cells1715,Page171.cells1716,Page171.cells1717,Page171.cells1718,Page171.cells1719]

noncomputable def total171 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 298752055286)),(.ofNat (nat_lit 298752087298)),true⟩,⟨(.ofNat (nat_lit 701187319085)),(.ofNat (nat_lit 701187351096)),true⟩,⟨(.ofNat (nat_lit 1766298207296144)),(.ofNat (nat_lit 1766298207328154)),true⟩,⟨(.ofNat (nat_lit 629846223971423)),(.ofNat (nat_lit 629846224003434)),true⟩,⟨(.ofNat (nat_lit 138143447509442)),(.ofNat (nat_lit 138143447541453)),true⟩,⟨(.ofNat (nat_lit 235135322841716)),(.ofNat (nat_lit 235135322873726)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17133876787860506)),(.ofNat (nat_lit 17133876799674198)),true⟩,⟨(.ofNat (nat_lit 6151924668165466)),(.ofNat (nat_lit 6151924673054120)),true⟩,⟨(.ofNat (nat_lit 1350505265249163)),(.ofNat (nat_lit 1350505266476282)),true⟩,⟨(.ofNat (nat_lit 2274401751037368)),(.ofNat (nat_lit 2274401752965992)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 156187214717)),(.ofNat (nat_lit 156187246730)),true⟩,⟨(.ofNat (nat_lit 321784957934)),(.ofNat (nat_lit 321784989944)),true⟩,⟨(.ofNat (nat_lit 157581267431930)),(.ofNat (nat_lit 157581267463942)),true⟩,⟨(.ofNat (nat_lit 51134318100935)),(.ofNat (nat_lit 51134318132947)),true⟩,⟨(.ofNat (nat_lit 12823747974190)),(.ofNat (nat_lit 12823748006202)),true⟩,⟨(.ofNat (nat_lit 17961647953828)),(.ofNat (nat_lit 17961647985839)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1240272463871576)),(.ofNat (nat_lit 1240272465098008)),true⟩,⟨(.ofNat (nat_lit 370119339896215)),(.ofNat (nat_lit 370119340263488)),true⟩,⟨(.ofNat (nat_lit 85405129202615)),(.ofNat (nat_lit 85405129308014)),true⟩,⟨(.ofNat (nat_lit 117120920179297)),(.ofNat (nat_lit 117120920311564)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 100014399780794544269)),(.ofNat (nat_lit 100014399780794546990)),true⟩⟩

theorem page171 : Span 1710 1720 list171 total171 :=
  ⟨.link (by decide +kernel) Page171.sums1710 <|
    .link (by decide +kernel) Page171.sums1711 <|
    .link (by decide +kernel) Page171.sums1712 <|
    .link (by decide +kernel) Page171.sums1713 <|
    .link (by decide +kernel) Page171.sums1714 <|
    .link (by decide +kernel) Page171.sums1715 <|
    .link (by decide +kernel) Page171.sums1716 <|
    .link (by decide +kernel) Page171.sums1717 <|
    .link (by decide +kernel) Page171.sums1718 <|
    .link (by decide +kernel) Page171.sums1719 <| .nil 1720,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

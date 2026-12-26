module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part001
public import Growth1324.Lower.Data.Facts.Slope.Part005
public import Growth1324.Lower.Data.Facts.Slope.Part009
public import Growth1324.Lower.Data.Facts.Slope.Part013
public import Growth1324.Lower.Data.Facts.Slope.Part017
public import Growth1324.Lower.Data.Facts.Slope.Part021
public import Growth1324.Lower.Data.Facts.Slope.Part025
public import Growth1324.Lower.Data.Facts.Slope.Part029
public import Growth1324.Lower.Data.Facts.Slope.Part033
public import Growth1324.Lower.Data.Facts.Slope.Part037
public import Growth1324.Lower.Data.Facts.Slope.Part041
public import Growth1324.Lower.Data.Facts.Slope.Part045
public import Growth1324.Lower.Data.Facts.Slope.Part049
public import Growth1324.Lower.Data.Facts.Slope.Part053
public import Growth1324.Lower.Data.Facts.Slope.Part057
public import Growth1324.Lower.Data.Facts.Slope.Part061
public import Growth1324.Lower.Data.Facts.Slope.Part065
public import Growth1324.Lower.Data.Facts.Slope.Part069
public import Growth1324.Lower.Data.Facts.Slope.Part073
public import Growth1324.Lower.Data.Facts.Slope.Part077
public import Growth1324.Lower.Data.Facts.Slope.Part081
public import Growth1324.Lower.Data.Facts.Slope.Part085
public import Growth1324.Lower.Data.Facts.Slope.Part089
public import Growth1324.Lower.Data.Facts.Slope.Part093
public import Growth1324.Lower.Data.Facts.Slope.Part097
public import Growth1324.Lower.Data.Facts.Slope.Part101
public import Growth1324.Lower.Data.Facts.Slope.Part105
public import Growth1324.Lower.Data.Facts.Slope.Part109
public import Growth1324.Lower.Data.Facts.Slope.Part113
public import Growth1324.Lower.Data.Facts.Slope.Part117
public import Growth1324.Lower.Data.Facts.Slope.Part121
public import Growth1324.Lower.Data.Facts.Slope.Part125
public import Growth1324.Lower.Data.Facts.Slope.Part129
public import Growth1324.Lower.Data.Facts.Slope.Part133
public import Growth1324.Lower.Data.Facts.Slope.Part137
public import Growth1324.Lower.Data.Facts.Slope.Part141
public import Growth1324.Lower.Data.Facts.Slope.Part145
public import Growth1324.Lower.Data.Facts.Slope.Part149
public import Growth1324.Lower.Data.Facts.Slope.Part153
public import Growth1324.Lower.Data.Facts.Slope.Part157
public import Growth1324.Lower.Data.Facts.Slope.Part161
public import Growth1324.Lower.Data.Facts.Slope.Part165
public import Growth1324.Lower.Data.Facts.Slope.Part169

/-! # Spans of 43 pages, 1 to 169

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list001 : List Wide := [Page001.cells10,Page001.cells11,Page001.cells12,Page001.cells13,Page001.cells14,Page001.cells15,Page001.cells16,Page001.cells17,Page001.cells18,Page001.cells19]

noncomputable def total001 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1530591842926981)),(.ofNat (nat_lit 1530591842958996)),true⟩,⟨(.ofNat (nat_lit 2309239439254379)),(.ofNat (nat_lit 2309239439286392)),true⟩,⟨(.ofNat (nat_lit 420884794943151254)),(.ofNat (nat_lit 420884794943183271)),true⟩,⟨(.ofNat (nat_lit 156801662265661184)),(.ofNat (nat_lit 156801662265693201)),true⟩,⟨(.ofNat (nat_lit 34453593987526041)),(.ofNat (nat_lit 34453593987558056)),true⟩,⟨(.ofNat (nat_lit 61181534675401943)),(.ofNat (nat_lit 61181534675433960)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2611864641500829564)),(.ofNat (nat_lit 2611864643269320936)),true⟩,⟨(.ofNat (nat_lit 977257053459884238)),(.ofNat (nat_lit 977257054257970423)),true⟩,⟨(.ofNat (nat_lit 216136526484657448)),(.ofNat (nat_lit 216136526689960828)),true⟩,⟨(.ofNat (nat_lit 373213677253958531)),(.ofNat (nat_lit 373213677580148484)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 732362018213126)),(.ofNat (nat_lit 732362018245142)),true⟩,⟨(.ofNat (nat_lit 982231713827556)),(.ofNat (nat_lit 982231713859568)),true⟩,⟨(.ofNat (nat_lit 51376735083983484)),(.ofNat (nat_lit 51376735084015497)),true⟩,⟨(.ofNat (nat_lit 20375458293599414)),(.ofNat (nat_lit 20375458293631431)),true⟩,⟨(.ofNat (nat_lit 4745944199476834)),(.ofNat (nat_lit 4745944199508849)),true⟩,⟨(.ofNat (nat_lit 8075342316103323)),(.ofNat (nat_lit 8075342316135336)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 308307161348316518)),(.ofNat (nat_lit 308307161590185643)),true⟩,⟨(.ofNat (nat_lit 106710254798356209)),(.ofNat (nat_lit 106710254877401496)),true⟩,⟨(.ofNat (nat_lit 22424567030354409)),(.ofNat (nat_lit 22424567047345546)),true⟩,⟨(.ofNat (nat_lit 36769130044512843)),(.ofNat (nat_lit 36769130071733544)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 445868538451399812786)),(.ofNat (nat_lit 445868538451399815506)),true⟩⟩

theorem page001 : Span 10 20 list001 total001 :=
  ⟨.link (by decide +kernel) Page001.sums10 <|
    .link (by decide +kernel) Page001.sums11 <|
    .link (by decide +kernel) Page001.sums12 <|
    .link (by decide +kernel) Page001.sums13 <|
    .link (by decide +kernel) Page001.sums14 <|
    .link (by decide +kernel) Page001.sums15 <|
    .link (by decide +kernel) Page001.sums16 <|
    .link (by decide +kernel) Page001.sums17 <|
    .link (by decide +kernel) Page001.sums18 <|
    .link (by decide +kernel) Page001.sums19 <| .nil 20,
    by decide +kernel⟩

noncomputable def list005 : List Wide := [Page005.cells50,Page005.cells51,Page005.cells52,Page005.cells53,Page005.cells54,Page005.cells55,Page005.cells56,Page005.cells57,Page005.cells58,Page005.cells59]

noncomputable def total005 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 127431282040297)),(.ofNat (nat_lit 127431282072308)),true⟩,⟨(.ofNat (nat_lit 220208580031302)),(.ofNat (nat_lit 220208580063313)),true⟩,⟨(.ofNat (nat_lit 74397217024524851)),(.ofNat (nat_lit 74397217024556863)),true⟩,⟨(.ofNat (nat_lit 27155413153988315)),(.ofNat (nat_lit 27155413154020327)),true⟩,⟨(.ofNat (nat_lit 6014671087398168)),(.ofNat (nat_lit 6014671087430184)),true⟩,⟨(.ofNat (nat_lit 10479685976333606)),(.ofNat (nat_lit 10479685976365619)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 501751662264598719)),(.ofNat (nat_lit 501751662600683607)),true⟩,⟨(.ofNat (nat_lit 184890004539171773)),(.ofNat (nat_lit 184890004688361360)),true⟩,⟨(.ofNat (nat_lit 41121143222950675)),(.ofNat (nat_lit 41121143261297585)),true⟩,⟨(.ofNat (nat_lit 70174563752852465)),(.ofNat (nat_lit 70174563813471967)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 94382681151189)),(.ofNat (nat_lit 94382681183205)),true⟩,⟨(.ofNat (nat_lit 143227870009090)),(.ofNat (nat_lit 143227870041105)),true⟩,⟨(.ofNat (nat_lit 10283580755075310)),(.ofNat (nat_lit 10283580755107324)),true⟩,⟨(.ofNat (nat_lit 3908464903712950)),(.ofNat (nat_lit 3908464903744965)),true⟩,⟨(.ofNat (nat_lit 970851356567932)),(.ofNat (nat_lit 970851356599946)),true⟩,⟨(.ofNat (nat_lit 1591272670412794)),(.ofNat (nat_lit 1591272670444806)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 61612860049817484)),(.ofNat (nat_lit 61612860099950333)),true⟩,⟨(.ofNat (nat_lit 20672764802362443)),(.ofNat (nat_lit 20672764818525106)),true⟩,⟨(.ofNat (nat_lit 4697536170787317)),(.ofNat (nat_lit 4697536174483949)),true⟩,⟨(.ofNat (nat_lit 7382436184251134)),(.ofNat (nat_lit 7382436190096264)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 237037379785383786997)),(.ofNat (nat_lit 237037379785383789718)),true⟩⟩

theorem page005 : Span 50 60 list005 total005 :=
  ⟨.link (by decide +kernel) Page005.sums50 <|
    .link (by decide +kernel) Page005.sums51 <|
    .link (by decide +kernel) Page005.sums52 <|
    .link (by decide +kernel) Page005.sums53 <|
    .link (by decide +kernel) Page005.sums54 <|
    .link (by decide +kernel) Page005.sums55 <|
    .link (by decide +kernel) Page005.sums56 <|
    .link (by decide +kernel) Page005.sums57 <|
    .link (by decide +kernel) Page005.sums58 <|
    .link (by decide +kernel) Page005.sums59 <| .nil 60,
    by decide +kernel⟩

noncomputable def list009 : List Wide := [Page009.cells90,Page009.cells91,Page009.cells92,Page009.cells93,Page009.cells94,Page009.cells95,Page009.cells96,Page009.cells97,Page009.cells98,Page009.cells99]

noncomputable def total009 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15987259776057)),(.ofNat (nat_lit 15987259808071)),true⟩,⟨(.ofNat (nat_lit 28957782653371)),(.ofNat (nat_lit 28957782685385)),true⟩,⟨(.ofNat (nat_lit 5652810237843038)),(.ofNat (nat_lit 5652810237875049)),true⟩,⟨(.ofNat (nat_lit 2170125456758231)),(.ofNat (nat_lit 2170125456790243)),true⟩,⟨(.ofNat (nat_lit 481185532261903)),(.ofNat (nat_lit 481185532293916)),true⟩,⟨(.ofNat (nat_lit 891972406943535)),(.ofNat (nat_lit 891972406975548)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 29468596240961559)),(.ofNat (nat_lit 29468596257500184)),true⟩,⟨(.ofNat (nat_lit 11492602667905823)),(.ofNat (nat_lit 11492602676148545)),true⟩,⟨(.ofNat (nat_lit 2589802554927858)),(.ofNat (nat_lit 2589802557160483)),true⟩,⟨(.ofNat (nat_lit 4627845651174589)),(.ofNat (nat_lit 4627845654740881)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2905927870374)),(.ofNat (nat_lit 2905927902384)),true⟩,⟨(.ofNat (nat_lit 4919991409002)),(.ofNat (nat_lit 4919991441013)),true⟩,⟨(.ofNat (nat_lit 316637075682586)),(.ofNat (nat_lit 316637075714596)),true⟩,⟨(.ofNat (nat_lit 157048705232709)),(.ofNat (nat_lit 157048705264720)),true⟩,⟨(.ofNat (nat_lit 33100103649500)),(.ofNat (nat_lit 33100103681512)),true⟩,⟨(.ofNat (nat_lit 74764945215761)),(.ofNat (nat_lit 74764945247772)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1871168945667879)),(.ofNat (nat_lit 1871168946423893)),true⟩,⟨(.ofNat (nat_lit 855440414452679)),(.ofNat (nat_lit 855440414838880)),true⟩,⟨(.ofNat (nat_lit 169736994808345)),(.ofNat (nat_lit 169736994910839)),true⟩,⟨(.ofNat (nat_lit 370940663867389)),(.ofNat (nat_lit 370940664061474)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 291269259986742280213)),(.ofNat (nat_lit 291269259986742282933)),true⟩⟩

theorem page009 : Span 90 100 list009 total009 :=
  ⟨.link (by decide +kernel) Page009.sums90 <|
    .link (by decide +kernel) Page009.sums91 <|
    .link (by decide +kernel) Page009.sums92 <|
    .link (by decide +kernel) Page009.sums93 <|
    .link (by decide +kernel) Page009.sums94 <|
    .link (by decide +kernel) Page009.sums95 <|
    .link (by decide +kernel) Page009.sums96 <|
    .link (by decide +kernel) Page009.sums97 <|
    .link (by decide +kernel) Page009.sums98 <|
    .link (by decide +kernel) Page009.sums99 <| .nil 100,
    by decide +kernel⟩

noncomputable def list013 : List Wide := [Page013.cells130,Page013.cells131,Page013.cells132,Page013.cells133,Page013.cells134,Page013.cells135,Page013.cells136,Page013.cells137,Page013.cells138,Page013.cells139]

noncomputable def total013 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 37298761368409)),(.ofNat (nat_lit 37298761400424)),true⟩,⟨(.ofNat (nat_lit 67936304037215)),(.ofNat (nat_lit 67936304069232)),true⟩,⟨(.ofNat (nat_lit 17719327777013889)),(.ofNat (nat_lit 17719327777045904)),true⟩,⟨(.ofNat (nat_lit 6610647568689464)),(.ofNat (nat_lit 6610647568721479)),true⟩,⟨(.ofNat (nat_lit 1506247400273628)),(.ofNat (nat_lit 1506247400305642)),true⟩,⟨(.ofNat (nat_lit 2627151765387948)),(.ofNat (nat_lit 2627151765419964)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 96324120725788274)),(.ofNat (nat_lit 96324120779964337)),true⟩,⟨(.ofNat (nat_lit 36655803381004858)),(.ofNat (nat_lit 36655803407433517)),true⟩,⟨(.ofNat (nat_lit 8436101335573966)),(.ofNat (nat_lit 8436101342725289)),true⟩,⟨(.ofNat (nat_lit 14381321892205187)),(.ofNat (nat_lit 14381321903432931)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5252954366252)),(.ofNat (nat_lit 5252954398263)),true⟩,⟨(.ofNat (nat_lit 8901735617406)),(.ofNat (nat_lit 8901735649417)),true⟩,⟨(.ofNat (nat_lit 683730529189735)),(.ofNat (nat_lit 683730529221747)),true⟩,⟨(.ofNat (nat_lit 321771940465258)),(.ofNat (nat_lit 321771940497269)),true⟩,⟨(.ofNat (nat_lit 75083192527353)),(.ofNat (nat_lit 75083192559363)),true⟩,⟨(.ofNat (nat_lit 147306288020841)),(.ofNat (nat_lit 147306288052853)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4100605831931592)),(.ofNat (nat_lit 4100605833529827)),true⟩,⟨(.ofNat (nat_lit 1775482934602308)),(.ofNat (nat_lit 1775482935352651)),true⟩,⟨(.ofNat (nat_lit 396688680615750)),(.ofNat (nat_lit 396688680811918)),true⟩,⟨(.ofNat (nat_lit 740476815888925)),(.ofNat (nat_lit 740476816235210)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 554507369573259255691)),(.ofNat (nat_lit 554507369573259258411)),true⟩⟩

theorem page013 : Span 130 140 list013 total013 :=
  ⟨.link (by decide +kernel) Page013.sums130 <|
    .link (by decide +kernel) Page013.sums131 <|
    .link (by decide +kernel) Page013.sums132 <|
    .link (by decide +kernel) Page013.sums133 <|
    .link (by decide +kernel) Page013.sums134 <|
    .link (by decide +kernel) Page013.sums135 <|
    .link (by decide +kernel) Page013.sums136 <|
    .link (by decide +kernel) Page013.sums137 <|
    .link (by decide +kernel) Page013.sums138 <|
    .link (by decide +kernel) Page013.sums139 <| .nil 140,
    by decide +kernel⟩

noncomputable def list017 : List Wide := [Page017.cells170,Page017.cells171,Page017.cells172,Page017.cells173,Page017.cells174,Page017.cells175,Page017.cells176,Page017.cells177,Page017.cells178,Page017.cells179]

noncomputable def total017 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13927256399299)),(.ofNat (nat_lit 13927256431309)),true⟩,⟨(.ofNat (nat_lit 26484218182608)),(.ofNat (nat_lit 26484218214619)),true⟩,⟨(.ofNat (nat_lit 12409138986912422)),(.ofNat (nat_lit 12409138986944434)),true⟩,⟨(.ofNat (nat_lit 4528597916751956)),(.ofNat (nat_lit 4528597916783970)),true⟩,⟨(.ofNat (nat_lit 1001529662851573)),(.ofNat (nat_lit 1001529662883584)),true⟩,⟨(.ofNat (nat_lit 1756461123437621)),(.ofNat (nat_lit 1756461123469633)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 86416590190838048)),(.ofNat (nat_lit 86416590246879136)),true⟩,⟨(.ofNat (nat_lit 31879656031447012)),(.ofNat (nat_lit 31879656056439753)),true⟩,⟨(.ofNat (nat_lit 7092410120126754)),(.ofNat (nat_lit 7092410126574104)),true⟩,⟨(.ofNat (nat_lit 12164532347800958)),(.ofNat (nat_lit 12164532358018188)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9138336416439)),(.ofNat (nat_lit 9138336448450)),true⟩,⟨(.ofNat (nat_lit 15487087690511)),(.ofNat (nat_lit 15487087722524)),true⟩,⟨(.ofNat (nat_lit 1465623656712212)),(.ofNat (nat_lit 1465623656744224)),true⟩,⟨(.ofNat (nat_lit 576971548329213)),(.ofNat (nat_lit 576971548361226)),true⟩,⟨(.ofNat (nat_lit 140220990360174)),(.ofNat (nat_lit 140220990392185)),true⟩,⟨(.ofNat (nat_lit 246732332573644)),(.ofNat (nat_lit 246732332605657)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8989364960029378)),(.ofNat (nat_lit 8989364967066933)),true⟩,⟨(.ofNat (nat_lit 3178145230239624)),(.ofNat (nat_lit 3178145232666508)),true⟩,⟨(.ofNat (nat_lit 718486979373382)),(.ofNat (nat_lit 718486979945243)),true⟩,⟨(.ofNat (nat_lit 1213463430343510)),(.ofNat (nat_lit 1213463431300290)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 190962261232721246762)),(.ofNat (nat_lit 190962261232721249482)),true⟩⟩

theorem page017 : Span 170 180 list017 total017 :=
  ⟨.link (by decide +kernel) Page017.sums170 <|
    .link (by decide +kernel) Page017.sums171 <|
    .link (by decide +kernel) Page017.sums172 <|
    .link (by decide +kernel) Page017.sums173 <|
    .link (by decide +kernel) Page017.sums174 <|
    .link (by decide +kernel) Page017.sums175 <|
    .link (by decide +kernel) Page017.sums176 <|
    .link (by decide +kernel) Page017.sums177 <|
    .link (by decide +kernel) Page017.sums178 <|
    .link (by decide +kernel) Page017.sums179 <| .nil 180,
    by decide +kernel⟩

noncomputable def list021 : List Wide := [Page021.cells210,Page021.cells211,Page021.cells212,Page021.cells213,Page021.cells214,Page021.cells215,Page021.cells216,Page021.cells217,Page021.cells218,Page021.cells219]

noncomputable def total021 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1899995948682)),(.ofNat (nat_lit 1899995980696)),true⟩,⟨(.ofNat (nat_lit 3777314024956)),(.ofNat (nat_lit 3777314056968)),true⟩,⟨(.ofNat (nat_lit 772382687578244)),(.ofNat (nat_lit 772382687610255)),true⟩,⟨(.ofNat (nat_lit 310292815582498)),(.ofNat (nat_lit 310292815614512)),true⟩,⟨(.ofNat (nat_lit 63396440172488)),(.ofNat (nat_lit 63396440204498)),true⟩,⟨(.ofNat (nat_lit 134042440632114)),(.ofNat (nat_lit 134042440664128)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3974148840440846)),(.ofNat (nat_lit 3974148842573796)),true⟩,⟨(.ofNat (nat_lit 1618418558527402)),(.ofNat (nat_lit 1618418559642933)),true⟩,⟨(.ofNat (nat_lit 340436386455886)),(.ofNat (nat_lit 340436386773668)),true⟩,⟨(.ofNat (nat_lit 680973014988508)),(.ofNat (nat_lit 680973015498332)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 183676355897)),(.ofNat (nat_lit 183676387908)),true⟩,⟨(.ofNat (nat_lit 346447308429)),(.ofNat (nat_lit 346447340440)),true⟩,⟨(.ofNat (nat_lit 22703394636293)),(.ofNat (nat_lit 22703394668303)),true⟩,⟨(.ofNat (nat_lit 12686284760747)),(.ofNat (nat_lit 12686284792758)),true⟩,⟨(.ofNat (nat_lit 2129782363973)),(.ofNat (nat_lit 2129782395983)),true⟩,⟨(.ofNat (nat_lit 6639044812327)),(.ofNat (nat_lit 6639044844337)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 131439341510713)),(.ofNat (nat_lit 131439341586692)),true⟩,⟨(.ofNat (nat_lit 67439298142065)),(.ofNat (nat_lit 67439298198534)),true⟩,⟨(.ofNat (nat_lit 10893206832430)),(.ofNat (nat_lit 10893206868473)),true⟩,⟨(.ofNat (nat_lit 32425749470394)),(.ofNat (nat_lit 32425749515056)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 262364080086185791688)),(.ofNat (nat_lit 262364080086185794409)),true⟩⟩

theorem page021 : Span 210 220 list021 total021 :=
  ⟨.link (by decide +kernel) Page021.sums210 <|
    .link (by decide +kernel) Page021.sums211 <|
    .link (by decide +kernel) Page021.sums212 <|
    .link (by decide +kernel) Page021.sums213 <|
    .link (by decide +kernel) Page021.sums214 <|
    .link (by decide +kernel) Page021.sums215 <|
    .link (by decide +kernel) Page021.sums216 <|
    .link (by decide +kernel) Page021.sums217 <|
    .link (by decide +kernel) Page021.sums218 <|
    .link (by decide +kernel) Page021.sums219 <| .nil 220,
    by decide +kernel⟩

noncomputable def list025 : List Wide := [Page025.cells250,Page025.cells251,Page025.cells252,Page025.cells253,Page025.cells254,Page025.cells255,Page025.cells256,Page025.cells257,Page025.cells258,Page025.cells259]

noncomputable def total025 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2152705501280)),(.ofNat (nat_lit 2152705533293)),true⟩,⟨(.ofNat (nat_lit 4285956680540)),(.ofNat (nat_lit 4285956712555)),true⟩,⟨(.ofNat (nat_lit 1131987773537825)),(.ofNat (nat_lit 1131987773569841)),true⟩,⟨(.ofNat (nat_lit 435933448104574)),(.ofNat (nat_lit 435933448136587)),true⟩,⟨(.ofNat (nat_lit 96702378140077)),(.ofNat (nat_lit 96702378172089)),true⟩,⟨(.ofNat (nat_lit 180805649299513)),(.ofNat (nat_lit 180805649331525)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6080738814086900)),(.ofNat (nat_lit 6080738817324232)),true⟩,⟨(.ofNat (nat_lit 2377123593937133)),(.ofNat (nat_lit 2377123595580656)),true⟩,⟨(.ofNat (nat_lit 537743251110679)),(.ofNat (nat_lit 537743251577601)),true⟩,⟨(.ofNat (nat_lit 965077147213493)),(.ofNat (nat_lit 965077147943542)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 258825982731)),(.ofNat (nat_lit 258826014741)),true⟩,⟨(.ofNat (nat_lit 485705232530)),(.ofNat (nat_lit 485705264540)),true⟩,⟨(.ofNat (nat_lit 40430521482785)),(.ofNat (nat_lit 40430521514795)),true⟩,⟨(.ofNat (nat_lit 20140382144194)),(.ofNat (nat_lit 20140382176204)),true⟩,⟨(.ofNat (nat_lit 4471075710214)),(.ofNat (nat_lit 4471075742224)),true⟩,⟨(.ofNat (nat_lit 9975698940484)),(.ofNat (nat_lit 9975698972494)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 240667159771772)),(.ofNat (nat_lit 240667159886153)),true⟩,⟨(.ofNat (nat_lit 110306906074420)),(.ofNat (nat_lit 110306906147264)),true⟩,⟨(.ofNat (nat_lit 23782755392265)),(.ofNat (nat_lit 23782755433232)),true⟩,⟨(.ofNat (nat_lit 50108688329727)),(.ofNat (nat_lit 50108688381651)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 235962665215628289334)),(.ofNat (nat_lit 235962665215628292056)),true⟩⟩

theorem page025 : Span 250 260 list025 total025 :=
  ⟨.link (by decide +kernel) Page025.sums250 <|
    .link (by decide +kernel) Page025.sums251 <|
    .link (by decide +kernel) Page025.sums252 <|
    .link (by decide +kernel) Page025.sums253 <|
    .link (by decide +kernel) Page025.sums254 <|
    .link (by decide +kernel) Page025.sums255 <|
    .link (by decide +kernel) Page025.sums256 <|
    .link (by decide +kernel) Page025.sums257 <|
    .link (by decide +kernel) Page025.sums258 <|
    .link (by decide +kernel) Page025.sums259 <| .nil 260,
    by decide +kernel⟩

noncomputable def list029 : List Wide := [Page029.cells290,Page029.cells291,Page029.cells292,Page029.cells293,Page029.cells294,Page029.cells295,Page029.cells296,Page029.cells297,Page029.cells298,Page029.cells299]

noncomputable def total029 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3487734327232)),(.ofNat (nat_lit 3487734359245)),true⟩,⟨(.ofNat (nat_lit 7100260432664)),(.ofNat (nat_lit 7100260464675)),true⟩,⟨(.ofNat (nat_lit 3102257967150460)),(.ofNat (nat_lit 3102257967182472)),true⟩,⟨(.ofNat (nat_lit 1204970164571356)),(.ofNat (nat_lit 1204970164603371)),true⟩,⟨(.ofNat (nat_lit 250312104050040)),(.ofNat (nat_lit 250312104082052)),true⟩,⟨(.ofNat (nat_lit 492292223012569)),(.ofNat (nat_lit 492292223044583)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 21652125179644332)),(.ofNat (nat_lit 21652125192435585)),true⟩,⟨(.ofNat (nat_lit 8393927963049568)),(.ofNat (nat_lit 8393927969008972)),true⟩,⟨(.ofNat (nat_lit 1778679056998193)),(.ofNat (nat_lit 1778679058528962)),true⟩,⟨(.ofNat (nat_lit 3330359945325918)),(.ofNat (nat_lit 3330359947832865)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 974403536319)),(.ofNat (nat_lit 974403568330)),true⟩,⟨(.ofNat (nat_lit 1828261714290)),(.ofNat (nat_lit 1828261746301)),true⟩,⟨(.ofNat (nat_lit 215050288642104)),(.ofNat (nat_lit 215050288674115)),true⟩,⟨(.ofNat (nat_lit 113519005208028)),(.ofNat (nat_lit 113519005240039)),true⟩,⟨(.ofNat (nat_lit 19043662112399)),(.ofNat (nat_lit 19043662144411)),true⟩,⟨(.ofNat (nat_lit 53225192929366)),(.ofNat (nat_lit 53225192961377)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1456442671809942)),(.ofNat (nat_lit 1456442672461495)),true⟩,⟨(.ofNat (nat_lit 713466533858484)),(.ofNat (nat_lit 713466534204660)),true⟩,⟨(.ofNat (nat_lit 112568314493664)),(.ofNat (nat_lit 112568314575475)),true⟩,⟨(.ofNat (nat_lit 308180210451861)),(.ofNat (nat_lit 308180210621911)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 309645598898522266382)),(.ofNat (nat_lit 309645598898522269102)),true⟩⟩

theorem page029 : Span 290 300 list029 total029 :=
  ⟨.link (by decide +kernel) Page029.sums290 <|
    .link (by decide +kernel) Page029.sums291 <|
    .link (by decide +kernel) Page029.sums292 <|
    .link (by decide +kernel) Page029.sums293 <|
    .link (by decide +kernel) Page029.sums294 <|
    .link (by decide +kernel) Page029.sums295 <|
    .link (by decide +kernel) Page029.sums296 <|
    .link (by decide +kernel) Page029.sums297 <|
    .link (by decide +kernel) Page029.sums298 <|
    .link (by decide +kernel) Page029.sums299 <| .nil 300,
    by decide +kernel⟩

noncomputable def list033 : List Wide := [Page033.cells330,Page033.cells331,Page033.cells332,Page033.cells333,Page033.cells334,Page033.cells335,Page033.cells336,Page033.cells337,Page033.cells338,Page033.cells339]

noncomputable def total033 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3325590859364)),(.ofNat (nat_lit 3325590891376)),true⟩,⟨(.ofNat (nat_lit 6648506909647)),(.ofNat (nat_lit 6648506941660)),true⟩,⟨(.ofNat (nat_lit 2284253416043674)),(.ofNat (nat_lit 2284253416075688)),true⟩,⟨(.ofNat (nat_lit 862081744424426)),(.ofNat (nat_lit 862081744456439)),true⟩,⟨(.ofNat (nat_lit 196015493617230)),(.ofNat (nat_lit 196015493649242)),true⟩,⟨(.ofNat (nat_lit 347521387502605)),(.ofNat (nat_lit 347521387534619)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12950867808858163)),(.ofNat (nat_lit 12950867815755035)),true⟩,⟨(.ofNat (nat_lit 4964877384836157)),(.ofNat (nat_lit 4964877388246756)),true⟩,⟨(.ofNat (nat_lit 1143778787048189)),(.ofNat (nat_lit 1143778787994358)),true⟩,⟨(.ofNat (nat_lit 1968034993868921)),(.ofNat (nat_lit 1968034995343288)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 446661237436)),(.ofNat (nat_lit 446661269446)),true⟩,⟨(.ofNat (nat_lit 837237981447)),(.ofNat (nat_lit 837238013457)),true⟩,⟨(.ofNat (nat_lit 85063292394675)),(.ofNat (nat_lit 85063292426688)),true⟩,⟨(.ofNat (nat_lit 39893146393529)),(.ofNat (nat_lit 39893146425540)),true⟩,⟨(.ofNat (nat_lit 9779124222961)),(.ofNat (nat_lit 9779124254972)),true⟩,⟨(.ofNat (nat_lit 18863331271924)),(.ofNat (nat_lit 18863331303934)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 516616176183650)),(.ofNat (nat_lit 516616176392481)),true⟩,⟨(.ofNat (nat_lit 223668442551573)),(.ofNat (nat_lit 223668442665729)),true⟩,⟨(.ofNat (nat_lit 53219193521371)),(.ofNat (nat_lit 53219193573434)),true⟩,⟨(.ofNat (nat_lit 96999354913039)),(.ofNat (nat_lit 96999354983088)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 273740003427832055297)),(.ofNat (nat_lit 273740003427832058017)),true⟩⟩

theorem page033 : Span 330 340 list033 total033 :=
  ⟨.link (by decide +kernel) Page033.sums330 <|
    .link (by decide +kernel) Page033.sums331 <|
    .link (by decide +kernel) Page033.sums332 <|
    .link (by decide +kernel) Page033.sums333 <|
    .link (by decide +kernel) Page033.sums334 <|
    .link (by decide +kernel) Page033.sums335 <|
    .link (by decide +kernel) Page033.sums336 <|
    .link (by decide +kernel) Page033.sums337 <|
    .link (by decide +kernel) Page033.sums338 <|
    .link (by decide +kernel) Page033.sums339 <| .nil 340,
    by decide +kernel⟩

noncomputable def list037 : List Wide := [Page037.cells370,Page037.cells371,Page037.cells372,Page037.cells373,Page037.cells374,Page037.cells375,Page037.cells376,Page037.cells377,Page037.cells378,Page037.cells379]

noncomputable def total037 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6299580338256)),(.ofNat (nat_lit 6299580370271)),true⟩,⟨(.ofNat (nat_lit 12671927565495)),(.ofNat (nat_lit 12671927597511)),true⟩,⟨(.ofNat (nat_lit 5390398718529598)),(.ofNat (nat_lit 5390398718561612)),true⟩,⟨(.ofNat (nat_lit 2051405001726074)),(.ofNat (nat_lit 2051405001758090)),true⟩,⟨(.ofNat (nat_lit 446553899737888)),(.ofNat (nat_lit 446553899769902)),true⟩,⟨(.ofNat (nat_lit 816956628184033)),(.ofNat (nat_lit 816956628216049)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 33055206146526830)),(.ofNat (nat_lit 33055206164881399)),true⟩,⟨(.ofNat (nat_lit 12739261828768843)),(.ofNat (nat_lit 12739261837594076)),true⟩,⟨(.ofNat (nat_lit 2809106660308591)),(.ofNat (nat_lit 2809106662651109)),true⟩,⟨(.ofNat (nat_lit 4997845744302419)),(.ofNat (nat_lit 4997845748034981)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 581568009602)),(.ofNat (nat_lit 581568041613)),true⟩,⟨(.ofNat (nat_lit 1090972878395)),(.ofNat (nat_lit 1090972910406)),true⟩,⟨(.ofNat (nat_lit 129725966138363)),(.ofNat (nat_lit 129725966170374)),true⟩,⟨(.ofNat (nat_lit 65306625661349)),(.ofNat (nat_lit 65306625693360)),true⟩,⟨(.ofNat (nat_lit 13414259456677)),(.ofNat (nat_lit 13414259488688)),true⟩,⟨(.ofNat (nat_lit 30296542675738)),(.ofNat (nat_lit 30296542707748)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 846345250046815)),(.ofNat (nat_lit 846345250405188)),true⟩,⟨(.ofNat (nat_lit 396985277813403)),(.ofNat (nat_lit 396985278006895)),true⟩,⟨(.ofNat (nat_lit 77744103176838)),(.ofNat (nat_lit 77744103241209)),true⟩,⟨(.ofNat (nat_lit 170203626595971)),(.ofNat (nat_lit 170203626700108)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 534058554607635752438)),(.ofNat (nat_lit 534058554607635755160)),true⟩⟩

theorem page037 : Span 370 380 list037 total037 :=
  ⟨.link (by decide +kernel) Page037.sums370 <|
    .link (by decide +kernel) Page037.sums371 <|
    .link (by decide +kernel) Page037.sums372 <|
    .link (by decide +kernel) Page037.sums373 <|
    .link (by decide +kernel) Page037.sums374 <|
    .link (by decide +kernel) Page037.sums375 <|
    .link (by decide +kernel) Page037.sums376 <|
    .link (by decide +kernel) Page037.sums377 <|
    .link (by decide +kernel) Page037.sums378 <|
    .link (by decide +kernel) Page037.sums379 <| .nil 380,
    by decide +kernel⟩

noncomputable def list041 : List Wide := [Page041.cells410,Page041.cells411,Page041.cells412,Page041.cells413,Page041.cells414,Page041.cells415,Page041.cells416,Page041.cells417,Page041.cells418,Page041.cells419]

noncomputable def total041 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2628625684700)),(.ofNat (nat_lit 2628625716713)),true⟩,⟨(.ofNat (nat_lit 5241002765771)),(.ofNat (nat_lit 5241002797783)),true⟩,⟨(.ofNat (nat_lit 1684396858862984)),(.ofNat (nat_lit 1684396858894995)),true⟩,⟨(.ofNat (nat_lit 628357563757941)),(.ofNat (nat_lit 628357563789953)),true⟩,⟨(.ofNat (nat_lit 142942053760827)),(.ofNat (nat_lit 142942053792842)),true⟩,⟨(.ofNat (nat_lit 252938470088699)),(.ofNat (nat_lit 252938470120712)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9085270715808937)),(.ofNat (nat_lit 9085270720660689)),true⟩,⟨(.ofNat (nat_lit 3462717434038624)),(.ofNat (nat_lit 3462717436460354)),true⟩,⟨(.ofNat (nat_lit 799252318587675)),(.ofNat (nat_lit 799252319270205)),true⟩,⟨(.ofNat (nat_lit 1375336981243698)),(.ofNat (nat_lit 1375336982299893)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 160143121446)),(.ofNat (nat_lit 160143153456)),true⟩,⟨(.ofNat (nat_lit 300579250973)),(.ofNat (nat_lit 300579282983)),true⟩,⟨(.ofNat (nat_lit 30948937025831)),(.ofNat (nat_lit 30948937057842)),true⟩,⟨(.ofNat (nat_lit 14436253556819)),(.ofNat (nat_lit 14436253588829)),true⟩,⟨(.ofNat (nat_lit 3481158915701)),(.ofNat (nat_lit 3481158947711)),true⟩,⟨(.ofNat (nat_lit 6928043066770)),(.ofNat (nat_lit 6928043098780)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 191628856776881)),(.ofNat (nat_lit 191628856877606)),true⟩,⟨(.ofNat (nat_lit 82732874065655)),(.ofNat (nat_lit 82732874129399)),true⟩,⟨(.ofNat (nat_lit 19350112430742)),(.ofNat (nat_lit 19350112470377)),true⟩,⟨(.ofNat (nat_lit 36490120494421)),(.ofNat (nat_lit 36490120541324)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 338750641339271639047)),(.ofNat (nat_lit 338750641339271641768)),true⟩⟩

theorem page041 : Span 410 420 list041 total041 :=
  ⟨.link (by decide +kernel) Page041.sums410 <|
    .link (by decide +kernel) Page041.sums411 <|
    .link (by decide +kernel) Page041.sums412 <|
    .link (by decide +kernel) Page041.sums413 <|
    .link (by decide +kernel) Page041.sums414 <|
    .link (by decide +kernel) Page041.sums415 <|
    .link (by decide +kernel) Page041.sums416 <|
    .link (by decide +kernel) Page041.sums417 <|
    .link (by decide +kernel) Page041.sums418 <|
    .link (by decide +kernel) Page041.sums419 <| .nil 420,
    by decide +kernel⟩

noncomputable def list045 : List Wide := [Page045.cells450,Page045.cells451,Page045.cells452,Page045.cells453,Page045.cells454,Page045.cells455,Page045.cells456,Page045.cells457,Page045.cells458,Page045.cells459]

noncomputable def total045 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3401126948001)),(.ofNat (nat_lit 3401126980015)),true⟩,⟨(.ofNat (nat_lit 6878055024295)),(.ofNat (nat_lit 6878055056310)),true⟩,⟨(.ofNat (nat_lit 3279226513133778)),(.ofNat (nat_lit 3279226513165794)),true⟩,⟨(.ofNat (nat_lit 1218668182597546)),(.ofNat (nat_lit 1218668182629560)),true⟩,⟨(.ofNat (nat_lit 272945438358566)),(.ofNat (nat_lit 272945438390580)),true⟩,⟨(.ofNat (nat_lit 481551997949704)),(.ofNat (nat_lit 481551997981715)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22292531949052195)),(.ofNat (nat_lit 22292531962199510)),true⟩,⟨(.ofNat (nat_lit 8368329366415450)),(.ofNat (nat_lit 8368329372472961)),true⟩,⟨(.ofNat (nat_lit 1882099819789323)),(.ofNat (nat_lit 1882099821387355)),true⟩,⟨(.ofNat (nat_lit 3242796752374958)),(.ofNat (nat_lit 3242796754899776)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 656391049614)),(.ofNat (nat_lit 656391081625)),true⟩,⟨(.ofNat (nat_lit 1231421700397)),(.ofNat (nat_lit 1231421732407)),true⟩,⟨(.ofNat (nat_lit 173926119083709)),(.ofNat (nat_lit 173926119115719)),true⟩,⟨(.ofNat (nat_lit 83206360108967)),(.ofNat (nat_lit 83206360140977)),true⟩,⟨(.ofNat (nat_lit 18234489149754)),(.ofNat (nat_lit 18234489181766)),true⟩,⟨(.ofNat (nat_lit 37433619114885)),(.ofNat (nat_lit 37433619146896)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1200603702472780)),(.ofNat (nat_lit 1200603703024254)),true⟩,⟨(.ofNat (nat_lit 532757831130761)),(.ofNat (nat_lit 532757831401630)),true⟩,⟨(.ofNat (nat_lit 111860380752751)),(.ofNat (nat_lit 111860380835221)),true⟩,⟨(.ofNat (nat_lit 220144711664817)),(.ofNat (nat_lit 220144711797066)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 382805875900556633623)),(.ofNat (nat_lit 382805875900556636343)),true⟩⟩

theorem page045 : Span 450 460 list045 total045 :=
  ⟨.link (by decide +kernel) Page045.sums450 <|
    .link (by decide +kernel) Page045.sums451 <|
    .link (by decide +kernel) Page045.sums452 <|
    .link (by decide +kernel) Page045.sums453 <|
    .link (by decide +kernel) Page045.sums454 <|
    .link (by decide +kernel) Page045.sums455 <|
    .link (by decide +kernel) Page045.sums456 <|
    .link (by decide +kernel) Page045.sums457 <|
    .link (by decide +kernel) Page045.sums458 <|
    .link (by decide +kernel) Page045.sums459 <| .nil 460,
    by decide +kernel⟩

noncomputable def list049 : List Wide := [Page049.cells490,Page049.cells491,Page049.cells492,Page049.cells493,Page049.cells494,Page049.cells495,Page049.cells496,Page049.cells497,Page049.cells498,Page049.cells499]

noncomputable def total049 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3757023553459)),(.ofNat (nat_lit 3757023585470)),true⟩,⟨(.ofNat (nat_lit 7894640334213)),(.ofNat (nat_lit 7894640366227)),true⟩,⟨(.ofNat (nat_lit 7107611269733501)),(.ofNat (nat_lit 7107611269765512)),true⟩,⟨(.ofNat (nat_lit 2646716716436109)),(.ofNat (nat_lit 2646716716468121)),true⟩,⟨(.ofNat (nat_lit 574097813039826)),(.ofNat (nat_lit 574097813071836)),true⟩,⟨(.ofNat (nat_lit 1030647694685248)),(.ofNat (nat_lit 1030647694717260)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 62200625516526180)),(.ofNat (nat_lit 62200625557147929)),true⟩,⟨(.ofNat (nat_lit 23073334129820237)),(.ofNat (nat_lit 23073334147375737)),true⟩,⟨(.ofNat (nat_lit 5040818337824246)),(.ofNat (nat_lit 5040818342209970)),true⟩,⟨(.ofNat (nat_lit 8766184028060659)),(.ofNat (nat_lit 8766184035114655)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1927119747592)),(.ofNat (nat_lit 1927119779604)),true⟩,⟨(.ofNat (nat_lit 3617705192822)),(.ofNat (nat_lit 3617705224835)),true⟩,⟨(.ofNat (nat_lit 650383372408528)),(.ofNat (nat_lit 650383372440538)),true⟩,⟨(.ofNat (nat_lit 299167549046348)),(.ofNat (nat_lit 299167549078360)),true⟩,⟨(.ofNat (nat_lit 63438290274972)),(.ofNat (nat_lit 63438290306985)),true⟩,⟨(.ofNat (nat_lit 125580141010981)),(.ofNat (nat_lit 125580141042996)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4735141328235334)),(.ofNat (nat_lit 4735141331029628)),true⟩,⟨(.ofNat (nat_lit 2021550775531482)),(.ofNat (nat_lit 2021550776757573)),true⟩,⟨(.ofNat (nat_lit 405146085212792)),(.ofNat (nat_lit 405146085482633)),true⟩,⟨(.ofNat (nat_lit 776041213324385)),(.ofNat (nat_lit 776041213811999)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 237078921972226295431)),(.ofNat (nat_lit 237078921972226298151)),true⟩⟩

theorem page049 : Span 490 500 list049 total049 :=
  ⟨.link (by decide +kernel) Page049.sums490 <|
    .link (by decide +kernel) Page049.sums491 <|
    .link (by decide +kernel) Page049.sums492 <|
    .link (by decide +kernel) Page049.sums493 <|
    .link (by decide +kernel) Page049.sums494 <|
    .link (by decide +kernel) Page049.sums495 <|
    .link (by decide +kernel) Page049.sums496 <|
    .link (by decide +kernel) Page049.sums497 <|
    .link (by decide +kernel) Page049.sums498 <|
    .link (by decide +kernel) Page049.sums499 <| .nil 500,
    by decide +kernel⟩

noncomputable def list053 : List Wide := [Page053.cells530,Page053.cells531,Page053.cells532,Page053.cells533,Page053.cells534,Page053.cells535,Page053.cells536,Page053.cells537,Page053.cells538,Page053.cells539]

noncomputable def total053 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3751093541450)),(.ofNat (nat_lit 3751093573461)),true⟩,⟨(.ofNat (nat_lit 8068153122444)),(.ofNat (nat_lit 8068153154454)),true⟩,⟨(.ofNat (nat_lit 11600283650785563)),(.ofNat (nat_lit 11600283650817574)),true⟩,⟨(.ofNat (nat_lit 4247439973948534)),(.ofNat (nat_lit 4247439973980545)),true⟩,⟨(.ofNat (nat_lit 912279436253345)),(.ofNat (nat_lit 912279436285356)),true⟩,⟨(.ofNat (nat_lit 1617580267709621)),(.ofNat (nat_lit 1617580267741633)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 114178638522398727)),(.ofNat (nat_lit 114178638602441765)),true⟩,⟨(.ofNat (nat_lit 41669933634109335)),(.ofNat (nat_lit 41669933667429536)),true⟩,⟨(.ofNat (nat_lit 9005609274640871)),(.ofNat (nat_lit 9005609282744853)),true⟩,⟨(.ofNat (nat_lit 15557274324677547)),(.ofNat (nat_lit 15557274337758598)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2858522298729)),(.ofNat (nat_lit 2858522330742)),true⟩,⟨(.ofNat (nat_lit 5364153417234)),(.ofNat (nat_lit 5364153449246)),true⟩,⟨(.ofNat (nat_lit 1392066930602733)),(.ofNat (nat_lit 1392066930634745)),true⟩,⟨(.ofNat (nat_lit 575616842965301)),(.ofNat (nat_lit 575616842997314)),true⟩,⟨(.ofNat (nat_lit 116742122581023)),(.ofNat (nat_lit 116742122613037)),true⟩,⟨(.ofNat (nat_lit 217990447057266)),(.ofNat (nat_lit 217990447089277)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10840647132287091)),(.ofNat (nat_lit 10840647141323202)),true⟩,⟨(.ofNat (nat_lit 4155899611165523)),(.ofNat (nat_lit 4155899614591035)),true⟩,⟨(.ofNat (nat_lit 768890513885929)),(.ofNat (nat_lit 768890514524410)),true⟩,⟨(.ofNat (nat_lit 1428254428596962)),(.ofNat (nat_lit 1428254429759289)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 173831618085934417516)),(.ofNat (nat_lit 173831618085934420237)),true⟩⟩

theorem page053 : Span 530 540 list053 total053 :=
  ⟨.link (by decide +kernel) Page053.sums530 <|
    .link (by decide +kernel) Page053.sums531 <|
    .link (by decide +kernel) Page053.sums532 <|
    .link (by decide +kernel) Page053.sums533 <|
    .link (by decide +kernel) Page053.sums534 <|
    .link (by decide +kernel) Page053.sums535 <|
    .link (by decide +kernel) Page053.sums536 <|
    .link (by decide +kernel) Page053.sums537 <|
    .link (by decide +kernel) Page053.sums538 <|
    .link (by decide +kernel) Page053.sums539 <| .nil 540,
    by decide +kernel⟩

noncomputable def list057 : List Wide := [Page057.cells570,Page057.cells571,Page057.cells572,Page057.cells573,Page057.cells574,Page057.cells575,Page057.cells576,Page057.cells577,Page057.cells578,Page057.cells579]

noncomputable def total057 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1599206507180)),(.ofNat (nat_lit 1599206539191)),true⟩,⟨(.ofNat (nat_lit 3329110400994)),(.ofNat (nat_lit 3329110433004)),true⟩,⟨(.ofNat (nat_lit 2353843085756409)),(.ofNat (nat_lit 2353843085788426)),true⟩,⟨(.ofNat (nat_lit 854782373538124)),(.ofNat (nat_lit 854782373570136)),true⟩,⟨(.ofNat (nat_lit 189618758221653)),(.ofNat (nat_lit 189618758253663)),true⟩,⟨(.ofNat (nat_lit 330496547378114)),(.ofNat (nat_lit 330496547410126)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 16934517284954647)),(.ofNat (nat_lit 16934517295561599)),true⟩,⟨(.ofNat (nat_lit 6229446729388022)),(.ofNat (nat_lit 6229446734140976)),true⟩,⟨(.ofNat (nat_lit 1391086332049807)),(.ofNat (nat_lit 1391086333300094)),true⟩,⟨(.ofNat (nat_lit 2375625903860883)),(.ofNat (nat_lit 2375625905821991)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 746475792788)),(.ofNat (nat_lit 746475824798)),true⟩,⟨(.ofNat (nat_lit 1401655571291)),(.ofNat (nat_lit 1401655603302)),true⟩,⟨(.ofNat (nat_lit 198944589801023)),(.ofNat (nat_lit 198944589833034)),true⟩,⟨(.ofNat (nat_lit 77853361022634)),(.ofNat (nat_lit 77853361054645)),true⟩,⟨(.ofNat (nat_lit 19390915973883)),(.ofNat (nat_lit 19390916005894)),true⟩,⟨(.ofNat (nat_lit 33866390080095)),(.ofNat (nat_lit 33866390112106)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1274275020014039)),(.ofNat (nat_lit 1274275020993196)),true⟩,⟨(.ofNat (nat_lit 454616855216750)),(.ofNat (nat_lit 454616855576387)),true⟩,⟨(.ofNat (nat_lit 107069134314799)),(.ofNat (nat_lit 107069134423726)),true⟩,⟨(.ofNat (nat_lit 178814595626385)),(.ofNat (nat_lit 178814595788775)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 142878776906041155819)),(.ofNat (nat_lit 142878776906041158540)),true⟩⟩

theorem page057 : Span 570 580 list057 total057 :=
  ⟨.link (by decide +kernel) Page057.sums570 <|
    .link (by decide +kernel) Page057.sums571 <|
    .link (by decide +kernel) Page057.sums572 <|
    .link (by decide +kernel) Page057.sums573 <|
    .link (by decide +kernel) Page057.sums574 <|
    .link (by decide +kernel) Page057.sums575 <|
    .link (by decide +kernel) Page057.sums576 <|
    .link (by decide +kernel) Page057.sums577 <|
    .link (by decide +kernel) Page057.sums578 <|
    .link (by decide +kernel) Page057.sums579 <| .nil 580,
    by decide +kernel⟩

noncomputable def list061 : List Wide := [Page061.cells610,Page061.cells611,Page061.cells612,Page061.cells613,Page061.cells614,Page061.cells615,Page061.cells616,Page061.cells617,Page061.cells618,Page061.cells619]

noncomputable def total061 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2289742311273)),(.ofNat (nat_lit 2289742343283)),true⟩,⟨(.ofNat (nat_lit 4847922924336)),(.ofNat (nat_lit 4847922956348)),true⟩,⟨(.ofNat (nat_lit 5331051128976091)),(.ofNat (nat_lit 5331051129008101)),true⟩,⟨(.ofNat (nat_lit 1921389730242505)),(.ofNat (nat_lit 1921389730274518)),true⟩,⟨(.ofNat (nat_lit 425932575494827)),(.ofNat (nat_lit 425932575526839)),true⟩,⟨(.ofNat (nat_lit 730604263127995)),(.ofNat (nat_lit 730604263160006)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 45161985749758815)),(.ofNat (nat_lit 45161985779676245)),true⟩,⟨(.ofNat (nat_lit 16407634558426249)),(.ofNat (nat_lit 16407634571219615)),true⟩,⟨(.ofNat (nat_lit 3641804719525100)),(.ofNat (nat_lit 3641804722770031)),true⟩,⟨(.ofNat (nat_lit 6154310084916960)),(.ofNat (nat_lit 6154310090038940)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1523859014506)),(.ofNat (nat_lit 1523859046519)),true⟩,⟨(.ofNat (nat_lit 2860267163521)),(.ofNat (nat_lit 2860267195533)),true⟩,⟨(.ofNat (nat_lit 567901712453672)),(.ofNat (nat_lit 567901712485683)),true⟩,⟨(.ofNat (nat_lit 212279903803938)),(.ofNat (nat_lit 212279903835949)),true⟩,⟨(.ofNat (nat_lit 53613884192399)),(.ofNat (nat_lit 53613884224411)),true⟩,⟨(.ofNat (nat_lit 85987505905740)),(.ofNat (nat_lit 85987505937753)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3986409380006981)),(.ofNat (nat_lit 3986409383421122)),true⟩,⟨(.ofNat (nat_lit 1361253421748432)),(.ofNat (nat_lit 1361253422891056)),true⟩,⟨(.ofNat (nat_lit 322200125786604)),(.ofNat (nat_lit 322200126077510)),true⟩,⟨(.ofNat (nat_lit 498072350983092)),(.ofNat (nat_lit 498072351415748)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 148548551161253788714)),(.ofNat (nat_lit 148548551161253791435)),true⟩⟩

theorem page061 : Span 610 620 list061 total061 :=
  ⟨.link (by decide +kernel) Page061.sums610 <|
    .link (by decide +kernel) Page061.sums611 <|
    .link (by decide +kernel) Page061.sums612 <|
    .link (by decide +kernel) Page061.sums613 <|
    .link (by decide +kernel) Page061.sums614 <|
    .link (by decide +kernel) Page061.sums615 <|
    .link (by decide +kernel) Page061.sums616 <|
    .link (by decide +kernel) Page061.sums617 <|
    .link (by decide +kernel) Page061.sums618 <|
    .link (by decide +kernel) Page061.sums619 <| .nil 620,
    by decide +kernel⟩

noncomputable def list065 : List Wide := [Page065.cells650,Page065.cells651,Page065.cells652,Page065.cells653,Page065.cells654,Page065.cells655,Page065.cells656,Page065.cells657,Page065.cells658,Page065.cells659]

noncomputable def total065 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2664666551596)),(.ofNat (nat_lit 2664666583607)),true⟩,⟨(.ofNat (nat_lit 5706746065528)),(.ofNat (nat_lit 5706746097539)),true⟩,⟨(.ofNat (nat_lit 7622747521384967)),(.ofNat (nat_lit 7622747521416978)),true⟩,⟨(.ofNat (nat_lit 2731490957699438)),(.ofNat (nat_lit 2731490957731449)),true⟩,⟨(.ofNat (nat_lit 602663823287800)),(.ofNat (nat_lit 602663823319813)),true⟩,⟨(.ofNat (nat_lit 1027895562642061)),(.ofNat (nat_lit 1027895562674072)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 66250744884667636)),(.ofNat (nat_lit 66250744929255948)),true⟩,⟨(.ofNat (nat_lit 23937676417684918)),(.ofNat (nat_lit 23937676436502995)),true⟩,⟨(.ofNat (nat_lit 5285030110149447)),(.ofNat (nat_lit 5285030114875698)),true⟩,⟨(.ofNat (nat_lit 8909249779777544)),(.ofNat (nat_lit 8909249787233069)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2024102796610)),(.ofNat (nat_lit 2024102828621)),true⟩,⟨(.ofNat (nat_lit 3798109411457)),(.ofNat (nat_lit 3798109443469)),true⟩,⟨(.ofNat (nat_lit 927192577510303)),(.ofNat (nat_lit 927192577542318)),true⟩,⟨(.ofNat (nat_lit 314876386332956)),(.ofNat (nat_lit 314876386364968)),true⟩,⟨(.ofNat (nat_lit 80572528319929)),(.ofNat (nat_lit 80572528351939)),true⟩,⟨(.ofNat (nat_lit 116964399138314)),(.ofNat (nat_lit 116964399170324)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6516483018578519)),(.ofNat (nat_lit 6516483024323905)),true⟩,⟨(.ofNat (nat_lit 2013023802283845)),(.ofNat (nat_lit 2013023803977071)),true⟩,⟨(.ofNat (nat_lit 472924896931987)),(.ofNat (nat_lit 472924897338903)),true⟩,⟨(.ofNat (nat_lit 667757232745587)),(.ofNat (nat_lit 667757233306356)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 139619957055031296947)),(.ofNat (nat_lit 139619957055031299668)),true⟩⟩

theorem page065 : Span 650 660 list065 total065 :=
  ⟨.link (by decide +kernel) Page065.sums650 <|
    .link (by decide +kernel) Page065.sums651 <|
    .link (by decide +kernel) Page065.sums652 <|
    .link (by decide +kernel) Page065.sums653 <|
    .link (by decide +kernel) Page065.sums654 <|
    .link (by decide +kernel) Page065.sums655 <|
    .link (by decide +kernel) Page065.sums656 <|
    .link (by decide +kernel) Page065.sums657 <|
    .link (by decide +kernel) Page065.sums658 <|
    .link (by decide +kernel) Page065.sums659 <| .nil 660,
    by decide +kernel⟩

noncomputable def list069 : List Wide := [Page069.cells690,Page069.cells691,Page069.cells692,Page069.cells693,Page069.cells694,Page069.cells695,Page069.cells696,Page069.cells697,Page069.cells698,Page069.cells699]

noncomputable def total069 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 324920157357)),(.ofNat (nat_lit 324920189367)),true⟩,⟨(.ofNat (nat_lit 709343876767)),(.ofNat (nat_lit 709343908778)),true⟩,⟨(.ofNat (nat_lit 278138452879933)),(.ofNat (nat_lit 278138452911946)),true⟩,⟨(.ofNat (nat_lit 108613393415866)),(.ofNat (nat_lit 108613393447877)),true⟩,⟨(.ofNat (nat_lit 23274611546510)),(.ofNat (nat_lit 23274611578524)),true⟩,⟨(.ofNat (nat_lit 45779801280076)),(.ofNat (nat_lit 45779801312091)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1689071132665337)),(.ofNat (nat_lit 1689071133580434)),true⟩,⟨(.ofNat (nat_lit 664414388878132)),(.ofNat (nat_lit 664414389345420)),true⟩,⟨(.ofNat (nat_lit 145592288903840)),(.ofNat (nat_lit 145592289050630)),true⟩,⟨(.ofNat (nat_lit 272391050327643)),(.ofNat (nat_lit 272391050547684)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7468808564)),(.ofNat (nat_lit 7468840574)),true⟩,⟨(.ofNat (nat_lit 15707541989)),(.ofNat (nat_lit 15707574000)),true⟩,⟨(.ofNat (nat_lit 2157104261133)),(.ofNat (nat_lit 2157104293143)),true⟩,⟨(.ofNat (nat_lit 1126133981709)),(.ofNat (nat_lit 1126134013719)),true⟩,⟨(.ofNat (nat_lit 232474578465)),(.ofNat (nat_lit 232474610475)),true⟩,⟨(.ofNat (nat_lit 580181793872)),(.ofNat (nat_lit 580181825882)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 14590896231109)),(.ofNat (nat_lit 14590896268176)),true⟩,⟨(.ofNat (nat_lit 7052580508307)),(.ofNat (nat_lit 7052580542935)),true⟩,⟨(.ofNat (nat_lit 1430558988689)),(.ofNat (nat_lit 1430559021238)),true⟩,⟨(.ofNat (nat_lit 3365341411523)),(.ofNat (nat_lit 3365341444862)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 234752489100241289089)),(.ofNat (nat_lit 234752489100241291809)),true⟩⟩

theorem page069 : Span 690 700 list069 total069 :=
  ⟨.link (by decide +kernel) Page069.sums690 <|
    .link (by decide +kernel) Page069.sums691 <|
    .link (by decide +kernel) Page069.sums692 <|
    .link (by decide +kernel) Page069.sums693 <|
    .link (by decide +kernel) Page069.sums694 <|
    .link (by decide +kernel) Page069.sums695 <|
    .link (by decide +kernel) Page069.sums696 <|
    .link (by decide +kernel) Page069.sums697 <|
    .link (by decide +kernel) Page069.sums698 <|
    .link (by decide +kernel) Page069.sums699 <| .nil 700,
    by decide +kernel⟩

noncomputable def list073 : List Wide := [Page073.cells730,Page073.cells731,Page073.cells732,Page073.cells733,Page073.cells734,Page073.cells735,Page073.cells736,Page073.cells737,Page073.cells738,Page073.cells739]

noncomputable def total073 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 278742424589)),(.ofNat (nat_lit 278742456601)),true⟩,⟨(.ofNat (nat_lit 612345225933)),(.ofNat (nat_lit 612345257944)),true⟩,⟨(.ofNat (nat_lit 314363808488426)),(.ofNat (nat_lit 314363808520437)),true⟩,⟨(.ofNat (nat_lit 120034276705325)),(.ofNat (nat_lit 120034276737339)),true⟩,⟨(.ofNat (nat_lit 26115273810771)),(.ofNat (nat_lit 26115273842784)),true⟩,⟨(.ofNat (nat_lit 49405852131063)),(.ofNat (nat_lit 49405852163074)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2184375821614915)),(.ofNat (nat_lit 2184375822876812)),true⟩,⟨(.ofNat (nat_lit 836728453265271)),(.ofNat (nat_lit 836728453871636)),true⟩,⟨(.ofNat (nat_lit 184284979152831)),(.ofNat (nat_lit 184284979332979)),true⟩,⟨(.ofNat (nat_lit 334281232318812)),(.ofNat (nat_lit 334281232592666)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16219727717)),(.ofNat (nat_lit 16219759727)),true⟩,⟨(.ofNat (nat_lit 33517840642)),(.ofNat (nat_lit 33517872652)),true⟩,⟨(.ofNat (nat_lit 7628412194540)),(.ofNat (nat_lit 7628412226550)),true⟩,⟨(.ofNat (nat_lit 4068392618632)),(.ofNat (nat_lit 4068392650642)),true⟩,⟨(.ofNat (nat_lit 685379893860)),(.ofNat (nat_lit 685379925870)),true⟩,⟨(.ofNat (nat_lit 1965092435153)),(.ofNat (nat_lit 1965092467163)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 60321556491573)),(.ofNat (nat_lit 60321556552158)),true⟩,⟨(.ofNat (nat_lit 30308169264214)),(.ofNat (nat_lit 30308169311201)),true⟩,⟨(.ofNat (nat_lit 4836808908071)),(.ofNat (nat_lit 4836808942426)),true⟩,⟨(.ofNat (nat_lit 13706833381416)),(.ofNat (nat_lit 13706833420318)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 213951141674763398591)),(.ofNat (nat_lit 213951141674763401311)),true⟩⟩

theorem page073 : Span 730 740 list073 total073 :=
  ⟨.link (by decide +kernel) Page073.sums730 <|
    .link (by decide +kernel) Page073.sums731 <|
    .link (by decide +kernel) Page073.sums732 <|
    .link (by decide +kernel) Page073.sums733 <|
    .link (by decide +kernel) Page073.sums734 <|
    .link (by decide +kernel) Page073.sums735 <|
    .link (by decide +kernel) Page073.sums736 <|
    .link (by decide +kernel) Page073.sums737 <|
    .link (by decide +kernel) Page073.sums738 <|
    .link (by decide +kernel) Page073.sums739 <| .nil 740,
    by decide +kernel⟩

noncomputable def list077 : List Wide := [Page077.cells770,Page077.cells771,Page077.cells772,Page077.cells773,Page077.cells774,Page077.cells775,Page077.cells776,Page077.cells777,Page077.cells778,Page077.cells779]

noncomputable def total077 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 485031559371)),(.ofNat (nat_lit 485031591385)),true⟩,⟨(.ofNat (nat_lit 1071598791936)),(.ofNat (nat_lit 1071598823950)),true⟩,⟨(.ofNat (nat_lit 641824115437905)),(.ofNat (nat_lit 641824115469918)),true⟩,⟨(.ofNat (nat_lit 248051571058113)),(.ofNat (nat_lit 248051571090127)),true⟩,⟨(.ofNat (nat_lit 52666597200847)),(.ofNat (nat_lit 52666597232862)),true⟩,⟨(.ofNat (nat_lit 101968195591959)),(.ofNat (nat_lit 101968195623973)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4610841665154120)),(.ofNat (nat_lit 4610841667803991)),true⟩,⟨(.ofNat (nat_lit 1779591673450848)),(.ofNat (nat_lit 1779591674700548)),true⟩,⟨(.ofNat (nat_lit 384814642642826)),(.ofNat (nat_lit 384814642986002)),true⟩,⟨(.ofNat (nat_lit 710056616734241)),(.ofNat (nat_lit 710056617277040)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 33473812979)),(.ofNat (nat_lit 33473844990)),true⟩,⟨(.ofNat (nat_lit 68982685162)),(.ofNat (nat_lit 68982717173)),true⟩,⟨(.ofNat (nat_lit 14576536149219)),(.ofNat (nat_lit 14576536181230)),true⟩,⟨(.ofNat (nat_lit 7646334276867)),(.ofNat (nat_lit 7646334308878)),true⟩,⟨(.ofNat (nat_lit 1422776677630)),(.ofNat (nat_lit 1422776709641)),true⟩,⟨(.ofNat (nat_lit 3684115421722)),(.ofNat (nat_lit 3684115453732)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 112147955387124)),(.ofNat (nat_lit 112147955469936)),true⟩,⟨(.ofNat (nat_lit 55041746111068)),(.ofNat (nat_lit 55041746169040)),true⟩,⟨(.ofNat (nat_lit 9911192307037)),(.ofNat (nat_lit 9911192343718)),true⟩,⟨(.ofNat (nat_lit 24758501954188)),(.ofNat (nat_lit 24758501998101)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 299271133312182523586)),(.ofNat (nat_lit 299271133312182526307)),true⟩⟩

theorem page077 : Span 770 780 list077 total077 :=
  ⟨.link (by decide +kernel) Page077.sums770 <|
    .link (by decide +kernel) Page077.sums771 <|
    .link (by decide +kernel) Page077.sums772 <|
    .link (by decide +kernel) Page077.sums773 <|
    .link (by decide +kernel) Page077.sums774 <|
    .link (by decide +kernel) Page077.sums775 <|
    .link (by decide +kernel) Page077.sums776 <|
    .link (by decide +kernel) Page077.sums777 <|
    .link (by decide +kernel) Page077.sums778 <|
    .link (by decide +kernel) Page077.sums779 <| .nil 780,
    by decide +kernel⟩

noncomputable def list081 : List Wide := [Page081.cells810,Page081.cells811,Page081.cells812,Page081.cells813,Page081.cells814,Page081.cells815,Page081.cells816,Page081.cells817,Page081.cells818,Page081.cells819]

noncomputable def total081 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 466984731061)),(.ofNat (nat_lit 466984763075)),true⟩,⟨(.ofNat (nat_lit 1016090919009)),(.ofNat (nat_lit 1016090951024)),true⟩,⟨(.ofNat (nat_lit 419430540913276)),(.ofNat (nat_lit 419430540945289)),true⟩,⟨(.ofNat (nat_lit 165037886040921)),(.ofNat (nat_lit 165037886072935)),true⟩,⟨(.ofNat (nat_lit 34287101861830)),(.ofNat (nat_lit 34287101893845)),true⟩,⟨(.ofNat (nat_lit 68622877894471)),(.ofNat (nat_lit 68622877926486)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2407599023868726)),(.ofNat (nat_lit 2407599025138958)),true⟩,⟨(.ofNat (nat_lit 960418551293780)),(.ofNat (nat_lit 960418551947615)),true⟩,⟨(.ofNat (nat_lit 204025448117318)),(.ofNat (nat_lit 204025448312996)),true⟩,⟨(.ofNat (nat_lit 391804436796874)),(.ofNat (nat_lit 391804437097541)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2333292191)),(.ofNat (nat_lit 2333324201)),true⟩,⟨(.ofNat (nat_lit 4962247183)),(.ofNat (nat_lit 4962279193)),true⟩,⟨(.ofNat (nat_lit 803872439594)),(.ofNat (nat_lit 803872471604)),true⟩,⟨(.ofNat (nat_lit 432779450120)),(.ofNat (nat_lit 432779482130)),true⟩,⟨(.ofNat (nat_lit 78872133657)),(.ofNat (nat_lit 78872165667)),true⟩,⟨(.ofNat (nat_lit 216329358259)),(.ofNat (nat_lit 216329390269)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5514006771223)),(.ofNat (nat_lit 5514006805120)),true⟩,⟨(.ofNat (nat_lit 2782384924222)),(.ofNat (nat_lit 2782384957247)),true⟩,⟨(.ofNat (nat_lit 488729436152)),(.ofNat (nat_lit 488729468345)),true⟩,⟨(.ofNat (nat_lit 1301107361740)),(.ofNat (nat_lit 1301107394254)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 368069265618028688560)),(.ofNat (nat_lit 368069265618028691280)),true⟩⟩

theorem page081 : Span 810 820 list081 total081 :=
  ⟨.link (by decide +kernel) Page081.sums810 <|
    .link (by decide +kernel) Page081.sums811 <|
    .link (by decide +kernel) Page081.sums812 <|
    .link (by decide +kernel) Page081.sums813 <|
    .link (by decide +kernel) Page081.sums814 <|
    .link (by decide +kernel) Page081.sums815 <|
    .link (by decide +kernel) Page081.sums816 <|
    .link (by decide +kernel) Page081.sums817 <|
    .link (by decide +kernel) Page081.sums818 <|
    .link (by decide +kernel) Page081.sums819 <| .nil 820,
    by decide +kernel⟩

noncomputable def list085 : List Wide := [Page085.cells850,Page085.cells851,Page085.cells852,Page085.cells853,Page085.cells854,Page085.cells855,Page085.cells856,Page085.cells857,Page085.cells858,Page085.cells859]

noncomputable def total085 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 301624613617)),(.ofNat (nat_lit 301624645627)),true⟩,⟨(.ofNat (nat_lit 661912415697)),(.ofNat (nat_lit 661912447709)),true⟩,⟨(.ofNat (nat_lit 335621236456084)),(.ofNat (nat_lit 335621236488095)),true⟩,⟨(.ofNat (nat_lit 127427980389810)),(.ofNat (nat_lit 127427980421822)),true⟩,⟨(.ofNat (nat_lit 28183844284678)),(.ofNat (nat_lit 28183844316691)),true⟩,⟨(.ofNat (nat_lit 52256393220067)),(.ofNat (nat_lit 52256393252080)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2178333454081063)),(.ofNat (nat_lit 2178333455285230)),true⟩,⟨(.ofNat (nat_lit 833980591663334)),(.ofNat (nat_lit 833980592255264)),true⟩,⟨(.ofNat (nat_lit 187059563200978)),(.ofNat (nat_lit 187059563380737)),true⟩,⟨(.ofNat (nat_lit 333734980884204)),(.ofNat (nat_lit 333734981154034)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9565981806)),(.ofNat (nat_lit 9566013816)),true⟩,⟨(.ofNat (nat_lit 19837999766)),(.ofNat (nat_lit 19838031777)),true⟩,⟨(.ofNat (nat_lit 3535360202033)),(.ofNat (nat_lit 3535360234044)),true⟩,⟨(.ofNat (nat_lit 1756408764003)),(.ofNat (nat_lit 1756408796013)),true⟩,⟨(.ofNat (nat_lit 382708571165)),(.ofNat (nat_lit 382708603176)),true⟩,⟨(.ofNat (nat_lit 869872265227)),(.ofNat (nat_lit 869872297237)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 25587063168745)),(.ofNat (nat_lit 25587063210994)),true⟩,⟨(.ofNat (nat_lit 11850614621403)),(.ofNat (nat_lit 11850614658427)),true⟩,⟨(.ofNat (nat_lit 2519944185732)),(.ofNat (nat_lit 2519944218820)),true⟩,⟨(.ofNat (nat_lit 5458681827903)),(.ofNat (nat_lit 5458681862319)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 234935148093121329132)),(.ofNat (nat_lit 234935148093121331853)),true⟩⟩

theorem page085 : Span 850 860 list085 total085 :=
  ⟨.link (by decide +kernel) Page085.sums850 <|
    .link (by decide +kernel) Page085.sums851 <|
    .link (by decide +kernel) Page085.sums852 <|
    .link (by decide +kernel) Page085.sums853 <|
    .link (by decide +kernel) Page085.sums854 <|
    .link (by decide +kernel) Page085.sums855 <|
    .link (by decide +kernel) Page085.sums856 <|
    .link (by decide +kernel) Page085.sums857 <|
    .link (by decide +kernel) Page085.sums858 <|
    .link (by decide +kernel) Page085.sums859 <| .nil 860,
    by decide +kernel⟩

noncomputable def list089 : List Wide := [Page089.cells890,Page089.cells891,Page089.cells892,Page089.cells893,Page089.cells894,Page089.cells895,Page089.cells896,Page089.cells897,Page089.cells898,Page089.cells899]

noncomputable def total089 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 246564855332)),(.ofNat (nat_lit 246564887344)),true⟩,⟨(.ofNat (nat_lit 546991469153)),(.ofNat (nat_lit 546991501165)),true⟩,⟨(.ofNat (nat_lit 408995818780415)),(.ofNat (nat_lit 408995818812427)),true⟩,⟨(.ofNat (nat_lit 152689376926602)),(.ofNat (nat_lit 152689376958615)),true⟩,⟨(.ofNat (nat_lit 33874645063481)),(.ofNat (nat_lit 33874645095494)),true⟩,⟨(.ofNat (nat_lit 60936289330703)),(.ofNat (nat_lit 60936289362717)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3085015419405399)),(.ofNat (nat_lit 3085015421227899)),true⟩,⟨(.ofNat (nat_lit 1157836206807344)),(.ofNat (nat_lit 1157836207651581)),true⟩,⟨(.ofNat (nat_lit 258370013301922)),(.ofNat (nat_lit 258370013542765)),true⟩,⟨(.ofNat (nat_lit 451399820224173)),(.ofNat (nat_lit 451399820592094)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 31621366747)),(.ofNat (nat_lit 31621398758)),true⟩,⟨(.ofNat (nat_lit 65116899928)),(.ofNat (nat_lit 65116931938)),true⟩,⟨(.ofNat (nat_lit 14702934239477)),(.ofNat (nat_lit 14702934271487)),true⟩,⟨(.ofNat (nat_lit 7323294005148)),(.ofNat (nat_lit 7323294037158)),true⟩,⟨(.ofNat (nat_lit 1535124795514)),(.ofNat (nat_lit 1535124827525)),true⟩,⟨(.ofNat (nat_lit 3466494707093)),(.ofNat (nat_lit 3466494739104)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 113135699476025)),(.ofNat (nat_lit 113135699559213)),true⟩,⟨(.ofNat (nat_lit 52791738480101)),(.ofNat (nat_lit 52791738537044)),true⟩,⟨(.ofNat (nat_lit 10721874456203)),(.ofNat (nat_lit 10721874493284)),true⟩,⟨(.ofNat (nat_lit 23304980803074)),(.ofNat (nat_lit 23304980846328)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 171911862507945105503)),(.ofNat (nat_lit 171911862507945108223)),true⟩⟩

theorem page089 : Span 890 900 list089 total089 :=
  ⟨.link (by decide +kernel) Page089.sums890 <|
    .link (by decide +kernel) Page089.sums891 <|
    .link (by decide +kernel) Page089.sums892 <|
    .link (by decide +kernel) Page089.sums893 <|
    .link (by decide +kernel) Page089.sums894 <|
    .link (by decide +kernel) Page089.sums895 <|
    .link (by decide +kernel) Page089.sums896 <|
    .link (by decide +kernel) Page089.sums897 <|
    .link (by decide +kernel) Page089.sums898 <|
    .link (by decide +kernel) Page089.sums899 <| .nil 900,
    by decide +kernel⟩

noncomputable def list093 : List Wide := [Page093.cells930,Page093.cells931,Page093.cells932,Page093.cells933,Page093.cells934,Page093.cells935,Page093.cells936,Page093.cells937,Page093.cells938,Page093.cells939]

noncomputable def total093 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 372609193373)),(.ofNat (nat_lit 372609225386)),true⟩,⟨(.ofNat (nat_lit 823701227927)),(.ofNat (nat_lit 823701259938)),true⟩,⟨(.ofNat (nat_lit 552842752428350)),(.ofNat (nat_lit 552842752460363)),true⟩,⟨(.ofNat (nat_lit 209734696537702)),(.ofNat (nat_lit 209734696569714)),true⟩,⟨(.ofNat (nat_lit 45911184316145)),(.ofNat (nat_lit 45911184348157)),true⟩,⟨(.ofNat (nat_lit 84586569012861)),(.ofNat (nat_lit 84586569044878)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4154217911081164)),(.ofNat (nat_lit 4154217913513234)),true⟩,⟨(.ofNat (nat_lit 1575226260729549)),(.ofNat (nat_lit 1575226261856005)),true⟩,⟨(.ofNat (nat_lit 348991855004197)),(.ofNat (nat_lit 348991855317437)),true⟩,⟨(.ofNat (nat_lit 617793749842045)),(.ofNat (nat_lit 617793750327823)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 52102732630)),(.ofNat (nat_lit 52102764640)),true⟩,⟨(.ofNat (nat_lit 107104484385)),(.ofNat (nat_lit 107104516396)),true⟩,⟨(.ofNat (nat_lit 25130650001264)),(.ofNat (nat_lit 25130650033274)),true⟩,⟨(.ofNat (nat_lit 12239872892425)),(.ofNat (nat_lit 12239872924435)),true⟩,⟨(.ofNat (nat_lit 2751516036378)),(.ofNat (nat_lit 2751516068388)),true⟩,⟨(.ofNat (nat_lit 5697203938026)),(.ofNat (nat_lit 5697203970036)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 191030004799707)),(.ofNat (nat_lit 191030004916051)),true⟩,⟨(.ofNat (nat_lit 86937459154615)),(.ofNat (nat_lit 86937459226682)),true⟩,⟨(.ofNat (nat_lit 19021764552978)),(.ofNat (nat_lit 19021764593811)),true⟩,⟨(.ofNat (nat_lit 37661028924325)),(.ofNat (nat_lit 37661028974082)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 258452938699946202387)),(.ofNat (nat_lit 258452938699946205107)),true⟩⟩

theorem page093 : Span 930 940 list093 total093 :=
  ⟨.link (by decide +kernel) Page093.sums930 <|
    .link (by decide +kernel) Page093.sums931 <|
    .link (by decide +kernel) Page093.sums932 <|
    .link (by decide +kernel) Page093.sums933 <|
    .link (by decide +kernel) Page093.sums934 <|
    .link (by decide +kernel) Page093.sums935 <|
    .link (by decide +kernel) Page093.sums936 <|
    .link (by decide +kernel) Page093.sums937 <|
    .link (by decide +kernel) Page093.sums938 <|
    .link (by decide +kernel) Page093.sums939 <| .nil 940,
    by decide +kernel⟩

noncomputable def list097 : List Wide := [Page097.cells970,Page097.cells971,Page097.cells972,Page097.cells973,Page097.cells974,Page097.cells975,Page097.cells976,Page097.cells977,Page097.cells978,Page097.cells979]

noncomputable def total097 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 285659980381)),(.ofNat (nat_lit 285660012394)),true⟩,⟨(.ofNat (nat_lit 622007139017)),(.ofNat (nat_lit 622007171029)),true⟩,⟨(.ofNat (nat_lit 254218553345762)),(.ofNat (nat_lit 254218553377774)),true⟩,⟨(.ofNat (nat_lit 98069255318091)),(.ofNat (nat_lit 98069255350104)),true⟩,⟨(.ofNat (nat_lit 21035687736350)),(.ofNat (nat_lit 21035687768363)),true⟩,⟨(.ofNat (nat_lit 40334050412941)),(.ofNat (nat_lit 40334050444954)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1452068885559900)),(.ofNat (nat_lit 1452068886337860)),true⟩,⟨(.ofNat (nat_lit 569514101829555)),(.ofNat (nat_lit 569514102234108)),true⟩,⟨(.ofNat (nat_lit 124541965921703)),(.ofNat (nat_lit 124541966052900)),true⟩,⟨(.ofNat (nat_lit 230095029093322)),(.ofNat (nat_lit 230095029285851)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 935871214)),(.ofNat (nat_lit 935903224)),true⟩,⟨(.ofNat (nat_lit 2010623309)),(.ofNat (nat_lit 2010655319)),true⟩,⟨(.ofNat (nat_lit 361944150283)),(.ofNat (nat_lit 361944182293)),true⟩,⟨(.ofNat (nat_lit 184397159719)),(.ofNat (nat_lit 184397191729)),true⟩,⟨(.ofNat (nat_lit 37249377642)),(.ofNat (nat_lit 37249409653)),true⟩,⟨(.ofNat (nat_lit 91241254781)),(.ofNat (nat_lit 91241286791)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2559517200207)),(.ofNat (nat_lit 2559517233147)),true⟩,⟨(.ofNat (nat_lit 1224227015775)),(.ofNat (nat_lit 1224227048260)),true⟩,⟨(.ofNat (nat_lit 239552144797)),(.ofNat (nat_lit 239552176903)),true⟩,⟨(.ofNat (nat_lit 565136974648)),(.ofNat (nat_lit 565137006891)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 302317699329271232158)),(.ofNat (nat_lit 302317699329271234878)),true⟩⟩

theorem page097 : Span 970 980 list097 total097 :=
  ⟨.link (by decide +kernel) Page097.sums970 <|
    .link (by decide +kernel) Page097.sums971 <|
    .link (by decide +kernel) Page097.sums972 <|
    .link (by decide +kernel) Page097.sums973 <|
    .link (by decide +kernel) Page097.sums974 <|
    .link (by decide +kernel) Page097.sums975 <|
    .link (by decide +kernel) Page097.sums976 <|
    .link (by decide +kernel) Page097.sums977 <|
    .link (by decide +kernel) Page097.sums978 <|
    .link (by decide +kernel) Page097.sums979 <| .nil 980,
    by decide +kernel⟩

noncomputable def list101 : List Wide := [Page101.cells1010,Page101.cells1011,Page101.cells1012,Page101.cells1013,Page101.cells1014,Page101.cells1015,Page101.cells1016,Page101.cells1017,Page101.cells1018,Page101.cells1019]

noncomputable def total101 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 472951725807)),(.ofNat (nat_lit 472951757820)),true⟩,⟨(.ofNat (nat_lit 1051939963467)),(.ofNat (nat_lit 1051939995480)),true⟩,⟨(.ofNat (nat_lit 788648725281418)),(.ofNat (nat_lit 788648725313431)),true⟩,⟨(.ofNat (nat_lit 300149249397735)),(.ofNat (nat_lit 300149249429747)),true⟩,⟨(.ofNat (nat_lit 64246689749455)),(.ofNat (nat_lit 64246689781469)),true⟩,⟨(.ofNat (nat_lit 120616428658609)),(.ofNat (nat_lit 120616428690620)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6021543952329530)),(.ofNat (nat_lit 6021543955876512)),true⟩,⟨(.ofNat (nat_lit 2291799843377661)),(.ofNat (nat_lit 2291799845009308)),true⟩,⟨(.ofNat (nat_lit 497278458745673)),(.ofNat (nat_lit 497278459183838)),true⟩,⟨(.ofNat (nat_lit 897474670944656)),(.ofNat (nat_lit 897474671638400)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 31069125891)),(.ofNat (nat_lit 31069157901)),true⟩,⟨(.ofNat (nat_lit 64111494913)),(.ofNat (nat_lit 64111526924)),true⟩,⟨(.ofNat (nat_lit 16135068911702)),(.ofNat (nat_lit 16135068943712)),true⟩,⟨(.ofNat (nat_lit 8318944569348)),(.ofNat (nat_lit 8318944601360)),true⟩,⟨(.ofNat (nat_lit 1599346888162)),(.ofNat (nat_lit 1599346920172)),true⟩,⟨(.ofNat (nat_lit 3900001996032)),(.ofNat (nat_lit 3900002028042)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 126980041340906)),(.ofNat (nat_lit 126980041431216)),true⟩,⟨(.ofNat (nat_lit 61568462060594)),(.ofNat (nat_lit 61568462121990)),true⟩,⟨(.ofNat (nat_lit 11377516069999)),(.ofNat (nat_lit 11377516107488)),true⟩,⟨(.ofNat (nat_lit 27017115346600)),(.ofNat (nat_lit 27017115391768)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 332377734999727377033)),(.ofNat (nat_lit 332377734999727379754)),true⟩⟩

theorem page101 : Span 1010 1020 list101 total101 :=
  ⟨.link (by decide +kernel) Page101.sums1010 <|
    .link (by decide +kernel) Page101.sums1011 <|
    .link (by decide +kernel) Page101.sums1012 <|
    .link (by decide +kernel) Page101.sums1013 <|
    .link (by decide +kernel) Page101.sums1014 <|
    .link (by decide +kernel) Page101.sums1015 <|
    .link (by decide +kernel) Page101.sums1016 <|
    .link (by decide +kernel) Page101.sums1017 <|
    .link (by decide +kernel) Page101.sums1018 <|
    .link (by decide +kernel) Page101.sums1019 <| .nil 1020,
    by decide +kernel⟩

noncomputable def list105 : List Wide := [Page105.cells1050,Page105.cells1051,Page105.cells1052,Page105.cells1053,Page105.cells1054,Page105.cells1055,Page105.cells1056,Page105.cells1057,Page105.cells1058,Page105.cells1059]

noncomputable def total105 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 513748522852)),(.ofNat (nat_lit 513748554866)),true⟩,⟨(.ofNat (nat_lit 1168648765606)),(.ofNat (nat_lit 1168648797619)),true⟩,⟨(.ofNat (nat_lit 1377268501016679)),(.ofNat (nat_lit 1377268501048691)),true⟩,⟨(.ofNat (nat_lit 520336448348901)),(.ofNat (nat_lit 520336448380912)),true⟩,⟨(.ofNat (nat_lit 110131392253208)),(.ofNat (nat_lit 110131392285221)),true⟩,⟨(.ofNat (nat_lit 206151090554521)),(.ofNat (nat_lit 206151090586533)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12332552747417332)),(.ofNat (nat_lit 12332552755219740)),true⟩,⟨(.ofNat (nat_lit 4625835308377479)),(.ofNat (nat_lit 4625835311790435)),true⟩,⟨(.ofNat (nat_lit 993070514217376)),(.ofNat (nat_lit 993070515083955)),true⟩,⟨(.ofNat (nat_lit 1781092291563926)),(.ofNat (nat_lit 1781092292962202)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 96941030237)),(.ofNat (nat_lit 96941062250)),true⟩,⟨(.ofNat (nat_lit 199975853454)),(.ofNat (nat_lit 199975885464)),true⟩,⟨(.ofNat (nat_lit 60687257567407)),(.ofNat (nat_lit 60687257599420)),true⟩,⟨(.ofNat (nat_lit 30490474367497)),(.ofNat (nat_lit 30490474399508)),true⟩,⟨(.ofNat (nat_lit 5628358830537)),(.ofNat (nat_lit 5628358862547)),true⟩,⟨(.ofNat (nat_lit 13547091405727)),(.ofNat (nat_lit 13547091437738)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 491392430948242)),(.ofNat (nat_lit 491392431225285)),true⟩,⟨(.ofNat (nat_lit 232316814690999)),(.ofNat (nat_lit 232316814841641)),true⟩,⟨(.ofNat (nat_lit 40842166209161)),(.ofNat (nat_lit 40842166261968)),true⟩,⟨(.ofNat (nat_lit 96406202670658)),(.ofNat (nat_lit 96406202752054)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 227952394226428593369)),(.ofNat (nat_lit 227952394226428596090)),true⟩⟩

theorem page105 : Span 1050 1060 list105 total105 :=
  ⟨.link (by decide +kernel) Page105.sums1050 <|
    .link (by decide +kernel) Page105.sums1051 <|
    .link (by decide +kernel) Page105.sums1052 <|
    .link (by decide +kernel) Page105.sums1053 <|
    .link (by decide +kernel) Page105.sums1054 <|
    .link (by decide +kernel) Page105.sums1055 <|
    .link (by decide +kernel) Page105.sums1056 <|
    .link (by decide +kernel) Page105.sums1057 <|
    .link (by decide +kernel) Page105.sums1058 <|
    .link (by decide +kernel) Page105.sums1059 <| .nil 1060,
    by decide +kernel⟩

noncomputable def list109 : List Wide := [Page109.cells1090,Page109.cells1091,Page109.cells1092,Page109.cells1093,Page109.cells1094,Page109.cells1095,Page109.cells1096,Page109.cells1097,Page109.cells1098,Page109.cells1099]

noncomputable def total109 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 255145397384)),(.ofNat (nat_lit 255145429397)),true⟩,⟨(.ofNat (nat_lit 568902450465)),(.ofNat (nat_lit 568902482476)),true⟩,⟨(.ofNat (nat_lit 683849793672672)),(.ofNat (nat_lit 683849793704686)),true⟩,⟨(.ofNat (nat_lit 252018025393216)),(.ofNat (nat_lit 252018025425227)),true⟩,⟨(.ofNat (nat_lit 54239937792860)),(.ofNat (nat_lit 54239937824871)),true⟩,⟨(.ofNat (nat_lit 98030786328485)),(.ofNat (nat_lit 98030786360499)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7069130998948176)),(.ofNat (nat_lit 7069131003918769)),true⟩,⟨(.ofNat (nat_lit 2589323718747598)),(.ofNat (nat_lit 2589323720825307)),true⟩,⟨(.ofNat (nat_lit 559256577973857)),(.ofNat (nat_lit 559256578498363)),true⟩,⟨(.ofNat (nat_lit 977711086708362)),(.ofNat (nat_lit 977711087546060)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 40486082987)),(.ofNat (nat_lit 40486114997)),true⟩,⟨(.ofNat (nat_lit 83195032404)),(.ofNat (nat_lit 83195064414)),true⟩,⟨(.ofNat (nat_lit 51908170538654)),(.ofNat (nat_lit 51908170570664)),true⟩,⟨(.ofNat (nat_lit 24133852399555)),(.ofNat (nat_lit 24133852431565)),true⟩,⟨(.ofNat (nat_lit 4206293137466)),(.ofNat (nat_lit 4206293169477)),true⟩,⟨(.ofNat (nat_lit 9646693746459)),(.ofNat (nat_lit 9646693778470)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 494731543087807)),(.ofNat (nat_lit 494731543498237)),true⟩,⟨(.ofNat (nat_lit 217840717661495)),(.ofNat (nat_lit 217840717860982)),true⟩,⟨(.ofNat (nat_lit 35454457259476)),(.ofNat (nat_lit 35454457318136)),true⟩,⟨(.ofNat (nat_lit 81698841077666)),(.ofNat (nat_lit 81698841171653)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 266534456372683020565)),(.ofNat (nat_lit 266534456372683023286)),true⟩⟩

theorem page109 : Span 1090 1100 list109 total109 :=
  ⟨.link (by decide +kernel) Page109.sums1090 <|
    .link (by decide +kernel) Page109.sums1091 <|
    .link (by decide +kernel) Page109.sums1092 <|
    .link (by decide +kernel) Page109.sums1093 <|
    .link (by decide +kernel) Page109.sums1094 <|
    .link (by decide +kernel) Page109.sums1095 <|
    .link (by decide +kernel) Page109.sums1096 <|
    .link (by decide +kernel) Page109.sums1097 <|
    .link (by decide +kernel) Page109.sums1098 <|
    .link (by decide +kernel) Page109.sums1099 <| .nil 1100,
    by decide +kernel⟩

noncomputable def list113 : List Wide := [Page113.cells1130,Page113.cells1131,Page113.cells1132,Page113.cells1133,Page113.cells1134,Page113.cells1135,Page113.cells1136,Page113.cells1137,Page113.cells1138,Page113.cells1139]

noncomputable def total113 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 339106224431)),(.ofNat (nat_lit 339106256443)),true⟩,⟨(.ofNat (nat_lit 743763795605)),(.ofNat (nat_lit 743763827616)),true⟩,⟨(.ofNat (nat_lit 432187001992920)),(.ofNat (nat_lit 432187002024932)),true⟩,⟨(.ofNat (nat_lit 160429465903259)),(.ofNat (nat_lit 160429465935272)),true⟩,⟨(.ofNat (nat_lit 36212114710482)),(.ofNat (nat_lit 36212114742495)),true⟩,⟨(.ofNat (nat_lit 64249575074818)),(.ofNat (nat_lit 64249575106831)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2782672028911971)),(.ofNat (nat_lit 2782672030442663)),true⟩,⟨(.ofNat (nat_lit 1047873407960314)),(.ofNat (nat_lit 1047873408703210)),true⟩,⟨(.ofNat (nat_lit 238927311550617)),(.ofNat (nat_lit 238927311771783)),true⟩,⟨(.ofNat (nat_lit 412346141610170)),(.ofNat (nat_lit 412346141941838)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7601066298)),(.ofNat (nat_lit 7601098308)),true⟩,⟨(.ofNat (nat_lit 15729321496)),(.ofNat (nat_lit 15729353506)),true⟩,⟨(.ofNat (nat_lit 3451785502899)),(.ofNat (nat_lit 3451785534909)),true⟩,⟨(.ofNat (nat_lit 1610524647250)),(.ofNat (nat_lit 1610524679260)),true⟩,⟨(.ofNat (nat_lit 387779991041)),(.ofNat (nat_lit 387780023051)),true⟩,⟨(.ofNat (nat_lit 770619065597)),(.ofNat (nat_lit 770619097607)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 25780108908639)),(.ofNat (nat_lit 25780108951256)),true⟩,⟨(.ofNat (nat_lit 11272641147863)),(.ofNat (nat_lit 11272641184757)),true⟩,⟨(.ofNat (nat_lit 2645946226087)),(.ofNat (nat_lit 2645946259263)),true⟩,⟨(.ofNat (nat_lit 5025501123656)),(.ofNat (nat_lit 5025501157928)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 296829193123207074307)),(.ofNat (nat_lit 296829193123207077027)),true⟩⟩

theorem page113 : Span 1130 1140 list113 total113 :=
  ⟨.link (by decide +kernel) Page113.sums1130 <|
    .link (by decide +kernel) Page113.sums1131 <|
    .link (by decide +kernel) Page113.sums1132 <|
    .link (by decide +kernel) Page113.sums1133 <|
    .link (by decide +kernel) Page113.sums1134 <|
    .link (by decide +kernel) Page113.sums1135 <|
    .link (by decide +kernel) Page113.sums1136 <|
    .link (by decide +kernel) Page113.sums1137 <|
    .link (by decide +kernel) Page113.sums1138 <|
    .link (by decide +kernel) Page113.sums1139 <| .nil 1140,
    by decide +kernel⟩

noncomputable def list117 : List Wide := [Page117.cells1170,Page117.cells1171,Page117.cells1172,Page117.cells1173,Page117.cells1174,Page117.cells1175,Page117.cells1176,Page117.cells1177,Page117.cells1178,Page117.cells1179]

noncomputable def total117 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 328446844683)),(.ofNat (nat_lit 328446876696)),true⟩,⟨(.ofNat (nat_lit 719753367959)),(.ofNat (nat_lit 719753399973)),true⟩,⟨(.ofNat (nat_lit 457604977466494)),(.ofNat (nat_lit 457604977498506)),true⟩,⟨(.ofNat (nat_lit 167735851887430)),(.ofNat (nat_lit 167735851919446)),true⟩,⟨(.ofNat (nat_lit 38439168811724)),(.ofNat (nat_lit 38439168843736)),true⟩,⟨(.ofNat (nat_lit 66113481121029)),(.ofNat (nat_lit 66113481153039)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2927967614889190)),(.ofNat (nat_lit 2927967616488599)),true⟩,⟨(.ofNat (nat_lit 1092135173469869)),(.ofNat (nat_lit 1092135174243868)),true⟩,⟨(.ofNat (nat_lit 252135416130867)),(.ofNat (nat_lit 252135416361622)),true⟩,⟨(.ofNat (nat_lit 424833999030308)),(.ofNat (nat_lit 424833999373773)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10775623819)),(.ofNat (nat_lit 10775655831)),true⟩,⟨(.ofNat (nat_lit 22250302144)),(.ofNat (nat_lit 22250334155)),true⟩,⟨(.ofNat (nat_lit 5162011456822)),(.ofNat (nat_lit 5162011488832)),true⟩,⟨(.ofNat (nat_lit 2330610436782)),(.ofNat (nat_lit 2330610468792)),true⟩,⟨(.ofNat (nat_lit 590817316376)),(.ofNat (nat_lit 590817348386)),true⟩,⟨(.ofNat (nat_lit 1087585384407)),(.ofNat (nat_lit 1087585416417)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 38121450377874)),(.ofNat (nat_lit 38121450425348)),true⟩,⟨(.ofNat (nat_lit 16137429462178)),(.ofNat (nat_lit 16137429501080)),true⟩,⟨(.ofNat (nat_lit 3981356410574)),(.ofNat (nat_lit 3981356444313)),true⟩,⟨(.ofNat (nat_lit 7007075842202)),(.ofNat (nat_lit 7007075877327)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 281906955993440053392)),(.ofNat (nat_lit 281906955993440056112)),true⟩⟩

theorem page117 : Span 1170 1180 list117 total117 :=
  ⟨.link (by decide +kernel) Page117.sums1170 <|
    .link (by decide +kernel) Page117.sums1171 <|
    .link (by decide +kernel) Page117.sums1172 <|
    .link (by decide +kernel) Page117.sums1173 <|
    .link (by decide +kernel) Page117.sums1174 <|
    .link (by decide +kernel) Page117.sums1175 <|
    .link (by decide +kernel) Page117.sums1176 <|
    .link (by decide +kernel) Page117.sums1177 <|
    .link (by decide +kernel) Page117.sums1178 <|
    .link (by decide +kernel) Page117.sums1179 <| .nil 1180,
    by decide +kernel⟩

noncomputable def list121 : List Wide := [Page121.cells1210,Page121.cells1211,Page121.cells1212,Page121.cells1213,Page121.cells1214,Page121.cells1215,Page121.cells1216,Page121.cells1217,Page121.cells1218,Page121.cells1219]

noncomputable def total121 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 577642974134)),(.ofNat (nat_lit 577643006150)),true⟩,⟨(.ofNat (nat_lit 1258859124404)),(.ofNat (nat_lit 1258859156418)),true⟩,⟨(.ofNat (nat_lit 752112560063658)),(.ofNat (nat_lit 752112560095670)),true⟩,⟨(.ofNat (nat_lit 275960073725528)),(.ofNat (nat_lit 275960073757544)),true⟩,⟨(.ofNat (nat_lit 62824680080197)),(.ofNat (nat_lit 62824680112210)),true⟩,⟨(.ofNat (nat_lit 108366174844028)),(.ofNat (nat_lit 108366174876041)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4367558681779201)),(.ofNat (nat_lit 4367558684063464)),true⟩,⟨(.ofNat (nat_lit 1640967813358090)),(.ofNat (nat_lit 1640967814489191)),true⟩,⟨(.ofNat (nat_lit 378118644656412)),(.ofNat (nat_lit 378118644986647)),true⟩,⟨(.ofNat (nat_lit 640288849314959)),(.ofNat (nat_lit 640288849812664)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4742215215)),(.ofNat (nat_lit 4742247225)),true⟩,⟨(.ofNat (nat_lit 9826321159)),(.ofNat (nat_lit 9826353169)),true⟩,⟨(.ofNat (nat_lit 2136106230583)),(.ofNat (nat_lit 2136106262593)),true⟩,⟨(.ofNat (nat_lit 957259614256)),(.ofNat (nat_lit 957259646266)),true⟩,⟨(.ofNat (nat_lit 239282850191)),(.ofNat (nat_lit 239282882201)),true⟩,⟨(.ofNat (nat_lit 446932604042)),(.ofNat (nat_lit 446932636052)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15095795539627)),(.ofNat (nat_lit 15095795577255)),true⟩,⟨(.ofNat (nat_lit 6365255701196)),(.ofNat (nat_lit 6365255735708)),true⟩,⟨(.ofNat (nat_lit 1543161107531)),(.ofNat (nat_lit 1543161140164)),true⟩,⟨(.ofNat (nat_lit 2771936902251)),(.ofNat (nat_lit 2771936935407)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 410578221012273559638)),(.ofNat (nat_lit 410578221012273562359)),true⟩⟩

theorem page121 : Span 1210 1220 list121 total121 :=
  ⟨.link (by decide +kernel) Page121.sums1210 <|
    .link (by decide +kernel) Page121.sums1211 <|
    .link (by decide +kernel) Page121.sums1212 <|
    .link (by decide +kernel) Page121.sums1213 <|
    .link (by decide +kernel) Page121.sums1214 <|
    .link (by decide +kernel) Page121.sums1215 <|
    .link (by decide +kernel) Page121.sums1216 <|
    .link (by decide +kernel) Page121.sums1217 <|
    .link (by decide +kernel) Page121.sums1218 <|
    .link (by decide +kernel) Page121.sums1219 <| .nil 1220,
    by decide +kernel⟩

noncomputable def list125 : List Wide := [Page125.cells1250,Page125.cells1251,Page125.cells1252,Page125.cells1253,Page125.cells1254,Page125.cells1255,Page125.cells1256,Page125.cells1257,Page125.cells1258,Page125.cells1259]

noncomputable def total125 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 312160456586)),(.ofNat (nat_lit 312160488598)),true⟩,⟨(.ofNat (nat_lit 679102784340)),(.ofNat (nat_lit 679102816354)),true⟩,⟨(.ofNat (nat_lit 378210116682524)),(.ofNat (nat_lit 378210116714538)),true⟩,⟨(.ofNat (nat_lit 136619578895395)),(.ofNat (nat_lit 136619578927407)),true⟩,⟨(.ofNat (nat_lit 31608982751634)),(.ofNat (nat_lit 31608982783647)),true⟩,⟨(.ofNat (nat_lit 53152830494735)),(.ofNat (nat_lit 53152830526750)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2116858629171711)),(.ofNat (nat_lit 2116858630285686)),true⟩,⟨(.ofNat (nat_lit 786071581128807)),(.ofNat (nat_lit 786071581691078)),true⟩,⟨(.ofNat (nat_lit 184138307489773)),(.ofNat (nat_lit 184138307667140)),true⟩,⟨(.ofNat (nat_lit 304697910970165)),(.ofNat (nat_lit 304697911227050)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1495455036)),(.ofNat (nat_lit 1495487046)),true⟩,⟨(.ofNat (nat_lit 3088986584)),(.ofNat (nat_lit 3089018594)),true⟩,⟨(.ofNat (nat_lit 667267438854)),(.ofNat (nat_lit 667267470864)),true⟩,⟨(.ofNat (nat_lit 290085971140)),(.ofNat (nat_lit 290086003150)),true⟩,⟨(.ofNat (nat_lit 75647436498)),(.ofNat (nat_lit 75647468508)),true⟩,⟨(.ofNat (nat_lit 134870305841)),(.ofNat (nat_lit 134870337851)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4749380453832)),(.ofNat (nat_lit 4749380487684)),true⟩,⟨(.ofNat (nat_lit 1942089879618)),(.ofNat (nat_lit 1942089912423)),true⟩,⟨(.ofNat (nat_lit 491837809501)),(.ofNat (nat_lit 491837841718)),true⟩,⟨(.ofNat (nat_lit 840123142108)),(.ofNat (nat_lit 840123174480)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 314624241618592486281)),(.ofNat (nat_lit 314624241618592489001)),true⟩⟩

theorem page125 : Span 1250 1260 list125 total125 :=
  ⟨.link (by decide +kernel) Page125.sums1250 <|
    .link (by decide +kernel) Page125.sums1251 <|
    .link (by decide +kernel) Page125.sums1252 <|
    .link (by decide +kernel) Page125.sums1253 <|
    .link (by decide +kernel) Page125.sums1254 <|
    .link (by decide +kernel) Page125.sums1255 <|
    .link (by decide +kernel) Page125.sums1256 <|
    .link (by decide +kernel) Page125.sums1257 <|
    .link (by decide +kernel) Page125.sums1258 <|
    .link (by decide +kernel) Page125.sums1259 <| .nil 1260,
    by decide +kernel⟩

noncomputable def list129 : List Wide := [Page129.cells1290,Page129.cells1291,Page129.cells1292,Page129.cells1293,Page129.cells1294,Page129.cells1295,Page129.cells1296,Page129.cells1297,Page129.cells1298,Page129.cells1299]

noncomputable def total129 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 899408193615)),(.ofNat (nat_lit 899408225628)),true⟩,⟨(.ofNat (nat_lit 1991118684301)),(.ofNat (nat_lit 1991118716316)),true⟩,⟨(.ofNat (nat_lit 1860957568314876)),(.ofNat (nat_lit 1860957568346891)),true⟩,⟨(.ofNat (nat_lit 677214016595505)),(.ofNat (nat_lit 677214016627520)),true⟩,⟨(.ofNat (nat_lit 154717658088800)),(.ofNat (nat_lit 154717658120816)),true⟩,⟨(.ofNat (nat_lit 261550115998447)),(.ofNat (nat_lit 261550116030460)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13350883919802644)),(.ofNat (nat_lit 13350883927374356)),true⟩,⟨(.ofNat (nat_lit 4930453891720042)),(.ofNat (nat_lit 4930453895190321)),true⟩,⟨(.ofNat (nat_lit 1128984324605407)),(.ofNat (nat_lit 1128984325540633)),true⟩,⟨(.ofNat (nat_lit 1884075156514431)),(.ofNat (nat_lit 1884075157961713)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 64071587520)),(.ofNat (nat_lit 64071619531)),true⟩,⟨(.ofNat (nat_lit 131800564476)),(.ofNat (nat_lit 131800596486)),true⟩,⟨(.ofNat (nat_lit 34894088559909)),(.ofNat (nat_lit 34894088591919)),true⟩,⟨(.ofNat (nat_lit 15699928116781)),(.ofNat (nat_lit 15699928148791)),true⟩,⟨(.ofNat (nat_lit 3987811745028)),(.ofNat (nat_lit 3987811777039)),true⟩,⟨(.ofNat (nat_lit 7048790299576)),(.ofNat (nat_lit 7048790331586)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 262337636637724)),(.ofNat (nat_lit 262337636782100)),true⟩,⟨(.ofNat (nat_lit 110800408631066)),(.ofNat (nat_lit 110800408712697)),true⟩,⟨(.ofNat (nat_lit 27290730548930)),(.ofNat (nat_lit 27290730593345)),true⟩,⟨(.ofNat (nat_lit 46286299133521)),(.ofNat (nat_lit 46286299186831)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 429790391452033536251)),(.ofNat (nat_lit 429790391452033538972)),true⟩⟩

theorem page129 : Span 1290 1300 list129 total129 :=
  ⟨.link (by decide +kernel) Page129.sums1290 <|
    .link (by decide +kernel) Page129.sums1291 <|
    .link (by decide +kernel) Page129.sums1292 <|
    .link (by decide +kernel) Page129.sums1293 <|
    .link (by decide +kernel) Page129.sums1294 <|
    .link (by decide +kernel) Page129.sums1295 <|
    .link (by decide +kernel) Page129.sums1296 <|
    .link (by decide +kernel) Page129.sums1297 <|
    .link (by decide +kernel) Page129.sums1298 <|
    .link (by decide +kernel) Page129.sums1299 <| .nil 1300,
    by decide +kernel⟩

noncomputable def list133 : List Wide := [Page133.cells1330,Page133.cells1331,Page133.cells1332,Page133.cells1333,Page133.cells1334,Page133.cells1335,Page133.cells1336,Page133.cells1337,Page133.cells1338,Page133.cells1339]

noncomputable def total133 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 551313689009)),(.ofNat (nat_lit 551313721021)),true⟩,⟨(.ofNat (nat_lit 1237419081504)),(.ofNat (nat_lit 1237419113517)),true⟩,⟨(.ofNat (nat_lit 1142444244687358)),(.ofNat (nat_lit 1142444244719373)),true⟩,⟨(.ofNat (nat_lit 426957334879383)),(.ofNat (nat_lit 426957334911396)),true⟩,⟨(.ofNat (nat_lit 95089159286281)),(.ofNat (nat_lit 95089159318295)),true⟩,⟨(.ofNat (nat_lit 168469452425106)),(.ofNat (nat_lit 168469452457117)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8912065273289880)),(.ofNat (nat_lit 8912065278512526)),true⟩,⟨(.ofNat (nat_lit 3335748302525243)),(.ofNat (nat_lit 3335748304893721)),true⟩,⟨(.ofNat (nat_lit 747031862594299)),(.ofNat (nat_lit 747031863227621)),true⟩,⟨(.ofNat (nat_lit 1286341725631279)),(.ofNat (nat_lit 1286341726620938)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 79695548206)),(.ofNat (nat_lit 79695580219)),true⟩,⟨(.ofNat (nat_lit 164275788723)),(.ofNat (nat_lit 164275820735)),true⟩,⟨(.ofNat (nat_lit 39108552429093)),(.ofNat (nat_lit 39108552461104)),true⟩,⟨(.ofNat (nat_lit 18352310473073)),(.ofNat (nat_lit 18352310505084)),true⟩,⟨(.ofNat (nat_lit 4317500911256)),(.ofNat (nat_lit 4317500943268)),true⟩,⟨(.ofNat (nat_lit 8230394053751)),(.ofNat (nat_lit 8230394085761)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 287790280003074)),(.ofNat (nat_lit 287790280157405)),true⟩,⟨(.ofNat (nat_lit 125984467779016)),(.ofNat (nat_lit 125984467866439)),true⟩,⟨(.ofNat (nat_lit 28727978486944)),(.ofNat (nat_lit 28727978531704)),true⟩,⟨(.ofNat (nat_lit 52306522351163)),(.ofNat (nat_lit 52306522406520)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 285805101656334898903)),(.ofNat (nat_lit 285805101656334901623)),true⟩⟩

theorem page133 : Span 1330 1340 list133 total133 :=
  ⟨.link (by decide +kernel) Page133.sums1330 <|
    .link (by decide +kernel) Page133.sums1331 <|
    .link (by decide +kernel) Page133.sums1332 <|
    .link (by decide +kernel) Page133.sums1333 <|
    .link (by decide +kernel) Page133.sums1334 <|
    .link (by decide +kernel) Page133.sums1335 <|
    .link (by decide +kernel) Page133.sums1336 <|
    .link (by decide +kernel) Page133.sums1337 <|
    .link (by decide +kernel) Page133.sums1338 <|
    .link (by decide +kernel) Page133.sums1339 <| .nil 1340,
    by decide +kernel⟩

noncomputable def list137 : List Wide := [Page137.cells1370,Page137.cells1371,Page137.cells1372,Page137.cells1373,Page137.cells1374,Page137.cells1375,Page137.cells1376,Page137.cells1377,Page137.cells1378,Page137.cells1379]

noncomputable def total137 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 498586380397)),(.ofNat (nat_lit 498586412407)),true⟩,⟨(.ofNat (nat_lit 1140589596052)),(.ofNat (nat_lit 1140589628062)),true⟩,⟨(.ofNat (nat_lit 1587675226163827)),(.ofNat (nat_lit 1587675226195839)),true⟩,⟨(.ofNat (nat_lit 589498039091267)),(.ofNat (nat_lit 589498039123277)),true⟩,⟨(.ofNat (nat_lit 128005691584188)),(.ofNat (nat_lit 128005691616200)),true⟩,⟨(.ofNat (nat_lit 228651602278595)),(.ofNat (nat_lit 228651602310607)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13973979876841865)),(.ofNat (nat_lit 13973979885707820)),true⟩,⟨(.ofNat (nat_lit 5178095650621145)),(.ofNat (nat_lit 5178095654481965)),true⟩,⟨(.ofNat (nat_lit 1132783531189128)),(.ofNat (nat_lit 1132783532176414)),true⟩,⟨(.ofNat (nat_lit 1965908975454761)),(.ofNat (nat_lit 1965908977022754)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 153342225720)),(.ofNat (nat_lit 153342257732)),true⟩,⟨(.ofNat (nat_lit 316038482259)),(.ofNat (nat_lit 316038514271)),true⟩,⟨(.ofNat (nat_lit 98172244929771)),(.ofNat (nat_lit 98172244961785)),true⟩,⟨(.ofNat (nat_lit 44786136169233)),(.ofNat (nat_lit 44786136201245)),true⟩,⟨(.ofNat (nat_lit 9523276626614)),(.ofNat (nat_lit 9523276658626)),true⟩,⟨(.ofNat (nat_lit 18629504176960)),(.ofNat (nat_lit 18629504208973)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 749229977416579)),(.ofNat (nat_lit 749229977882838)),true⟩,⟨(.ofNat (nat_lit 319946868491145)),(.ofNat (nat_lit 319946868710611)),true⟩,⟨(.ofNat (nat_lit 64684911231282)),(.ofNat (nat_lit 64684911300811)),true⟩,⟨(.ofNat (nat_lit 123100466482267)),(.ofNat (nat_lit 123100466585687)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 189967053243091596265)),(.ofNat (nat_lit 189967053243091598986)),true⟩⟩

theorem page137 : Span 1370 1380 list137 total137 :=
  ⟨.link (by decide +kernel) Page137.sums1370 <|
    .link (by decide +kernel) Page137.sums1371 <|
    .link (by decide +kernel) Page137.sums1372 <|
    .link (by decide +kernel) Page137.sums1373 <|
    .link (by decide +kernel) Page137.sums1374 <|
    .link (by decide +kernel) Page137.sums1375 <|
    .link (by decide +kernel) Page137.sums1376 <|
    .link (by decide +kernel) Page137.sums1377 <|
    .link (by decide +kernel) Page137.sums1378 <|
    .link (by decide +kernel) Page137.sums1379 <| .nil 1380,
    by decide +kernel⟩

noncomputable def list141 : List Wide := [Page141.cells1410,Page141.cells1411,Page141.cells1412,Page141.cells1413,Page141.cells1414,Page141.cells1415,Page141.cells1416,Page141.cells1417,Page141.cells1418,Page141.cells1419]

noncomputable def total141 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 278794673807)),(.ofNat (nat_lit 278794705818)),true⟩,⟨(.ofNat (nat_lit 639060151693)),(.ofNat (nat_lit 639060183705)),true⟩,⟨(.ofNat (nat_lit 861162553450361)),(.ofNat (nat_lit 861162553482371)),true⟩,⟨(.ofNat (nat_lit 318694858898896)),(.ofNat (nat_lit 318694858930908)),true⟩,⟨(.ofNat (nat_lit 68198669476101)),(.ofNat (nat_lit 68198669508114)),true⟩,⟨(.ofNat (nat_lit 123949626134324)),(.ofNat (nat_lit 123949626166334)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7666379240692705)),(.ofNat (nat_lit 7666379245682883)),true⟩,⟨(.ofNat (nat_lit 2835225013135625)),(.ofNat (nat_lit 2835225015306785)),true⟩,⟨(.ofNat (nat_lit 613584556449914)),(.ofNat (nat_lit 613584557010723)),true⟩,⟨(.ofNat (nat_lit 1078712682183597)),(.ofNat (nat_lit 1078712683074122)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 86189653736)),(.ofNat (nat_lit 86189685748)),true⟩,⟨(.ofNat (nat_lit 177605431323)),(.ofNat (nat_lit 177605463334)),true⟩,⟨(.ofNat (nat_lit 52901080841053)),(.ofNat (nat_lit 52901080873063)),true⟩,⟨(.ofNat (nat_lit 23831143038877)),(.ofNat (nat_lit 23831143070888)),true⟩,⟨(.ofNat (nat_lit 4663165472072)),(.ofNat (nat_lit 4663165504083)),true⟩,⟨(.ofNat (nat_lit 10155256717554)),(.ofNat (nat_lit 10155256749565)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 414088079336514)),(.ofNat (nat_lit 414088079686561)),true⟩,⟨(.ofNat (nat_lit 173861613989182)),(.ofNat (nat_lit 173861614153726)),true⟩,⟨(.ofNat (nat_lit 32027303503792)),(.ofNat (nat_lit 32027303559885)),true⟩,⟨(.ofNat (nat_lit 68260392910463)),(.ofNat (nat_lit 68260392993779)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 146054945574283298265)),(.ofNat (nat_lit 146054945574283300988)),true⟩⟩

theorem page141 : Span 1410 1420 list141 total141 :=
  ⟨.link (by decide +kernel) Page141.sums1410 <|
    .link (by decide +kernel) Page141.sums1411 <|
    .link (by decide +kernel) Page141.sums1412 <|
    .link (by decide +kernel) Page141.sums1413 <|
    .link (by decide +kernel) Page141.sums1414 <|
    .link (by decide +kernel) Page141.sums1415 <|
    .link (by decide +kernel) Page141.sums1416 <|
    .link (by decide +kernel) Page141.sums1417 <|
    .link (by decide +kernel) Page141.sums1418 <|
    .link (by decide +kernel) Page141.sums1419 <| .nil 1420,
    by decide +kernel⟩

noncomputable def list145 : List Wide := [Page145.cells1450,Page145.cells1451,Page145.cells1452,Page145.cells1453,Page145.cells1454,Page145.cells1455,Page145.cells1456,Page145.cells1457,Page145.cells1458,Page145.cells1459]

noncomputable def total145 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 318975255216)),(.ofNat (nat_lit 318975287226)),true⟩,⟨(.ofNat (nat_lit 740742100077)),(.ofNat (nat_lit 740742132089)),true⟩,⟨(.ofNat (nat_lit 1476413310146648)),(.ofNat (nat_lit 1476413310178659)),true⟩,⟨(.ofNat (nat_lit 540461379361359)),(.ofNat (nat_lit 540461379393370)),true⟩,⟨(.ofNat (nat_lit 115792075876916)),(.ofNat (nat_lit 115792075908926)),true⟩,⟨(.ofNat (nat_lit 206617328947741)),(.ofNat (nat_lit 206617328979753)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15208959288196911)),(.ofNat (nat_lit 15208959298807339)),true⟩,⟨(.ofNat (nat_lit 5546591539080887)),(.ofNat (nat_lit 5546591543497202)),true⟩,⟨(.ofNat (nat_lit 1197747603442938)),(.ofNat (nat_lit 1197747604535105)),true⟩,⟨(.ofNat (nat_lit 2076458584103502)),(.ofNat (nat_lit 2076458585855967)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 131485379213)),(.ofNat (nat_lit 131485411226)),true⟩,⟨(.ofNat (nat_lit 271006728454)),(.ofNat (nat_lit 271006760468)),true⟩,⟨(.ofNat (nat_lit 118234335933119)),(.ofNat (nat_lit 118234335965132)),true⟩,⟨(.ofNat (nat_lit 50722330098342)),(.ofNat (nat_lit 50722330130352)),true⟩,⟨(.ofNat (nat_lit 9961482799855)),(.ofNat (nat_lit 9961482831866)),true⟩,⟨(.ofNat (nat_lit 19997128691332)),(.ofNat (nat_lit 19997128723346)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1005318440075157)),(.ofNat (nat_lit 1005318440976559)),true⟩,⟨(.ofNat (nat_lit 403398233814917)),(.ofNat (nat_lit 403398234191522)),true⟩,⟨(.ofNat (nat_lit 73796213302168)),(.ofNat (nat_lit 73796213395624)),true⟩,⟨(.ofNat (nat_lit 146645908750564)),(.ofNat (nat_lit 146645908904721)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 134184126352215815597)),(.ofNat (nat_lit 134184126352215818317)),true⟩⟩

theorem page145 : Span 1450 1460 list145 total145 :=
  ⟨.link (by decide +kernel) Page145.sums1450 <|
    .link (by decide +kernel) Page145.sums1451 <|
    .link (by decide +kernel) Page145.sums1452 <|
    .link (by decide +kernel) Page145.sums1453 <|
    .link (by decide +kernel) Page145.sums1454 <|
    .link (by decide +kernel) Page145.sums1455 <|
    .link (by decide +kernel) Page145.sums1456 <|
    .link (by decide +kernel) Page145.sums1457 <|
    .link (by decide +kernel) Page145.sums1458 <|
    .link (by decide +kernel) Page145.sums1459 <| .nil 1460,
    by decide +kernel⟩

noncomputable def list149 : List Wide := [Page149.cells1490,Page149.cells1491,Page149.cells1492,Page149.cells1493,Page149.cells1494,Page149.cells1495,Page149.cells1496,Page149.cells1497,Page149.cells1498,Page149.cells1499]

noncomputable def total149 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 487900919578)),(.ofNat (nat_lit 487900951588)),true⟩,⟨(.ofNat (nat_lit 1150910331327)),(.ofNat (nat_lit 1150910363337)),true⟩,⟨(.ofNat (nat_lit 3527434115789170)),(.ofNat (nat_lit 3527434115821181)),true⟩,⟨(.ofNat (nat_lit 1276427825855401)),(.ofNat (nat_lit 1276427825887415)),true⟩,⟨(.ofNat (nat_lit 274559501650325)),(.ofNat (nat_lit 274559501682335)),true⟩,⟨(.ofNat (nat_lit 481338348539685)),(.ofNat (nat_lit 481338348571698)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 40795450592971032)),(.ofNat (nat_lit 40795450623022114)),true⟩,⟨(.ofNat (nat_lit 14708806411080409)),(.ofNat (nat_lit 14708806423203851)),true⟩,⟨(.ofNat (nat_lit 3176725373480834)),(.ofNat (nat_lit 3176725376393851)),true⟩,⟨(.ofNat (nat_lit 5443906327783335)),(.ofNat (nat_lit 5443906332486181)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 270183327223)),(.ofNat (nat_lit 270183359236)),true⟩,⟨(.ofNat (nat_lit 555309359778)),(.ofNat (nat_lit 555309391791)),true⟩,⟨(.ofNat (nat_lit 323765075393684)),(.ofNat (nat_lit 323765075425696)),true⟩,⟨(.ofNat (nat_lit 130515337497802)),(.ofNat (nat_lit 130515337529813)),true⟩,⟨(.ofNat (nat_lit 26085807827438)),(.ofNat (nat_lit 26085807859451)),true⟩,⟨(.ofNat (nat_lit 47864419259787)),(.ofNat (nat_lit 47864419291800)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2926669085878951)),(.ofNat (nat_lit 2926669088678239)),true⟩,⟨(.ofNat (nat_lit 1106269456960402)),(.ofNat (nat_lit 1106269458021862)),true⟩,⟨(.ofNat (nat_lit 203323660866587)),(.ofNat (nat_lit 203323661080797)),true⟩,⟨(.ofNat (nat_lit 373078757331959)),(.ofNat (nat_lit 373078757700335)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 147540263667738968018)),(.ofNat (nat_lit 147540263667738970738)),true⟩⟩

theorem page149 : Span 1490 1500 list149 total149 :=
  ⟨.link (by decide +kernel) Page149.sums1490 <|
    .link (by decide +kernel) Page149.sums1491 <|
    .link (by decide +kernel) Page149.sums1492 <|
    .link (by decide +kernel) Page149.sums1493 <|
    .link (by decide +kernel) Page149.sums1494 <|
    .link (by decide +kernel) Page149.sums1495 <|
    .link (by decide +kernel) Page149.sums1496 <|
    .link (by decide +kernel) Page149.sums1497 <|
    .link (by decide +kernel) Page149.sums1498 <|
    .link (by decide +kernel) Page149.sums1499 <| .nil 1500,
    by decide +kernel⟩

noncomputable def list153 : List Wide := [Page153.cells1530,Page153.cells1531,Page153.cells1532,Page153.cells1533,Page153.cells1534,Page153.cells1535,Page153.cells1536,Page153.cells1537,Page153.cells1538,Page153.cells1539]

noncomputable def total153 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 286655692028)),(.ofNat (nat_lit 286655724042)),true⟩,⟨(.ofNat (nat_lit 660437379337)),(.ofNat (nat_lit 660437411348)),true⟩,⟨(.ofNat (nat_lit 1070378505451281)),(.ofNat (nat_lit 1070378505483292)),true⟩,⟨(.ofNat (nat_lit 386435809949061)),(.ofNat (nat_lit 386435809981071)),true⟩,⟨(.ofNat (nat_lit 85043284416071)),(.ofNat (nat_lit 85043284448083)),true⟩,⟨(.ofNat (nat_lit 147841464070312)),(.ofNat (nat_lit 147841464102324)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9378466478553580)),(.ofNat (nat_lit 9378466484624784)),true⟩,⟨(.ofNat (nat_lit 3413177620979706)),(.ofNat (nat_lit 3413177623598549)),true⟩,⟨(.ofNat (nat_lit 754484886413884)),(.ofNat (nat_lit 754484887096193)),true⟩,⟨(.ofNat (nat_lit 1287312493747776)),(.ofNat (nat_lit 1287312494816770)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 112652059143)),(.ofNat (nat_lit 112652091156)),true⟩,⟨(.ofNat (nat_lit 231512845484)),(.ofNat (nat_lit 231512877495)),true⟩,⟨(.ofNat (nat_lit 67665060981873)),(.ofNat (nat_lit 67665061013883)),true⟩,⟨(.ofNat (nat_lit 26304056228264)),(.ofNat (nat_lit 26304056260274)),true⟩,⟨(.ofNat (nat_lit 6325055531395)),(.ofNat (nat_lit 6325055563406)),true⟩,⟨(.ofNat (nat_lit 11233488732418)),(.ofNat (nat_lit 11233488764431)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 506584321431082)),(.ofNat (nat_lit 506584321894716)),true⟩,⟨(.ofNat (nat_lit 181821375178583)),(.ofNat (nat_lit 181821375360166)),true⟩,⟨(.ofNat (nat_lit 41520480487746)),(.ofNat (nat_lit 41520480553574)),true⟩,⟨(.ofNat (nat_lit 71224708584645)),(.ofNat (nat_lit 71224708674794)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 121642595510398167861)),(.ofNat (nat_lit 121642595510398170581)),true⟩⟩

theorem page153 : Span 1530 1540 list153 total153 :=
  ⟨.link (by decide +kernel) Page153.sums1530 <|
    .link (by decide +kernel) Page153.sums1531 <|
    .link (by decide +kernel) Page153.sums1532 <|
    .link (by decide +kernel) Page153.sums1533 <|
    .link (by decide +kernel) Page153.sums1534 <|
    .link (by decide +kernel) Page153.sums1535 <|
    .link (by decide +kernel) Page153.sums1536 <|
    .link (by decide +kernel) Page153.sums1537 <|
    .link (by decide +kernel) Page153.sums1538 <|
    .link (by decide +kernel) Page153.sums1539 <| .nil 1540,
    by decide +kernel⟩

noncomputable def list157 : List Wide := [Page157.cells1570,Page157.cells1571,Page157.cells1572,Page157.cells1573,Page157.cells1574,Page157.cells1575,Page157.cells1576,Page157.cells1577,Page157.cells1578,Page157.cells1579]

noncomputable def total157 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 215033608331)),(.ofNat (nat_lit 215033640342)),true⟩,⟨(.ofNat (nat_lit 488616999134)),(.ofNat (nat_lit 488617031145)),true⟩,⟨(.ofNat (nat_lit 824056309417440)),(.ofNat (nat_lit 824056309449452)),true⟩,⟨(.ofNat (nat_lit 292576977458105)),(.ofNat (nat_lit 292576977490115)),true⟩,⟨(.ofNat (nat_lit 65410052821826)),(.ofNat (nat_lit 65410052853836)),true⟩,⟨(.ofNat (nat_lit 109182388518310)),(.ofNat (nat_lit 109182388550320)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6258689505882726)),(.ofNat (nat_lit 6258689509702662)),true⟩,⟨(.ofNat (nat_lit 2267861216041903)),(.ofNat (nat_lit 2267861217747248)),true⟩,⟨(.ofNat (nat_lit 509521098238719)),(.ofNat (nat_lit 509521098704239)),true⟩,⟨(.ofNat (nat_lit 846953346294095)),(.ofNat (nat_lit 846953347002278)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 56688414932)),(.ofNat (nat_lit 56688446943)),true⟩,⟨(.ofNat (nat_lit 116702007799)),(.ofNat (nat_lit 116702039811)),true⟩,⟨(.ofNat (nat_lit 37600874289603)),(.ofNat (nat_lit 37600874321613)),true⟩,⟨(.ofNat (nat_lit 13453287250361)),(.ofNat (nat_lit 13453287282371)),true⟩,⟨(.ofNat (nat_lit 3622417019357)),(.ofNat (nat_lit 3622417051367)),true⟩,⟨(.ofNat (nat_lit 5397810798212)),(.ofNat (nat_lit 5397810830222)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 261744576857278)),(.ofNat (nat_lit 261744577085110)),true⟩,⟨(.ofNat (nat_lit 87677030431936)),(.ofNat (nat_lit 87677030527754)),true⟩,⟨(.ofNat (nat_lit 22435133976354)),(.ofNat (nat_lit 22435134024649)),true⟩,⟨(.ofNat (nat_lit 32448316042444)),(.ofNat (nat_lit 32448316098301)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 96195720629660077851)),(.ofNat (nat_lit 96195720629660080571)),true⟩⟩

theorem page157 : Span 1570 1580 list157 total157 :=
  ⟨.link (by decide +kernel) Page157.sums1570 <|
    .link (by decide +kernel) Page157.sums1571 <|
    .link (by decide +kernel) Page157.sums1572 <|
    .link (by decide +kernel) Page157.sums1573 <|
    .link (by decide +kernel) Page157.sums1574 <|
    .link (by decide +kernel) Page157.sums1575 <|
    .link (by decide +kernel) Page157.sums1576 <|
    .link (by decide +kernel) Page157.sums1577 <|
    .link (by decide +kernel) Page157.sums1578 <|
    .link (by decide +kernel) Page157.sums1579 <| .nil 1580,
    by decide +kernel⟩

noncomputable def list161 : List Wide := [Page161.cells1610,Page161.cells1611,Page161.cells1612,Page161.cells1613,Page161.cells1614,Page161.cells1615,Page161.cells1616,Page161.cells1617,Page161.cells1618,Page161.cells1619]

noncomputable def total161 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 341933620126)),(.ofNat (nat_lit 341933652137)),true⟩,⟨(.ofNat (nat_lit 800446985450)),(.ofNat (nat_lit 800447017463)),true⟩,⟨(.ofNat (nat_lit 1807935784151766)),(.ofNat (nat_lit 1807935784183777)),true⟩,⟨(.ofNat (nat_lit 650229094493757)),(.ofNat (nat_lit 650229094525767)),true⟩,⟨(.ofNat (nat_lit 142182376009824)),(.ofNat (nat_lit 142182376041835)),true⟩,⟨(.ofNat (nat_lit 245862978000921)),(.ofNat (nat_lit 245862978032932)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18058293721115510)),(.ofNat (nat_lit 18058293733637677)),true⟩,⟨(.ofNat (nat_lit 6512523521362520)),(.ofNat (nat_lit 6512523526545430)),true⟩,⟨(.ofNat (nat_lit 1426849818087951)),(.ofNat (nat_lit 1426849819382687)),true⟩,⟨(.ofNat (nat_lit 2423942987591142)),(.ofNat (nat_lit 2423942989641390)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 212525075245)),(.ofNat (nat_lit 212525107256)),true⟩,⟨(.ofNat (nat_lit 437386559709)),(.ofNat (nat_lit 437386591720)),true⟩,⟨(.ofNat (nat_lit 180447826833403)),(.ofNat (nat_lit 180447826865414)),true⟩,⟨(.ofNat (nat_lit 65108151201996)),(.ofNat (nat_lit 65108151234010)),true⟩,⟨(.ofNat (nat_lit 15485438946820)),(.ofNat (nat_lit 15485438978832)),true⟩,⟨(.ofNat (nat_lit 24997853900802)),(.ofNat (nat_lit 24997853932815)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1439197426796637)),(.ofNat (nat_lit 1439197428217337)),true⟩,⟨(.ofNat (nat_lit 477045083471524)),(.ofNat (nat_lit 477045083941428)),true⟩,⟨(.ofNat (nat_lit 105893025833253)),(.ofNat (nat_lit 105893025959528)),true⟩,⟨(.ofNat (nat_lit 166483702887584)),(.ofNat (nat_lit 166483703066641)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 118649385211191527657)),(.ofNat (nat_lit 118649385211191530377)),true⟩⟩

theorem page161 : Span 1610 1620 list161 total161 :=
  ⟨.link (by decide +kernel) Page161.sums1610 <|
    .link (by decide +kernel) Page161.sums1611 <|
    .link (by decide +kernel) Page161.sums1612 <|
    .link (by decide +kernel) Page161.sums1613 <|
    .link (by decide +kernel) Page161.sums1614 <|
    .link (by decide +kernel) Page161.sums1615 <|
    .link (by decide +kernel) Page161.sums1616 <|
    .link (by decide +kernel) Page161.sums1617 <|
    .link (by decide +kernel) Page161.sums1618 <|
    .link (by decide +kernel) Page161.sums1619 <| .nil 1620,
    by decide +kernel⟩

noncomputable def list165 : List Wide := [Page165.cells1650,Page165.cells1651,Page165.cells1652,Page165.cells1653,Page165.cells1654,Page165.cells1655,Page165.cells1656,Page165.cells1657,Page165.cells1658,Page165.cells1659]

noncomputable def total165 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 274149169030)),(.ofNat (nat_lit 274149201042)),true⟩,⟨(.ofNat (nat_lit 636072282011)),(.ofNat (nat_lit 636072314022)),true⟩,⟨(.ofNat (nat_lit 1183677085751016)),(.ofNat (nat_lit 1183677085783027)),true⟩,⟨(.ofNat (nat_lit 423634811448116)),(.ofNat (nat_lit 423634811480126)),true⟩,⟨(.ofNat (nat_lit 93256683137227)),(.ofNat (nat_lit 93256683169238)),true⟩,⟨(.ofNat (nat_lit 159801694782855)),(.ofNat (nat_lit 159801694814866)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10500692952556997)),(.ofNat (nat_lit 10500692959457528)),true⟩,⟨(.ofNat (nat_lit 3794051619676247)),(.ofNat (nat_lit 3794051622613525)),true⟩,⟨(.ofNat (nat_lit 837581728916904)),(.ofNat (nat_lit 837581729676289)),true⟩,⟨(.ofNat (nat_lit 1416041248480505)),(.ofNat (nat_lit 1416041249664617)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 110641628230)),(.ofNat (nat_lit 110641660241)),true⟩,⟨(.ofNat (nat_lit 227937863892)),(.ofNat (nat_lit 227937895906)),true⟩,⟨(.ofNat (nat_lit 83473102563811)),(.ofNat (nat_lit 83473102595822)),true⟩,⟨(.ofNat (nat_lit 28642089627099)),(.ofNat (nat_lit 28642089659110)),true⟩,⟨(.ofNat (nat_lit 7244554685637)),(.ofNat (nat_lit 7244554717650)),true⟩,⟨(.ofNat (nat_lit 11036878428561)),(.ofNat (nat_lit 11036878460573)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 627683242788954)),(.ofNat (nat_lit 627683243377236)),true⟩,⟨(.ofNat (nat_lit 198182527330207)),(.ofNat (nat_lit 198182527527877)),true⟩,⟨(.ofNat (nat_lit 46816321860134)),(.ofNat (nat_lit 46816321929912)),true⟩,⟨(.ofNat (nat_lit 69114458787172)),(.ofNat (nat_lit 69114458874784)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 111116778512444182166)),(.ofNat (nat_lit 111116778512444184886)),true⟩⟩

theorem page165 : Span 1650 1660 list165 total165 :=
  ⟨.link (by decide +kernel) Page165.sums1650 <|
    .link (by decide +kernel) Page165.sums1651 <|
    .link (by decide +kernel) Page165.sums1652 <|
    .link (by decide +kernel) Page165.sums1653 <|
    .link (by decide +kernel) Page165.sums1654 <|
    .link (by decide +kernel) Page165.sums1655 <|
    .link (by decide +kernel) Page165.sums1656 <|
    .link (by decide +kernel) Page165.sums1657 <|
    .link (by decide +kernel) Page165.sums1658 <|
    .link (by decide +kernel) Page165.sums1659 <| .nil 1660,
    by decide +kernel⟩

noncomputable def list169 : List Wide := [Page169.cells1690,Page169.cells1691,Page169.cells1692,Page169.cells1693,Page169.cells1694,Page169.cells1695,Page169.cells1696,Page169.cells1697,Page169.cells1698,Page169.cells1699]

noncomputable def total169 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 453984544151)),(.ofNat (nat_lit 453984576162)),true⟩,⟨(.ofNat (nat_lit 1075637583926)),(.ofNat (nat_lit 1075637615937)),true⟩,⟨(.ofNat (nat_lit 3249445370969920)),(.ofNat (nat_lit 3249445371001931)),true⟩,⟨(.ofNat (nat_lit 1159788167456724)),(.ofNat (nat_lit 1159788167488737)),true⟩,⟨(.ofNat (nat_lit 254062960029673)),(.ofNat (nat_lit 254062960061685)),true⟩,⟨(.ofNat (nat_lit 433810010211101)),(.ofNat (nat_lit 433810010243111)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 34382559640773357)),(.ofNat (nat_lit 34382559665196965)),true⟩,⟨(.ofNat (nat_lit 12313867464725039)),(.ofNat (nat_lit 12313867474653939)),true⟩,⟨(.ofNat (nat_lit 2696184925456976)),(.ofNat (nat_lit 2696184927896858)),true⟩,⟨(.ofNat (nat_lit 4546272641957695)),(.ofNat (nat_lit 4546272645829615)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 309682979219)),(.ofNat (nat_lit 309683011235)),true⟩,⟨(.ofNat (nat_lit 636677186705)),(.ofNat (nat_lit 636677218716)),true⟩,⟨(.ofNat (nat_lit 335036936933805)),(.ofNat (nat_lit 335036936965816)),true⟩,⟨(.ofNat (nat_lit 111189488370136)),(.ofNat (nat_lit 111189488402148)),true⟩,⟨(.ofNat (nat_lit 27531544590166)),(.ofNat (nat_lit 27531544622179)),true⟩,⟨(.ofNat (nat_lit 39647770505386)),(.ofNat (nat_lit 39647770537399)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2740446052207569)),(.ofNat (nat_lit 2740446055001803)),true⟩,⟨(.ofNat (nat_lit 833658683104140)),(.ofNat (nat_lit 833658683928459)),true⟩,⟨(.ofNat (nat_lit 190381177306157)),(.ofNat (nat_lit 190381177510950)),true⟩,⟨(.ofNat (nat_lit 268165217881698)),(.ofNat (nat_lit 268165218155207)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 114208393766492644451)),(.ofNat (nat_lit 114208393766492647171)),true⟩⟩

theorem page169 : Span 1690 1700 list169 total169 :=
  ⟨.link (by decide +kernel) Page169.sums1690 <|
    .link (by decide +kernel) Page169.sums1691 <|
    .link (by decide +kernel) Page169.sums1692 <|
    .link (by decide +kernel) Page169.sums1693 <|
    .link (by decide +kernel) Page169.sums1694 <|
    .link (by decide +kernel) Page169.sums1695 <|
    .link (by decide +kernel) Page169.sums1696 <|
    .link (by decide +kernel) Page169.sums1697 <|
    .link (by decide +kernel) Page169.sums1698 <|
    .link (by decide +kernel) Page169.sums1699 <| .nil 1700,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

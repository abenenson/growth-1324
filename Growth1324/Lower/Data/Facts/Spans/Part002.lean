module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part002
public import Growth1324.Lower.Data.Facts.Slope.Part006
public import Growth1324.Lower.Data.Facts.Slope.Part010
public import Growth1324.Lower.Data.Facts.Slope.Part014
public import Growth1324.Lower.Data.Facts.Slope.Part018
public import Growth1324.Lower.Data.Facts.Slope.Part022
public import Growth1324.Lower.Data.Facts.Slope.Part026
public import Growth1324.Lower.Data.Facts.Slope.Part030
public import Growth1324.Lower.Data.Facts.Slope.Part034
public import Growth1324.Lower.Data.Facts.Slope.Part038
public import Growth1324.Lower.Data.Facts.Slope.Part042
public import Growth1324.Lower.Data.Facts.Slope.Part046
public import Growth1324.Lower.Data.Facts.Slope.Part050
public import Growth1324.Lower.Data.Facts.Slope.Part054
public import Growth1324.Lower.Data.Facts.Slope.Part058
public import Growth1324.Lower.Data.Facts.Slope.Part062
public import Growth1324.Lower.Data.Facts.Slope.Part066
public import Growth1324.Lower.Data.Facts.Slope.Part070
public import Growth1324.Lower.Data.Facts.Slope.Part074
public import Growth1324.Lower.Data.Facts.Slope.Part078
public import Growth1324.Lower.Data.Facts.Slope.Part082
public import Growth1324.Lower.Data.Facts.Slope.Part086
public import Growth1324.Lower.Data.Facts.Slope.Part090
public import Growth1324.Lower.Data.Facts.Slope.Part094
public import Growth1324.Lower.Data.Facts.Slope.Part098
public import Growth1324.Lower.Data.Facts.Slope.Part102
public import Growth1324.Lower.Data.Facts.Slope.Part106
public import Growth1324.Lower.Data.Facts.Slope.Part110
public import Growth1324.Lower.Data.Facts.Slope.Part114
public import Growth1324.Lower.Data.Facts.Slope.Part118
public import Growth1324.Lower.Data.Facts.Slope.Part122
public import Growth1324.Lower.Data.Facts.Slope.Part126
public import Growth1324.Lower.Data.Facts.Slope.Part130
public import Growth1324.Lower.Data.Facts.Slope.Part134
public import Growth1324.Lower.Data.Facts.Slope.Part138
public import Growth1324.Lower.Data.Facts.Slope.Part142
public import Growth1324.Lower.Data.Facts.Slope.Part146
public import Growth1324.Lower.Data.Facts.Slope.Part150
public import Growth1324.Lower.Data.Facts.Slope.Part154
public import Growth1324.Lower.Data.Facts.Slope.Part158
public import Growth1324.Lower.Data.Facts.Slope.Part162
public import Growth1324.Lower.Data.Facts.Slope.Part166
public import Growth1324.Lower.Data.Facts.Slope.Part170

/-! # Spans of 43 pages, 2 to 170

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list002 : List Wide := [Page002.cells20,Page002.cells21,Page002.cells22,Page002.cells23,Page002.cells24,Page002.cells25,Page002.cells26,Page002.cells27,Page002.cells28,Page002.cells29]

noncomputable def total002 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 145231705075657)),(.ofNat (nat_lit 145231705107667)),true⟩,⟨(.ofNat (nat_lit 236513124631409)),(.ofNat (nat_lit 236513124663421)),true⟩,⟨(.ofNat (nat_lit 26963822059374234)),(.ofNat (nat_lit 26963822059406250)),true⟩,⟨(.ofNat (nat_lit 10727498938282138)),(.ofNat (nat_lit 10727498938314153)),true⟩,⟨(.ofNat (nat_lit 2243817993442221)),(.ofNat (nat_lit 2243817993474234)),true⟩,⟨(.ofNat (nat_lit 4505422223840409)),(.ofNat (nat_lit 4505422223872420)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 121201205437047975)),(.ofNat (nat_lit 121201205506371194)),true⟩,⟨(.ofNat (nat_lit 49234819912086656)),(.ofNat (nat_lit 49234819948169359)),true⟩,⟨(.ofNat (nat_lit 10588765757025063)),(.ofNat (nat_lit 10588765766706523)),true⟩,⟨(.ofNat (nat_lit 20309257435109982)),(.ofNat (nat_lit 20309257450989727)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 30184541299257)),(.ofNat (nat_lit 30184541331268)),true⟩,⟨(.ofNat (nat_lit 45748363797930)),(.ofNat (nat_lit 45748363829944)),true⟩,⟨(.ofNat (nat_lit 1679864685150975)),(.ofNat (nat_lit 1679864685182985)),true⟩,⟨(.ofNat (nat_lit 888098133779000)),(.ofNat (nat_lit 888098133811013)),true⟩,⟨(.ofNat (nat_lit 160620490741363)),(.ofNat (nat_lit 160620490773374)),true⟩,⟨(.ofNat (nat_lit 428467868628964)),(.ofNat (nat_lit 428467868660975)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8662762017428426)),(.ofNat (nat_lit 8662762020558580)),true⟩,⟨(.ofNat (nat_lit 4155648666968342)),(.ofNat (nat_lit 4155648668609841)),true⟩,⟨(.ofNat (nat_lit 712345563745582)),(.ofNat (nat_lit 712345564069861)),true⟩,⟨(.ofNat (nat_lit 1819797464346819)),(.ofNat (nat_lit 1819797465147912)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 387473435295943147661)),(.ofNat (nat_lit 387473435295943150381)),true⟩⟩

theorem page002 : Span 20 30 list002 total002 :=
  ⟨.link (by decide +kernel) Page002.sums20 <|
    .link (by decide +kernel) Page002.sums21 <|
    .link (by decide +kernel) Page002.sums22 <|
    .link (by decide +kernel) Page002.sums23 <|
    .link (by decide +kernel) Page002.sums24 <|
    .link (by decide +kernel) Page002.sums25 <|
    .link (by decide +kernel) Page002.sums26 <|
    .link (by decide +kernel) Page002.sums27 <|
    .link (by decide +kernel) Page002.sums28 <|
    .link (by decide +kernel) Page002.sums29 <| .nil 30,
    by decide +kernel⟩

noncomputable def list006 : List Wide := [Page006.cells60,Page006.cells61,Page006.cells62,Page006.cells63,Page006.cells64,Page006.cells65,Page006.cells66,Page006.cells67,Page006.cells68,Page006.cells69]

noncomputable def total006 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 71962656126946)),(.ofNat (nat_lit 71962656158963)),true⟩,⟨(.ofNat (nat_lit 129450220164347)),(.ofNat (nat_lit 129450220196359)),true⟩,⟨(.ofNat (nat_lit 77717212700797470)),(.ofNat (nat_lit 77717212700829482)),true⟩,⟨(.ofNat (nat_lit 28069805805796782)),(.ofNat (nat_lit 28069805805828792)),true⟩,⟨(.ofNat (nat_lit 6174853723091558)),(.ofNat (nat_lit 6174853723123573)),true⟩,⟨(.ofNat (nat_lit 10624294372922059)),(.ofNat (nat_lit 10624294372954072)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 678853059728379544)),(.ofNat (nat_lit 678853060217952556)),true⟩,⟨(.ofNat (nat_lit 245407666895629891)),(.ofNat (nat_lit 245407667098995600)),true⟩,⟨(.ofNat (nat_lit 53897137042533642)),(.ofNat (nat_lit 53897137092774201)),true⟩,⟨(.ofNat (nat_lit 91146169497684884)),(.ofNat (nat_lit 91146169577404556)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 59638108740048)),(.ofNat (nat_lit 59638108772059)),true⟩,⟨(.ofNat (nat_lit 90876923410194)),(.ofNat (nat_lit 90876923442204)),true⟩,⟨(.ofNat (nat_lit 11708557146224034)),(.ofNat (nat_lit 11708557146256048)),true⟩,⟨(.ofNat (nat_lit 3934574279160062)),(.ofNat (nat_lit 3934574279192073)),true⟩,⟨(.ofNat (nat_lit 1001313867870693)),(.ofNat (nat_lit 1001313867902704)),true⟩,⟨(.ofNat (nat_lit 1395231839513056)),(.ofNat (nat_lit 1395231839545069)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 84316196927369453)),(.ofNat (nat_lit 84316197010131710)),true⟩,⟨(.ofNat (nat_lit 25074896889271542)),(.ofNat (nat_lit 25074896912463601)),true⟩,⟨(.ofNat (nat_lit 5668967865441270)),(.ofNat (nat_lit 5668967870513911)),true⟩,⟨(.ofNat (nat_lit 7710948188699677)),(.ofNat (nat_lit 7710948195552991)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 279707346353555404011)),(.ofNat (nat_lit 279707346353555406731)),true⟩⟩

theorem page006 : Span 60 70 list006 total006 :=
  ⟨.link (by decide +kernel) Page006.sums60 <|
    .link (by decide +kernel) Page006.sums61 <|
    .link (by decide +kernel) Page006.sums62 <|
    .link (by decide +kernel) Page006.sums63 <|
    .link (by decide +kernel) Page006.sums64 <|
    .link (by decide +kernel) Page006.sums65 <|
    .link (by decide +kernel) Page006.sums66 <|
    .link (by decide +kernel) Page006.sums67 <|
    .link (by decide +kernel) Page006.sums68 <|
    .link (by decide +kernel) Page006.sums69 <| .nil 70,
    by decide +kernel⟩

noncomputable def list010 : List Wide := [Page010.cells100,Page010.cells101,Page010.cells102,Page010.cells103,Page010.cells104,Page010.cells105,Page010.cells106,Page010.cells107,Page010.cells108,Page010.cells109]

noncomputable def total010 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 29485104153636)),(.ofNat (nat_lit 29485104185650)),true⟩,⟨(.ofNat (nat_lit 53710738269408)),(.ofNat (nat_lit 53710738301424)),true⟩,⟨(.ofNat (nat_lit 11781399698259915)),(.ofNat (nat_lit 11781399698291930)),true⟩,⟨(.ofNat (nat_lit 4564320004592800)),(.ofNat (nat_lit 4564320004624815)),true⟩,⟨(.ofNat (nat_lit 993139787879905)),(.ofNat (nat_lit 993139787911920)),true⟩,⟨(.ofNat (nat_lit 1869037186178586)),(.ofNat (nat_lit 1869037186210601)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 64896518786890257)),(.ofNat (nat_lit 64896518823521541)),true⟩,⟨(.ofNat (nat_lit 25420163497605545)),(.ofNat (nat_lit 25420163515645504)),true⟩,⟨(.ofNat (nat_lit 5631160774383632)),(.ofNat (nat_lit 5631160779190776)),true⟩,⟨(.ofNat (nat_lit 10182592582290616)),(.ofNat (nat_lit 10182592590021487)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5867626727129)),(.ofNat (nat_lit 5867626759141)),true⟩,⟨(.ofNat (nat_lit 9941412183699)),(.ofNat (nat_lit 9941412215712)),true⟩,⟨(.ofNat (nat_lit 678584466682827)),(.ofNat (nat_lit 678584466714838)),true⟩,⟨(.ofNat (nat_lit 340199621557641)),(.ofNat (nat_lit 340199621589651)),true⟩,⟨(.ofNat (nat_lit 70722199594399)),(.ofNat (nat_lit 70722199626409)),true⟩,⟨(.ofNat (nat_lit 159465321247893)),(.ofNat (nat_lit 159465321279906)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4038395513597987)),(.ofNat (nat_lit 4038395515171737)),true⟩,⟨(.ofNat (nat_lit 1856070177522501)),(.ofNat (nat_lit 1856070178304629)),true⟩,⟨(.ofNat (nat_lit 369103676304950)),(.ofNat (nat_lit 369103676489357)),true⟩,⟨(.ofNat (nat_lit 792713236227251)),(.ofNat (nat_lit 792713236595433)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 437106036166896049346)),(.ofNat (nat_lit 437106036166896052066)),true⟩⟩

theorem page010 : Span 100 110 list010 total010 :=
  ⟨.link (by decide +kernel) Page010.sums100 <|
    .link (by decide +kernel) Page010.sums101 <|
    .link (by decide +kernel) Page010.sums102 <|
    .link (by decide +kernel) Page010.sums103 <|
    .link (by decide +kernel) Page010.sums104 <|
    .link (by decide +kernel) Page010.sums105 <|
    .link (by decide +kernel) Page010.sums106 <|
    .link (by decide +kernel) Page010.sums107 <|
    .link (by decide +kernel) Page010.sums108 <|
    .link (by decide +kernel) Page010.sums109 <| .nil 110,
    by decide +kernel⟩

noncomputable def list014 : List Wide := [Page014.cells140,Page014.cells141,Page014.cells142,Page014.cells143,Page014.cells144,Page014.cells145,Page014.cells146,Page014.cells147,Page014.cells148,Page014.cells149]

noncomputable def total014 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 46219765273172)),(.ofNat (nat_lit 46219765305187)),true⟩,⟨(.ofNat (nat_lit 85790364671285)),(.ofNat (nat_lit 85790364703300)),true⟩,⟨(.ofNat (nat_lit 32749179643900171)),(.ofNat (nat_lit 32749179643932185)),true⟩,⟨(.ofNat (nat_lit 12160554700658355)),(.ofNat (nat_lit 12160554700690371)),true⟩,⟨(.ofNat (nat_lit 2739309881163534)),(.ofNat (nat_lit 2739309881195549)),true⟩,⟨(.ofNat (nat_lit 4754572589774933)),(.ofNat (nat_lit 4754572589806948)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 214941919191564810)),(.ofNat (nat_lit 214941919320704140)),true⟩,⟨(.ofNat (nat_lit 80664134842844368)),(.ofNat (nat_lit 80664134902368085)),true⟩,⟨(.ofNat (nat_lit 18229865766790059)),(.ofNat (nat_lit 18229865782344361)),true⟩,⟨(.ofNat (nat_lit 31017405151406864)),(.ofNat (nat_lit 31017405175990445)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12967546395333)),(.ofNat (nat_lit 12967546427346)),true⟩,⟨(.ofNat (nat_lit 21990241227477)),(.ofNat (nat_lit 21990241259489)),true⟩,⟨(.ofNat (nat_lit 2052272768499032)),(.ofNat (nat_lit 2052272768531046)),true⟩,⟨(.ofNat (nat_lit 948077188563443)),(.ofNat (nat_lit 948077188595457)),true⟩,⟨(.ofNat (nat_lit 214439926996513)),(.ofNat (nat_lit 214439927028528)),true⟩,⟨(.ofNat (nat_lit 411243461946221)),(.ofNat (nat_lit 411243461978235)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13140603056113227)),(.ofNat (nat_lit 13140603062543997)),true⟩,⟨(.ofNat (nat_lit 5580438567412364)),(.ofNat (nat_lit 5580438570244319)),true⟩,⟨(.ofNat (nat_lit 1194556631522994)),(.ofNat (nat_lit 1194556632153741)),true⟩,⟨(.ofNat (nat_lit 2192130658925533)),(.ofNat (nat_lit 2192130660073548)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 494414589499622231718)),(.ofNat (nat_lit 494414589499622234438)),true⟩⟩

theorem page014 : Span 140 150 list014 total014 :=
  ⟨.link (by decide +kernel) Page014.sums140 <|
    .link (by decide +kernel) Page014.sums141 <|
    .link (by decide +kernel) Page014.sums142 <|
    .link (by decide +kernel) Page014.sums143 <|
    .link (by decide +kernel) Page014.sums144 <|
    .link (by decide +kernel) Page014.sums145 <|
    .link (by decide +kernel) Page014.sums146 <|
    .link (by decide +kernel) Page014.sums147 <|
    .link (by decide +kernel) Page014.sums148 <|
    .link (by decide +kernel) Page014.sums149 <| .nil 150,
    by decide +kernel⟩

noncomputable def list018 : List Wide := [Page018.cells180,Page018.cells181,Page018.cells182,Page018.cells183,Page018.cells184,Page018.cells185,Page018.cells186,Page018.cells187,Page018.cells188,Page018.cells189]

noncomputable def total018 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15065934871197)),(.ofNat (nat_lit 15065934903207)),true⟩,⟨(.ofNat (nat_lit 28738353880995)),(.ofNat (nat_lit 28738353913006)),true⟩,⟨(.ofNat (nat_lit 15439128886930095)),(.ofNat (nat_lit 15439128886962106)),true⟩,⟨(.ofNat (nat_lit 5592835983302578)),(.ofNat (nat_lit 5592835983334592)),true⟩,⟨(.ofNat (nat_lit 1246716795009309)),(.ofNat (nat_lit 1246716795041322)),true⟩,⟨(.ofNat (nat_lit 2143318426014480)),(.ofNat (nat_lit 2143318426046492)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 108199824310593706)),(.ofNat (nat_lit 108199824380446506)),true⟩,⟨(.ofNat (nat_lit 39711001970494243)),(.ofNat (nat_lit 39711002001537402)),true⟩,⟨(.ofNat (nat_lit 8884607252724326)),(.ofNat (nat_lit 8884607260756008)),true⟩,⟨(.ofNat (nat_lit 15036305522841273)),(.ofNat (nat_lit 15036305535470591)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9924912906454)),(.ofNat (nat_lit 9924912938467)),true⟩,⟨(.ofNat (nat_lit 16825029325078)),(.ofNat (nat_lit 16825029357092)),true⟩,⟨(.ofNat (nat_lit 1773744355972821)),(.ofNat (nat_lit 1773744356004833)),true⟩,⟨(.ofNat (nat_lit 673239465001760)),(.ofNat (nat_lit 673239465033771)),true⟩,⟨(.ofNat (nat_lit 171677827148065)),(.ofNat (nat_lit 171677827180079)),true⟩,⟨(.ofNat (nat_lit 278097021716487)),(.ofNat (nat_lit 278097021748501)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10877954769975841)),(.ofNat (nat_lit 10877954778405832)),true⟩,⟨(.ofNat (nat_lit 3721520307187635)),(.ofNat (nat_lit 3721520309993952)),true⟩,⟨(.ofNat (nat_lit 883111032016131)),(.ofNat (nat_lit 883111032704577)),true⟩,⟨(.ofNat (nat_lit 1372235126794717)),(.ofNat (nat_lit 1372235127858257)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 187812780618334916642)),(.ofNat (nat_lit 187812780618334919362)),true⟩⟩

theorem page018 : Span 180 190 list018 total018 :=
  ⟨.link (by decide +kernel) Page018.sums180 <|
    .link (by decide +kernel) Page018.sums181 <|
    .link (by decide +kernel) Page018.sums182 <|
    .link (by decide +kernel) Page018.sums183 <|
    .link (by decide +kernel) Page018.sums184 <|
    .link (by decide +kernel) Page018.sums185 <|
    .link (by decide +kernel) Page018.sums186 <|
    .link (by decide +kernel) Page018.sums187 <|
    .link (by decide +kernel) Page018.sums188 <|
    .link (by decide +kernel) Page018.sums189 <| .nil 190,
    by decide +kernel⟩

noncomputable def list022 : List Wide := [Page022.cells220,Page022.cells221,Page022.cells222,Page022.cells223,Page022.cells224,Page022.cells225,Page022.cells226,Page022.cells227,Page022.cells228,Page022.cells229]

noncomputable def total022 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1992172070267)),(.ofNat (nat_lit 1992172102279)),true⟩,⟨(.ofNat (nat_lit 3956517546724)),(.ofNat (nat_lit 3956517578734)),true⟩,⟨(.ofNat (nat_lit 854979172628499)),(.ofNat (nat_lit 854979172660511)),true⟩,⟨(.ofNat (nat_lit 339609647732624)),(.ofNat (nat_lit 339609647764638)),true⟩,⟨(.ofNat (nat_lit 71629289753793)),(.ofNat (nat_lit 71629289785804)),true⟩,⟨(.ofNat (nat_lit 144833348217711)),(.ofNat (nat_lit 144833348249722)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4388807486815376)),(.ofNat (nat_lit 4388807489146372)),true⟩,⟨(.ofNat (nat_lit 1768813487694384)),(.ofNat (nat_lit 1768813488909906)),true⟩,⟨(.ofNat (nat_lit 383295985546246)),(.ofNat (nat_lit 383295985894319)),true⟩,⟨(.ofNat (nat_lit 736190381012506)),(.ofNat (nat_lit 736190381564338)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 192007669225)),(.ofNat (nat_lit 192007701235)),true⟩,⟨(.ofNat (nat_lit 362900475392)),(.ofNat (nat_lit 362900507402)),true⟩,⟨(.ofNat (nat_lit 25504441096118)),(.ofNat (nat_lit 25504441128128)),true⟩,⟨(.ofNat (nat_lit 13735489057428)),(.ofNat (nat_lit 13735489089439)),true⟩,⟨(.ofNat (nat_lit 2605148126127)),(.ofNat (nat_lit 2605148158138)),true⟩,⟨(.ofNat (nat_lit 7063679821526)),(.ofNat (nat_lit 7063679853537)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 148278677891242)),(.ofNat (nat_lit 148278677971779)),true⟩,⟨(.ofNat (nat_lit 73163518294186)),(.ofNat (nat_lit 73163518352168)),true⟩,⟨(.ofNat (nat_lit 13499442769823)),(.ofNat (nat_lit 13499442806728)),true⟩,⟨(.ofNat (nat_lit 34512455319281)),(.ofNat (nat_lit 34512455364518)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 238414641443487175537)),(.ofNat (nat_lit 238414641443487178259)),true⟩⟩

theorem page022 : Span 220 230 list022 total022 :=
  ⟨.link (by decide +kernel) Page022.sums220 <|
    .link (by decide +kernel) Page022.sums221 <|
    .link (by decide +kernel) Page022.sums222 <|
    .link (by decide +kernel) Page022.sums223 <|
    .link (by decide +kernel) Page022.sums224 <|
    .link (by decide +kernel) Page022.sums225 <|
    .link (by decide +kernel) Page022.sums226 <|
    .link (by decide +kernel) Page022.sums227 <|
    .link (by decide +kernel) Page022.sums228 <|
    .link (by decide +kernel) Page022.sums229 <| .nil 230,
    by decide +kernel⟩

noncomputable def list026 : List Wide := [Page026.cells260,Page026.cells261,Page026.cells262,Page026.cells263,Page026.cells264,Page026.cells265,Page026.cells266,Page026.cells267,Page026.cells268,Page026.cells269]

noncomputable def total026 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2819210137059)),(.ofNat (nat_lit 2819210169073)),true⟩,⟨(.ofNat (nat_lit 5647875587362)),(.ofNat (nat_lit 5647875619377)),true⟩,⟨(.ofNat (nat_lit 1645122243166244)),(.ofNat (nat_lit 1645122243198257)),true⟩,⟨(.ofNat (nat_lit 645794540754868)),(.ofNat (nat_lit 645794540786882)),true⟩,⟨(.ofNat (nat_lit 137078951394281)),(.ofNat (nat_lit 137078951426294)),true⟩,⟨(.ofNat (nat_lit 270000608856435)),(.ofNat (nat_lit 270000608888446)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9726615113166523)),(.ofNat (nat_lit 9726615118545152)),true⟩,⟨(.ofNat (nat_lit 3840108101367005)),(.ofNat (nat_lit 3840108104018573)),true⟩,⟨(.ofNat (nat_lit 833252143728445)),(.ofNat (nat_lit 833252144446127)),true⟩,⟨(.ofNat (nat_lit 1561622145828290)),(.ofNat (nat_lit 1561622146984358)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 404207000199)),(.ofNat (nat_lit 404207032209)),true⟩,⟨(.ofNat (nat_lit 759000288099)),(.ofNat (nat_lit 759000320109)),true⟩,⟨(.ofNat (nat_lit 70732274633803)),(.ofNat (nat_lit 70732274665814)),true⟩,⟨(.ofNat (nat_lit 37455845516884)),(.ofNat (nat_lit 37455845548894)),true⟩,⟨(.ofNat (nat_lit 7119253643747)),(.ofNat (nat_lit 7119253675759)),true⟩,⟨(.ofNat (nat_lit 18460404444295)),(.ofNat (nat_lit 18460404476305)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 450743148248056)),(.ofNat (nat_lit 450743148451540)),true⟩,⟨(.ofNat (nat_lit 220099263108400)),(.ofNat (nat_lit 220099263229121)),true⟩,⟨(.ofNat (nat_lit 40403280321228)),(.ofNat (nat_lit 40403280369732)),true⟩,⟨(.ofNat (nat_lit 99854194641834)),(.ofNat (nat_lit 99854194715861)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 291444927113919337834)),(.ofNat (nat_lit 291444927113919340554)),true⟩⟩

theorem page026 : Span 260 270 list026 total026 :=
  ⟨.link (by decide +kernel) Page026.sums260 <|
    .link (by decide +kernel) Page026.sums261 <|
    .link (by decide +kernel) Page026.sums262 <|
    .link (by decide +kernel) Page026.sums263 <|
    .link (by decide +kernel) Page026.sums264 <|
    .link (by decide +kernel) Page026.sums265 <|
    .link (by decide +kernel) Page026.sums266 <|
    .link (by decide +kernel) Page026.sums267 <|
    .link (by decide +kernel) Page026.sums268 <|
    .link (by decide +kernel) Page026.sums269 <| .nil 270,
    by decide +kernel⟩

noncomputable def list030 : List Wide := [Page030.cells300,Page030.cells301,Page030.cells302,Page030.cells303,Page030.cells304,Page030.cells305,Page030.cells306,Page030.cells307,Page030.cells308,Page030.cells309]

noncomputable def total030 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1462665825000)),(.ofNat (nat_lit 1462665857013)),true⟩,⟨(.ofNat (nat_lit 2910316948573)),(.ofNat (nat_lit 2910316980587)),true⟩,⟨(.ofNat (nat_lit 748427922810050)),(.ofNat (nat_lit 748427922842061)),true⟩,⟨(.ofNat (nat_lit 286314120597114)),(.ofNat (nat_lit 286314120629126)),true⟩,⟨(.ofNat (nat_lit 63772153445816)),(.ofNat (nat_lit 63772153477828)),true⟩,⟨(.ofNat (nat_lit 118700016592381)),(.ofNat (nat_lit 118700016624396)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3907477789705923)),(.ofNat (nat_lit 3907477791788320)),true⟩,⟨(.ofNat (nat_lit 1522216469891984)),(.ofNat (nat_lit 1522216470960321)),true⟩,⟨(.ofNat (nat_lit 345828764188188)),(.ofNat (nat_lit 345828764501422)),true⟩,⟨(.ofNat (nat_lit 619063425055537)),(.ofNat (nat_lit 619063425537653)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 125767536915)),(.ofNat (nat_lit 125767568925)),true⟩,⟨(.ofNat (nat_lit 236468000544)),(.ofNat (nat_lit 236468032554)),true⟩,⟨(.ofNat (nat_lit 20047318501145)),(.ofNat (nat_lit 20047318533156)),true⟩,⟨(.ofNat (nat_lit 9905203221971)),(.ofNat (nat_lit 9905203253981)),true⟩,⟨(.ofNat (nat_lit 2188609436403)),(.ofNat (nat_lit 2188609468413)),true⟩,⟨(.ofNat (nat_lit 4938578140795)),(.ofNat (nat_lit 4938578172805)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 120370485512682)),(.ofNat (nat_lit 120370485587012)),true⟩,⟨(.ofNat (nat_lit 54757148180835)),(.ofNat (nat_lit 54757148233593)),true⟩,⟨(.ofNat (nat_lit 11759452609527)),(.ofNat (nat_lit 11759452646097)),true⟩,⟨(.ofNat (nat_lit 25059613987864)),(.ofNat (nat_lit 25059614030038)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 222293438856910770153)),(.ofNat (nat_lit 222293438856910772873)),true⟩⟩

theorem page030 : Span 300 310 list030 total030 :=
  ⟨.link (by decide +kernel) Page030.sums300 <|
    .link (by decide +kernel) Page030.sums301 <|
    .link (by decide +kernel) Page030.sums302 <|
    .link (by decide +kernel) Page030.sums303 <|
    .link (by decide +kernel) Page030.sums304 <|
    .link (by decide +kernel) Page030.sums305 <|
    .link (by decide +kernel) Page030.sums306 <|
    .link (by decide +kernel) Page030.sums307 <|
    .link (by decide +kernel) Page030.sums308 <|
    .link (by decide +kernel) Page030.sums309 <| .nil 310,
    by decide +kernel⟩

noncomputable def list034 : List Wide := [Page034.cells340,Page034.cells341,Page034.cells342,Page034.cells343,Page034.cells344,Page034.cells345,Page034.cells346,Page034.cells347,Page034.cells348,Page034.cells349]

noncomputable def total034 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4820224803643)),(.ofNat (nat_lit 4820224835656)),true⟩,⟨(.ofNat (nat_lit 9693447482178)),(.ofNat (nat_lit 9693447514194)),true⟩,⟨(.ofNat (nat_lit 3555916567724549)),(.ofNat (nat_lit 3555916567756563)),true⟩,⟨(.ofNat (nat_lit 1371819540360634)),(.ofNat (nat_lit 1371819540392647)),true⟩,⟨(.ofNat (nat_lit 298436747567402)),(.ofNat (nat_lit 298436747599416)),true⟩,⟨(.ofNat (nat_lit 559164839558995)),(.ofNat (nat_lit 559164839591010)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22089667207089406)),(.ofNat (nat_lit 22089667219410878)),true⟩,⟨(.ofNat (nat_lit 8576864315432654)),(.ofNat (nat_lit 8576864321367360)),true⟩,⟨(.ofNat (nat_lit 1895562899835198)),(.ofNat (nat_lit 1895562901415064)),true⟩,⟨(.ofNat (nat_lit 3415672395563614)),(.ofNat (nat_lit 3415672398094422)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 568821086685)),(.ofNat (nat_lit 568821118695)),true⟩,⟨(.ofNat (nat_lit 1067469196253)),(.ofNat (nat_lit 1067469228263)),true⟩,⟨(.ofNat (nat_lit 122182545091433)),(.ofNat (nat_lit 122182545123443)),true⟩,⟨(.ofNat (nat_lit 61870692511225)),(.ofNat (nat_lit 61870692543236)),true⟩,⟨(.ofNat (nat_lit 13033552420136)),(.ofNat (nat_lit 13033552452146)),true⟩,⟨(.ofNat (nat_lit 29370038402434)),(.ofNat (nat_lit 29370038434445)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 809964283886181)),(.ofNat (nat_lit 809964284236656)),true⟩,⟨(.ofNat (nat_lit 379454020864901)),(.ofNat (nat_lit 379454021054059)),true⟩,⟨(.ofNat (nat_lit 77380100815953)),(.ofNat (nat_lit 77380100880553)),true⟩,⟨(.ofNat (nat_lit 166086589981291)),(.ofNat (nat_lit 166086590084677)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 423534913363771909343)),(.ofNat (nat_lit 423534913363771912065)),true⟩⟩

theorem page034 : Span 340 350 list034 total034 :=
  ⟨.link (by decide +kernel) Page034.sums340 <|
    .link (by decide +kernel) Page034.sums341 <|
    .link (by decide +kernel) Page034.sums342 <|
    .link (by decide +kernel) Page034.sums343 <|
    .link (by decide +kernel) Page034.sums344 <|
    .link (by decide +kernel) Page034.sums345 <|
    .link (by decide +kernel) Page034.sums346 <|
    .link (by decide +kernel) Page034.sums347 <|
    .link (by decide +kernel) Page034.sums348 <|
    .link (by decide +kernel) Page034.sums349 <| .nil 350,
    by decide +kernel⟩

noncomputable def list038 : List Wide := [Page038.cells380,Page038.cells381,Page038.cells382,Page038.cells383,Page038.cells384,Page038.cells385,Page038.cells386,Page038.cells387,Page038.cells388,Page038.cells389]

noncomputable def total038 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2716748861974)),(.ofNat (nat_lit 2716748893985)),true⟩,⟨(.ofNat (nat_lit 5606394873378)),(.ofNat (nat_lit 5606394905390)),true⟩,⟨(.ofNat (nat_lit 3101440374997578)),(.ofNat (nat_lit 3101440375029590)),true⟩,⟨(.ofNat (nat_lit 1187771810373373)),(.ofNat (nat_lit 1187771810405385)),true⟩,⟨(.ofNat (nat_lit 249809144670548)),(.ofNat (nat_lit 249809144702560)),true⟩,⟨(.ofNat (nat_lit 477327574397951)),(.ofNat (nat_lit 477327574429965)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 23501256147120588)),(.ofNat (nat_lit 23501256161497222)),true⟩,⟨(.ofNat (nat_lit 8963543046014624)),(.ofNat (nat_lit 8963543052536889)),true⟩,⟨(.ofNat (nat_lit 1918508356908909)),(.ofNat (nat_lit 1918508358570794)),true⟩,⟨(.ofNat (nat_lit 3498084425402009)),(.ofNat (nat_lit 3498084428103644)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1121577251115)),(.ofNat (nat_lit 1121577283127)),true⟩,⟨(.ofNat (nat_lit 2107375421059)),(.ofNat (nat_lit 2107375453072)),true⟩,⟨(.ofNat (nat_lit 254847880087642)),(.ofNat (nat_lit 254847880119657)),true⟩,⟨(.ofNat (nat_lit 129344312709611)),(.ofNat (nat_lit 129344312741621)),true⟩,⟨(.ofNat (nat_lit 23742022467501)),(.ofNat (nat_lit 23742022499514)),true⟩,⟨(.ofNat (nat_lit 59130436829479)),(.ofNat (nat_lit 59130436861493)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1699087365390278)),(.ofNat (nat_lit 1699087366183101)),true⟩,⟨(.ofNat (nat_lit 799084338852237)),(.ofNat (nat_lit 799084339252702)),true⟩,⟨(.ofNat (nat_lit 138686253215108)),(.ofNat (nat_lit 138686253311576)),true⟩,⟨(.ofNat (nat_lit 335122156271441)),(.ofNat (nat_lit 335122156460530)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 235812663688574518539)),(.ofNat (nat_lit 235812663688574521259)),true⟩⟩

theorem page038 : Span 380 390 list038 total038 :=
  ⟨.link (by decide +kernel) Page038.sums380 <|
    .link (by decide +kernel) Page038.sums381 <|
    .link (by decide +kernel) Page038.sums382 <|
    .link (by decide +kernel) Page038.sums383 <|
    .link (by decide +kernel) Page038.sums384 <|
    .link (by decide +kernel) Page038.sums385 <|
    .link (by decide +kernel) Page038.sums386 <|
    .link (by decide +kernel) Page038.sums387 <|
    .link (by decide +kernel) Page038.sums388 <|
    .link (by decide +kernel) Page038.sums389 <| .nil 390,
    by decide +kernel⟩

noncomputable def list042 : List Wide := [Page042.cells420,Page042.cells421,Page042.cells422,Page042.cells423,Page042.cells424,Page042.cells425,Page042.cells426,Page042.cells427,Page042.cells428,Page042.cells429]

noncomputable def total042 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2918740001147)),(.ofNat (nat_lit 2918740033159)),true⟩,⟨(.ofNat (nat_lit 5849746990259)),(.ofNat (nat_lit 5849747022274)),true⟩,⟨(.ofNat (nat_lit 2163392554721266)),(.ofNat (nat_lit 2163392554753280)),true⟩,⟨(.ofNat (nat_lit 808387285864756)),(.ofNat (nat_lit 808387285896770)),true⟩,⟨(.ofNat (nat_lit 182001523476317)),(.ofNat (nat_lit 182001523508328)),true⟩,⟨(.ofNat (nat_lit 324263839364470)),(.ofNat (nat_lit 324263839396483)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12698034707313364)),(.ofNat (nat_lit 12698034714334086)),true⟩,⟨(.ofNat (nat_lit 4825386670504240)),(.ofNat (nat_lit 4825386673905839)),true⟩,⟨(.ofNat (nat_lit 1098191085327518)),(.ofNat (nat_lit 1098191086259780)),true⟩,⟨(.ofNat (nat_lit 1904739784818699)),(.ofNat (nat_lit 1904739786278106)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 282442647314)),(.ofNat (nat_lit 282442679325)),true⟩,⟨(.ofNat (nat_lit 529804239345)),(.ofNat (nat_lit 529804271355)),true⟩,⟨(.ofNat (nat_lit 60613136024521)),(.ofNat (nat_lit 60613136056531)),true⟩,⟨(.ofNat (nat_lit 29081459739837)),(.ofNat (nat_lit 29081459771847)),true⟩,⟨(.ofNat (nat_lit 6590397283940)),(.ofNat (nat_lit 6590397315950)),true⟩,⟨(.ofNat (nat_lit 13782051919065)),(.ofNat (nat_lit 13782051951075)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 393379355123404)),(.ofNat (nat_lit 393379355308328)),true⟩,⟨(.ofNat (nat_lit 174999229288248)),(.ofNat (nat_lit 174999229392218)),true⟩,⟨(.ofNat (nat_lit 38258805474008)),(.ofNat (nat_lit 38258805522013)),true⟩,⟨(.ofNat (nat_lit 76357570013221)),(.ofNat (nat_lit 76357570077943)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 364386624288775705773)),(.ofNat (nat_lit 364386624288775708493)),true⟩⟩

theorem page042 : Span 420 430 list042 total042 :=
  ⟨.link (by decide +kernel) Page042.sums420 <|
    .link (by decide +kernel) Page042.sums421 <|
    .link (by decide +kernel) Page042.sums422 <|
    .link (by decide +kernel) Page042.sums423 <|
    .link (by decide +kernel) Page042.sums424 <|
    .link (by decide +kernel) Page042.sums425 <|
    .link (by decide +kernel) Page042.sums426 <|
    .link (by decide +kernel) Page042.sums427 <|
    .link (by decide +kernel) Page042.sums428 <|
    .link (by decide +kernel) Page042.sums429 <| .nil 430,
    by decide +kernel⟩

noncomputable def list046 : List Wide := [Page046.cells460,Page046.cells461,Page046.cells462,Page046.cells463,Page046.cells464,Page046.cells465,Page046.cells466,Page046.cells467,Page046.cells468,Page046.cells469]

noncomputable def total046 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 5567097212829)),(.ofNat (nat_lit 5567097244843)),true⟩,⟨(.ofNat (nat_lit 11149073328925)),(.ofNat (nat_lit 11149073360938)),true⟩,⟨(.ofNat (nat_lit 4946275794547396)),(.ofNat (nat_lit 4946275794579410)),true⟩,⟨(.ofNat (nat_lit 1802339769848130)),(.ofNat (nat_lit 1802339769880144)),true⟩,⟨(.ofNat (nat_lit 417737544856971)),(.ofNat (nat_lit 417737544888985)),true⟩,⟨(.ofNat (nat_lit 700500774136471)),(.ofNat (nat_lit 700500774168484)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 28047046447157011)),(.ofNat (nat_lit 28047046462219635)),true⟩,⟨(.ofNat (nat_lit 10469197380545643)),(.ofNat (nat_lit 10469197387863701)),true⟩,⟨(.ofNat (nat_lit 2447938029578220)),(.ofNat (nat_lit 2447938031593895)),true⟩,⟨(.ofNat (nat_lit 4045071421476387)),(.ofNat (nat_lit 4045071424580985)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 444921270092)),(.ofNat (nat_lit 444921302102)),true⟩,⟨(.ofNat (nat_lit 833749334631)),(.ofNat (nat_lit 833749366641)),true⟩,⟨(.ofNat (nat_lit 99094929927869)),(.ofNat (nat_lit 99094929959881)),true⟩,⟨(.ofNat (nat_lit 43644309909839)),(.ofNat (nat_lit 43644309941850)),true⟩,⟨(.ofNat (nat_lit 11422587931360)),(.ofNat (nat_lit 11422587963372)),true⟩,⟨(.ofNat (nat_lit 19878701085360)),(.ofNat (nat_lit 19878701117370)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 608347855344778)),(.ofNat (nat_lit 608347855589817)),true⟩,⟨(.ofNat (nat_lit 248734847168861)),(.ofNat (nat_lit 248734847293642)),true⟩,⟨(.ofNat (nat_lit 62893181585308)),(.ofNat (nat_lit 62893181641537)),true⟩,⟨(.ofNat (nat_lit 103955433147811)),(.ofNat (nat_lit 103955433221005)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 497497406459529520235)),(.ofNat (nat_lit 497497406459529522957)),true⟩⟩

theorem page046 : Span 460 470 list046 total046 :=
  ⟨.link (by decide +kernel) Page046.sums460 <|
    .link (by decide +kernel) Page046.sums461 <|
    .link (by decide +kernel) Page046.sums462 <|
    .link (by decide +kernel) Page046.sums463 <|
    .link (by decide +kernel) Page046.sums464 <|
    .link (by decide +kernel) Page046.sums465 <|
    .link (by decide +kernel) Page046.sums466 <|
    .link (by decide +kernel) Page046.sums467 <|
    .link (by decide +kernel) Page046.sums468 <|
    .link (by decide +kernel) Page046.sums469 <| .nil 470,
    by decide +kernel⟩

noncomputable def list050 : List Wide := [Page050.cells500,Page050.cells501,Page050.cells502,Page050.cells503,Page050.cells504,Page050.cells505,Page050.cells506,Page050.cells507,Page050.cells508,Page050.cells509]

noncomputable def total050 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1659616957343)),(.ofNat (nat_lit 1659616989355)),true⟩,⟨(.ofNat (nat_lit 3407483520386)),(.ofNat (nat_lit 3407483552396)),true⟩,⟨(.ofNat (nat_lit 1610380771470191)),(.ofNat (nat_lit 1610380771502203)),true⟩,⟨(.ofNat (nat_lit 606229923332471)),(.ofNat (nat_lit 606229923364481)),true⟩,⟨(.ofNat (nat_lit 129773980577432)),(.ofNat (nat_lit 129773980609443)),true⟩,⟨(.ofNat (nat_lit 240667041827224)),(.ofNat (nat_lit 240667041859237)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10369712974405102)),(.ofNat (nat_lit 10369712980604787)),true⟩,⟨(.ofNat (nat_lit 3943233403465440)),(.ofNat (nat_lit 3943233406387389)),true⟩,⟨(.ofNat (nat_lit 858008683825011)),(.ofNat (nat_lit 858008684603214)),true⟩,⟨(.ofNat (nat_lit 1536658220465860)),(.ofNat (nat_lit 1536658221701356)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 688833234923)),(.ofNat (nat_lit 688833266933)),true⟩,⟨(.ofNat (nat_lit 1296215153419)),(.ofNat (nat_lit 1296215185429)),true⟩,⟨(.ofNat (nat_lit 136629421173739)),(.ofNat (nat_lit 136629421205753)),true⟩,⟨(.ofNat (nat_lit 63138580011061)),(.ofNat (nat_lit 63138580043072)),true⟩,⟨(.ofNat (nat_lit 12856491351158)),(.ofNat (nat_lit 12856491383169)),true⟩,⟨(.ofNat (nat_lit 28401516543244)),(.ofNat (nat_lit 28401516575258)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 820222904038346)),(.ofNat (nat_lit 820222904537774)),true⟩,⟨(.ofNat (nat_lit 347954648024352)),(.ofNat (nat_lit 347954648256149)),true⟩,⟨(.ofNat (nat_lit 66569535870167)),(.ofNat (nat_lit 66569535940718)),true⟩,⟨(.ofNat (nat_lit 141972384328158)),(.ofNat (nat_lit 141972384443660)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 174412907317576990412)),(.ofNat (nat_lit 174412907317576993133)),true⟩⟩

theorem page050 : Span 500 510 list050 total050 :=
  ⟨.link (by decide +kernel) Page050.sums500 <|
    .link (by decide +kernel) Page050.sums501 <|
    .link (by decide +kernel) Page050.sums502 <|
    .link (by decide +kernel) Page050.sums503 <|
    .link (by decide +kernel) Page050.sums504 <|
    .link (by decide +kernel) Page050.sums505 <|
    .link (by decide +kernel) Page050.sums506 <|
    .link (by decide +kernel) Page050.sums507 <|
    .link (by decide +kernel) Page050.sums508 <|
    .link (by decide +kernel) Page050.sums509 <| .nil 510,
    by decide +kernel⟩

noncomputable def list054 : List Wide := [Page054.cells540,Page054.cells541,Page054.cells542,Page054.cells543,Page054.cells544,Page054.cells545,Page054.cells546,Page054.cells547,Page054.cells548,Page054.cells549]

noncomputable def total054 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1354351038853)),(.ofNat (nat_lit 1354351070864)),true⟩,⟨(.ofNat (nat_lit 2790133891675)),(.ofNat (nat_lit 2790133923687)),true⟩,⟨(.ofNat (nat_lit 1330834816486984)),(.ofNat (nat_lit 1330834816518997)),true⟩,⟨(.ofNat (nat_lit 487155734573297)),(.ofNat (nat_lit 487155734605308)),true⟩,⟨(.ofNat (nat_lit 107514962620558)),(.ofNat (nat_lit 107514962652570)),true⟩,⟨(.ofNat (nat_lit 191803863255612)),(.ofNat (nat_lit 191803863287624)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8239419588554598)),(.ofNat (nat_lit 8239419593532475)),true⟩,⟨(.ofNat (nat_lit 3071034823864387)),(.ofNat (nat_lit 3071034826200877)),true⟩,⟨(.ofNat (nat_lit 686622736661981)),(.ofNat (nat_lit 686622737300285)),true⟩,⟨(.ofNat (nat_lit 1192630501561551)),(.ofNat (nat_lit 1192630502556772)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 500896363875)),(.ofNat (nat_lit 500896395886)),true⟩,⟨(.ofNat (nat_lit 944115071270)),(.ofNat (nat_lit 944115103281)),true⟩,⟨(.ofNat (nat_lit 97034898515676)),(.ofNat (nat_lit 97034898547688)),true⟩,⟨(.ofNat (nat_lit 39342374141209)),(.ofNat (nat_lit 39342374173219)),true⟩,⟨(.ofNat (nat_lit 9461476771495)),(.ofNat (nat_lit 9461476803508)),true⟩,⟨(.ofNat (nat_lit 18144176471376)),(.ofNat (nat_lit 18144176503386)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 566523920848097)),(.ofNat (nat_lit 566523921249809)),true⟩,⟨(.ofNat (nat_lit 208614315894915)),(.ofNat (nat_lit 208614316060180)),true⟩,⟨(.ofNat (nat_lit 47664922160052)),(.ofNat (nat_lit 47664922222672)),true⟩,⟨(.ofNat (nat_lit 86833786241115)),(.ofNat (nat_lit 86833786330938)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 153987577170942175162)),(.ofNat (nat_lit 153987577170942177882)),true⟩⟩

theorem page054 : Span 540 550 list054 total054 :=
  ⟨.link (by decide +kernel) Page054.sums540 <|
    .link (by decide +kernel) Page054.sums541 <|
    .link (by decide +kernel) Page054.sums542 <|
    .link (by decide +kernel) Page054.sums543 <|
    .link (by decide +kernel) Page054.sums544 <|
    .link (by decide +kernel) Page054.sums545 <|
    .link (by decide +kernel) Page054.sums546 <|
    .link (by decide +kernel) Page054.sums547 <|
    .link (by decide +kernel) Page054.sums548 <|
    .link (by decide +kernel) Page054.sums549 <| .nil 550,
    by decide +kernel⟩

noncomputable def list058 : List Wide := [Page058.cells580,Page058.cells581,Page058.cells582,Page058.cells583,Page058.cells584,Page058.cells585,Page058.cells586,Page058.cells587,Page058.cells588,Page058.cells589]

noncomputable def total058 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2071944123956)),(.ofNat (nat_lit 2071944155966)),true⟩,⟨(.ofNat (nat_lit 4389586411043)),(.ofNat (nat_lit 4389586443054)),true⟩,⟨(.ofNat (nat_lit 4403413085789830)),(.ofNat (nat_lit 4403413085821841)),true⟩,⟨(.ofNat (nat_lit 1598450958892754)),(.ofNat (nat_lit 1598450958924765)),true⟩,⟨(.ofNat (nat_lit 350777732514675)),(.ofNat (nat_lit 350777732546686)),true⟩,⟨(.ofNat (nat_lit 614386256062056)),(.ofNat (nat_lit 614386256094066)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 37521024606332189)),(.ofNat (nat_lit 37521024631370529)),true⟩,⟨(.ofNat (nat_lit 13689252930404658)),(.ofNat (nat_lit 13689252941120337)),true⟩,⟨(.ofNat (nat_lit 3016347437373506)),(.ofNat (nat_lit 3016347440079092)),true⟩,⟨(.ofNat (nat_lit 5166944259730116)),(.ofNat (nat_lit 5166944264034102)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1364781012172)),(.ofNat (nat_lit 1364781044185)),true⟩,⟨(.ofNat (nat_lit 2561110388800)),(.ofNat (nat_lit 2561110420814)),true⟩,⟨(.ofNat (nat_lit 477247597624788)),(.ofNat (nat_lit 477247597656799)),true⟩,⟨(.ofNat (nat_lit 184723035551798)),(.ofNat (nat_lit 184723035583809)),true⟩,⟨(.ofNat (nat_lit 43573863736027)),(.ofNat (nat_lit 43573863768040)),true⟩,⟨(.ofNat (nat_lit 76994125929475)),(.ofNat (nat_lit 76994125961485)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3387127888425304)),(.ofNat (nat_lit 3387127891391176)),true⟩,⟨(.ofNat (nat_lit 1192594332913361)),(.ofNat (nat_lit 1192594333935973)),true⟩,⟨(.ofNat (nat_lit 263212470940507)),(.ofNat (nat_lit 263212471187790)),true⟩,⟨(.ofNat (nat_lit 449030403986928)),(.ofNat (nat_lit 449030404385755)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 153441153413804751492)),(.ofNat (nat_lit 153441153413804754212)),true⟩⟩

theorem page058 : Span 580 590 list058 total058 :=
  ⟨.link (by decide +kernel) Page058.sums580 <|
    .link (by decide +kernel) Page058.sums581 <|
    .link (by decide +kernel) Page058.sums582 <|
    .link (by decide +kernel) Page058.sums583 <|
    .link (by decide +kernel) Page058.sums584 <|
    .link (by decide +kernel) Page058.sums585 <|
    .link (by decide +kernel) Page058.sums586 <|
    .link (by decide +kernel) Page058.sums587 <|
    .link (by decide +kernel) Page058.sums588 <|
    .link (by decide +kernel) Page058.sums589 <| .nil 590,
    by decide +kernel⟩

noncomputable def list062 : List Wide := [Page062.cells620,Page062.cells621,Page062.cells622,Page062.cells623,Page062.cells624,Page062.cells625,Page062.cells626,Page062.cells627,Page062.cells628,Page062.cells629]

noncomputable def total062 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2573049230613)),(.ofNat (nat_lit 2573049262623)),true⟩,⟨(.ofNat (nat_lit 5499442004385)),(.ofNat (nat_lit 5499442036399)),true⟩,⟨(.ofNat (nat_lit 6534397925703690)),(.ofNat (nat_lit 6534397925735703)),true⟩,⟨(.ofNat (nat_lit 2362579339070612)),(.ofNat (nat_lit 2362579339102624)),true⟩,⟨(.ofNat (nat_lit 518359359496009)),(.ofNat (nat_lit 518359359528022)),true⟩,⟨(.ofNat (nat_lit 899432850278225)),(.ofNat (nat_lit 899432850310238)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 57529721186151104)),(.ofNat (nat_lit 57529721225060780)),true⟩,⟨(.ofNat (nat_lit 20893344131061948)),(.ofNat (nat_lit 20893344147514199)),true⟩,⟨(.ofNat (nat_lit 4595848254102977)),(.ofNat (nat_lit 4595848258221867)),true⟩,⟨(.ofNat (nat_lit 7825229335219770)),(.ofNat (nat_lit 7825229341758334)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2102274497832)),(.ofNat (nat_lit 2102274529849)),true⟩,⟨(.ofNat (nat_lit 3945051152021)),(.ofNat (nat_lit 3945051184035)),true⟩,⟨(.ofNat (nat_lit 851538089532389)),(.ofNat (nat_lit 851538089564403)),true⟩,⟨(.ofNat (nat_lit 311709393650741)),(.ofNat (nat_lit 311709393682755)),true⟩,⟨(.ofNat (nat_lit 75244270355168)),(.ofNat (nat_lit 75244270387181)),true⟩,⟨(.ofNat (nat_lit 121722799603878)),(.ofNat (nat_lit 121722799635890)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6034590469292280)),(.ofNat (nat_lit 6034590474640729)),true⟩,⟨(.ofNat (nat_lit 2006453957433473)),(.ofNat (nat_lit 2006453959143217)),true⟩,⟨(.ofNat (nat_lit 448040163290660)),(.ofNat (nat_lit 448040163687165)),true⟩,⟨(.ofNat (nat_lit 702931689690926)),(.ofNat (nat_lit 702931690291594)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 149925233296616191159)),(.ofNat (nat_lit 149925233296616193879)),true⟩⟩

theorem page062 : Span 620 630 list062 total062 :=
  ⟨.link (by decide +kernel) Page062.sums620 <|
    .link (by decide +kernel) Page062.sums621 <|
    .link (by decide +kernel) Page062.sums622 <|
    .link (by decide +kernel) Page062.sums623 <|
    .link (by decide +kernel) Page062.sums624 <|
    .link (by decide +kernel) Page062.sums625 <|
    .link (by decide +kernel) Page062.sums626 <|
    .link (by decide +kernel) Page062.sums627 <|
    .link (by decide +kernel) Page062.sums628 <|
    .link (by decide +kernel) Page062.sums629 <| .nil 630,
    by decide +kernel⟩

noncomputable def list066 : List Wide := [Page066.cells660,Page066.cells661,Page066.cells662,Page066.cells663,Page066.cells664,Page066.cells665,Page066.cells666,Page066.cells667,Page066.cells668,Page066.cells669]

noncomputable def total066 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3522490822494)),(.ofNat (nat_lit 3522490854504)),true⟩,⟨(.ofNat (nat_lit 7661672420815)),(.ofNat (nat_lit 7661672452825)),true⟩,⟨(.ofNat (nat_lit 14093160758004812)),(.ofNat (nat_lit 14093160758036823)),true⟩,⟨(.ofNat (nat_lit 5035023104783091)),(.ofNat (nat_lit 5035023104815103)),true⟩,⟨(.ofNat (nat_lit 1105094177499841)),(.ofNat (nat_lit 1105094177531853)),true⟩,⟨(.ofNat (nat_lit 1882882335300197)),(.ofNat (nat_lit 1882882335332209)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 142258640442168718)),(.ofNat (nat_lit 142258640544332070)),true⟩,⟨(.ofNat (nat_lit 51003021983253813)),(.ofNat (nat_lit 51003022024857826)),true⟩,⟨(.ofNat (nat_lit 11176580266379231)),(.ofNat (nat_lit 11176580276549653)),true⟩,⟨(.ofNat (nat_lit 18822864383845831)),(.ofNat (nat_lit 18822864400015430)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2787302569840)),(.ofNat (nat_lit 2787302601853)),true⟩,⟨(.ofNat (nat_lit 5233222863158)),(.ofNat (nat_lit 5233222895170)),true⟩,⟨(.ofNat (nat_lit 1714879004956406)),(.ofNat (nat_lit 1714879004988422)),true⟩,⟨(.ofNat (nat_lit 562112905541704)),(.ofNat (nat_lit 562112905573719)),true⟩,⟨(.ofNat (nat_lit 141307040332542)),(.ofNat (nat_lit 141307040364555)),true⟩,⟨(.ofNat (nat_lit 196852282773470)),(.ofNat (nat_lit 196852282805485)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13437036799868609)),(.ofNat (nat_lit 13437036813340852)),true⟩,⟨(.ofNat (nat_lit 4005207044688614)),(.ofNat (nat_lit 4005207048497101)),true⟩,⟨(.ofNat (nat_lit 914965737732334)),(.ofNat (nat_lit 914965738584847)),true⟩,⟨(.ofNat (nat_lit 1249550988478342)),(.ofNat (nat_lit 1249550989627362)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 142763896090943114900)),(.ofNat (nat_lit 142763896090943117620)),true⟩⟩

theorem page066 : Span 660 670 list066 total066 :=
  ⟨.link (by decide +kernel) Page066.sums660 <|
    .link (by decide +kernel) Page066.sums661 <|
    .link (by decide +kernel) Page066.sums662 <|
    .link (by decide +kernel) Page066.sums663 <|
    .link (by decide +kernel) Page066.sums664 <|
    .link (by decide +kernel) Page066.sums665 <|
    .link (by decide +kernel) Page066.sums666 <|
    .link (by decide +kernel) Page066.sums667 <|
    .link (by decide +kernel) Page066.sums668 <|
    .link (by decide +kernel) Page066.sums669 <| .nil 670,
    by decide +kernel⟩

noncomputable def list070 : List Wide := [Page070.cells700,Page070.cells701,Page070.cells702,Page070.cells703,Page070.cells704,Page070.cells705,Page070.cells706,Page070.cells707,Page070.cells708,Page070.cells709]

noncomputable def total070 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 343511188835)),(.ofNat (nat_lit 343511220847)),true⟩,⟨(.ofNat (nat_lit 754043976792)),(.ofNat (nat_lit 754044008804)),true⟩,⟨(.ofNat (nat_lit 332390528550517)),(.ofNat (nat_lit 332390528582529)),true⟩,⟨(.ofNat (nat_lit 130316811762297)),(.ofNat (nat_lit 130316811794307)),true⟩,⟨(.ofNat (nat_lit 27314563064779)),(.ofNat (nat_lit 27314563096792)),true⟩,⟨(.ofNat (nat_lit 54744735010284)),(.ofNat (nat_lit 54744735042294)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2158203614489913)),(.ofNat (nat_lit 2158203615686321)),true⟩,⟨(.ofNat (nat_lit 848672690117096)),(.ofNat (nat_lit 848672690711925)),true⟩,⟨(.ofNat (nat_lit 181979672360067)),(.ofNat (nat_lit 181979672537779)),true⟩,⟨(.ofNat (nat_lit 345939846555176)),(.ofNat (nat_lit 345939846828228)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11998286471)),(.ofNat (nat_lit 11998318481)),true⟩,⟨(.ofNat (nat_lit 24947436265)),(.ofNat (nat_lit 24947468275)),true⟩,⟨(.ofNat (nat_lit 3698036657906)),(.ofNat (nat_lit 3698036689916)),true⟩,⟨(.ofNat (nat_lit 2000895237943)),(.ofNat (nat_lit 2000895269953)),true⟩,⟨(.ofNat (nat_lit 366523774886)),(.ofNat (nat_lit 366523806896)),true⟩,⟨(.ofNat (nat_lit 1016626035340)),(.ofNat (nat_lit 1016626067350)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 26091707200991)),(.ofNat (nat_lit 26091707243070)),true⟩,⟨(.ofNat (nat_lit 13135332584038)),(.ofNat (nat_lit 13135332621415)),true⟩,⟨(.ofNat (nat_lit 2340185091901)),(.ofNat (nat_lit 2340185124874)),true⟩,⟨(.ofNat (nat_lit 6204536003321)),(.ofNat (nat_lit 6204536037974)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 234333559201656836084)),(.ofNat (nat_lit 234333559201656838804)),true⟩⟩

theorem page070 : Span 700 710 list070 total070 :=
  ⟨.link (by decide +kernel) Page070.sums700 <|
    .link (by decide +kernel) Page070.sums701 <|
    .link (by decide +kernel) Page070.sums702 <|
    .link (by decide +kernel) Page070.sums703 <|
    .link (by decide +kernel) Page070.sums704 <|
    .link (by decide +kernel) Page070.sums705 <|
    .link (by decide +kernel) Page070.sums706 <|
    .link (by decide +kernel) Page070.sums707 <|
    .link (by decide +kernel) Page070.sums708 <|
    .link (by decide +kernel) Page070.sums709 <| .nil 710,
    by decide +kernel⟩

noncomputable def list074 : List Wide := [Page074.cells740,Page074.cells741,Page074.cells742,Page074.cells743,Page074.cells744,Page074.cells745,Page074.cells746,Page074.cells747,Page074.cells748,Page074.cells749]

noncomputable def total074 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 308316222850)),(.ofNat (nat_lit 308316254861)),true⟩,⟨(.ofNat (nat_lit 675526360459)),(.ofNat (nat_lit 675526392470)),true⟩,⟨(.ofNat (nat_lit 323524247548836)),(.ofNat (nat_lit 323524247580847)),true⟩,⟨(.ofNat (nat_lit 123484030771366)),(.ofNat (nat_lit 123484030803377)),true⟩,⟨(.ofNat (nat_lit 27213731932333)),(.ofNat (nat_lit 27213731964346)),true⟩,⟨(.ofNat (nat_lit 50834430809815)),(.ofNat (nat_lit 50834430841825)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2065190601798188)),(.ofNat (nat_lit 2065190602932781)),true⟩,⟨(.ofNat (nat_lit 794874717601857)),(.ofNat (nat_lit 794874718164420)),true⟩,⟨(.ofNat (nat_lit 177840796569161)),(.ofNat (nat_lit 177840796741236)),true⟩,⟨(.ofNat (nat_lit 319218172951489)),(.ofNat (nat_lit 319218173209570)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10447667193)),(.ofNat (nat_lit 10447699203)),true⟩,⟨(.ofNat (nat_lit 21693728175)),(.ofNat (nat_lit 21693760185)),true⟩,⟨(.ofNat (nat_lit 3651306183633)),(.ofNat (nat_lit 3651306215643)),true⟩,⟨(.ofNat (nat_lit 1849382464488)),(.ofNat (nat_lit 1849382496498)),true⟩,⟨(.ofNat (nat_lit 392086972260)),(.ofNat (nat_lit 392087004270)),true⟩,⟨(.ofNat (nat_lit 921700594109)),(.ofNat (nat_lit 921700626119)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 26177723167419)),(.ofNat (nat_lit 26177723209709)),true⟩,⟨(.ofNat (nat_lit 12343493045544)),(.ofNat (nat_lit 12343493082691)),true⟩,⟨(.ofNat (nat_lit 2557108200004)),(.ofNat (nat_lit 2557108233085)),true⟩,⟨(.ofNat (nat_lit 5716900220619)),(.ofNat (nat_lit 5716900255113)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 224386447825109797276)),(.ofNat (nat_lit 224386447825109799996)),true⟩⟩

theorem page074 : Span 740 750 list074 total074 :=
  ⟨.link (by decide +kernel) Page074.sums740 <|
    .link (by decide +kernel) Page074.sums741 <|
    .link (by decide +kernel) Page074.sums742 <|
    .link (by decide +kernel) Page074.sums743 <|
    .link (by decide +kernel) Page074.sums744 <|
    .link (by decide +kernel) Page074.sums745 <|
    .link (by decide +kernel) Page074.sums746 <|
    .link (by decide +kernel) Page074.sums747 <|
    .link (by decide +kernel) Page074.sums748 <|
    .link (by decide +kernel) Page074.sums749 <| .nil 750,
    by decide +kernel⟩

noncomputable def list078 : List Wide := [Page078.cells780,Page078.cells781,Page078.cells782,Page078.cells783,Page078.cells784,Page078.cells785,Page078.cells786,Page078.cells787,Page078.cells788,Page078.cells789]

noncomputable def total078 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 329990500752)),(.ofNat (nat_lit 329990532765)),true⟩,⟨(.ofNat (nat_lit 724270380938)),(.ofNat (nat_lit 724270412951)),true⟩,⟨(.ofNat (nat_lit 351186846728994)),(.ofNat (nat_lit 351186846761007)),true⟩,⟨(.ofNat (nat_lit 136377358437861)),(.ofNat (nat_lit 136377358469874)),true⟩,⟨(.ofNat (nat_lit 28978115504792)),(.ofNat (nat_lit 28978115536804)),true⟩,⟨(.ofNat (nat_lit 56439237710115)),(.ofNat (nat_lit 56439237742129)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2283765918990757)),(.ofNat (nat_lit 2283765920252999)),true⟩,⟨(.ofNat (nat_lit 891648696084814)),(.ofNat (nat_lit 891648696709177)),true⟩,⟨(.ofNat (nat_lit 193065134019071)),(.ofNat (nat_lit 193065134205138)),true⟩,⟨(.ofNat (nat_lit 359433146212512)),(.ofNat (nat_lit 359433146496830)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11962303422)),(.ofNat (nat_lit 11962335432)),true⟩,⟨(.ofNat (nat_lit 24791318244)),(.ofNat (nat_lit 24791350254)),true⟩,⟨(.ofNat (nat_lit 4055558985114)),(.ofNat (nat_lit 4055559017124)),true⟩,⟨(.ofNat (nat_lit 2152187592278)),(.ofNat (nat_lit 2152187624289)),true⟩,⟨(.ofNat (nat_lit 407286190431)),(.ofNat (nat_lit 407286222441)),true⟩,⟨(.ofNat (nat_lit 1067348348091)),(.ofNat (nat_lit 1067348380101)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 28934309100340)),(.ofNat (nat_lit 28934309143680)),true⟩,⟨(.ofNat (nat_lit 14338163494841)),(.ofNat (nat_lit 14338163532783)),true⟩,⟨(.ofNat (nat_lit 2623999462544)),(.ofNat (nat_lit 2623999495655)),true⟩,⟨(.ofNat (nat_lit 6618230391404)),(.ofNat (nat_lit 6618230426266)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 222773425147860619912)),(.ofNat (nat_lit 222773425147860622632)),true⟩⟩

theorem page078 : Span 780 790 list078 total078 :=
  ⟨.link (by decide +kernel) Page078.sums780 <|
    .link (by decide +kernel) Page078.sums781 <|
    .link (by decide +kernel) Page078.sums782 <|
    .link (by decide +kernel) Page078.sums783 <|
    .link (by decide +kernel) Page078.sums784 <|
    .link (by decide +kernel) Page078.sums785 <|
    .link (by decide +kernel) Page078.sums786 <|
    .link (by decide +kernel) Page078.sums787 <|
    .link (by decide +kernel) Page078.sums788 <|
    .link (by decide +kernel) Page078.sums789 <| .nil 790,
    by decide +kernel⟩

noncomputable def list082 : List Wide := [Page082.cells820,Page082.cells821,Page082.cells822,Page082.cells823,Page082.cells824,Page082.cells825,Page082.cells826,Page082.cells827,Page082.cells828,Page082.cells829]

noncomputable def total082 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 759759216433)),(.ofNat (nat_lit 759759248446)),true⟩,⟨(.ofNat (nat_lit 1663128974259)),(.ofNat (nat_lit 1663129006273)),true⟩,⟨(.ofNat (nat_lit 909096491537387)),(.ofNat (nat_lit 909096491569401)),true⟩,⟨(.ofNat (nat_lit 353269548282344)),(.ofNat (nat_lit 353269548314360)),true⟩,⟨(.ofNat (nat_lit 74103454172501)),(.ofNat (nat_lit 74103454204517)),true⟩,⟨(.ofNat (nat_lit 143954646636232)),(.ofNat (nat_lit 143954646668246)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5681733308436329)),(.ofNat (nat_lit 5681733311485721)),true⟩,⟨(.ofNat (nat_lit 2230250307075558)),(.ofNat (nat_lit 2230250308576847)),true⟩,⟨(.ofNat (nat_lit 477002329783919)),(.ofNat (nat_lit 477002330198758)),true⟩,⟨(.ofNat (nat_lit 892787294576250)),(.ofNat (nat_lit 892787295233134)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11165302131)),(.ofNat (nat_lit 11165334141)),true⟩,⟨(.ofNat (nat_lit 23136624738)),(.ofNat (nat_lit 23136656749)),true⟩,⟨(.ofNat (nat_lit 4524504118064)),(.ofNat (nat_lit 4524504150075)),true⟩,⟨(.ofNat (nat_lit 2434383390485)),(.ofNat (nat_lit 2434383422496)),true⟩,⟨(.ofNat (nat_lit 438582515306)),(.ofNat (nat_lit 438582547317)),true⟩,⟨(.ofNat (nat_lit 1190073707189)),(.ofNat (nat_lit 1190073739199)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 33460927199014)),(.ofNat (nat_lit 33460927244532)),true⟩,⟨(.ofNat (nat_lit 16921292872265)),(.ofNat (nat_lit 16921292911468)),true⟩,⟨(.ofNat (nat_lit 2927778691576)),(.ofNat (nat_lit 2927778724853)),true⟩,⟨(.ofNat (nat_lit 7759319431993)),(.ofNat (nat_lit 7759319467428)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 452029984215709093495)),(.ofNat (nat_lit 452029984215709096216)),true⟩⟩

theorem page082 : Span 820 830 list082 total082 :=
  ⟨.link (by decide +kernel) Page082.sums820 <|
    .link (by decide +kernel) Page082.sums821 <|
    .link (by decide +kernel) Page082.sums822 <|
    .link (by decide +kernel) Page082.sums823 <|
    .link (by decide +kernel) Page082.sums824 <|
    .link (by decide +kernel) Page082.sums825 <|
    .link (by decide +kernel) Page082.sums826 <|
    .link (by decide +kernel) Page082.sums827 <|
    .link (by decide +kernel) Page082.sums828 <|
    .link (by decide +kernel) Page082.sums829 <| .nil 830,
    by decide +kernel⟩

noncomputable def list086 : List Wide := [Page086.cells860,Page086.cells861,Page086.cells862,Page086.cells863,Page086.cells864,Page086.cells865,Page086.cells866,Page086.cells867,Page086.cells868,Page086.cells869]

noncomputable def total086 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 253914370110)),(.ofNat (nat_lit 253914402122)),true⟩,⟨(.ofNat (nat_lit 553796873936)),(.ofNat (nat_lit 553796905951)),true⟩,⟨(.ofNat (nat_lit 273138878387385)),(.ofNat (nat_lit 273138878419397)),true⟩,⟨(.ofNat (nat_lit 102053176993878)),(.ofNat (nat_lit 102053177025890)),true⟩,⟨(.ofNat (nat_lit 23267364567724)),(.ofNat (nat_lit 23267364599735)),true⟩,⟨(.ofNat (nat_lit 41157424521278)),(.ofNat (nat_lit 41157424553291)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1647064797902466)),(.ofNat (nat_lit 1647064798784317)),true⟩,⟨(.ofNat (nat_lit 624939989880610)),(.ofNat (nat_lit 624939990326455)),true⟩,⟨(.ofNat (nat_lit 144230114788780)),(.ofNat (nat_lit 144230114932597)),true⟩,⟨(.ofNat (nat_lit 247649047734465)),(.ofNat (nat_lit 247649047942816)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6698205845)),(.ofNat (nat_lit 6698237855)),true⟩,⟨(.ofNat (nat_lit 13881084290)),(.ofNat (nat_lit 13881116300)),true⟩,⟨(.ofNat (nat_lit 2514146306965)),(.ofNat (nat_lit 2514146338975)),true⟩,⟨(.ofNat (nat_lit 1156992277764)),(.ofNat (nat_lit 1156992309774)),true⟩,⟨(.ofNat (nat_lit 289269502469)),(.ofNat (nat_lit 289269534479)),true⟩,⟨(.ofNat (nat_lit 556370597185)),(.ofNat (nat_lit 556370629196)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 17508974920428)),(.ofNat (nat_lit 17508974958917)),true⟩,⟨(.ofNat (nat_lit 7526569438205)),(.ofNat (nat_lit 7526569473180)),true⟩,⟨(.ofNat (nat_lit 1834126426338)),(.ofNat (nat_lit 1834126459083)),true⟩,⟨(.ofNat (nat_lit 3356843167484)),(.ofNat (nat_lit 3356843200893)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 198860110889356718053)),(.ofNat (nat_lit 198860110889356720773)),true⟩⟩

theorem page086 : Span 860 870 list086 total086 :=
  ⟨.link (by decide +kernel) Page086.sums860 <|
    .link (by decide +kernel) Page086.sums861 <|
    .link (by decide +kernel) Page086.sums862 <|
    .link (by decide +kernel) Page086.sums863 <|
    .link (by decide +kernel) Page086.sums864 <|
    .link (by decide +kernel) Page086.sums865 <|
    .link (by decide +kernel) Page086.sums866 <|
    .link (by decide +kernel) Page086.sums867 <|
    .link (by decide +kernel) Page086.sums868 <|
    .link (by decide +kernel) Page086.sums869 <| .nil 870,
    by decide +kernel⟩

noncomputable def list090 : List Wide := [Page090.cells900,Page090.cells901,Page090.cells902,Page090.cells903,Page090.cells904,Page090.cells905,Page090.cells906,Page090.cells907,Page090.cells908,Page090.cells909]

noncomputable def total090 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 343743142403)),(.ofNat (nat_lit 343743174414)),true⟩,⟨(.ofNat (nat_lit 752205547444)),(.ofNat (nat_lit 752205579457)),true⟩,⟨(.ofNat (nat_lit 433111516522433)),(.ofNat (nat_lit 433111516554444)),true⟩,⟨(.ofNat (nat_lit 161072728780978)),(.ofNat (nat_lit 161072728812990)),true⟩,⟨(.ofNat (nat_lit 36790813954671)),(.ofNat (nat_lit 36790813986685)),true⟩,⟨(.ofNat (nat_lit 64300819997306)),(.ofNat (nat_lit 64300820029316)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2769598722058961)),(.ofNat (nat_lit 2769598723560617)),true⟩,⟨(.ofNat (nat_lit 1043910208294752)),(.ofNat (nat_lit 1043910209027408)),true⟩,⟨(.ofNat (nat_lit 240433814397549)),(.ofNat (nat_lit 240433814617070)),true⟩,⟨(.ofNat (nat_lit 409534263705604)),(.ofNat (nat_lit 409534264033065)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 18603804078)),(.ofNat (nat_lit 18603836088)),true⟩,⟨(.ofNat (nat_lit 38334860909)),(.ofNat (nat_lit 38334892919)),true⟩,⟨(.ofNat (nat_lit 7987057452794)),(.ofNat (nat_lit 7987057484804)),true⟩,⟨(.ofNat (nat_lit 3699091132233)),(.ofNat (nat_lit 3699091164244)),true⟩,⟨(.ofNat (nat_lit 916763433051)),(.ofNat (nat_lit 916763465061)),true⟩,⟨(.ofNat (nat_lit 1745244624633)),(.ofNat (nat_lit 1745244656643)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 57873118767395)),(.ofNat (nat_lit 57873118822418)),true⟩,⟨(.ofNat (nat_lit 25067466004978)),(.ofNat (nat_lit 25067466047528)),true⟩,⟨(.ofNat (nat_lit 6050824158261)),(.ofNat (nat_lit 6050824192853)),true⟩,⟨(.ofNat (nat_lit 10989890884615)),(.ofNat (nat_lit 10989890921448)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 201774233095175518224)),(.ofNat (nat_lit 201774233095175520945)),true⟩⟩

theorem page090 : Span 900 910 list090 total090 :=
  ⟨.link (by decide +kernel) Page090.sums900 <|
    .link (by decide +kernel) Page090.sums901 <|
    .link (by decide +kernel) Page090.sums902 <|
    .link (by decide +kernel) Page090.sums903 <|
    .link (by decide +kernel) Page090.sums904 <|
    .link (by decide +kernel) Page090.sums905 <|
    .link (by decide +kernel) Page090.sums906 <|
    .link (by decide +kernel) Page090.sums907 <|
    .link (by decide +kernel) Page090.sums908 <|
    .link (by decide +kernel) Page090.sums909 <| .nil 910,
    by decide +kernel⟩

noncomputable def list094 : List Wide := [Page094.cells940,Page094.cells941,Page094.cells942,Page094.cells943,Page094.cells944,Page094.cells945,Page094.cells946,Page094.cells947,Page094.cells948,Page094.cells949]

noncomputable def total094 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 575924627336)),(.ofNat (nat_lit 575924659350)),true⟩,⟨(.ofNat (nat_lit 1258795436649)),(.ofNat (nat_lit 1258795468660)),true⟩,⟨(.ofNat (nat_lit 654582063818971)),(.ofNat (nat_lit 654582063850987)),true⟩,⟨(.ofNat (nat_lit 251874877290195)),(.ofNat (nat_lit 251874877322208)),true⟩,⟨(.ofNat (nat_lit 54880801556729)),(.ofNat (nat_lit 54880801588743)),true⟩,⟨(.ofNat (nat_lit 102519319639967)),(.ofNat (nat_lit 102519319671983)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4094328501659863)),(.ofNat (nat_lit 4094328503862305)),true⟩,⟨(.ofNat (nat_lit 1590883516687713)),(.ofNat (nat_lit 1590883517772300)),true⟩,⟨(.ofNat (nat_lit 352117913452470)),(.ofNat (nat_lit 352117913762107)),true⟩,⟨(.ofNat (nat_lit 635056417794115)),(.ofNat (nat_lit 635056418273469)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9081260395)),(.ofNat (nat_lit 9081292405)),true⟩,⟨(.ofNat (nat_lit 18804111756)),(.ofNat (nat_lit 18804143766)),true⟩,⟨(.ofNat (nat_lit 3819397912578)),(.ofNat (nat_lit 3819397944588)),true⟩,⟨(.ofNat (nat_lit 1976449537284)),(.ofNat (nat_lit 1976449569294)),true⟩,⟨(.ofNat (nat_lit 408513335513)),(.ofNat (nat_lit 408513367523)),true⟩,⟨(.ofNat (nat_lit 960423294323)),(.ofNat (nat_lit 960423326333)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 28599284559022)),(.ofNat (nat_lit 28599284602751)),true⟩,⟨(.ofNat (nat_lit 13871448997283)),(.ofNat (nat_lit 13871449035287)),true⟩,⟨(.ofNat (nat_lit 2784984016541)),(.ofNat (nat_lit 2784984049768)),true⟩,⟨(.ofNat (nat_lit 6307568998605)),(.ofNat (nat_lit 6307569033443)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 367997522818669892930)),(.ofNat (nat_lit 367997522818669895650)),true⟩⟩

theorem page094 : Span 940 950 list094 total094 :=
  ⟨.link (by decide +kernel) Page094.sums940 <|
    .link (by decide +kernel) Page094.sums941 <|
    .link (by decide +kernel) Page094.sums942 <|
    .link (by decide +kernel) Page094.sums943 <|
    .link (by decide +kernel) Page094.sums944 <|
    .link (by decide +kernel) Page094.sums945 <|
    .link (by decide +kernel) Page094.sums946 <|
    .link (by decide +kernel) Page094.sums947 <|
    .link (by decide +kernel) Page094.sums948 <|
    .link (by decide +kernel) Page094.sums949 <| .nil 950,
    by decide +kernel⟩

noncomputable def list098 : List Wide := [Page098.cells980,Page098.cells981,Page098.cells982,Page098.cells983,Page098.cells984,Page098.cells985,Page098.cells986,Page098.cells987,Page098.cells988,Page098.cells989]

noncomputable def total098 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 433158022300)),(.ofNat (nat_lit 433158054313)),true⟩,⟨(.ofNat (nat_lit 949732554845)),(.ofNat (nat_lit 949732586857)),true⟩,⟨(.ofNat (nat_lit 494222721108635)),(.ofNat (nat_lit 494222721140645)),true⟩,⟨(.ofNat (nat_lit 189867027612576)),(.ofNat (nat_lit 189867027644587)),true⟩,⟨(.ofNat (nat_lit 40647807503118)),(.ofNat (nat_lit 40647807535130)),true⟩,⟨(.ofNat (nat_lit 77456009708818)),(.ofNat (nat_lit 77456009740832)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3171559577752307)),(.ofNat (nat_lit 3171559579497904)),true⟩,⟨(.ofNat (nat_lit 1229410364946850)),(.ofNat (nat_lit 1229410365801898)),true⟩,⟨(.ofNat (nat_lit 267718599952836)),(.ofNat (nat_lit 267718600199737)),true⟩,⟨(.ofNat (nat_lit 490859134287281)),(.ofNat (nat_lit 490859134668251)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6415016218)),(.ofNat (nat_lit 6415048229)),true⟩,⟨(.ofNat (nat_lit 13350863401)),(.ofNat (nat_lit 13350895412)),true⟩,⟨(.ofNat (nat_lit 2802793467432)),(.ofNat (nat_lit 2802793499442)),true⟩,⟨(.ofNat (nat_lit 1454708748500)),(.ofNat (nat_lit 1454708780510)),true⟩,⟨(.ofNat (nat_lit 283449882340)),(.ofNat (nat_lit 283449914350)),true⟩,⟨(.ofNat (nat_lit 707278832356)),(.ofNat (nat_lit 707278864366)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 21229023986457)),(.ofNat (nat_lit 21229024027353)),true⟩,⟨(.ofNat (nat_lit 10354090347250)),(.ofNat (nat_lit 10354090383813)),true⟩,⟨(.ofNat (nat_lit 1948074632201)),(.ofNat (nat_lit 1948074665082)),true⟩,⟨(.ofNat (nat_lit 4710980135860)),(.ofNat (nat_lit 4710980170017)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 343971753941256245187)),(.ofNat (nat_lit 343971753941256247907)),true⟩⟩

theorem page098 : Span 980 990 list098 total098 :=
  ⟨.link (by decide +kernel) Page098.sums980 <|
    .link (by decide +kernel) Page098.sums981 <|
    .link (by decide +kernel) Page098.sums982 <|
    .link (by decide +kernel) Page098.sums983 <|
    .link (by decide +kernel) Page098.sums984 <|
    .link (by decide +kernel) Page098.sums985 <|
    .link (by decide +kernel) Page098.sums986 <|
    .link (by decide +kernel) Page098.sums987 <|
    .link (by decide +kernel) Page098.sums988 <|
    .link (by decide +kernel) Page098.sums989 <| .nil 990,
    by decide +kernel⟩

noncomputable def list102 : List Wide := [Page102.cells1020,Page102.cells1021,Page102.cells1022,Page102.cells1023,Page102.cells1024,Page102.cells1025,Page102.cells1026,Page102.cells1027,Page102.cells1028,Page102.cells1029]

noncomputable def total102 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 647229246511)),(.ofNat (nat_lit 647229278522)),true⟩,⟨(.ofNat (nat_lit 1409535838448)),(.ofNat (nat_lit 1409535870466)),true⟩,⟨(.ofNat (nat_lit 807836759460701)),(.ofNat (nat_lit 807836759492712)),true⟩,⟨(.ofNat (nat_lit 304991223486488)),(.ofNat (nat_lit 304991223518502)),true⟩,⟨(.ofNat (nat_lit 66742772055159)),(.ofNat (nat_lit 66742772087172)),true⟩,⟨(.ofNat (nat_lit 120514182100592)),(.ofNat (nat_lit 120514182132605)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4672256867613417)),(.ofNat (nat_lit 4672256870042507)),true⟩,⟨(.ofNat (nat_lit 1801097912720229)),(.ofNat (nat_lit 1801097913936598)),true⟩,⟨(.ofNat (nat_lit 400085154878838)),(.ofNat (nat_lit 400085155228210)),true⟩,⟨(.ofNat (nat_lit 706364610699977)),(.ofNat (nat_lit 706364611234867)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5552099784)),(.ofNat (nat_lit 5552131794)),true⟩,⟨(.ofNat (nat_lit 11542068902)),(.ofNat (nat_lit 11542100912)),true⟩,⟨(.ofNat (nat_lit 2413522348197)),(.ofNat (nat_lit 2413522380207)),true⟩,⟨(.ofNat (nat_lit 1172145616038)),(.ofNat (nat_lit 1172145648048)),true⟩,⟨(.ofNat (nat_lit 255607925217)),(.ofNat (nat_lit 255607957227)),true⟩,⟨(.ofNat (nat_lit 542583173999)),(.ofNat (nat_lit 542583206009)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 16905015979507)),(.ofNat (nat_lit 16905016017628)),true⟩,⟨(.ofNat (nat_lit 7736034775974)),(.ofNat (nat_lit 7736034810940)),true⟩,⟨(.ofNat (nat_lit 1623395453593)),(.ofNat (nat_lit 1623395486243)),true⟩,⟨(.ofNat (nat_lit 3349119923586)),(.ofNat (nat_lit 3349119956945)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 424288729242180212422)),(.ofNat (nat_lit 424288729242180215142)),true⟩⟩

theorem page102 : Span 1020 1030 list102 total102 :=
  ⟨.link (by decide +kernel) Page102.sums1020 <|
    .link (by decide +kernel) Page102.sums1021 <|
    .link (by decide +kernel) Page102.sums1022 <|
    .link (by decide +kernel) Page102.sums1023 <|
    .link (by decide +kernel) Page102.sums1024 <|
    .link (by decide +kernel) Page102.sums1025 <|
    .link (by decide +kernel) Page102.sums1026 <|
    .link (by decide +kernel) Page102.sums1027 <|
    .link (by decide +kernel) Page102.sums1028 <|
    .link (by decide +kernel) Page102.sums1029 <| .nil 1030,
    by decide +kernel⟩

noncomputable def list106 : List Wide := [Page106.cells1060,Page106.cells1061,Page106.cells1062,Page106.cells1063,Page106.cells1064,Page106.cells1065,Page106.cells1066,Page106.cells1067,Page106.cells1068,Page106.cells1069]

noncomputable def total106 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 259496255791)),(.ofNat (nat_lit 259496287802)),true⟩,⟨(.ofNat (nat_lit 583791826708)),(.ofNat (nat_lit 583791858719)),true⟩,⟨(.ofNat (nat_lit 491179303521737)),(.ofNat (nat_lit 491179303553749)),true⟩,⟨(.ofNat (nat_lit 186800788393426)),(.ofNat (nat_lit 186800788425438)),true⟩,⟨(.ofNat (nat_lit 39135858901494)),(.ofNat (nat_lit 39135858933504)),true⟩,⟨(.ofNat (nat_lit 74674293045757)),(.ofNat (nat_lit 74674293077769)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3766010633570854)),(.ofNat (nat_lit 3766010635845389)),true⟩,⟨(.ofNat (nat_lit 1431702468403859)),(.ofNat (nat_lit 1431702469454193)),true⟩,⟨(.ofNat (nat_lit 305579747302562)),(.ofNat (nat_lit 305579747590511)),true⟩,⟨(.ofNat (nat_lit 558303450490619)),(.ofNat (nat_lit 558303450942059)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 49742896644)),(.ofNat (nat_lit 49742928655)),true⟩,⟨(.ofNat (nat_lit 103096800862)),(.ofNat (nat_lit 103096832873)),true⟩,⟨(.ofNat (nat_lit 22117398953222)),(.ofNat (nat_lit 22117398985232)),true⟩,⟨(.ofNat (nat_lit 11063449784416)),(.ofNat (nat_lit 11063449816427)),true⟩,⟨(.ofNat (nat_lit 1963591151680)),(.ofNat (nat_lit 1963591183692)),true⟩,⟨(.ofNat (nat_lit 5045471247908)),(.ofNat (nat_lit 5045471279918)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 162105359481666)),(.ofNat (nat_lit 162105359601481)),true⟩,⟨(.ofNat (nat_lit 75793739497195)),(.ofNat (nat_lit 75793739570969)),true⟩,⟨(.ofNat (nat_lit 12738237763959)),(.ofNat (nat_lit 12738237802968)),true⟩,⟨(.ofNat (nat_lit 32023492545355)),(.ofNat (nat_lit 32023492595096)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 152327045316636060776)),(.ofNat (nat_lit 152327045316636063496)),true⟩⟩

theorem page106 : Span 1060 1070 list106 total106 :=
  ⟨.link (by decide +kernel) Page106.sums1060 <|
    .link (by decide +kernel) Page106.sums1061 <|
    .link (by decide +kernel) Page106.sums1062 <|
    .link (by decide +kernel) Page106.sums1063 <|
    .link (by decide +kernel) Page106.sums1064 <|
    .link (by decide +kernel) Page106.sums1065 <|
    .link (by decide +kernel) Page106.sums1066 <|
    .link (by decide +kernel) Page106.sums1067 <|
    .link (by decide +kernel) Page106.sums1068 <|
    .link (by decide +kernel) Page106.sums1069 <| .nil 1070,
    by decide +kernel⟩

noncomputable def list110 : List Wide := [Page110.cells1100,Page110.cells1101,Page110.cells1102,Page110.cells1103,Page110.cells1104,Page110.cells1105,Page110.cells1106,Page110.cells1107,Page110.cells1108,Page110.cells1109]

noncomputable def total110 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 255826835245)),(.ofNat (nat_lit 255826867256)),true⟩,⟨(.ofNat (nat_lit 558626889177)),(.ofNat (nat_lit 558626921187)),true⟩,⟨(.ofNat (nat_lit 265130341619378)),(.ofNat (nat_lit 265130341651391)),true⟩,⟨(.ofNat (nat_lit 98895657024283)),(.ofNat (nat_lit 98895657056296)),true⟩,⟨(.ofNat (nat_lit 22231670352012)),(.ofNat (nat_lit 22231670384025)),true⟩,⟨(.ofNat (nat_lit 40083134840700)),(.ofNat (nat_lit 40083134872714)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1573828614667913)),(.ofNat (nat_lit 1573828615519583)),true⟩,⟨(.ofNat (nat_lit 597727141040754)),(.ofNat (nat_lit 597727141472254)),true⟩,⟨(.ofNat (nat_lit 136336360452950)),(.ofNat (nat_lit 136336360592476)),true⟩,⟨(.ofNat (nat_lit 238293457941225)),(.ofNat (nat_lit 238293458143889)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 532070189)),(.ofNat (nat_lit 532102199)),true⟩,⟨(.ofNat (nat_lit 1157713041)),(.ofNat (nat_lit 1157745051)),true⟩,⟨(.ofNat (nat_lit 277830500926)),(.ofNat (nat_lit 277830532936)),true⟩,⟨(.ofNat (nat_lit 129848957682)),(.ofNat (nat_lit 129848989692)),true⟩,⟨(.ofNat (nat_lit 30779150362)),(.ofNat (nat_lit 30779182373)),true⟩,⟨(.ofNat (nat_lit 64035291099)),(.ofNat (nat_lit 64035323109)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2094447513078)),(.ofNat (nat_lit 2094447545904)),true⟩,⟨(.ofNat (nat_lit 920595822827)),(.ofNat (nat_lit 920595855218)),true⟩,⟨(.ofNat (nat_lit 213400268447)),(.ofNat (nat_lit 213400300547)),true⟩,⟨(.ofNat (nat_lit 424304274869)),(.ofNat (nat_lit 424304307064)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 257528024088299463596)),(.ofNat (nat_lit 257528024088299466316)),true⟩⟩

theorem page110 : Span 1100 1110 list110 total110 :=
  ⟨.link (by decide +kernel) Page110.sums1100 <|
    .link (by decide +kernel) Page110.sums1101 <|
    .link (by decide +kernel) Page110.sums1102 <|
    .link (by decide +kernel) Page110.sums1103 <|
    .link (by decide +kernel) Page110.sums1104 <|
    .link (by decide +kernel) Page110.sums1105 <|
    .link (by decide +kernel) Page110.sums1106 <|
    .link (by decide +kernel) Page110.sums1107 <|
    .link (by decide +kernel) Page110.sums1108 <|
    .link (by decide +kernel) Page110.sums1109 <| .nil 1110,
    by decide +kernel⟩

noncomputable def list114 : List Wide := [Page114.cells1140,Page114.cells1141,Page114.cells1142,Page114.cells1143,Page114.cells1144,Page114.cells1145,Page114.cells1146,Page114.cells1147,Page114.cells1148,Page114.cells1149]

noncomputable def total114 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 347637775438)),(.ofNat (nat_lit 347637807451)),true⟩,⟨(.ofNat (nat_lit 761036052583)),(.ofNat (nat_lit 761036084594)),true⟩,⟨(.ofNat (nat_lit 441095175809998)),(.ofNat (nat_lit 441095175842011)),true⟩,⟨(.ofNat (nat_lit 163706810340742)),(.ofNat (nat_lit 163706810372758)),true⟩,⟨(.ofNat (nat_lit 36870118630901)),(.ofNat (nat_lit 36870118662913)),true⟩,⟨(.ofNat (nat_lit 65388676085436)),(.ofNat (nat_lit 65388676117451)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2786126540814508)),(.ofNat (nat_lit 2786126542336482)),true⟩,⟨(.ofNat (nat_lit 1050705385536101)),(.ofNat (nat_lit 1050705386278523)),true⟩,⟨(.ofNat (nat_lit 239169070370982)),(.ofNat (nat_lit 239169070592354)),true⟩,⟨(.ofNat (nat_lit 413222391472370)),(.ofNat (nat_lit 413222391804120)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5575214928)),(.ofNat (nat_lit 5575246939)),true⟩,⟨(.ofNat (nat_lit 11518217380)),(.ofNat (nat_lit 11518249390)),true⟩,⟨(.ofNat (nat_lit 2715202940393)),(.ofNat (nat_lit 2715202972403)),true⟩,⟨(.ofNat (nat_lit 1271411559872)),(.ofNat (nat_lit 1271411591883)),true⟩,⟨(.ofNat (nat_lit 301902895461)),(.ofNat (nat_lit 301902927471)),true⟩,⟨(.ofNat (nat_lit 604565025251)),(.ofNat (nat_lit 604565057261)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 20608773650449)),(.ofNat (nat_lit 20608773691121)),true⟩,⟨(.ofNat (nat_lit 9071363021299)),(.ofNat (nat_lit 9071363057320)),true⟩,⟨(.ofNat (nat_lit 2094041613205)),(.ofNat (nat_lit 2094041646156)),true⟩,⟨(.ofNat (nat_lit 4030341878041)),(.ofNat (nat_lit 4030341911902)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 298031934444103204672)),(.ofNat (nat_lit 298031934444103207393)),true⟩⟩

theorem page114 : Span 1140 1150 list114 total114 :=
  ⟨.link (by decide +kernel) Page114.sums1140 <|
    .link (by decide +kernel) Page114.sums1141 <|
    .link (by decide +kernel) Page114.sums1142 <|
    .link (by decide +kernel) Page114.sums1143 <|
    .link (by decide +kernel) Page114.sums1144 <|
    .link (by decide +kernel) Page114.sums1145 <|
    .link (by decide +kernel) Page114.sums1146 <|
    .link (by decide +kernel) Page114.sums1147 <|
    .link (by decide +kernel) Page114.sums1148 <|
    .link (by decide +kernel) Page114.sums1149 <| .nil 1150,
    by decide +kernel⟩

noncomputable def list118 : List Wide := [Page118.cells1180,Page118.cells1181,Page118.cells1182,Page118.cells1183,Page118.cells1184,Page118.cells1185,Page118.cells1186,Page118.cells1187,Page118.cells1188,Page118.cells1189]

noncomputable def total118 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 281091213110)),(.ofNat (nat_lit 281091245123)),true⟩,⟨(.ofNat (nat_lit 612306242336)),(.ofNat (nat_lit 612306274347)),true⟩,⟨(.ofNat (nat_lit 404937758731431)),(.ofNat (nat_lit 404937758763443)),true⟩,⟨(.ofNat (nat_lit 145724668898372)),(.ofNat (nat_lit 145724668930384)),true⟩,⟨(.ofNat (nat_lit 33930730259505)),(.ofNat (nat_lit 33930730291516)),true⟩,⟨(.ofNat (nat_lit 56041227227538)),(.ofNat (nat_lit 56041227259550)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2378635067204584)),(.ofNat (nat_lit 2378635068454993)),true⟩,⟨(.ofNat (nat_lit 878362088545589)),(.ofNat (nat_lit 878362089167245)),true⟩,⟨(.ofNat (nat_lit 206390383318329)),(.ofNat (nat_lit 206390383511525)),true⟩,⟨(.ofNat (nat_lit 336705502323580)),(.ofNat (nat_lit 336705502603706)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5524435382)),(.ofNat (nat_lit 5524467392)),true⟩,⟨(.ofNat (nat_lit 11403760803)),(.ofNat (nat_lit 11403792813)),true⟩,⟨(.ofNat (nat_lit 2655573325019)),(.ofNat (nat_lit 2655573357029)),true⟩,⟨(.ofNat (nat_lit 1109550454318)),(.ofNat (nat_lit 1109550486328)),true⟩,⟨(.ofNat (nat_lit 304290349081)),(.ofNat (nat_lit 304290381091)),true⟩,⟨(.ofNat (nat_lit 494777294593)),(.ofNat (nat_lit 494777326603)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18495713039121)),(.ofNat (nat_lit 18495713077902)),true⟩,⟨(.ofNat (nat_lit 7280998374830)),(.ofNat (nat_lit 7280998409657)),true⟩,⟨(.ofNat (nat_lit 1934163600401)),(.ofNat (nat_lit 1934163633181)),true⟩,⟨(.ofNat (nat_lit 3015603201147)),(.ofNat (nat_lit 3015603234390)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 216647629472499395684)),(.ofNat (nat_lit 216647629472499398404)),true⟩⟩

theorem page118 : Span 1180 1190 list118 total118 :=
  ⟨.link (by decide +kernel) Page118.sums1180 <|
    .link (by decide +kernel) Page118.sums1181 <|
    .link (by decide +kernel) Page118.sums1182 <|
    .link (by decide +kernel) Page118.sums1183 <|
    .link (by decide +kernel) Page118.sums1184 <|
    .link (by decide +kernel) Page118.sums1185 <|
    .link (by decide +kernel) Page118.sums1186 <|
    .link (by decide +kernel) Page118.sums1187 <|
    .link (by decide +kernel) Page118.sums1188 <|
    .link (by decide +kernel) Page118.sums1189 <| .nil 1190,
    by decide +kernel⟩

noncomputable def list122 : List Wide := [Page122.cells1220,Page122.cells1221,Page122.cells1222,Page122.cells1223,Page122.cells1224,Page122.cells1225,Page122.cells1226,Page122.cells1227,Page122.cells1228,Page122.cells1229]

noncomputable def total122 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 874383106079)),(.ofNat (nat_lit 874383138094)),true⟩,⟨(.ofNat (nat_lit 1915224580758)),(.ofNat (nat_lit 1915224612771)),true⟩,⟨(.ofNat (nat_lit 1451888327627647)),(.ofNat (nat_lit 1451888327659662)),true⟩,⟨(.ofNat (nat_lit 530534648618012)),(.ofNat (nat_lit 530534648650027)),true⟩,⟨(.ofNat (nat_lit 120748394222681)),(.ofNat (nat_lit 120748394254699)),true⟩,⟨(.ofNat (nat_lit 205767311522229)),(.ofNat (nat_lit 205767311554245)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9096036589374805)),(.ofNat (nat_lit 9096036594240018)),true⟩,⟨(.ofNat (nat_lit 3394856228876195)),(.ofNat (nat_lit 3394856231207885)),true⟩,⟨(.ofNat (nat_lit 779295277077539)),(.ofNat (nat_lit 779295277726047)),true⟩,⟨(.ofNat (nat_lit 1309538408285159)),(.ofNat (nat_lit 1309538409279861)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 22781615447)),(.ofNat (nat_lit 22781647458)),true⟩,⟨(.ofNat (nat_lit 46882919411)),(.ofNat (nat_lit 46882951421)),true⟩,⟨(.ofNat (nat_lit 10679815095230)),(.ofNat (nat_lit 10679815127240)),true⟩,⟨(.ofNat (nat_lit 4846089663338)),(.ofNat (nat_lit 4846089695348)),true⟩,⟨(.ofNat (nat_lit 1201772960458)),(.ofNat (nat_lit 1201772992468)),true⟩,⟨(.ofNat (nat_lit 2235835722293)),(.ofNat (nat_lit 2235835754303)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 76522405608450)),(.ofNat (nat_lit 76522405670285)),true⟩,⟨(.ofNat (nat_lit 32638893556091)),(.ofNat (nat_lit 32638893601515)),true⟩,⟨(.ofNat (nat_lit 7839296635310)),(.ofNat (nat_lit 7839296670612)),true⟩,⟨(.ofNat (nat_lit 14043023661060)),(.ofNat (nat_lit 14043023699091)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 486544194863950057784)),(.ofNat (nat_lit 486544194863950060504)),true⟩⟩

theorem page122 : Span 1220 1230 list122 total122 :=
  ⟨.link (by decide +kernel) Page122.sums1220 <|
    .link (by decide +kernel) Page122.sums1221 <|
    .link (by decide +kernel) Page122.sums1222 <|
    .link (by decide +kernel) Page122.sums1223 <|
    .link (by decide +kernel) Page122.sums1224 <|
    .link (by decide +kernel) Page122.sums1225 <|
    .link (by decide +kernel) Page122.sums1226 <|
    .link (by decide +kernel) Page122.sums1227 <|
    .link (by decide +kernel) Page122.sums1228 <|
    .link (by decide +kernel) Page122.sums1229 <| .nil 1230,
    by decide +kernel⟩

noncomputable def list126 : List Wide := [Page126.cells1260,Page126.cells1261,Page126.cells1262,Page126.cells1263,Page126.cells1264,Page126.cells1265,Page126.cells1266,Page126.cells1267,Page126.cells1268,Page126.cells1269]

noncomputable def total126 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 517922844565)),(.ofNat (nat_lit 517922876578)),true⟩,⟨(.ofNat (nat_lit 1128125500626)),(.ofNat (nat_lit 1128125532641)),true⟩,⟨(.ofNat (nat_lit 709977436347960)),(.ofNat (nat_lit 709977436379975)),true⟩,⟨(.ofNat (nat_lit 256306576631010)),(.ofNat (nat_lit 256306576663023)),true⟩,⟨(.ofNat (nat_lit 59279461113958)),(.ofNat (nat_lit 59279461145972)),true⟩,⟨(.ofNat (nat_lit 99229309019341)),(.ofNat (nat_lit 99229309051355)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4095903163944446)),(.ofNat (nat_lit 4095903166084970)),true⟩,⟨(.ofNat (nat_lit 1518246762179855)),(.ofNat (nat_lit 1518246763236563)),true⟩,⟨(.ofNat (nat_lit 354970391164072)),(.ofNat (nat_lit 354970391475970)),true⟩,⟨(.ofNat (nat_lit 585839145976121)),(.ofNat (nat_lit 585839146440693)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3813065782)),(.ofNat (nat_lit 3813097792)),true⟩,⟨(.ofNat (nat_lit 7907818953)),(.ofNat (nat_lit 7907850963)),true⟩,⟨(.ofNat (nat_lit 1854376023583)),(.ofNat (nat_lit 1854376055593)),true⟩,⟨(.ofNat (nat_lit 790154231887)),(.ofNat (nat_lit 790154263897)),true⟩,⟨(.ofNat (nat_lit 211057633556)),(.ofNat (nat_lit 211057665566)),true⟩,⟨(.ofNat (nat_lit 360055704945)),(.ofNat (nat_lit 360055736955)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13159997717752)),(.ofNat (nat_lit 13159997754685)),true⟩,⟨(.ofNat (nat_lit 5280763666979)),(.ofNat (nat_lit 5280763701074)),true⟩,⟨(.ofNat (nat_lit 1368753118357)),(.ofNat (nat_lit 1368753150925)),true⟩,⟨(.ofNat (nat_lit 2239190465593)),(.ofNat (nat_lit 2239190498536)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 371623102373523569531)),(.ofNat (nat_lit 371623102373523572251)),true⟩⟩

theorem page126 : Span 1260 1270 list126 total126 :=
  ⟨.link (by decide +kernel) Page126.sums1260 <|
    .link (by decide +kernel) Page126.sums1261 <|
    .link (by decide +kernel) Page126.sums1262 <|
    .link (by decide +kernel) Page126.sums1263 <|
    .link (by decide +kernel) Page126.sums1264 <|
    .link (by decide +kernel) Page126.sums1265 <|
    .link (by decide +kernel) Page126.sums1266 <|
    .link (by decide +kernel) Page126.sums1267 <|
    .link (by decide +kernel) Page126.sums1268 <|
    .link (by decide +kernel) Page126.sums1269 <| .nil 1270,
    by decide +kernel⟩

noncomputable def list130 : List Wide := [Page130.cells1300,Page130.cells1301,Page130.cells1302,Page130.cells1303,Page130.cells1304,Page130.cells1305,Page130.cells1306,Page130.cells1307,Page130.cells1308,Page130.cells1309]

noncomputable def total130 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 536152991548)),(.ofNat (nat_lit 536153023562)),true⟩,⟨(.ofNat (nat_lit 1164941467201)),(.ofNat (nat_lit 1164941499215)),true⟩,⟨(.ofNat (nat_lit 826762738088548)),(.ofNat (nat_lit 826762738120561)),true⟩,⟨(.ofNat (nat_lit 293959506284089)),(.ofNat (nat_lit 293959506316104)),true⟩,⟨(.ofNat (nat_lit 68495915801911)),(.ofNat (nat_lit 68495915833926)),true⟩,⟨(.ofNat (nat_lit 111003771534521)),(.ofNat (nat_lit 111003771566535)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4572936807585173)),(.ofNat (nat_lit 4572936809939889)),true⟩,⟨(.ofNat (nat_lit 1678585895872797)),(.ofNat (nat_lit 1678585897041600)),true⟩,⟨(.ofNat (nat_lit 395816750664437)),(.ofNat (nat_lit 395816751009656)),true⟩,⟨(.ofNat (nat_lit 637007436691053)),(.ofNat (nat_lit 637007437201350)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3649453030)),(.ofNat (nat_lit 3649485040)),true⟩,⟨(.ofNat (nat_lit 7496307975)),(.ofNat (nat_lit 7496339985)),true⟩,⟨(.ofNat (nat_lit 1806439743993)),(.ofNat (nat_lit 1806439776003)),true⟩,⟨(.ofNat (nat_lit 734690689685)),(.ofNat (nat_lit 734690721696)),true⟩,⟨(.ofNat (nat_lit 203869249518)),(.ofNat (nat_lit 203869281529)),true⟩,⟨(.ofNat (nat_lit 319649805185)),(.ofNat (nat_lit 319649837195)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12325712589644)),(.ofNat (nat_lit 12325712626156)),true⟩,⟨(.ofNat (nat_lit 4742681697273)),(.ofNat (nat_lit 4742681731110)),true⟩,⟨(.ofNat (nat_lit 1270659843289)),(.ofNat (nat_lit 1270659875805)),true⟩,⟨(.ofNat (nat_lit 1921445132042)),(.ofNat (nat_lit 1921445164836)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 406753421289573300954)),(.ofNat (nat_lit 406753421289573303674)),true⟩⟩

theorem page130 : Span 1300 1310 list130 total130 :=
  ⟨.link (by decide +kernel) Page130.sums1300 <|
    .link (by decide +kernel) Page130.sums1301 <|
    .link (by decide +kernel) Page130.sums1302 <|
    .link (by decide +kernel) Page130.sums1303 <|
    .link (by decide +kernel) Page130.sums1304 <|
    .link (by decide +kernel) Page130.sums1305 <|
    .link (by decide +kernel) Page130.sums1306 <|
    .link (by decide +kernel) Page130.sums1307 <|
    .link (by decide +kernel) Page130.sums1308 <|
    .link (by decide +kernel) Page130.sums1309 <| .nil 1310,
    by decide +kernel⟩

noncomputable def list134 : List Wide := [Page134.cells1340,Page134.cells1341,Page134.cells1342,Page134.cells1343,Page134.cells1344,Page134.cells1345,Page134.cells1346,Page134.cells1347,Page134.cells1348,Page134.cells1349]

noncomputable def total134 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 454992447967)),(.ofNat (nat_lit 454992479978)),true⟩,⟨(.ofNat (nat_lit 1035937784826)),(.ofNat (nat_lit 1035937816837)),true⟩,⟨(.ofNat (nat_lit 1455137912386653)),(.ofNat (nat_lit 1455137912418664)),true⟩,⟨(.ofNat (nat_lit 537845666486198)),(.ofNat (nat_lit 537845666518210)),true⟩,⟨(.ofNat (nat_lit 118682065314376)),(.ofNat (nat_lit 118682065346387)),true⟩,⟨(.ofNat (nat_lit 208856397486311)),(.ofNat (nat_lit 208856397518323)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13529524366511245)),(.ofNat (nat_lit 13529524375178074)),true⟩,⟨(.ofNat (nat_lit 4986072553992537)),(.ofNat (nat_lit 4986072557719781)),true⟩,⟨(.ofNat (nat_lit 1103908508734747)),(.ofNat (nat_lit 1103908509689530)),true⟩,⟨(.ofNat (nat_lit 1891163311334670)),(.ofNat (nat_lit 1891163312845398)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 95491396054)),(.ofNat (nat_lit 95491428064)),true⟩,⟨(.ofNat (nat_lit 196738346125)),(.ofNat (nat_lit 196738378136)),true⟩,⟨(.ofNat (nat_lit 68076108428251)),(.ofNat (nat_lit 68076108460263)),true⟩,⟨(.ofNat (nat_lit 31242774809355)),(.ofNat (nat_lit 31242774841366)),true⟩,⟨(.ofNat (nat_lit 7347999298154)),(.ofNat (nat_lit 7347999330166)),true⟩,⟨(.ofNat (nat_lit 13383941850954)),(.ofNat (nat_lit 13383941882965)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 551074819257804)),(.ofNat (nat_lit 551074819563492)),true⟩,⟨(.ofNat (nat_lit 237543308542034)),(.ofNat (nat_lit 237543308695214)),true⟩,⟨(.ofNat (nat_lit 53957429505919)),(.ofNat (nat_lit 53957429565539)),true⟩,⟨(.ofNat (nat_lit 94801113850354)),(.ofNat (nat_lit 94801113930972)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 215986357900356901158)),(.ofNat (nat_lit 215986357900356903878)),true⟩⟩

theorem page134 : Span 1340 1350 list134 total134 :=
  ⟨.link (by decide +kernel) Page134.sums1340 <|
    .link (by decide +kernel) Page134.sums1341 <|
    .link (by decide +kernel) Page134.sums1342 <|
    .link (by decide +kernel) Page134.sums1343 <|
    .link (by decide +kernel) Page134.sums1344 <|
    .link (by decide +kernel) Page134.sums1345 <|
    .link (by decide +kernel) Page134.sums1346 <|
    .link (by decide +kernel) Page134.sums1347 <|
    .link (by decide +kernel) Page134.sums1348 <|
    .link (by decide +kernel) Page134.sums1349 <| .nil 1350,
    by decide +kernel⟩

noncomputable def list138 : List Wide := [Page138.cells1380,Page138.cells1381,Page138.cells1382,Page138.cells1383,Page138.cells1384,Page138.cells1385,Page138.cells1386,Page138.cells1387,Page138.cells1388,Page138.cells1389]

noncomputable def total138 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 407766602752)),(.ofNat (nat_lit 407766634763)),true⟩,⟨(.ofNat (nat_lit 944599778732)),(.ofNat (nat_lit 944599810744)),true⟩,⟨(.ofNat (nat_lit 1952676591877360)),(.ofNat (nat_lit 1952676591909370)),true⟩,⟨(.ofNat (nat_lit 716558994060163)),(.ofNat (nat_lit 716558994092175)),true⟩,⟨(.ofNat (nat_lit 154976356106956)),(.ofNat (nat_lit 154976356138967)),true⟩,⟨(.ofNat (nat_lit 274647013318400)),(.ofNat (nat_lit 274647013350413)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 20611044315277914)),(.ofNat (nat_lit 20611044329559498)),true⟩,⟨(.ofNat (nat_lit 7524795489332247)),(.ofNat (nat_lit 7524795495263446)),true⟩,⟨(.ofNat (nat_lit 1636153719588783)),(.ofNat (nat_lit 1636153721052105)),true⟩,⟨(.ofNat (nat_lit 2820201179635429)),(.ofNat (nat_lit 2820201181984432)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 139751024779)),(.ofNat (nat_lit 139751056789)),true⟩,⟨(.ofNat (nat_lit 287610880166)),(.ofNat (nat_lit 287610912176)),true⟩,⟨(.ofNat (nat_lit 135214801195783)),(.ofNat (nat_lit 135214801227796)),true⟩,⟨(.ofNat (nat_lit 60589470673368)),(.ofNat (nat_lit 60589470705381)),true⟩,⟨(.ofNat (nat_lit 12718173548112)),(.ofNat (nat_lit 12718173580124)),true⟩,⟨(.ofNat (nat_lit 24274657112537)),(.ofNat (nat_lit 24274657144548)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1176168863315082)),(.ofNat (nat_lit 1176168864155012)),true⟩,⟨(.ofNat (nat_lit 496375031830299)),(.ofNat (nat_lit 496375032206004)),true⟩,⟨(.ofNat (nat_lit 98907898300509)),(.ofNat (nat_lit 98907898400071)),true⟩,⟨(.ofNat (nat_lit 185138819212580)),(.ofNat (nat_lit 185138819371193)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 167202149873556872880)),(.ofNat (nat_lit 167202149873556875602)),true⟩⟩

theorem page138 : Span 1380 1390 list138 total138 :=
  ⟨.link (by decide +kernel) Page138.sums1380 <|
    .link (by decide +kernel) Page138.sums1381 <|
    .link (by decide +kernel) Page138.sums1382 <|
    .link (by decide +kernel) Page138.sums1383 <|
    .link (by decide +kernel) Page138.sums1384 <|
    .link (by decide +kernel) Page138.sums1385 <|
    .link (by decide +kernel) Page138.sums1386 <|
    .link (by decide +kernel) Page138.sums1387 <|
    .link (by decide +kernel) Page138.sums1388 <|
    .link (by decide +kernel) Page138.sums1389 <| .nil 1390,
    by decide +kernel⟩

noncomputable def list142 : List Wide := [Page142.cells1420,Page142.cells1421,Page142.cells1422,Page142.cells1423,Page142.cells1424,Page142.cells1425,Page142.cells1426,Page142.cells1427,Page142.cells1428,Page142.cells1429]

noncomputable def total142 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 195675212789)),(.ofNat (nat_lit 195675244802)),true⟩,⟨(.ofNat (nat_lit 442286167008)),(.ofNat (nat_lit 442286199018)),true⟩,⟨(.ofNat (nat_lit 486613577305184)),(.ofNat (nat_lit 486613577337195)),true⟩,⟨(.ofNat (nat_lit 179970356456799)),(.ofNat (nat_lit 179970356488811)),true⟩,⟨(.ofNat (nat_lit 38857299946395)),(.ofNat (nat_lit 38857299978405)),true⟩,⟨(.ofNat (nat_lit 69660215030689)),(.ofNat (nat_lit 69660215062703)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3695429676903193)),(.ofNat (nat_lit 3695429679153825)),true⟩,⟨(.ofNat (nat_lit 1378554564349534)),(.ofNat (nat_lit 1378554565380604)),true⟩,⟨(.ofNat (nat_lit 301170696539309)),(.ofNat (nat_lit 301170696825595)),true⟩,⟨(.ofNat (nat_lit 526645844558679)),(.ofNat (nat_lit 526645844998465)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 39543221791)),(.ofNat (nat_lit 39543253803)),true⟩,⟨(.ofNat (nat_lit 81852869297)),(.ofNat (nat_lit 81852901308)),true⟩,⟨(.ofNat (nat_lit 20945709630734)),(.ofNat (nat_lit 20945709662744)),true⟩,⟨(.ofNat (nat_lit 9292137233479)),(.ofNat (nat_lit 9292137265489)),true⟩,⟨(.ofNat (nat_lit 1949853076595)),(.ofNat (nat_lit 1949853108606)),true⟩,⟨(.ofNat (nat_lit 3970492251234)),(.ofNat (nat_lit 3970492283244)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 150390614837492)),(.ofNat (nat_lit 150390614968534)),true⟩,⟨(.ofNat (nat_lit 62489776757474)),(.ofNat (nat_lit 62489776830688)),true⟩,⟨(.ofNat (nat_lit 12391981731418)),(.ofNat (nat_lit 12391981771563)),true⟩,⟨(.ofNat (nat_lit 24693164741209)),(.ofNat (nat_lit 24693164789566)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 125669991599027374600)),(.ofNat (nat_lit 125669991599027377320)),true⟩⟩

theorem page142 : Span 1420 1430 list142 total142 :=
  ⟨.link (by decide +kernel) Page142.sums1420 <|
    .link (by decide +kernel) Page142.sums1421 <|
    .link (by decide +kernel) Page142.sums1422 <|
    .link (by decide +kernel) Page142.sums1423 <|
    .link (by decide +kernel) Page142.sums1424 <|
    .link (by decide +kernel) Page142.sums1425 <|
    .link (by decide +kernel) Page142.sums1426 <|
    .link (by decide +kernel) Page142.sums1427 <|
    .link (by decide +kernel) Page142.sums1428 <|
    .link (by decide +kernel) Page142.sums1429 <| .nil 1430,
    by decide +kernel⟩

noncomputable def list146 : List Wide := [Page146.cells1460,Page146.cells1461,Page146.cells1462,Page146.cells1463,Page146.cells1464,Page146.cells1465,Page146.cells1466,Page146.cells1467,Page146.cells1468,Page146.cells1469]

noncomputable def total146 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 274832389894)),(.ofNat (nat_lit 274832421906)),true⟩,⟨(.ofNat (nat_lit 631440091673)),(.ofNat (nat_lit 631440123685)),true⟩,⟨(.ofNat (nat_lit 920935970950373)),(.ofNat (nat_lit 920935970982383)),true⟩,⟨(.ofNat (nat_lit 338796800914685)),(.ofNat (nat_lit 338796800946697)),true⟩,⟨(.ofNat (nat_lit 72728691662758)),(.ofNat (nat_lit 72728691694769)),true⟩,⟨(.ofNat (nat_lit 130093099960941)),(.ofNat (nat_lit 130093099992953)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7987123417363847)),(.ofNat (nat_lit 7987123422530655)),true⟩,⟨(.ofNat (nat_lit 2944186039402636)),(.ofNat (nat_lit 2944186041651606)),true⟩,⟨(.ofNat (nat_lit 638409176047052)),(.ofNat (nat_lit 638409176629311)),true⟩,⟨(.ofNat (nat_lit 1111448867277601)),(.ofNat (nat_lit 1111448868195273)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 99703579662)),(.ofNat (nat_lit 99703611674)),true⟩,⟨(.ofNat (nat_lit 205699867720)),(.ofNat (nat_lit 205699899731)),true⟩,⟨(.ofNat (nat_lit 64401975536240)),(.ofNat (nat_lit 64401975568251)),true⟩,⟨(.ofNat (nat_lit 27225631347279)),(.ofNat (nat_lit 27225631379289)),true⟩,⟨(.ofNat (nat_lit 5551436024565)),(.ofNat (nat_lit 5551436056577)),true⟩,⟨(.ofNat (nat_lit 10867775545905)),(.ofNat (nat_lit 10867775577918)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 483450130063711)),(.ofNat (nat_lit 483450130454757)),true⟩,⟨(.ofNat (nat_lit 190627312169205)),(.ofNat (nat_lit 190627312340520)),true⟩,⟨(.ofNat (nat_lit 36162716113875)),(.ofNat (nat_lit 36162716171583)),true⟩,⟨(.ofNat (nat_lit 69689730893855)),(.ofNat (nat_lit 69689730975487)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 125305811753592183671)),(.ofNat (nat_lit 125305811753592186391)),true⟩⟩

theorem page146 : Span 1460 1470 list146 total146 :=
  ⟨.link (by decide +kernel) Page146.sums1460 <|
    .link (by decide +kernel) Page146.sums1461 <|
    .link (by decide +kernel) Page146.sums1462 <|
    .link (by decide +kernel) Page146.sums1463 <|
    .link (by decide +kernel) Page146.sums1464 <|
    .link (by decide +kernel) Page146.sums1465 <|
    .link (by decide +kernel) Page146.sums1466 <|
    .link (by decide +kernel) Page146.sums1467 <|
    .link (by decide +kernel) Page146.sums1468 <|
    .link (by decide +kernel) Page146.sums1469 <| .nil 1470,
    by decide +kernel⟩

noncomputable def list150 : List Wide := [Page150.cells1500,Page150.cells1501,Page150.cells1502,Page150.cells1503,Page150.cells1504,Page150.cells1505,Page150.cells1506,Page150.cells1507,Page150.cells1508,Page150.cells1509]

noncomputable def total150 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 298098588510)),(.ofNat (nat_lit 298098620521)),true⟩,⟨(.ofNat (nat_lit 684402570354)),(.ofNat (nat_lit 684402602367)),true⟩,⟨(.ofNat (nat_lit 886553519457080)),(.ofNat (nat_lit 886553519489090)),true⟩,⟨(.ofNat (nat_lit 321493621156147)),(.ofNat (nat_lit 321493621188160)),true⟩,⟨(.ofNat (nat_lit 70661808980644)),(.ofNat (nat_lit 70661809012655)),true⟩,⟨(.ofNat (nat_lit 124385896239222)),(.ofNat (nat_lit 124385896271232)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7334525779865360)),(.ofNat (nat_lit 7334525784492157)),true⟩,⟨(.ofNat (nat_lit 2683938417264644)),(.ofNat (nat_lit 2683938419300098)),true⟩,⟨(.ofNat (nat_lit 593988240657907)),(.ofNat (nat_lit 593988241198136)),true⟩,⟨(.ofNat (nat_lit 1021697655225250)),(.ofNat (nat_lit 1021697656069638)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 95068480224)),(.ofNat (nat_lit 95068512234)),true⟩,⟨(.ofNat (nat_lit 195454297010)),(.ofNat (nat_lit 195454329022)),true⟩,⟨(.ofNat (nat_lit 45908292274633)),(.ofNat (nat_lit 45908292306644)),true⟩,⟨(.ofNat (nat_lit 18284443910153)),(.ofNat (nat_lit 18284443942164)),true⟩,⟨(.ofNat (nat_lit 4336803281659)),(.ofNat (nat_lit 4336803313670)),true⟩,⟨(.ofNat (nat_lit 8175068079286)),(.ofNat (nat_lit 8175068111297)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 329779174765642)),(.ofNat (nat_lit 329779175060908)),true⟩,⟨(.ofNat (nat_lit 121060702806440)),(.ofNat (nat_lit 121060702932106)),true⟩,⟨(.ofNat (nat_lit 27412319001926)),(.ofNat (nat_lit 27412319055014)),true⟩,⟨(.ofNat (nat_lit 49602549051780)),(.ofNat (nat_lit 49602549122303)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 137055970753516619562)),(.ofNat (nat_lit 137055970753516622282)),true⟩⟩

theorem page150 : Span 1500 1510 list150 total150 :=
  ⟨.link (by decide +kernel) Page150.sums1500 <|
    .link (by decide +kernel) Page150.sums1501 <|
    .link (by decide +kernel) Page150.sums1502 <|
    .link (by decide +kernel) Page150.sums1503 <|
    .link (by decide +kernel) Page150.sums1504 <|
    .link (by decide +kernel) Page150.sums1505 <|
    .link (by decide +kernel) Page150.sums1506 <|
    .link (by decide +kernel) Page150.sums1507 <|
    .link (by decide +kernel) Page150.sums1508 <|
    .link (by decide +kernel) Page150.sums1509 <| .nil 1510,
    by decide +kernel⟩

noncomputable def list154 : List Wide := [Page154.cells1540,Page154.cells1541,Page154.cells1542,Page154.cells1543,Page154.cells1544,Page154.cells1545,Page154.cells1546,Page154.cells1547,Page154.cells1548,Page154.cells1549]

noncomputable def total154 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 361420061063)),(.ofNat (nat_lit 361420093075)),true⟩,⟨(.ofNat (nat_lit 844547148880)),(.ofNat (nat_lit 844547180891)),true⟩,⟨(.ofNat (nat_lit 1809265222955826)),(.ofNat (nat_lit 1809265222987839)),true⟩,⟨(.ofNat (nat_lit 652848347114219)),(.ofNat (nat_lit 652848347146231)),true⟩,⟨(.ofNat (nat_lit 142478907786173)),(.ofNat (nat_lit 142478907818183)),true⟩,⟨(.ofNat (nat_lit 248676177688409)),(.ofNat (nat_lit 248676177720419)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18179915597749605)),(.ofNat (nat_lit 18179915610336477)),true⟩,⟨(.ofNat (nat_lit 6571218141375163)),(.ofNat (nat_lit 6571218146597454)),true⟩,⟨(.ofNat (nat_lit 1438472423002155)),(.ofNat (nat_lit 1438472424305696)),true⟩,⟨(.ofNat (nat_lit 2457330574249474)),(.ofNat (nat_lit 2457330576323204)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 221021083205)),(.ofNat (nat_lit 221021115216)),true⟩,⟨(.ofNat (nat_lit 454311632051)),(.ofNat (nat_lit 454311664062)),true⟩,⟨(.ofNat (nat_lit 168660022751312)),(.ofNat (nat_lit 168660022783323)),true⟩,⟨(.ofNat (nat_lit 63993023156364)),(.ofNat (nat_lit 63993023188376)),true⟩,⟨(.ofNat (nat_lit 14786901266873)),(.ofNat (nat_lit 14786901298886)),true⟩,⟨(.ofNat (nat_lit 25943078154418)),(.ofNat (nat_lit 25943078186431)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1350825792390788)),(.ofNat (nat_lit 1350825793718167)),true⟩,⟨(.ofNat (nat_lit 470939356993468)),(.ofNat (nat_lit 470939357457941)),true⟩,⟨(.ofNat (nat_lit 102333368386509)),(.ofNat (nat_lit 102333368510422)),true⟩,⟨(.ofNat (nat_lit 174356613585659)),(.ofNat (nat_lit 174356613773337)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 133212084086285535956)),(.ofNat (nat_lit 133212084086285538677)),true⟩⟩

theorem page154 : Span 1540 1550 list154 total154 :=
  ⟨.link (by decide +kernel) Page154.sums1540 <|
    .link (by decide +kernel) Page154.sums1541 <|
    .link (by decide +kernel) Page154.sums1542 <|
    .link (by decide +kernel) Page154.sums1543 <|
    .link (by decide +kernel) Page154.sums1544 <|
    .link (by decide +kernel) Page154.sums1545 <|
    .link (by decide +kernel) Page154.sums1546 <|
    .link (by decide +kernel) Page154.sums1547 <|
    .link (by decide +kernel) Page154.sums1548 <|
    .link (by decide +kernel) Page154.sums1549 <| .nil 1550,
    by decide +kernel⟩

noncomputable def list158 : List Wide := [Page158.cells1580,Page158.cells1581,Page158.cells1582,Page158.cells1583,Page158.cells1584,Page158.cells1585,Page158.cells1586,Page158.cells1587,Page158.cells1588,Page158.cells1589]

noncomputable def total158 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 310618641818)),(.ofNat (nat_lit 310618673828)),true⟩,⟨(.ofNat (nat_lit 720106603178)),(.ofNat (nat_lit 720106635190)),true⟩,⟨(.ofNat (nat_lit 1377109410274573)),(.ofNat (nat_lit 1377109410306583)),true⟩,⟨(.ofNat (nat_lit 494784463545698)),(.ofNat (nat_lit 494784463577709)),true⟩,⟨(.ofNat (nat_lit 109615037608234)),(.ofNat (nat_lit 109615037640245)),true⟩,⟨(.ofNat (nat_lit 187666014777479)),(.ofNat (nat_lit 187666014809490)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12597769463081206)),(.ofNat (nat_lit 12597769471326165)),true⟩,⟨(.ofNat (nat_lit 4560048045719970)),(.ofNat (nat_lit 4560048049228387)),true⟩,⟨(.ofNat (nat_lit 1011383781073844)),(.ofNat (nat_lit 1011383781977442)),true⟩,⟨(.ofNat (nat_lit 1706909628562748)),(.ofNat (nat_lit 1706909629977089)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 172016520733)),(.ofNat (nat_lit 172016552746)),true⟩,⟨(.ofNat (nat_lit 353522480154)),(.ofNat (nat_lit 353522512167)),true⟩,⟨(.ofNat (nat_lit 114602347433111)),(.ofNat (nat_lit 114602347465123)),true⟩,⟨(.ofNat (nat_lit 42727687040967)),(.ofNat (nat_lit 42727687072979)),true⟩,⟨(.ofNat (nat_lit 10890178240172)),(.ofNat (nat_lit 10890178272184)),true⟩,⟨(.ofNat (nat_lit 17475077900154)),(.ofNat (nat_lit 17475077932166)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 855593743360119)),(.ofNat (nat_lit 855593744122214)),true⟩,⟨(.ofNat (nat_lit 294587241615859)),(.ofNat (nat_lit 294587241890042)),true⟩,⟨(.ofNat (nat_lit 71212778261254)),(.ofNat (nat_lit 71212778351077)),true⟩,⟨(.ofNat (nat_lit 110122814675376)),(.ofNat (nat_lit 110122814796658)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 117931819185855819058)),(.ofNat (nat_lit 117931819185855821779)),true⟩⟩

theorem page158 : Span 1580 1590 list158 total158 :=
  ⟨.link (by decide +kernel) Page158.sums1580 <|
    .link (by decide +kernel) Page158.sums1581 <|
    .link (by decide +kernel) Page158.sums1582 <|
    .link (by decide +kernel) Page158.sums1583 <|
    .link (by decide +kernel) Page158.sums1584 <|
    .link (by decide +kernel) Page158.sums1585 <|
    .link (by decide +kernel) Page158.sums1586 <|
    .link (by decide +kernel) Page158.sums1587 <|
    .link (by decide +kernel) Page158.sums1588 <|
    .link (by decide +kernel) Page158.sums1589 <| .nil 1590,
    by decide +kernel⟩

noncomputable def list162 : List Wide := [Page162.cells1620,Page162.cells1621,Page162.cells1622,Page162.cells1623,Page162.cells1624,Page162.cells1625,Page162.cells1626,Page162.cells1627,Page162.cells1628,Page162.cells1629]

noncomputable def total162 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 468017868810)),(.ofNat (nat_lit 468017900821)),true⟩,⟨(.ofNat (nat_lit 1111171361576)),(.ofNat (nat_lit 1111171393588)),true⟩,⟨(.ofNat (nat_lit 3848998992239117)),(.ofNat (nat_lit 3848998992271132)),true⟩,⟨(.ofNat (nat_lit 1376319022151420)),(.ofNat (nat_lit 1376319022183431)),true⟩,⟨(.ofNat (nat_lit 300235859468901)),(.ofNat (nat_lit 300235859500911)),true⟩,⟨(.ofNat (nat_lit 515287507744802)),(.ofNat (nat_lit 515287507776813)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 44170369559961986)),(.ofNat (nat_lit 44170369592528150)),true⟩,⟨(.ofNat (nat_lit 15800259536435331)),(.ofNat (nat_lit 15800259549485367)),true⟩,⟨(.ofNat (nat_lit 3445616196715264)),(.ofNat (nat_lit 3445616199874883)),true⟩,⟨(.ofNat (nat_lit 5826216977031175)),(.ofNat (nat_lit 5826216982082701)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 320257485951)),(.ofNat (nat_lit 320257517965)),true⟩,⟨(.ofNat (nat_lit 658345627122)),(.ofNat (nat_lit 658345659134)),true⟩,⟨(.ofNat (nat_lit 397262760841918)),(.ofNat (nat_lit 397262760873929)),true⟩,⟨(.ofNat (nat_lit 139443311046382)),(.ofNat (nat_lit 139443311078395)),true⟩,⟨(.ofNat (nat_lit 32890219344019)),(.ofNat (nat_lit 32890219376031)),true⟩,⟨(.ofNat (nat_lit 50720539099356)),(.ofNat (nat_lit 50720539131370)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3498698463811713)),(.ofNat (nat_lit 3498698467621144)),true⟩,⟨(.ofNat (nat_lit 1129869785017172)),(.ofNat (nat_lit 1129869786213023)),true⟩,⟨(.ofNat (nat_lit 247431812891678)),(.ofNat (nat_lit 247431813169712)),true⟩,⟨(.ofNat (nat_lit 374849418741325)),(.ofNat (nat_lit 374849419143693)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 120367014657786125190)),(.ofNat (nat_lit 120367014657786127911)),true⟩⟩

theorem page162 : Span 1620 1630 list162 total162 :=
  ⟨.link (by decide +kernel) Page162.sums1620 <|
    .link (by decide +kernel) Page162.sums1621 <|
    .link (by decide +kernel) Page162.sums1622 <|
    .link (by decide +kernel) Page162.sums1623 <|
    .link (by decide +kernel) Page162.sums1624 <|
    .link (by decide +kernel) Page162.sums1625 <|
    .link (by decide +kernel) Page162.sums1626 <|
    .link (by decide +kernel) Page162.sums1627 <|
    .link (by decide +kernel) Page162.sums1628 <|
    .link (by decide +kernel) Page162.sums1629 <| .nil 1630,
    by decide +kernel⟩

noncomputable def list166 : List Wide := [Page166.cells1660,Page166.cells1661,Page166.cells1662,Page166.cells1663,Page166.cells1664,Page166.cells1665,Page166.cells1666,Page166.cells1667,Page166.cells1668,Page166.cells1669]

noncomputable def total166 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 266308808979)),(.ofNat (nat_lit 266308840992)),true⟩,⟨(.ofNat (nat_lit 622825391584)),(.ofNat (nat_lit 622825423594)),true⟩,⟨(.ofNat (nat_lit 1457512380415414)),(.ofNat (nat_lit 1457512380447424)),true⟩,⟨(.ofNat (nat_lit 520434530138344)),(.ofNat (nat_lit 520434530170355)),true⟩,⟨(.ofNat (nat_lit 114261704486592)),(.ofNat (nat_lit 114261704518606)),true⟩,⟨(.ofNat (nat_lit 195353408656192)),(.ofNat (nat_lit 195353408688205)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 14369927932398319)),(.ofNat (nat_lit 14369927942346119)),true⟩,⟨(.ofNat (nat_lit 5162854804621150)),(.ofNat (nat_lit 5162854808736899)),true⟩,⟨(.ofNat (nat_lit 1134229132065045)),(.ofNat (nat_lit 1134229133101145)),true⟩,⟨(.ofNat (nat_lit 1914705526731293)),(.ofNat (nat_lit 1914705528361459)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 130430784588)),(.ofNat (nat_lit 130430816601)),true⟩,⟨(.ofNat (nat_lit 268474565809)),(.ofNat (nat_lit 268474597821)),true⟩,⟨(.ofNat (nat_lit 121250814709865)),(.ofNat (nat_lit 121250814741875)),true⟩,⟨(.ofNat (nat_lit 41120229956345)),(.ofNat (nat_lit 41120229988356)),true⟩,⟨(.ofNat (nat_lit 10215900746116)),(.ofNat (nat_lit 10215900778130)),true⟩,⟨(.ofNat (nat_lit 15353707626540)),(.ofNat (nat_lit 15353707658552)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 981835124420298)),(.ofNat (nat_lit 981835125417827)),true⟩,⟨(.ofNat (nat_lit 305488236489224)),(.ofNat (nat_lit 305488236804928)),true⟩,⟨(.ofNat (nat_lit 70458974522405)),(.ofNat (nat_lit 70458974617262)),true⟩,⟨(.ofNat (nat_lit 103033276107471)),(.ofNat (nat_lit 103033276230804)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 114029192671110529700)),(.ofNat (nat_lit 114029192671110532420)),true⟩⟩

theorem page166 : Span 1660 1670 list166 total166 :=
  ⟨.link (by decide +kernel) Page166.sums1660 <|
    .link (by decide +kernel) Page166.sums1661 <|
    .link (by decide +kernel) Page166.sums1662 <|
    .link (by decide +kernel) Page166.sums1663 <|
    .link (by decide +kernel) Page166.sums1664 <|
    .link (by decide +kernel) Page166.sums1665 <|
    .link (by decide +kernel) Page166.sums1666 <|
    .link (by decide +kernel) Page166.sums1667 <|
    .link (by decide +kernel) Page166.sums1668 <|
    .link (by decide +kernel) Page166.sums1669 <| .nil 1670,
    by decide +kernel⟩

noncomputable def list170 : List Wide := [Page170.cells1700,Page170.cells1701,Page170.cells1702,Page170.cells1703,Page170.cells1704,Page170.cells1705,Page170.cells1706,Page170.cells1707,Page170.cells1708,Page170.cells1709]

noncomputable def total170 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 293318600359)),(.ofNat (nat_lit 293318632370)),true⟩,⟨(.ofNat (nat_lit 689265089765)),(.ofNat (nat_lit 689265121776)),true⟩,⟨(.ofNat (nat_lit 2020858302554829)),(.ofNat (nat_lit 2020858302586843)),true⟩,⟨(.ofNat (nat_lit 718831970223033)),(.ofNat (nat_lit 718831970255044)),true⟩,⟨(.ofNat (nat_lit 157177330710987)),(.ofNat (nat_lit 157177330742997)),true⟩,⟨(.ofNat (nat_lit 267641565050876)),(.ofNat (nat_lit 267641565082886)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22869189100667733)),(.ofNat (nat_lit 22869189117716795)),true⟩,⟨(.ofNat (nat_lit 8154696127803862)),(.ofNat (nat_lit 8154696134618275)),true⟩,⟨(.ofNat (nat_lit 1780354128185168)),(.ofNat (nat_lit 1780354129846976)),true⟩,⟨(.ofNat (nat_lit 2996628011963069)),(.ofNat (nat_lit 2996628014602301)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 117989065132)),(.ofNat (nat_lit 117989097143)),true⟩,⟨(.ofNat (nat_lit 243684361332)),(.ofNat (nat_lit 243684393343)),true⟩,⟨(.ofNat (nat_lit 153182475621768)),(.ofNat (nat_lit 153182475653781)),true⟩,⟨(.ofNat (nat_lit 49884325998332)),(.ofNat (nat_lit 49884326030343)),true⟩,⟨(.ofNat (nat_lit 12283462221244)),(.ofNat (nat_lit 12283462253255)),true⟩,⟨(.ofNat (nat_lit 17375531488966)),(.ofNat (nat_lit 17375531520978)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1397253056141391)),(.ofNat (nat_lit 1397253057742010)),true⟩,⟨(.ofNat (nat_lit 418318623000974)),(.ofNat (nat_lit 418318623478514)),true⟩,⟨(.ofNat (nat_lit 94820039948373)),(.ofNat (nat_lit 94820040076773)),true⟩,⟨(.ofNat (nat_lit 131571964117058)),(.ofNat (nat_lit 131571964282132)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 108026408658536436491)),(.ofNat (nat_lit 108026408658536439212)),true⟩⟩

theorem page170 : Span 1700 1710 list170 total170 :=
  ⟨.link (by decide +kernel) Page170.sums1700 <|
    .link (by decide +kernel) Page170.sums1701 <|
    .link (by decide +kernel) Page170.sums1702 <|
    .link (by decide +kernel) Page170.sums1703 <|
    .link (by decide +kernel) Page170.sums1704 <|
    .link (by decide +kernel) Page170.sums1705 <|
    .link (by decide +kernel) Page170.sums1706 <|
    .link (by decide +kernel) Page170.sums1707 <|
    .link (by decide +kernel) Page170.sums1708 <|
    .link (by decide +kernel) Page170.sums1709 <| .nil 1710,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

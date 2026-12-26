module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part000
public import Growth1324.Lower.Data.Facts.Slope.Part004
public import Growth1324.Lower.Data.Facts.Slope.Part008
public import Growth1324.Lower.Data.Facts.Slope.Part012
public import Growth1324.Lower.Data.Facts.Slope.Part016
public import Growth1324.Lower.Data.Facts.Slope.Part020
public import Growth1324.Lower.Data.Facts.Slope.Part024
public import Growth1324.Lower.Data.Facts.Slope.Part028
public import Growth1324.Lower.Data.Facts.Slope.Part032
public import Growth1324.Lower.Data.Facts.Slope.Part036
public import Growth1324.Lower.Data.Facts.Slope.Part040
public import Growth1324.Lower.Data.Facts.Slope.Part044
public import Growth1324.Lower.Data.Facts.Slope.Part048
public import Growth1324.Lower.Data.Facts.Slope.Part052
public import Growth1324.Lower.Data.Facts.Slope.Part056
public import Growth1324.Lower.Data.Facts.Slope.Part060
public import Growth1324.Lower.Data.Facts.Slope.Part064
public import Growth1324.Lower.Data.Facts.Slope.Part068
public import Growth1324.Lower.Data.Facts.Slope.Part072
public import Growth1324.Lower.Data.Facts.Slope.Part076
public import Growth1324.Lower.Data.Facts.Slope.Part080
public import Growth1324.Lower.Data.Facts.Slope.Part084
public import Growth1324.Lower.Data.Facts.Slope.Part088
public import Growth1324.Lower.Data.Facts.Slope.Part092
public import Growth1324.Lower.Data.Facts.Slope.Part096
public import Growth1324.Lower.Data.Facts.Slope.Part100
public import Growth1324.Lower.Data.Facts.Slope.Part104
public import Growth1324.Lower.Data.Facts.Slope.Part108
public import Growth1324.Lower.Data.Facts.Slope.Part112
public import Growth1324.Lower.Data.Facts.Slope.Part116
public import Growth1324.Lower.Data.Facts.Slope.Part120
public import Growth1324.Lower.Data.Facts.Slope.Part124
public import Growth1324.Lower.Data.Facts.Slope.Part128
public import Growth1324.Lower.Data.Facts.Slope.Part132
public import Growth1324.Lower.Data.Facts.Slope.Part136
public import Growth1324.Lower.Data.Facts.Slope.Part140
public import Growth1324.Lower.Data.Facts.Slope.Part144
public import Growth1324.Lower.Data.Facts.Slope.Part148
public import Growth1324.Lower.Data.Facts.Slope.Part152
public import Growth1324.Lower.Data.Facts.Slope.Part156
public import Growth1324.Lower.Data.Facts.Slope.Part160
public import Growth1324.Lower.Data.Facts.Slope.Part164
public import Growth1324.Lower.Data.Facts.Slope.Part168

/-! # Spans of 43 pages, 0 to 168

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list000 : List Wide := [Page000.cells0,Page000.cells1,Page000.cells2,Page000.cells3,Page000.cells4,Page000.cells5,Page000.cells6,Page000.cells7,Page000.cells8,Page000.cells9]

noncomputable def total000 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 494097276485507821)),(.ofNat (nat_lit 494097276485539517)),true⟩,⟨(.ofNat (nat_lit 312780720562248442)),(.ofNat (nat_lit 312780720562280141)),true⟩,⟨(.ofNat (nat_lit 10898667771016346685)),(.ofNat (nat_lit 10898667771016378380)),true⟩,⟨(.ofNat (nat_lit 3937786942977363519)),(.ofNat (nat_lit 3937786942977395215)),true⟩,⟨(.ofNat (nat_lit 843477703080994416)),(.ofNat (nat_lit 843477703081026109)),true⟩,⟨(.ofNat (nat_lit 1443939525814816080)),(.ofNat (nat_lit 1443939525814847774)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.ofNat (nat_lit 30884099466370916403)),(.ofNat (nat_lit 30884099493586100985)),true⟩,⟨(.ofNat (nat_lit 11935221717467503602)),(.ofNat (nat_lit 11935221731763795655)),true⟩,⟨(.ofNat (nat_lit 2690175300783644341)),(.ofNat (nat_lit 2690175304890483057)),true⟩,⟨(.ofNat (nat_lit 4593685352455521795)),(.ofNat (nat_lit 4593685358742887868)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 23555210697750314)),(.ofNat (nat_lit 23555210697782006)),true⟩,⟨(.ofNat (nat_lit 18694647599240732)),(.ofNat (nat_lit 18694647599272423)),true⟩,⟨(.ofNat (nat_lit 357790977703815729)),(.ofNat (nat_lit 357790977703847420)),true⟩,⟨(.ofNat (nat_lit 137443538279707713)),(.ofNat (nat_lit 137443538279739404)),true⟩,⟨(.ofNat (nat_lit 32787102144206332)),(.ofNat (nat_lit 32787102144238026)),true⟩,⟨(.ofNat (nat_lit 50990394682779268)),(.ofNat (nat_lit 50990394682810959)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.negSucc (nat_lit 15849)),(.ofNat (nat_lit 15850)),true⟩,⟨(.ofNat (nat_lit 1658946354824451393)),(.ofNat (nat_lit 1658946356050779971)),true⟩,⟨(.ofNat (nat_lit 539928029549428704)),(.ofNat (nat_lit 539928029964569502)),true⟩,⟨(.ofNat (nat_lit 114406864613558329)),(.ofNat (nat_lit 114406864721215172)),true⟩,⟨(.ofNat (nat_lit 175626294826250794)),(.ofNat (nat_lit 175626294986511435)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 504178453420968955451)),(.ofNat (nat_lit 504178453420968958144)),true⟩⟩

theorem page000 : Span 0 10 list000 total000 :=
  ⟨.link (by decide +kernel) Page000.sums0 <|
    .link (by decide +kernel) Page000.sums1 <|
    .link (by decide +kernel) Page000.sums2 <|
    .link (by decide +kernel) Page000.sums3 <|
    .link (by decide +kernel) Page000.sums4 <|
    .link (by decide +kernel) Page000.sums5 <|
    .link (by decide +kernel) Page000.sums6 <|
    .link (by decide +kernel) Page000.sums7 <|
    .link (by decide +kernel) Page000.sums8 <|
    .link (by decide +kernel) Page000.sums9 <| .nil 10,
    by decide +kernel⟩

noncomputable def list004 : List Wide := [Page004.cells40,Page004.cells41,Page004.cells42,Page004.cells43,Page004.cells44,Page004.cells45,Page004.cells46,Page004.cells47,Page004.cells48,Page004.cells49]

noncomputable def total004 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 253215114701190)),(.ofNat (nat_lit 253215114733207)),true⟩,⟨(.ofNat (nat_lit 425465814015801)),(.ofNat (nat_lit 425465814047820)),true⟩,⟨(.ofNat (nat_lit 105654686437902655)),(.ofNat (nat_lit 105654686437934670)),true⟩,⟨(.ofNat (nat_lit 39593410726443372)),(.ofNat (nat_lit 39593410726475388)),true⟩,⟨(.ofNat (nat_lit 8751746315180076)),(.ofNat (nat_lit 8751746315212091)),true⟩,⟨(.ofNat (nat_lit 15561417648934575)),(.ofNat (nat_lit 15561417648966590)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 666877125536669317)),(.ofNat (nat_lit 666877125959679476)),true⟩,⟨(.ofNat (nat_lit 251743157181528984)),(.ofNat (nat_lit 251743157376099898)),true⟩,⟨(.ofNat (nat_lit 55944808120032479)),(.ofNat (nat_lit 55944808170286800)),true⟩,⟨(.ofNat (nat_lit 96930818079812053)),(.ofNat (nat_lit 96930818159981931)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 101321250827562)),(.ofNat (nat_lit 101321250859576)),true⟩,⟨(.ofNat (nat_lit 153840466798078)),(.ofNat (nat_lit 153840466830091)),true⟩,⟨(.ofNat (nat_lit 10264974731007325)),(.ofNat (nat_lit 10264974731039335)),true⟩,⟨(.ofNat (nat_lit 4581436453886408)),(.ofNat (nat_lit 4581436453918420)),true⟩,⟨(.ofNat (nat_lit 978084671329166)),(.ofNat (nat_lit 978084671361182)),true⟩,⟨(.ofNat (nat_lit 1909142501141018)),(.ofNat (nat_lit 1909142501173030)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 63331179430466195)),(.ofNat (nat_lit 63331179470455138)),true⟩,⟨(.ofNat (nat_lit 25567057120033932)),(.ofNat (nat_lit 25567057136140679)),true⟩,⟨(.ofNat (nat_lit 5007138924491383)),(.ofNat (nat_lit 5007138927642759)),true⟩,⟨(.ofNat (nat_lit 9477095749142213)),(.ofNat (nat_lit 9477095755136334)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 457827408215417670279)),(.ofNat (nat_lit 457827408215417673000)),true⟩⟩

theorem page004 : Span 40 50 list004 total004 :=
  ⟨.link (by decide +kernel) Page004.sums40 <|
    .link (by decide +kernel) Page004.sums41 <|
    .link (by decide +kernel) Page004.sums42 <|
    .link (by decide +kernel) Page004.sums43 <|
    .link (by decide +kernel) Page004.sums44 <|
    .link (by decide +kernel) Page004.sums45 <|
    .link (by decide +kernel) Page004.sums46 <|
    .link (by decide +kernel) Page004.sums47 <|
    .link (by decide +kernel) Page004.sums48 <|
    .link (by decide +kernel) Page004.sums49 <| .nil 50,
    by decide +kernel⟩

noncomputable def list008 : List Wide := [Page008.cells80,Page008.cells81,Page008.cells82,Page008.cells83,Page008.cells84,Page008.cells85,Page008.cells86,Page008.cells87,Page008.cells88,Page008.cells89]

noncomputable def total008 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 26454685895251)),(.ofNat (nat_lit 26454685927265)),true⟩,⟨(.ofNat (nat_lit 48246364961516)),(.ofNat (nat_lit 48246364993531)),true⟩,⟨(.ofNat (nat_lit 9615537458497502)),(.ofNat (nat_lit 9615537458529517)),true⟩,⟨(.ofNat (nat_lit 3808266084752508)),(.ofNat (nat_lit 3808266084784522)),true⟩,⟨(.ofNat (nat_lit 790658347609838)),(.ofNat (nat_lit 790658347641851)),true⟩,⟨(.ofNat (nat_lit 1589303772945987)),(.ofNat (nat_lit 1589303772978000)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 52278505154075786)),(.ofNat (nat_lit 52278505183589256)),true⟩,⟨(.ofNat (nat_lit 20898490399174801)),(.ofNat (nat_lit 20898490413887307)),true⟩,⟨(.ofNat (nat_lit 4443121683867790)),(.ofNat (nat_lit 4443121687737745)),true⟩,⟨(.ofNat (nat_lit 8507377075495367)),(.ofNat (nat_lit 8507377081853819)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6208911388615)),(.ofNat (nat_lit 6208911420626)),true⟩,⟨(.ofNat (nat_lit 10519070091882)),(.ofNat (nat_lit 10519070123893)),true⟩,⟨(.ofNat (nat_lit 613324336332472)),(.ofNat (nat_lit 613324336364483)),true⟩,⟨(.ofNat (nat_lit 327403348087285)),(.ofNat (nat_lit 327403348119297)),true⟩,⟨(.ofNat (nat_lit 57783764621810)),(.ofNat (nat_lit 57783764653821)),true⟩,⟨(.ofNat (nat_lit 158200590537841)),(.ofNat (nat_lit 158200590569853)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3508942409246832)),(.ofNat (nat_lit 3508942410567093)),true⟩,⟨(.ofNat (nat_lit 1715432707145966)),(.ofNat (nat_lit 1715432707846851)),true⟩,⟨(.ofNat (nat_lit 286804973072659)),(.ofNat (nat_lit 286804973220295)),true⟩,⟨(.ofNat (nat_lit 756748578318871)),(.ofNat (nat_lit 756748578662673)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 398609288277003878881)),(.ofNat (nat_lit 398609288277003881601)),true⟩⟩

theorem page008 : Span 80 90 list008 total008 :=
  ⟨.link (by decide +kernel) Page008.sums80 <|
    .link (by decide +kernel) Page008.sums81 <|
    .link (by decide +kernel) Page008.sums82 <|
    .link (by decide +kernel) Page008.sums83 <|
    .link (by decide +kernel) Page008.sums84 <|
    .link (by decide +kernel) Page008.sums85 <|
    .link (by decide +kernel) Page008.sums86 <|
    .link (by decide +kernel) Page008.sums87 <|
    .link (by decide +kernel) Page008.sums88 <|
    .link (by decide +kernel) Page008.sums89 <| .nil 90,
    by decide +kernel⟩

noncomputable def list012 : List Wide := [Page012.cells120,Page012.cells121,Page012.cells122,Page012.cells123,Page012.cells124,Page012.cells125,Page012.cells126,Page012.cells127,Page012.cells128,Page012.cells129]

noncomputable def total012 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 21573175205634)),(.ofNat (nat_lit 21573175237647)),true⟩,⟨(.ofNat (nat_lit 38973549578592)),(.ofNat (nat_lit 38973549610607)),true⟩,⟨(.ofNat (nat_lit 7675417109492979)),(.ofNat (nat_lit 7675417109524992)),true⟩,⟨(.ofNat (nat_lit 2895441137021277)),(.ofNat (nat_lit 2895441137053293)),true⟩,⟨(.ofNat (nat_lit 655186958387000)),(.ofNat (nat_lit 655186958419016)),true⟩,⟨(.ofNat (nat_lit 1175611708785046)),(.ofNat (nat_lit 1175611708817058)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 37002368613960993)),(.ofNat (nat_lit 37002368634254753)),true⟩,⟨(.ofNat (nat_lit 14303160817647647)),(.ofNat (nat_lit 14303160827964442)),true⟩,⟨(.ofNat (nat_lit 3296829304264583)),(.ofNat (nat_lit 3296829307115110)),true⟩,⟨(.ofNat (nat_lit 5735548967142020)),(.ofNat (nat_lit 5735548971627234)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1968137039943)),(.ofNat (nat_lit 1968137071953)),true⟩,⟨(.ofNat (nat_lit 3333585697301)),(.ofNat (nat_lit 3333585729311)),true⟩,⟨(.ofNat (nat_lit 209768418191596)),(.ofNat (nat_lit 209768418223607)),true⟩,⟨(.ofNat (nat_lit 99930632993552)),(.ofNat (nat_lit 99930633025564)),true⟩,⟨(.ofNat (nat_lit 23162318706505)),(.ofNat (nat_lit 23162318738515)),true⟩,⟨(.ofNat (nat_lit 47712163869364)),(.ofNat (nat_lit 47712163901374)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1178670065122382)),(.ofNat (nat_lit 1178670065569555)),true⟩,⟨(.ofNat (nat_lit 514588208870116)),(.ofNat (nat_lit 514588209097550)),true⟩,⟨(.ofNat (nat_lit 115112171984841)),(.ofNat (nat_lit 115112172062083)),true⟩,⟨(.ofNat (nat_lit 224013661078360)),(.ofNat (nat_lit 224013661201905)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 447641475131732518007)),(.ofNat (nat_lit 447641475131732520727)),true⟩⟩

theorem page012 : Span 120 130 list012 total012 :=
  ⟨.link (by decide +kernel) Page012.sums120 <|
    .link (by decide +kernel) Page012.sums121 <|
    .link (by decide +kernel) Page012.sums122 <|
    .link (by decide +kernel) Page012.sums123 <|
    .link (by decide +kernel) Page012.sums124 <|
    .link (by decide +kernel) Page012.sums125 <|
    .link (by decide +kernel) Page012.sums126 <|
    .link (by decide +kernel) Page012.sums127 <|
    .link (by decide +kernel) Page012.sums128 <|
    .link (by decide +kernel) Page012.sums129 <| .nil 130,
    by decide +kernel⟩

noncomputable def list016 : List Wide := [Page016.cells160,Page016.cells161,Page016.cells162,Page016.cells163,Page016.cells164,Page016.cells165,Page016.cells166,Page016.cells167,Page016.cells168,Page016.cells169]

noncomputable def total016 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16948661789141)),(.ofNat (nat_lit 16948661821153)),true⟩,⟨(.ofNat (nat_lit 32586341802768)),(.ofNat (nat_lit 32586341834783)),true⟩,⟨(.ofNat (nat_lit 19877947289073149)),(.ofNat (nat_lit 19877947289105161)),true⟩,⟨(.ofNat (nat_lit 7320726216786866)),(.ofNat (nat_lit 7320726216818879)),true⟩,⟨(.ofNat (nat_lit 1581797700467586)),(.ofNat (nat_lit 1581797700499598)),true⟩,⟨(.ofNat (nat_lit 2823529541084573)),(.ofNat (nat_lit 2823529541116585)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 165912557579764175)),(.ofNat (nat_lit 165912557693453570)),true⟩,⟨(.ofNat (nat_lit 61108168505913938)),(.ofNat (nat_lit 61108168554677359)),true⟩,⟨(.ofNat (nat_lit 13278771859583465)),(.ofNat (nat_lit 13278771871661376)),true⟩,⟨(.ofNat (nat_lit 23043426067860987)),(.ofNat (nat_lit 23043426087302153)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12854624168411)),(.ofNat (nat_lit 12854624200424)),true⟩,⟨(.ofNat (nat_lit 21801673332507)),(.ofNat (nat_lit 21801673364521)),true⟩,⟨(.ofNat (nat_lit 2680457300724911)),(.ofNat (nat_lit 2680457300756924)),true⟩,⟨(.ofNat (nat_lit 1113336909608101)),(.ofNat (nat_lit 1113336909640114)),true⟩,⟨(.ofNat (nat_lit 235217362772684)),(.ofNat (nat_lit 235217362804697)),true⟩,⟨(.ofNat (nat_lit 440472931817563)),(.ofNat (nat_lit 440472931849576)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18632630669402313)),(.ofNat (nat_lit 18632630684069322)),true⟩,⟨(.ofNat (nat_lit 7086648772748916)),(.ofNat (nat_lit 7086648778267141)),true⟩,⟨(.ofNat (nat_lit 1349341205837544)),(.ofNat (nat_lit 1349341206885672)),true⟩,⟨(.ofNat (nat_lit 2490939291702125)),(.ofNat (nat_lit 2490939293627613)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 199107204330658353012)),(.ofNat (nat_lit 199107204330658355732)),true⟩⟩

theorem page016 : Span 160 170 list016 total016 :=
  ⟨.link (by decide +kernel) Page016.sums160 <|
    .link (by decide +kernel) Page016.sums161 <|
    .link (by decide +kernel) Page016.sums162 <|
    .link (by decide +kernel) Page016.sums163 <|
    .link (by decide +kernel) Page016.sums164 <|
    .link (by decide +kernel) Page016.sums165 <|
    .link (by decide +kernel) Page016.sums166 <|
    .link (by decide +kernel) Page016.sums167 <|
    .link (by decide +kernel) Page016.sums168 <|
    .link (by decide +kernel) Page016.sums169 <| .nil 170,
    by decide +kernel⟩

noncomputable def list020 : List Wide := [Page020.cells200,Page020.cells201,Page020.cells202,Page020.cells203,Page020.cells204,Page020.cells205,Page020.cells206,Page020.cells207,Page020.cells208,Page020.cells209]

noncomputable def total020 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19302187329435)),(.ofNat (nat_lit 19302187361448)),true⟩,⟨(.ofNat (nat_lit 38598563140550)),(.ofNat (nat_lit 38598563172563)),true⟩,⟨(.ofNat (nat_lit 47024261468452052)),(.ofNat (nat_lit 47024261468484065)),true⟩,⟨(.ofNat (nat_lit 16851999832841505)),(.ofNat (nat_lit 16851999832873517)),true⟩,⟨(.ofNat (nat_lit 3700513226753615)),(.ofNat (nat_lit 3700513226785628)),true⟩,⟨(.ofNat (nat_lit 6318265263888866)),(.ofNat (nat_lit 6318265263920877)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 467950076552180827)),(.ofNat (nat_lit 467950076895414226)),true⟩,⟨(.ofNat (nat_lit 167914316290920258)),(.ofNat (nat_lit 167914316430391987)),true⟩,⟨(.ofNat (nat_lit 36769871671298338)),(.ofNat (nat_lit 36769871705275001)),true⟩,⟨(.ofNat (nat_lit 61962119860157350)),(.ofNat (nat_lit 61962119914239154)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17589461062626)),(.ofNat (nat_lit 17589461094640)),true⟩,⟨(.ofNat (nat_lit 29862327597368)),(.ofNat (nat_lit 29862327629380)),true⟩,⟨(.ofNat (nat_lit 6645075999397961)),(.ofNat (nat_lit 6645075999429975)),true⟩,⟨(.ofNat (nat_lit 2181418565956541)),(.ofNat (nat_lit 2181418565988554)),true⟩,⟨(.ofNat (nat_lit 549728469120680)),(.ofNat (nat_lit 549728469152692)),true⟩,⟨(.ofNat (nat_lit 755198384932374)),(.ofNat (nat_lit 755198384964388)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 51614663941123111)),(.ofNat (nat_lit 51614663994136561)),true⟩,⟨(.ofNat (nat_lit 15218261558582565)),(.ofNat (nat_lit 15218261573342836)),true⟩,⟨(.ofNat (nat_lit 3436031198247545)),(.ofNat (nat_lit 3436031201447156)),true⟩,⟨(.ofNat (nat_lit 4629738699952674)),(.ofNat (nat_lit 4629738704237832)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 222592224186978220010)),(.ofNat (nat_lit 222592224186978222731)),true⟩⟩

theorem page020 : Span 200 210 list020 total020 :=
  ⟨.link (by decide +kernel) Page020.sums200 <|
    .link (by decide +kernel) Page020.sums201 <|
    .link (by decide +kernel) Page020.sums202 <|
    .link (by decide +kernel) Page020.sums203 <|
    .link (by decide +kernel) Page020.sums204 <|
    .link (by decide +kernel) Page020.sums205 <|
    .link (by decide +kernel) Page020.sums206 <|
    .link (by decide +kernel) Page020.sums207 <|
    .link (by decide +kernel) Page020.sums208 <|
    .link (by decide +kernel) Page020.sums209 <| .nil 210,
    by decide +kernel⟩

noncomputable def list024 : List Wide := [Page024.cells240,Page024.cells241,Page024.cells242,Page024.cells243,Page024.cells244,Page024.cells245,Page024.cells246,Page024.cells247,Page024.cells248,Page024.cells249]

noncomputable def total024 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1569677438835)),(.ofNat (nat_lit 1569677470848)),true⟩,⟨(.ofNat (nat_lit 3142216738952)),(.ofNat (nat_lit 3142216770963)),true⟩,⟨(.ofNat (nat_lit 882892597238160)),(.ofNat (nat_lit 882892597270172)),true⟩,⟨(.ofNat (nat_lit 343410673972397)),(.ofNat (nat_lit 343410674004410)),true⟩,⟨(.ofNat (nat_lit 73265257428576)),(.ofNat (nat_lit 73265257460587)),true⟩,⟨(.ofNat (nat_lit 143533394730088)),(.ofNat (nat_lit 143533394762099)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5274311384878087)),(.ofNat (nat_lit 5274311387860475)),true⟩,⟨(.ofNat (nat_lit 2065882208922564)),(.ofNat (nat_lit 2065882210387170)),true⟩,⟨(.ofNat (nat_lit 448362208794863)),(.ofNat (nat_lit 448362209199613)),true⟩,⟨(.ofNat (nat_lit 838791724614096)),(.ofNat (nat_lit 838791725259362)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 285191543412)),(.ofNat (nat_lit 285191575423)),true⟩,⟨(.ofNat (nat_lit 535363187020)),(.ofNat (nat_lit 535363219031)),true⟩,⟨(.ofNat (nat_lit 48207860465091)),(.ofNat (nat_lit 48207860497102)),true⟩,⟨(.ofNat (nat_lit 26055567379714)),(.ofNat (nat_lit 26055567411725)),true⟩,⟨(.ofNat (nat_lit 4421076351246)),(.ofNat (nat_lit 4421076383256)),true⟩,⟨(.ofNat (nat_lit 12916747807059)),(.ofNat (nat_lit 12916747839070)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 307207269571514)),(.ofNat (nat_lit 307207269723426)),true⟩,⟨(.ofNat (nat_lit 153937743423421)),(.ofNat (nat_lit 153937743519050)),true⟩,⟨(.ofNat (nat_lit 24656834669156)),(.ofNat (nat_lit 24656834711389)),true⟩,⟨(.ofNat (nat_lit 70305236259314)),(.ofNat (nat_lit 70305236321536)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 216325517274432895092)),(.ofNat (nat_lit 216325517274432897812)),true⟩⟩

theorem page024 : Span 240 250 list024 total024 :=
  ⟨.link (by decide +kernel) Page024.sums240 <|
    .link (by decide +kernel) Page024.sums241 <|
    .link (by decide +kernel) Page024.sums242 <|
    .link (by decide +kernel) Page024.sums243 <|
    .link (by decide +kernel) Page024.sums244 <|
    .link (by decide +kernel) Page024.sums245 <|
    .link (by decide +kernel) Page024.sums246 <|
    .link (by decide +kernel) Page024.sums247 <|
    .link (by decide +kernel) Page024.sums248 <|
    .link (by decide +kernel) Page024.sums249 <| .nil 250,
    by decide +kernel⟩

noncomputable def list028 : List Wide := [Page028.cells280,Page028.cells281,Page028.cells282,Page028.cells283,Page028.cells284,Page028.cells285,Page028.cells286,Page028.cells287,Page028.cells288,Page028.cells289]

noncomputable def total028 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3856007584846)),(.ofNat (nat_lit 3856007616859)),true⟩,⟨(.ofNat (nat_lit 7713826125356)),(.ofNat (nat_lit 7713826157369)),true⟩,⟨(.ofNat (nat_lit 2230427246440228)),(.ofNat (nat_lit 2230427246472242)),true⟩,⟨(.ofNat (nat_lit 880932790976808)),(.ofNat (nat_lit 880932791008822)),true⟩,⟨(.ofNat (nat_lit 183049149640280)),(.ofNat (nat_lit 183049149672293)),true⟩,⟨(.ofNat (nat_lit 367657050958325)),(.ofNat (nat_lit 367657050990340)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12873894084431874)),(.ofNat (nat_lit 12873894091503218)),true⟩,⟨(.ofNat (nat_lit 5125747662155700)),(.ofNat (nat_lit 5125747665666968)),true⟩,⟨(.ofNat (nat_lit 1090179685862345)),(.ofNat (nat_lit 1090179686802037)),true⟩,⟨(.ofNat (nat_lit 2086580136870245)),(.ofNat (nat_lit 2086580138397936)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 396753804369)),(.ofNat (nat_lit 396753836380)),true⟩,⟨(.ofNat (nat_lit 745113445474)),(.ofNat (nat_lit 745113477485)),true⟩,⟨(.ofNat (nat_lit 72687351616925)),(.ofNat (nat_lit 72687351648937)),true⟩,⟨(.ofNat (nat_lit 39134284367998)),(.ofNat (nat_lit 39134284400009)),true⟩,⟨(.ofNat (nat_lit 6987612117390)),(.ofNat (nat_lit 6987612149400)),true⟩,⟨(.ofNat (nat_lit 19146868636758)),(.ofNat (nat_lit 19146868668769)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 469324688384544)),(.ofNat (nat_lit 469324688597458)),true⟩,⟨(.ofNat (nat_lit 233872088699889)),(.ofNat (nat_lit 233872088827044)),true⟩,⟨(.ofNat (nat_lit 40006516499796)),(.ofNat (nat_lit 40006516548433)),true⟩,⟨(.ofNat (nat_lit 105579862582584)),(.ofNat (nat_lit 105579862659329)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 416433282734577802077)),(.ofNat (nat_lit 416433282734577804797)),true⟩⟩

theorem page028 : Span 280 290 list028 total028 :=
  ⟨.link (by decide +kernel) Page028.sums280 <|
    .link (by decide +kernel) Page028.sums281 <|
    .link (by decide +kernel) Page028.sums282 <|
    .link (by decide +kernel) Page028.sums283 <|
    .link (by decide +kernel) Page028.sums284 <|
    .link (by decide +kernel) Page028.sums285 <|
    .link (by decide +kernel) Page028.sums286 <|
    .link (by decide +kernel) Page028.sums287 <|
    .link (by decide +kernel) Page028.sums288 <|
    .link (by decide +kernel) Page028.sums289 <| .nil 290,
    by decide +kernel⟩

noncomputable def list032 : List Wide := [Page032.cells320,Page032.cells321,Page032.cells322,Page032.cells323,Page032.cells324,Page032.cells325,Page032.cells326,Page032.cells327,Page032.cells328,Page032.cells329]

noncomputable def total032 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2361878743441)),(.ofNat (nat_lit 2361878775454)),true⟩,⟨(.ofNat (nat_lit 4726621804180)),(.ofNat (nat_lit 4726621836193)),true⟩,⟨(.ofNat (nat_lit 1530915383168942)),(.ofNat (nat_lit 1530915383200954)),true⟩,⟨(.ofNat (nat_lit 583901742994042)),(.ofNat (nat_lit 583901743026053)),true⟩,⟨(.ofNat (nat_lit 129694176110971)),(.ofNat (nat_lit 129694176142984)),true⟩,⟨(.ofNat (nat_lit 238396431076212)),(.ofNat (nat_lit 238396431108226)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8869306532787372)),(.ofNat (nat_lit 8869306537643914)),true⟩,⟨(.ofNat (nat_lit 3426205207854946)),(.ofNat (nat_lit 3426205210243211)),true⟩,⟨(.ofNat (nat_lit 771890211506331)),(.ofNat (nat_lit 771890212166261)),true⟩,⟨(.ofNat (nat_lit 1370198546803700)),(.ofNat (nat_lit 1370198547841525)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 326831878423)),(.ofNat (nat_lit 326831910434)),true⟩,⟨(.ofNat (nat_lit 612950852276)),(.ofNat (nat_lit 612950884286)),true⟩,⟨(.ofNat (nat_lit 62808535935761)),(.ofNat (nat_lit 62808535967773)),true⟩,⟨(.ofNat (nat_lit 31101649790053)),(.ofNat (nat_lit 31101649822063)),true⟩,⟨(.ofNat (nat_lit 6732429932070)),(.ofNat (nat_lit 6732429964081)),true⟩,⟨(.ofNat (nat_lit 14943665809628)),(.ofNat (nat_lit 14943665841639)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 398615410995282)),(.ofNat (nat_lit 398615411178676)),true⟩,⟨(.ofNat (nat_lit 182785854779903)),(.ofNat (nat_lit 182785854885706)),true⟩,⟨(.ofNat (nat_lit 38093885557314)),(.ofNat (nat_lit 38093885604879)),true⟩,⟨(.ofNat (nat_lit 80793686119061)),(.ofNat (nat_lit 80793686185202)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 262875714933364415750)),(.ofNat (nat_lit 262875714933364418470)),true⟩⟩

theorem page032 : Span 320 330 list032 total032 :=
  ⟨.link (by decide +kernel) Page032.sums320 <|
    .link (by decide +kernel) Page032.sums321 <|
    .link (by decide +kernel) Page032.sums322 <|
    .link (by decide +kernel) Page032.sums323 <|
    .link (by decide +kernel) Page032.sums324 <|
    .link (by decide +kernel) Page032.sums325 <|
    .link (by decide +kernel) Page032.sums326 <|
    .link (by decide +kernel) Page032.sums327 <|
    .link (by decide +kernel) Page032.sums328 <|
    .link (by decide +kernel) Page032.sums329 <| .nil 330,
    by decide +kernel⟩

noncomputable def list036 : List Wide := [Page036.cells360,Page036.cells361,Page036.cells362,Page036.cells363,Page036.cells364,Page036.cells365,Page036.cells366,Page036.cells367,Page036.cells368,Page036.cells369]

noncomputable def total036 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4246187833358)),(.ofNat (nat_lit 4246187865372)),true⟩,⟨(.ofNat (nat_lit 8501617664337)),(.ofNat (nat_lit 8501617696353)),true⟩,⟨(.ofNat (nat_lit 2810650278821419)),(.ofNat (nat_lit 2810650278853434)),true⟩,⟨(.ofNat (nat_lit 1085172231435662)),(.ofNat (nat_lit 1085172231467678)),true⟩,⟨(.ofNat (nat_lit 233473070633586)),(.ofNat (nat_lit 233473070665598)),true⟩,⟨(.ofNat (nat_lit 442059663177828)),(.ofNat (nat_lit 442059663209845)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15943365633747194)),(.ofNat (nat_lit 15943365642366469)),true⟩,⟨(.ofNat (nat_lit 6245247593855518)),(.ofNat (nat_lit 6245247598133167)),true⟩,⟨(.ofNat (nat_lit 1367323540705327)),(.ofNat (nat_lit 1367323541862671)),true⟩,⟨(.ofNat (nat_lit 2499497266987625)),(.ofNat (nat_lit 2499497268835640)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 354760190071)),(.ofNat (nat_lit 354760222081)),true⟩,⟨(.ofNat (nat_lit 665932592333)),(.ofNat (nat_lit 665932624344)),true⟩,⟨(.ofNat (nat_lit 64352129245084)),(.ofNat (nat_lit 64352129277095)),true⟩,⟨(.ofNat (nat_lit 33185117485464)),(.ofNat (nat_lit 33185117517475)),true⟩,⟨(.ofNat (nat_lit 6597762415492)),(.ofNat (nat_lit 6597762447502)),true⟩,⟨(.ofNat (nat_lit 15972203530802)),(.ofNat (nat_lit 15972203562813)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 397028057838610)),(.ofNat (nat_lit 397028058012927)),true⟩,⟨(.ofNat (nat_lit 189606565805287)),(.ofNat (nat_lit 189606565909604)),true⟩,⟨(.ofNat (nat_lit 36150291061966)),(.ofNat (nat_lit 36150291108209)),true⟩,⟨(.ofNat (nat_lit 84094023775444)),(.ofNat (nat_lit 84094023841319)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 441758171475808185520)),(.ofNat (nat_lit 441758171475808188240)),true⟩⟩

theorem page036 : Span 360 370 list036 total036 :=
  ⟨.link (by decide +kernel) Page036.sums360 <|
    .link (by decide +kernel) Page036.sums361 <|
    .link (by decide +kernel) Page036.sums362 <|
    .link (by decide +kernel) Page036.sums363 <|
    .link (by decide +kernel) Page036.sums364 <|
    .link (by decide +kernel) Page036.sums365 <|
    .link (by decide +kernel) Page036.sums366 <|
    .link (by decide +kernel) Page036.sums367 <|
    .link (by decide +kernel) Page036.sums368 <|
    .link (by decide +kernel) Page036.sums369 <| .nil 370,
    by decide +kernel⟩

noncomputable def list040 : List Wide := [Page040.cells400,Page040.cells401,Page040.cells402,Page040.cells403,Page040.cells404,Page040.cells405,Page040.cells406,Page040.cells407,Page040.cells408,Page040.cells409]

noncomputable def total040 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2152269186143)),(.ofNat (nat_lit 2152269218157)),true⟩,⟨(.ofNat (nat_lit 4280595228757)),(.ofNat (nat_lit 4280595260770)),true⟩,⟨(.ofNat (nat_lit 1173441600904260)),(.ofNat (nat_lit 1173441600936275)),true⟩,⟨(.ofNat (nat_lit 441463120974673)),(.ofNat (nat_lit 441463121006686)),true⟩,⟨(.ofNat (nat_lit 99376174727783)),(.ofNat (nat_lit 99376174759797)),true⟩,⟨(.ofNat (nat_lit 180397345670882)),(.ofNat (nat_lit 180397345702893)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6038104670626516)),(.ofNat (nat_lit 6038104673845698)),true⟩,⟨(.ofNat (nat_lit 2323728086891154)),(.ofNat (nat_lit 2323728088528398)),true⟩,⟨(.ofNat (nat_lit 532630217176557)),(.ofNat (nat_lit 532630217646411)),true⟩,⟨(.ofNat (nat_lit 935831166854162)),(.ofNat (nat_lit 935831167580666)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 81876917157)),(.ofNat (nat_lit 81876949168)),true⟩,⟨(.ofNat (nat_lit 153921394453)),(.ofNat (nat_lit 153921426463)),true⟩,⟨(.ofNat (nat_lit 14705131321248)),(.ofNat (nat_lit 14705131353258)),true⟩,⟨(.ofNat (nat_lit 7082742212746)),(.ofNat (nat_lit 7082742244756)),true⟩,⟨(.ofNat (nat_lit 1603095309695)),(.ofNat (nat_lit 1603095341705)),true⟩,⟨(.ofNat (nat_lit 3487927608401)),(.ofNat (nat_lit 3487927640411)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 91065560470076)),(.ofNat (nat_lit 91065560535199)),true⟩,⟨(.ofNat (nat_lit 40531083117116)),(.ofNat (nat_lit 40531083164902)),true⟩,⟨(.ofNat (nat_lit 8906081537496)),(.ofNat (nat_lit 8906081573057)),true⟩,⟨(.ofNat (nat_lit 18362558958027)),(.ofNat (nat_lit 18362558997629)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 347219171280021904259)),(.ofNat (nat_lit 347219171280021906979)),true⟩⟩

theorem page040 : Span 400 410 list040 total040 :=
  ⟨.link (by decide +kernel) Page040.sums400 <|
    .link (by decide +kernel) Page040.sums401 <|
    .link (by decide +kernel) Page040.sums402 <|
    .link (by decide +kernel) Page040.sums403 <|
    .link (by decide +kernel) Page040.sums404 <|
    .link (by decide +kernel) Page040.sums405 <|
    .link (by decide +kernel) Page040.sums406 <|
    .link (by decide +kernel) Page040.sums407 <|
    .link (by decide +kernel) Page040.sums408 <|
    .link (by decide +kernel) Page040.sums409 <| .nil 410,
    by decide +kernel⟩

noncomputable def list044 : List Wide := [Page044.cells440,Page044.cells441,Page044.cells442,Page044.cells443,Page044.cells444,Page044.cells445,Page044.cells446,Page044.cells447,Page044.cells448,Page044.cells449]

noncomputable def total044 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 5630357664155)),(.ofNat (nat_lit 5630357696171)),true⟩,⟨(.ofNat (nat_lit 11326400915687)),(.ofNat (nat_lit 11326400947704)),true⟩,⟨(.ofNat (nat_lit 5050725448447093)),(.ofNat (nat_lit 5050725448479108)),true⟩,⟨(.ofNat (nat_lit 1873891879035267)),(.ofNat (nat_lit 1873891879067281)),true⟩,⟨(.ofNat (nat_lit 424491439069616)),(.ofNat (nat_lit 424491439101630)),true⟩,⟨(.ofNat (nat_lit 740213600002343)),(.ofNat (nat_lit 740213600034359)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 31012587051474591)),(.ofNat (nat_lit 31012587068728429)),true⟩,⟨(.ofNat (nat_lit 11695467462412905)),(.ofNat (nat_lit 11695467470629163)),true⟩,⟨(.ofNat (nat_lit 2671307623264210)),(.ofNat (nat_lit 2671307625476508)),true⟩,⟨(.ofNat (nat_lit 4558486097496793)),(.ofNat (nat_lit 4558486100963967)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 586538958992)),(.ofNat (nat_lit 586538991003)),true⟩,⟨(.ofNat (nat_lit 1099561021404)),(.ofNat (nat_lit 1099561053415)),true⟩,⟨(.ofNat (nat_lit 137997695719547)),(.ofNat (nat_lit 137997695751559)),true⟩,⟨(.ofNat (nat_lit 64490714175289)),(.ofNat (nat_lit 64490714207300)),true⟩,⟨(.ofNat (nat_lit 15449554627760)),(.ofNat (nat_lit 15449554659771)),true⟩,⟨(.ofNat (nat_lit 29814134000209)),(.ofNat (nat_lit 29814134032219)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 902838664342772)),(.ofNat (nat_lit 902838664724659)),true⟩,⟨(.ofNat (nat_lit 391827441150758)),(.ofNat (nat_lit 391827441343165)),true⟩,⟨(.ofNat (nat_lit 90629437340779)),(.ofNat (nat_lit 90629437410663)),true⟩,⟨(.ofNat (nat_lit 166803988196211)),(.ofNat (nat_lit 166803988299365)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 515001135910327290286)),(.ofNat (nat_lit 515001135910327293007)),true⟩⟩

theorem page044 : Span 440 450 list044 total044 :=
  ⟨.link (by decide +kernel) Page044.sums440 <|
    .link (by decide +kernel) Page044.sums441 <|
    .link (by decide +kernel) Page044.sums442 <|
    .link (by decide +kernel) Page044.sums443 <|
    .link (by decide +kernel) Page044.sums444 <|
    .link (by decide +kernel) Page044.sums445 <|
    .link (by decide +kernel) Page044.sums446 <|
    .link (by decide +kernel) Page044.sums447 <|
    .link (by decide +kernel) Page044.sums448 <|
    .link (by decide +kernel) Page044.sums449 <| .nil 450,
    by decide +kernel⟩

noncomputable def list048 : List Wide := [Page048.cells480,Page048.cells481,Page048.cells482,Page048.cells483,Page048.cells484,Page048.cells485,Page048.cells486,Page048.cells487,Page048.cells488,Page048.cells489]

noncomputable def total048 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3982229838106)),(.ofNat (nat_lit 3982229870120)),true⟩,⟨(.ofNat (nat_lit 8210918298001)),(.ofNat (nat_lit 8210918330013)),true⟩,⟨(.ofNat (nat_lit 5056200258098932)),(.ofNat (nat_lit 5056200258130947)),true⟩,⟨(.ofNat (nat_lit 1897046212541043)),(.ofNat (nat_lit 1897046212573059)),true⟩,⟨(.ofNat (nat_lit 419076073263070)),(.ofNat (nat_lit 419076073295082)),true⟩,⟨(.ofNat (nat_lit 749364427735411)),(.ofNat (nat_lit 749364427767424)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 38523948661041387)),(.ofNat (nat_lit 38523948684399175)),true⟩,⟨(.ofNat (nat_lit 14453235372948132)),(.ofNat (nat_lit 14453235383453563)),true⟩,⟨(.ofNat (nat_lit 3216646640820044)),(.ofNat (nat_lit 3216646643533537)),true⟩,⟨(.ofNat (nat_lit 5568849592832379)),(.ofNat (nat_lit 5568849597149292)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1190283109087)),(.ofNat (nat_lit 1190283141098)),true⟩,⟨(.ofNat (nat_lit 2237141190658)),(.ofNat (nat_lit 2237141222672)),true⟩,⟨(.ofNat (nat_lit 308992215634694)),(.ofNat (nat_lit 308992215666706)),true⟩,⟨(.ofNat (nat_lit 145459569950487)),(.ofNat (nat_lit 145459569982499)),true⟩,⟨(.ofNat (nat_lit 33220723454015)),(.ofNat (nat_lit 33220723486027)),true⟩,⟨(.ofNat (nat_lit 64754112770585)),(.ofNat (nat_lit 64754112802598)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2096184259414521)),(.ofNat (nat_lit 2096184260372186)),true⟩,⟨(.ofNat (nat_lit 912106352731261)),(.ofNat (nat_lit 912106353179670)),true⟩,⟨(.ofNat (nat_lit 200968293984436)),(.ofNat (nat_lit 200968294109145)),true⟩,⟨(.ofNat (nat_lit 371585139143067)),(.ofNat (nat_lit 371585139347829)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 306468816806810302740)),(.ofNat (nat_lit 306468816806810305461)),true⟩⟩

theorem page048 : Span 480 490 list048 total048 :=
  ⟨.link (by decide +kernel) Page048.sums480 <|
    .link (by decide +kernel) Page048.sums481 <|
    .link (by decide +kernel) Page048.sums482 <|
    .link (by decide +kernel) Page048.sums483 <|
    .link (by decide +kernel) Page048.sums484 <|
    .link (by decide +kernel) Page048.sums485 <|
    .link (by decide +kernel) Page048.sums486 <|
    .link (by decide +kernel) Page048.sums487 <|
    .link (by decide +kernel) Page048.sums488 <|
    .link (by decide +kernel) Page048.sums489 <| .nil 490,
    by decide +kernel⟩

noncomputable def list052 : List Wide := [Page052.cells520,Page052.cells521,Page052.cells522,Page052.cells523,Page052.cells524,Page052.cells525,Page052.cells526,Page052.cells527,Page052.cells528,Page052.cells529]

noncomputable def total052 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2769676666226)),(.ofNat (nat_lit 2769676698238)),true⟩,⟨(.ofNat (nat_lit 5852450161790)),(.ofNat (nat_lit 5852450193802)),true⟩,⟨(.ofNat (nat_lit 5411183660405104)),(.ofNat (nat_lit 5411183660437115)),true⟩,⟨(.ofNat (nat_lit 2004289604588697)),(.ofNat (nat_lit 2004289604620710)),true⟩,⟨(.ofNat (nat_lit 429951926066195)),(.ofNat (nat_lit 429951926098209)),true⟩,⟨(.ofNat (nat_lit 776380580461761)),(.ofNat (nat_lit 776380580493774)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 46271434120520195)),(.ofNat (nat_lit 46271434151047515)),true⟩,⟨(.ofNat (nat_lit 17122651650633606)),(.ofNat (nat_lit 17122651663842373)),true⟩,⟨(.ofNat (nat_lit 3708771297187818)),(.ofNat (nat_lit 3708771300481359)),true⟩,⟨(.ofNat (nat_lit 6489884702038059)),(.ofNat (nat_lit 6489884707343933)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1958282738763)),(.ofNat (nat_lit 1958282770779)),true⟩,⟨(.ofNat (nat_lit 3675507207654)),(.ofNat (nat_lit 3675507239667)),true⟩,⟨(.ofNat (nat_lit 631202138975272)),(.ofNat (nat_lit 631202139007284)),true⟩,⟨(.ofNat (nat_lit 277159490031085)),(.ofNat (nat_lit 277159490063099)),true⟩,⟨(.ofNat (nat_lit 56036267579613)),(.ofNat (nat_lit 56036267611626)),true⟩,⟨(.ofNat (nat_lit 114081456253975)),(.ofNat (nat_lit 114081456285990)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4427421663736326)),(.ofNat (nat_lit 4427421666977903)),true⟩,⟨(.ofNat (nat_lit 1794710893698433)),(.ofNat (nat_lit 1794710895019130)),true⟩,⟨(.ofNat (nat_lit 335524619991007)),(.ofNat (nat_lit 335524620259781)),true⟩,⟨(.ofNat (nat_lit 670152898964268)),(.ofNat (nat_lit 670152899469911)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 179706595864096516472)),(.ofNat (nat_lit 179706595864096519193)),true⟩⟩

theorem page052 : Span 520 530 list052 total052 :=
  ⟨.link (by decide +kernel) Page052.sums520 <|
    .link (by decide +kernel) Page052.sums521 <|
    .link (by decide +kernel) Page052.sums522 <|
    .link (by decide +kernel) Page052.sums523 <|
    .link (by decide +kernel) Page052.sums524 <|
    .link (by decide +kernel) Page052.sums525 <|
    .link (by decide +kernel) Page052.sums526 <|
    .link (by decide +kernel) Page052.sums527 <|
    .link (by decide +kernel) Page052.sums528 <|
    .link (by decide +kernel) Page052.sums529 <| .nil 530,
    by decide +kernel⟩

noncomputable def list056 : List Wide := [Page056.cells560,Page056.cells561,Page056.cells562,Page056.cells563,Page056.cells564,Page056.cells565,Page056.cells566,Page056.cells567,Page056.cells568,Page056.cells569]

noncomputable def total056 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1281456598973)),(.ofNat (nat_lit 1281456630985)),true⟩,⟨(.ofNat (nat_lit 2644372466027)),(.ofNat (nat_lit 2644372498039)),true⟩,⟨(.ofNat (nat_lit 1636112159132646)),(.ofNat (nat_lit 1636112159164656)),true⟩,⟨(.ofNat (nat_lit 591132418010605)),(.ofNat (nat_lit 591132418042617)),true⟩,⟨(.ofNat (nat_lit 131863624094648)),(.ofNat (nat_lit 131863624126660)),true⟩,⟨(.ofNat (nat_lit 227571098467784)),(.ofNat (nat_lit 227571098499796)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10822797937101339)),(.ofNat (nat_lit 10822797943788066)),true⟩,⟨(.ofNat (nat_lit 3984485064946266)),(.ofNat (nat_lit 3984485068001476)),true⟩,⟨(.ofNat (nat_lit 895169259518412)),(.ofNat (nat_lit 895169260339975)),true⟩,⟨(.ofNat (nat_lit 1520447336115341)),(.ofNat (nat_lit 1520447337391104)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 490884417370)),(.ofNat (nat_lit 490884449381)),true⟩,⟨(.ofNat (nat_lit 922964643275)),(.ofNat (nat_lit 922964675287)),true⟩,⟨(.ofNat (nat_lit 124640383966838)),(.ofNat (nat_lit 124640383998848)),true⟩,⟨(.ofNat (nat_lit 47891850615755)),(.ofNat (nat_lit 47891850647766)),true⟩,⟨(.ofNat (nat_lit 12136864925209)),(.ofNat (nat_lit 12136864957221)),true⟩,⟨(.ofNat (nat_lit 20713575568773)),(.ofNat (nat_lit 20713575600783)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 771616427754535)),(.ofNat (nat_lit 771616428342585)),true⟩,⟨(.ofNat (nat_lit 271862328995110)),(.ofNat (nat_lit 271862329218565)),true⟩,⟨(.ofNat (nat_lit 64611824294758)),(.ofNat (nat_lit 64611824371735)),true⟩,⟨(.ofNat (nat_lit 106504144384562)),(.ofNat (nat_lit 106504144493325)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 143050305232054771346)),(.ofNat (nat_lit 143050305232054774066)),true⟩⟩

theorem page056 : Span 560 570 list056 total056 :=
  ⟨.link (by decide +kernel) Page056.sums560 <|
    .link (by decide +kernel) Page056.sums561 <|
    .link (by decide +kernel) Page056.sums562 <|
    .link (by decide +kernel) Page056.sums563 <|
    .link (by decide +kernel) Page056.sums564 <|
    .link (by decide +kernel) Page056.sums565 <|
    .link (by decide +kernel) Page056.sums566 <|
    .link (by decide +kernel) Page056.sums567 <|
    .link (by decide +kernel) Page056.sums568 <|
    .link (by decide +kernel) Page056.sums569 <| .nil 570,
    by decide +kernel⟩

noncomputable def list060 : List Wide := [Page060.cells600,Page060.cells601,Page060.cells602,Page060.cells603,Page060.cells604,Page060.cells605,Page060.cells606,Page060.cells607,Page060.cells608,Page060.cells609]

noncomputable def total060 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1464232842138)),(.ofNat (nat_lit 1464232874151)),true⟩,⟨(.ofNat (nat_lit 3056229050370)),(.ofNat (nat_lit 3056229082382)),true⟩,⟨(.ofNat (nat_lit 2629797323424678)),(.ofNat (nat_lit 2629797323456691)),true⟩,⟨(.ofNat (nat_lit 944654846787459)),(.ofNat (nat_lit 944654846819470)),true⟩,⟨(.ofNat (nat_lit 211184071971639)),(.ofNat (nat_lit 211184072003650)),true⟩,⟨(.ofNat (nat_lit 359096045107987)),(.ofNat (nat_lit 359096045139997)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 19028736390332142)),(.ofNat (nat_lit 19028736402241987)),true⟩,⟨(.ofNat (nat_lit 6950764765570715)),(.ofNat (nat_lit 6950764770878700)),true⟩,⟨(.ofNat (nat_lit 1560425062744197)),(.ofNat (nat_lit 1560425064141734)),true⟩,⟨(.ofNat (nat_lit 2623755056039316)),(.ofNat (nat_lit 2623755058215087)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 715877566024)),(.ofNat (nat_lit 715877598035)),true⟩,⟨(.ofNat (nat_lit 1342330774286)),(.ofNat (nat_lit 1342330806298)),true⟩,⟨(.ofNat (nat_lit 219368304986538)),(.ofNat (nat_lit 219368305018550)),true⟩,⟨(.ofNat (nat_lit 82124409860438)),(.ofNat (nat_lit 82124409892451)),true⟩,⟨(.ofNat (nat_lit 21467519505039)),(.ofNat (nat_lit 21467519537050)),true⟩,⟨(.ofNat (nat_lit 34267260518117)),(.ofNat (nat_lit 34267260550128)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1405644965206672)),(.ofNat (nat_lit 1405644966287743)),true⟩,⟨(.ofNat (nat_lit 483344789453150)),(.ofNat (nat_lit 483344789835891)),true⟩,⟨(.ofNat (nat_lit 119023098457486)),(.ofNat (nat_lit 119023098575553)),true⟩,⟨(.ofNat (nat_lit 183009121311554)),(.ofNat (nat_lit 183009121478054)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 136131128048843958552)),(.ofNat (nat_lit 136131128048843961274)),true⟩⟩

theorem page060 : Span 600 610 list060 total060 :=
  ⟨.link (by decide +kernel) Page060.sums600 <|
    .link (by decide +kernel) Page060.sums601 <|
    .link (by decide +kernel) Page060.sums602 <|
    .link (by decide +kernel) Page060.sums603 <|
    .link (by decide +kernel) Page060.sums604 <|
    .link (by decide +kernel) Page060.sums605 <|
    .link (by decide +kernel) Page060.sums606 <|
    .link (by decide +kernel) Page060.sums607 <|
    .link (by decide +kernel) Page060.sums608 <|
    .link (by decide +kernel) Page060.sums609 <| .nil 610,
    by decide +kernel⟩

noncomputable def list064 : List Wide := [Page064.cells640,Page064.cells641,Page064.cells642,Page064.cells643,Page064.cells644,Page064.cells645,Page064.cells646,Page064.cells647,Page064.cells648,Page064.cells649]

noncomputable def total064 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2095833938479)),(.ofNat (nat_lit 2095833970490)),true⟩,⟨(.ofNat (nat_lit 4448968177242)),(.ofNat (nat_lit 4448968209254)),true⟩,⟨(.ofNat (nat_lit 4737058917035922)),(.ofNat (nat_lit 4737058917067933)),true⟩,⟨(.ofNat (nat_lit 1701457620562287)),(.ofNat (nat_lit 1701457620594297)),true⟩,⟨(.ofNat (nat_lit 375522961157355)),(.ofNat (nat_lit 375522961189365)),true⟩,⟨(.ofNat (nat_lit 644297099854019)),(.ofNat (nat_lit 644297099886030)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 38840755028794960)),(.ofNat (nat_lit 38840755054522420)),true⟩,⟨(.ofNat (nat_lit 14086464460440756)),(.ofNat (nat_lit 14086464471452017)),true⟩,⟨(.ofNat (nat_lit 3115702129844022)),(.ofNat (nat_lit 3115702132641139)),true⟩,⟨(.ofNat (nat_lit 5270829989670204)),(.ofNat (nat_lit 5270829994073707)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1340452716560)),(.ofNat (nat_lit 1340452748571)),true⟩,⟨(.ofNat (nat_lit 2518428116430)),(.ofNat (nat_lit 2518428148441)),true⟩,⟨(.ofNat (nat_lit 523880579608348)),(.ofNat (nat_lit 523880579640359)),true⟩,⟨(.ofNat (nat_lit 181446055096721)),(.ofNat (nat_lit 181446055128734)),true⟩,⟨(.ofNat (nat_lit 46232621166420)),(.ofNat (nat_lit 46232621198431)),true⟩,⟨(.ofNat (nat_lit 69973386616440)),(.ofNat (nat_lit 69973386648453)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3599934740464996)),(.ofNat (nat_lit 3599934743554293)),true⟩,⟨(.ofNat (nat_lit 1132164460884220)),(.ofNat (nat_lit 1132164461821542)),true⟩,⟨(.ofNat (nat_lit 265947811307005)),(.ofNat (nat_lit 265947811544174)),true⟩,⟨(.ofNat (nat_lit 389322578611155)),(.ofNat (nat_lit 389322578943801)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 141894723447046733605)),(.ofNat (nat_lit 141894723447046736325)),true⟩⟩

theorem page064 : Span 640 650 list064 total064 :=
  ⟨.link (by decide +kernel) Page064.sums640 <|
    .link (by decide +kernel) Page064.sums641 <|
    .link (by decide +kernel) Page064.sums642 <|
    .link (by decide +kernel) Page064.sums643 <|
    .link (by decide +kernel) Page064.sums644 <|
    .link (by decide +kernel) Page064.sums645 <|
    .link (by decide +kernel) Page064.sums646 <|
    .link (by decide +kernel) Page064.sums647 <|
    .link (by decide +kernel) Page064.sums648 <|
    .link (by decide +kernel) Page064.sums649 <| .nil 650,
    by decide +kernel⟩

noncomputable def list068 : List Wide := [Page068.cells680,Page068.cells681,Page068.cells682,Page068.cells683,Page068.cells684,Page068.cells685,Page068.cells686,Page068.cells687,Page068.cells688,Page068.cells689]

noncomputable def total068 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 357179821098)),(.ofNat (nat_lit 357179853111)),true⟩,⟨(.ofNat (nat_lit 783773068685)),(.ofNat (nat_lit 783773100699)),true⟩,⟨(.ofNat (nat_lit 315454719612597)),(.ofNat (nat_lit 315454719644609)),true⟩,⟨(.ofNat (nat_lit 125395392530825)),(.ofNat (nat_lit 125395392562840)),true⟩,⟨(.ofNat (nat_lit 25445124391547)),(.ofNat (nat_lit 25445124423561)),true⟩,⟨(.ofNat (nat_lit 53569030211144)),(.ofNat (nat_lit 53569030243155)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2030301790986071)),(.ofNat (nat_lit 2030301792119213)),true⟩,⟨(.ofNat (nat_lit 807906085098847)),(.ofNat (nat_lit 807906085666240)),true⟩,⟨(.ofNat (nat_lit 168623789154682)),(.ofNat (nat_lit 168623789323757)),true⟩,⟨(.ofNat (nat_lit 333891332829264)),(.ofNat (nat_lit 333891333092002)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9353116867)),(.ofNat (nat_lit 9353148877)),true⟩,⟨(.ofNat (nat_lit 19521912598)),(.ofNat (nat_lit 19521944609)),true⟩,⟨(.ofNat (nat_lit 2816775262083)),(.ofNat (nat_lit 2816775294094)),true⟩,⟨(.ofNat (nat_lit 1598432928222)),(.ofNat (nat_lit 1598432960233)),true⟩,⟨(.ofNat (nat_lit 249142589150)),(.ofNat (nat_lit 249142621161)),true⟩,⟨(.ofNat (nat_lit 829150251019)),(.ofNat (nat_lit 829150283029)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 20084656660828)),(.ofNat (nat_lit 20084656700799)),true⟩,⟨(.ofNat (nat_lit 10624054176941)),(.ofNat (nat_lit 10624054213396)),true⟩,⟨(.ofNat (nat_lit 1597253030552)),(.ofNat (nat_lit 1597253063231)),true⟩,⟨(.ofNat (nat_lit 5136579837000)),(.ofNat (nat_lit 5136579871242)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 280258978175272067630)),(.ofNat (nat_lit 280258978175272070350)),true⟩⟩

theorem page068 : Span 680 690 list068 total068 :=
  ⟨.link (by decide +kernel) Page068.sums680 <|
    .link (by decide +kernel) Page068.sums681 <|
    .link (by decide +kernel) Page068.sums682 <|
    .link (by decide +kernel) Page068.sums683 <|
    .link (by decide +kernel) Page068.sums684 <|
    .link (by decide +kernel) Page068.sums685 <|
    .link (by decide +kernel) Page068.sums686 <|
    .link (by decide +kernel) Page068.sums687 <|
    .link (by decide +kernel) Page068.sums688 <|
    .link (by decide +kernel) Page068.sums689 <| .nil 690,
    by decide +kernel⟩

noncomputable def list072 : List Wide := [Page072.cells720,Page072.cells721,Page072.cells722,Page072.cells723,Page072.cells724,Page072.cells725,Page072.cells726,Page072.cells727,Page072.cells728,Page072.cells729]

noncomputable def total072 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 494463911352)),(.ofNat (nat_lit 494463943365)),true⟩,⟨(.ofNat (nat_lit 1088272851319)),(.ofNat (nat_lit 1088272883330)),true⟩,⟨(.ofNat (nat_lit 541234273028257)),(.ofNat (nat_lit 541234273060268)),true⟩,⟨(.ofNat (nat_lit 213540948121532)),(.ofNat (nat_lit 213540948153545)),true⟩,⟨(.ofNat (nat_lit 43428340904277)),(.ofNat (nat_lit 43428340936291)),true⟩,⟨(.ofNat (nat_lit 89419019479067)),(.ofNat (nat_lit 89419019511078)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3625740589015563)),(.ofNat (nat_lit 3625740591050925)),true⟩,⟨(.ofNat (nat_lit 1430583845402669)),(.ofNat (nat_lit 1430583846392945)),true⟩,⟨(.ofNat (nat_lit 298582195063650)),(.ofNat (nat_lit 298582195339602)),true⟩,⟨(.ofNat (nat_lit 581384667408655)),(.ofNat (nat_lit 581384667848331)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21150819569)),(.ofNat (nat_lit 21150851579)),true⟩,⟨(.ofNat (nat_lit 43696796866)),(.ofNat (nat_lit 43696828877)),true⟩,⟨(.ofNat (nat_lit 7239720987774)),(.ofNat (nat_lit 7239721019785)),true⟩,⟨(.ofNat (nat_lit 4020537111934)),(.ofNat (nat_lit 4020537143944)),true⟩,⟨(.ofNat (nat_lit 633026659071)),(.ofNat (nat_lit 633026691081)),true⟩,⟨(.ofNat (nat_lit 2003514332115)),(.ofNat (nat_lit 2003514364126)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 52504507079012)),(.ofNat (nat_lit 52504507132837)),true⟩,⟨(.ofNat (nat_lit 27252058763208)),(.ofNat (nat_lit 27252058807052)),true⟩,⟨(.ofNat (nat_lit 4110539150921)),(.ofNat (nat_lit 4110539184731)),true⟩,⟨(.ofNat (nat_lit 12672357062824)),(.ofNat (nat_lit 12672357100480)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 353502265385170095035)),(.ofNat (nat_lit 353502265385170097755)),true⟩⟩

theorem page072 : Span 720 730 list072 total072 :=
  ⟨.link (by decide +kernel) Page072.sums720 <|
    .link (by decide +kernel) Page072.sums721 <|
    .link (by decide +kernel) Page072.sums722 <|
    .link (by decide +kernel) Page072.sums723 <|
    .link (by decide +kernel) Page072.sums724 <|
    .link (by decide +kernel) Page072.sums725 <|
    .link (by decide +kernel) Page072.sums726 <|
    .link (by decide +kernel) Page072.sums727 <|
    .link (by decide +kernel) Page072.sums728 <|
    .link (by decide +kernel) Page072.sums729 <| .nil 730,
    by decide +kernel⟩

noncomputable def list076 : List Wide := [Page076.cells760,Page076.cells761,Page076.cells762,Page076.cells763,Page076.cells764,Page076.cells765,Page076.cells766,Page076.cells767,Page076.cells768,Page076.cells769]

noncomputable def total076 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 396593746623)),(.ofNat (nat_lit 396593778637)),true⟩,⟨(.ofNat (nat_lit 868229999875)),(.ofNat (nat_lit 868230031887)),true⟩,⟨(.ofNat (nat_lit 396418850937528)),(.ofNat (nat_lit 396418850969539)),true⟩,⟨(.ofNat (nat_lit 154531780186694)),(.ofNat (nat_lit 154531780218709)),true⟩,⟨(.ofNat (nat_lit 33073419310043)),(.ofNat (nat_lit 33073419342057)),true⟩,⟨(.ofNat (nat_lit 64370474289090)),(.ofNat (nat_lit 64370474321101)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2535771800777958)),(.ofNat (nat_lit 2535771802163911)),true⟩,⟨(.ofNat (nat_lit 993200519687345)),(.ofNat (nat_lit 993200520375288)),true⟩,⟨(.ofNat (nat_lit 216850883998738)),(.ofNat (nat_lit 216850884202213)),true⟩,⟨(.ofNat (nat_lit 402579740243143)),(.ofNat (nat_lit 402579740555583)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10779107624)),(.ofNat (nat_lit 10779139634)),true⟩,⟨(.ofNat (nat_lit 22279890277)),(.ofNat (nat_lit 22279922287)),true⟩,⟨(.ofNat (nat_lit 3731313566389)),(.ofNat (nat_lit 3731313598399)),true⟩,⟨(.ofNat (nat_lit 1978083789848)),(.ofNat (nat_lit 1978083821858)),true⟩,⟨(.ofNat (nat_lit 389152258443)),(.ofNat (nat_lit 389152290453)),true⟩,⟨(.ofNat (nat_lit 985661701448)),(.ofNat (nat_lit 985661733458)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 27102168949638)),(.ofNat (nat_lit 27102168992515)),true⟩,⟨(.ofNat (nat_lit 13394073589252)),(.ofNat (nat_lit 13394073626935)),true⟩,⟨(.ofNat (nat_lit 2567843183745)),(.ofNat (nat_lit 2567843216853)),true⟩,⟨(.ofNat (nat_lit 6216696419063)),(.ofNat (nat_lit 6216696453810)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 250051406792129811983)),(.ofNat (nat_lit 250051406792129814703)),true⟩⟩

theorem page076 : Span 760 770 list076 total076 :=
  ⟨.link (by decide +kernel) Page076.sums760 <|
    .link (by decide +kernel) Page076.sums761 <|
    .link (by decide +kernel) Page076.sums762 <|
    .link (by decide +kernel) Page076.sums763 <|
    .link (by decide +kernel) Page076.sums764 <|
    .link (by decide +kernel) Page076.sums765 <|
    .link (by decide +kernel) Page076.sums766 <|
    .link (by decide +kernel) Page076.sums767 <|
    .link (by decide +kernel) Page076.sums768 <|
    .link (by decide +kernel) Page076.sums769 <| .nil 770,
    by decide +kernel⟩

noncomputable def list080 : List Wide := [Page080.cells800,Page080.cells801,Page080.cells802,Page080.cells803,Page080.cells804,Page080.cells805,Page080.cells806,Page080.cells807,Page080.cells808,Page080.cells809]

noncomputable def total080 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 509878728805)),(.ofNat (nat_lit 509878760819)),true⟩,⟨(.ofNat (nat_lit 1124977151898)),(.ofNat (nat_lit 1124977183912)),true⟩,⟨(.ofNat (nat_lit 658122931173251)),(.ofNat (nat_lit 658122931205263)),true⟩,⟨(.ofNat (nat_lit 255794183657822)),(.ofNat (nat_lit 255794183689834)),true⟩,⟨(.ofNat (nat_lit 53617331856494)),(.ofNat (nat_lit 53617331888507)),true⟩,⟨(.ofNat (nat_lit 105258300266782)),(.ofNat (nat_lit 105258300298797)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4686330021583939)),(.ofNat (nat_lit 4686330024268660)),true⟩,⟨(.ofNat (nat_lit 1818695989798923)),(.ofNat (nat_lit 1818695991070039)),true⟩,⟨(.ofNat (nat_lit 388857164212059)),(.ofNat (nat_lit 388857164559700)),true⟩,⟨(.ofNat (nat_lit 726596701582511)),(.ofNat (nat_lit 726596702134821)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 34759287808)),(.ofNat (nat_lit 34759319820)),true⟩,⟨(.ofNat (nat_lit 71625560836)),(.ofNat (nat_lit 71625592848)),true⟩,⟨(.ofNat (nat_lit 15053196065730)),(.ofNat (nat_lit 15053196097741)),true⟩,⟨(.ofNat (nat_lit 8026328439767)),(.ofNat (nat_lit 8026328471778)),true⟩,⟨(.ofNat (nat_lit 1417874163676)),(.ofNat (nat_lit 1417874195686)),true⟩,⟨(.ofNat (nat_lit 3850608305060)),(.ofNat (nat_lit 3850608337070)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 115634884906830)),(.ofNat (nat_lit 115634884991125)),true⟩,⟨(.ofNat (nat_lit 57789097312357)),(.ofNat (nat_lit 57789097371533)),true⟩,⟨(.ofNat (nat_lit 9810415083614)),(.ofNat (nat_lit 9810415120255)),true⟩,⟨(.ofNat (nat_lit 25890573752337)),(.ofNat (nat_lit 25890573796755)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 305521883069250055489)),(.ofNat (nat_lit 305521883069250058210)),true⟩⟩

theorem page080 : Span 800 810 list080 total080 :=
  ⟨.link (by decide +kernel) Page080.sums800 <|
    .link (by decide +kernel) Page080.sums801 <|
    .link (by decide +kernel) Page080.sums802 <|
    .link (by decide +kernel) Page080.sums803 <|
    .link (by decide +kernel) Page080.sums804 <|
    .link (by decide +kernel) Page080.sums805 <|
    .link (by decide +kernel) Page080.sums806 <|
    .link (by decide +kernel) Page080.sums807 <|
    .link (by decide +kernel) Page080.sums808 <|
    .link (by decide +kernel) Page080.sums809 <| .nil 810,
    by decide +kernel⟩

noncomputable def list084 : List Wide := [Page084.cells840,Page084.cells841,Page084.cells842,Page084.cells843,Page084.cells844,Page084.cells845,Page084.cells846,Page084.cells847,Page084.cells848,Page084.cells849]

noncomputable def total084 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 315713995236)),(.ofNat (nat_lit 315714027249)),true⟩,⟨(.ofNat (nat_lit 712235312272)),(.ofNat (nat_lit 712235344285)),true⟩,⟨(.ofNat (nat_lit 718012715149871)),(.ofNat (nat_lit 718012715181881)),true⟩,⟨(.ofNat (nat_lit 272154667264041)),(.ofNat (nat_lit 272154667296054)),true⟩,⟨(.ofNat (nat_lit 57083316209774)),(.ofNat (nat_lit 57083316241786)),true⟩,⟨(.ofNat (nat_lit 108861884312930)),(.ofNat (nat_lit 108861884344943)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6361398601094643)),(.ofNat (nat_lit 6361398605147763)),true⟩,⟨(.ofNat (nat_lit 2393146938274382)),(.ofNat (nat_lit 2393146940059747)),true⟩,⟨(.ofNat (nat_lit 509667854444794)),(.ofNat (nat_lit 509667854907345)),true⟩,⟨(.ofNat (nat_lit 927484488932510)),(.ofNat (nat_lit 927484489675505)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 87872935314)),(.ofNat (nat_lit 87872967326)),true⟩,⟨(.ofNat (nat_lit 180769333684)),(.ofNat (nat_lit 180769365695)),true⟩,⟨(.ofNat (nat_lit 52101469074353)),(.ofNat (nat_lit 52101469106364)),true⟩,⟨(.ofNat (nat_lit 26878698357444)),(.ofNat (nat_lit 26878698389454)),true⟩,⟨(.ofNat (nat_lit 4397001664755)),(.ofNat (nat_lit 4397001696767)),true⟩,⟨(.ofNat (nat_lit 12119254522500)),(.ofNat (nat_lit 12119254554511)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 421236215141751)),(.ofNat (nat_lit 421236215386172)),true⟩,⟨(.ofNat (nat_lit 204500016199825)),(.ofNat (nat_lit 204500016337319)),true⟩,⟨(.ofNat (nat_lit 31553756586331)),(.ofNat (nat_lit 31553756634443)),true⟩,⟨(.ofNat (nat_lit 86205792774856)),(.ofNat (nat_lit 86205792851388)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 198949366096982204551)),(.ofNat (nat_lit 198949366096982207271)),true⟩⟩

theorem page084 : Span 840 850 list084 total084 :=
  ⟨.link (by decide +kernel) Page084.sums840 <|
    .link (by decide +kernel) Page084.sums841 <|
    .link (by decide +kernel) Page084.sums842 <|
    .link (by decide +kernel) Page084.sums843 <|
    .link (by decide +kernel) Page084.sums844 <|
    .link (by decide +kernel) Page084.sums845 <|
    .link (by decide +kernel) Page084.sums846 <|
    .link (by decide +kernel) Page084.sums847 <|
    .link (by decide +kernel) Page084.sums848 <|
    .link (by decide +kernel) Page084.sums849 <| .nil 850,
    by decide +kernel⟩

noncomputable def list088 : List Wide := [Page088.cells880,Page088.cells881,Page088.cells882,Page088.cells883,Page088.cells884,Page088.cells885,Page088.cells886,Page088.cells887,Page088.cells888,Page088.cells889]

noncomputable def total088 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 522051266492)),(.ofNat (nat_lit 522051298505)),true⟩,⟨(.ofNat (nat_lit 1144759686311)),(.ofNat (nat_lit 1144759718323)),true⟩,⟨(.ofNat (nat_lit 604730208423179)),(.ofNat (nat_lit 604730208455193)),true⟩,⟨(.ofNat (nat_lit 232017567721228)),(.ofNat (nat_lit 232017567753242)),true⟩,⟨(.ofNat (nat_lit 50906920638832)),(.ofNat (nat_lit 50906920670845)),true⟩,⟨(.ofNat (nat_lit 95103763526008)),(.ofNat (nat_lit 95103763558023)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3915049417403795)),(.ofNat (nat_lit 3915049419530620)),true⟩,⟨(.ofNat (nat_lit 1512117045439236)),(.ofNat (nat_lit 1512117046476985)),true⟩,⟨(.ofNat (nat_lit 336845074527558)),(.ofNat (nat_lit 336845074824420)),true⟩,⟨(.ofNat (nat_lit 605295439891459)),(.ofNat (nat_lit 605295440350537)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14564712943)),(.ofNat (nat_lit 14564744953)),true⟩,⟨(.ofNat (nat_lit 30070379335)),(.ofNat (nat_lit 30070411345)),true⟩,⟨(.ofNat (nat_lit 5964893652669)),(.ofNat (nat_lit 5964893684679)),true⟩,⟨(.ofNat (nat_lit 2959770884671)),(.ofNat (nat_lit 2959770916681)),true⟩,⟨(.ofNat (nat_lit 658277110505)),(.ofNat (nat_lit 658277142516)),true⟩,⟨(.ofNat (nat_lit 1439612182834)),(.ofNat (nat_lit 1439612214844)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 43950906972663)),(.ofNat (nat_lit 43950907022479)),true⟩,⟨(.ofNat (nat_lit 20355965471433)),(.ofNat (nat_lit 20355965512133)),true⟩,⟨(.ofNat (nat_lit 4417875089294)),(.ofNat (nat_lit 4417875123215)),true⟩,⟨(.ofNat (nat_lit 9226684604248)),(.ofNat (nat_lit 9226684640346)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 341999089024320998728)),(.ofNat (nat_lit 341999089024321001449)),true⟩⟩

theorem page088 : Span 880 890 list088 total088 :=
  ⟨.link (by decide +kernel) Page088.sums880 <|
    .link (by decide +kernel) Page088.sums881 <|
    .link (by decide +kernel) Page088.sums882 <|
    .link (by decide +kernel) Page088.sums883 <|
    .link (by decide +kernel) Page088.sums884 <|
    .link (by decide +kernel) Page088.sums885 <|
    .link (by decide +kernel) Page088.sums886 <|
    .link (by decide +kernel) Page088.sums887 <|
    .link (by decide +kernel) Page088.sums888 <|
    .link (by decide +kernel) Page088.sums889 <| .nil 890,
    by decide +kernel⟩

noncomputable def list092 : List Wide := [Page092.cells920,Page092.cells921,Page092.cells922,Page092.cells923,Page092.cells924,Page092.cells925,Page092.cells926,Page092.cells927,Page092.cells928,Page092.cells929]

noncomputable def total092 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 577528064572)),(.ofNat (nat_lit 577528096586)),true⟩,⟨(.ofNat (nat_lit 1265270206575)),(.ofNat (nat_lit 1265270238587)),true⟩,⟨(.ofNat (nat_lit 721905973606045)),(.ofNat (nat_lit 721905973638057)),true⟩,⟨(.ofNat (nat_lit 273400520610130)),(.ofNat (nat_lit 273400520642143)),true⟩,⟨(.ofNat (nat_lit 61539718833992)),(.ofNat (nat_lit 61539718866006)),true⟩,⟨(.ofNat (nat_lit 110340346036970)),(.ofNat (nat_lit 110340346068981)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4651949021539215)),(.ofNat (nat_lit 4651949024028895)),true⟩,⟨(.ofNat (nat_lit 1778220693011758)),(.ofNat (nat_lit 1778220694222447)),true⟩,⟨(.ofNat (nat_lit 404813006008064)),(.ofNat (nat_lit 404813006353933)),true⟩,⟨(.ofNat (nat_lit 703340102069723)),(.ofNat (nat_lit 703340102600269)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21584403280)),(.ofNat (nat_lit 21584435290)),true⟩,⟨(.ofNat (nat_lit 44400380583)),(.ofNat (nat_lit 44400412593)),true⟩,⟨(.ofNat (nat_lit 9527331708166)),(.ofNat (nat_lit 9527331740176)),true⟩,⟨(.ofNat (nat_lit 4486881827484)),(.ofNat (nat_lit 4486881859494)),true⟩,⟨(.ofNat (nat_lit 1103888702361)),(.ofNat (nat_lit 1103888734371)),true⟩,⟨(.ofNat (nat_lit 2109857071636)),(.ofNat (nat_lit 2109857103647)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 70002155311716)),(.ofNat (nat_lit 70002155371682)),true⟩,⟨(.ofNat (nat_lit 30775936168534)),(.ofNat (nat_lit 30775936213495)),true⟩,⟨(.ofNat (nat_lit 7394285083830)),(.ofNat (nat_lit 7394285119006)),true⟩,⟨(.ofNat (nat_lit 13450539304639)),(.ofNat (nat_lit 13450539342538)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 301948976772931283044)),(.ofNat (nat_lit 301948976772931285764)),true⟩⟩

theorem page092 : Span 920 930 list092 total092 :=
  ⟨.link (by decide +kernel) Page092.sums920 <|
    .link (by decide +kernel) Page092.sums921 <|
    .link (by decide +kernel) Page092.sums922 <|
    .link (by decide +kernel) Page092.sums923 <|
    .link (by decide +kernel) Page092.sums924 <|
    .link (by decide +kernel) Page092.sums925 <|
    .link (by decide +kernel) Page092.sums926 <|
    .link (by decide +kernel) Page092.sums927 <|
    .link (by decide +kernel) Page092.sums928 <|
    .link (by decide +kernel) Page092.sums929 <| .nil 930,
    by decide +kernel⟩

noncomputable def list096 : List Wide := [Page096.cells960,Page096.cells961,Page096.cells962,Page096.cells963,Page096.cells964,Page096.cells965,Page096.cells966,Page096.cells967,Page096.cells968,Page096.cells969]

noncomputable def total096 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 325398392674)),(.ofNat (nat_lit 325398424687)),true⟩,⟨(.ofNat (nat_lit 739091110376)),(.ofNat (nat_lit 739091142388)),true⟩,⟨(.ofNat (nat_lit 847941325758438)),(.ofNat (nat_lit 847941325790448)),true⟩,⟨(.ofNat (nat_lit 319363074134915)),(.ofNat (nat_lit 319363074166926)),true⟩,⟨(.ofNat (nat_lit 68306792466067)),(.ofNat (nat_lit 68306792498079)),true⟩,⟨(.ofNat (nat_lit 126642332379675)),(.ofNat (nat_lit 126642332411687)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7574057329620298)),(.ofNat (nat_lit 7574057334413872)),true⟩,⟨(.ofNat (nat_lit 2833833737126264)),(.ofNat (nat_lit 2833833739228738)),true⟩,⟨(.ofNat (nat_lit 613524375022990)),(.ofNat (nat_lit 613524375568303)),true⟩,⟨(.ofNat (nat_lit 1091644366698768)),(.ofNat (nat_lit 1091644367568000)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 109938166102)),(.ofNat (nat_lit 109938198112)),true⟩,⟨(.ofNat (nat_lit 226430428264)),(.ofNat (nat_lit 226430460279)),true⟩,⟨(.ofNat (nat_lit 64382218383279)),(.ofNat (nat_lit 64382218415289)),true⟩,⟨(.ofNat (nat_lit 31872284280807)),(.ofNat (nat_lit 31872284312819)),true⟩,⟨(.ofNat (nat_lit 6211947964428)),(.ofNat (nat_lit 6211947996440)),true⟩,⟨(.ofNat (nat_lit 14267498453015)),(.ofNat (nat_lit 14267498485027)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 514726495109295)),(.ofNat (nat_lit 514726495393970)),true⟩,⟨(.ofNat (nat_lit 239004808364806)),(.ofNat (nat_lit 239004808517167)),true⟩,⟨(.ofNat (nat_lit 44687034750905)),(.ofNat (nat_lit 44687034805287)),true⟩,⟨(.ofNat (nat_lit 99697719623327)),(.ofNat (nat_lit 99697719705691)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 165381079384734987650)),(.ofNat (nat_lit 165381079384734990372)),true⟩⟩

theorem page096 : Span 960 970 list096 total096 :=
  ⟨.link (by decide +kernel) Page096.sums960 <|
    .link (by decide +kernel) Page096.sums961 <|
    .link (by decide +kernel) Page096.sums962 <|
    .link (by decide +kernel) Page096.sums963 <|
    .link (by decide +kernel) Page096.sums964 <|
    .link (by decide +kernel) Page096.sums965 <|
    .link (by decide +kernel) Page096.sums966 <|
    .link (by decide +kernel) Page096.sums967 <|
    .link (by decide +kernel) Page096.sums968 <|
    .link (by decide +kernel) Page096.sums969 <| .nil 970,
    by decide +kernel⟩

noncomputable def list100 : List Wide := [Page100.cells1000,Page100.cells1001,Page100.cells1002,Page100.cells1003,Page100.cells1004,Page100.cells1005,Page100.cells1006,Page100.cells1007,Page100.cells1008,Page100.cells1009]

noncomputable def total100 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 664707189771)),(.ofNat (nat_lit 664707221784)),true⟩,⟨(.ofNat (nat_lit 1452500347800)),(.ofNat (nat_lit 1452500379813)),true⟩,⟨(.ofNat (nat_lit 816912030311276)),(.ofNat (nat_lit 816912030343290)),true⟩,⟨(.ofNat (nat_lit 311727780638852)),(.ofNat (nat_lit 311727780670867)),true⟩,⟨(.ofNat (nat_lit 67393512119650)),(.ofNat (nat_lit 67393512151667)),true⟩,⟨(.ofNat (nat_lit 125194286599840)),(.ofNat (nat_lit 125194286631855)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4994377998872760)),(.ofNat (nat_lit 4994378001534272)),true⟩,⟨(.ofNat (nat_lit 1933740501053591)),(.ofNat (nat_lit 1933740502365697)),true⟩,⟨(.ofNat (nat_lit 424693617071186)),(.ofNat (nat_lit 424693617441470)),true⟩,⟨(.ofNat (nat_lit 765752981651290)),(.ofNat (nat_lit 765752982226224)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8441971853)),(.ofNat (nat_lit 8442003864)),true⟩,⟨(.ofNat (nat_lit 17495073517)),(.ofNat (nat_lit 17495105527)),true⟩,⟨(.ofNat (nat_lit 3758496005461)),(.ofNat (nat_lit 3758496037471)),true⟩,⟨(.ofNat (nat_lit 1905415358459)),(.ofNat (nat_lit 1905415390470)),true⟩,⟨(.ofNat (nat_lit 391246623032)),(.ofNat (nat_lit 391246655042)),true⟩,⟨(.ofNat (nat_lit 905993413343)),(.ofNat (nat_lit 905993445353)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 27986078350130)),(.ofNat (nat_lit 27986078393491)),true⟩,⟨(.ofNat (nat_lit 13346392940232)),(.ofNat (nat_lit 13346392977935)),true⟩,⟨(.ofNat (nat_lit 2643425937626)),(.ofNat (nat_lit 2643425970787)),true⟩,⟨(.ofNat (nat_lit 5937949262595)),(.ofNat (nat_lit 5937949297235)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 432283352184695472564)),(.ofNat (nat_lit 432283352184695475286)),true⟩⟩

theorem page100 : Span 1000 1010 list100 total100 :=
  ⟨.link (by decide +kernel) Page100.sums1000 <|
    .link (by decide +kernel) Page100.sums1001 <|
    .link (by decide +kernel) Page100.sums1002 <|
    .link (by decide +kernel) Page100.sums1003 <|
    .link (by decide +kernel) Page100.sums1004 <|
    .link (by decide +kernel) Page100.sums1005 <|
    .link (by decide +kernel) Page100.sums1006 <|
    .link (by decide +kernel) Page100.sums1007 <|
    .link (by decide +kernel) Page100.sums1008 <|
    .link (by decide +kernel) Page100.sums1009 <| .nil 1010,
    by decide +kernel⟩

noncomputable def list104 : List Wide := [Page104.cells1040,Page104.cells1041,Page104.cells1042,Page104.cells1043,Page104.cells1044,Page104.cells1045,Page104.cells1046,Page104.cells1047,Page104.cells1048,Page104.cells1049]

noncomputable def total104 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 587472419438)),(.ofNat (nat_lit 587472451451)),true⟩,⟨(.ofNat (nat_lit 1319979653348)),(.ofNat (nat_lit 1319979685361)),true⟩,⟨(.ofNat (nat_lit 1200549431788228)),(.ofNat (nat_lit 1200549431820243)),true⟩,⟨(.ofNat (nat_lit 455224995583206)),(.ofNat (nat_lit 455224995615217)),true⟩,⟨(.ofNat (nat_lit 97836073862461)),(.ofNat (nat_lit 97836073894476)),true⟩,⟨(.ofNat (nat_lit 181666642122503)),(.ofNat (nat_lit 181666642154516)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9717151246859932)),(.ofNat (nat_lit 9717151252644443)),true⟩,⟨(.ofNat (nat_lit 3675170907150327)),(.ofNat (nat_lit 3675170909763976)),true⟩,⟨(.ofNat (nat_lit 799899382314157)),(.ofNat (nat_lit 799899382998891)),true⟩,⟨(.ofNat (nat_lit 1428033681593644)),(.ofNat (nat_lit 1428033682685254)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 57755811590)),(.ofNat (nat_lit 57755843600)),true⟩,⟨(.ofNat (nat_lit 119173169320)),(.ofNat (nat_lit 119173201332)),true⟩,⟨(.ofNat (nat_lit 29226266962317)),(.ofNat (nat_lit 29226266994329)),true⟩,⟨(.ofNat (nat_lit 14787433165705)),(.ofNat (nat_lit 14787433197717)),true⟩,⟨(.ofNat (nat_lit 2988977437191)),(.ofNat (nat_lit 2988977469203)),true⟩,⟨(.ofNat (nat_lit 6812891428627)),(.ofNat (nat_lit 6812891460640)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 223810549618961)),(.ofNat (nat_lit 223810549749626)),true⟩,⟨(.ofNat (nat_lit 106353737188816)),(.ofNat (nat_lit 106353737269559)),true⟩,⟨(.ofNat (nat_lit 20677796094201)),(.ofNat (nat_lit 20677796135824)),true⟩,⟨(.ofNat (nat_lit 45743935011845)),(.ofNat (nat_lit 45743935065267)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 300062280900123744148)),(.ofNat (nat_lit 300062280900123746869)),true⟩⟩

theorem page104 : Span 1040 1050 list104 total104 :=
  ⟨.link (by decide +kernel) Page104.sums1040 <|
    .link (by decide +kernel) Page104.sums1041 <|
    .link (by decide +kernel) Page104.sums1042 <|
    .link (by decide +kernel) Page104.sums1043 <|
    .link (by decide +kernel) Page104.sums1044 <|
    .link (by decide +kernel) Page104.sums1045 <|
    .link (by decide +kernel) Page104.sums1046 <|
    .link (by decide +kernel) Page104.sums1047 <|
    .link (by decide +kernel) Page104.sums1048 <|
    .link (by decide +kernel) Page104.sums1049 <| .nil 1050,
    by decide +kernel⟩

noncomputable def list108 : List Wide := [Page108.cells1080,Page108.cells1081,Page108.cells1082,Page108.cells1083,Page108.cells1084,Page108.cells1085,Page108.cells1086,Page108.cells1087,Page108.cells1088,Page108.cells1089]

noncomputable def total108 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 404632821995)),(.ofNat (nat_lit 404632854007)),true⟩,⟨(.ofNat (nat_lit 933254907113)),(.ofNat (nat_lit 933254939126)),true⟩,⟨(.ofNat (nat_lit 1472144695877119)),(.ofNat (nat_lit 1472144695909129)),true⟩,⟨(.ofNat (nat_lit 549749650750240)),(.ofNat (nat_lit 549749650782250)),true⟩,⟨(.ofNat (nat_lit 115846272406862)),(.ofNat (nat_lit 115846272438875)),true⟩,⟨(.ofNat (nat_lit 213971374591980)),(.ofNat (nat_lit 213971374623990)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13758532280209936)),(.ofNat (nat_lit 13758532289232967)),true⟩,⟨(.ofNat (nat_lit 5107728543699134)),(.ofNat (nat_lit 5107728547579789)),true⟩,⟨(.ofNat (nat_lit 1091627177969652)),(.ofNat (nat_lit 1091627178941109)),true⟩,⟨(.ofNat (nat_lit 1940621934163725)),(.ofNat (nat_lit 1940621935731621)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 230969873725)),(.ofNat (nat_lit 230969905737)),true⟩,⟨(.ofNat (nat_lit 475114625407)),(.ofNat (nat_lit 475114657419)),true⟩,⟨(.ofNat (nat_lit 155584741321893)),(.ofNat (nat_lit 155584741353907)),true⟩,⟨(.ofNat (nat_lit 73618948946742)),(.ofNat (nat_lit 73618948978753)),true⟩,⟨(.ofNat (nat_lit 13102503965580)),(.ofNat (nat_lit 13102503997593)),true⟩,⟨(.ofNat (nat_lit 30618023138575)),(.ofNat (nat_lit 30618023170586)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1217937336009577)),(.ofNat (nat_lit 1217937336799546)),true⟩,⟨(.ofNat (nat_lit 541047774053571)),(.ofNat (nat_lit 541047774424612)),true⟩,⟨(.ofNat (nat_lit 89758126708654)),(.ofNat (nat_lit 89758126795732)),true⟩,⟨(.ofNat (nat_lit 208749193810028)),(.ofNat (nat_lit 208749193971112)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 142405875072730245203)),(.ofNat (nat_lit 142405875072730247923)),true⟩⟩

theorem page108 : Span 1080 1090 list108 total108 :=
  ⟨.link (by decide +kernel) Page108.sums1080 <|
    .link (by decide +kernel) Page108.sums1081 <|
    .link (by decide +kernel) Page108.sums1082 <|
    .link (by decide +kernel) Page108.sums1083 <|
    .link (by decide +kernel) Page108.sums1084 <|
    .link (by decide +kernel) Page108.sums1085 <|
    .link (by decide +kernel) Page108.sums1086 <|
    .link (by decide +kernel) Page108.sums1087 <|
    .link (by decide +kernel) Page108.sums1088 <|
    .link (by decide +kernel) Page108.sums1089 <| .nil 1090,
    by decide +kernel⟩

noncomputable def list112 : List Wide := [Page112.cells1120,Page112.cells1121,Page112.cells1122,Page112.cells1123,Page112.cells1124,Page112.cells1125,Page112.cells1126,Page112.cells1127,Page112.cells1128,Page112.cells1129]

noncomputable def total112 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 256024354488)),(.ofNat (nat_lit 256024386502)),true⟩,⟨(.ofNat (nat_lit 558049617108)),(.ofNat (nat_lit 558049649122)),true⟩,⟨(.ofNat (nat_lit 295472592049239)),(.ofNat (nat_lit 295472592081252)),true⟩,⟨(.ofNat (nat_lit 108282085156793)),(.ofNat (nat_lit 108282085188805)),true⟩,⟨(.ofNat (nat_lit 24908690994371)),(.ofNat (nat_lit 24908691026381)),true⟩,⟨(.ofNat (nat_lit 42881761281039)),(.ofNat (nat_lit 42881761313052)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1729734739746382)),(.ofNat (nat_lit 1729734740668331)),true⟩,⟨(.ofNat (nat_lit 647946025112270)),(.ofNat (nat_lit 647946025577699)),true⟩,⟨(.ofNat (nat_lit 150789618679340)),(.ofNat (nat_lit 150789618829242)),true⟩,⟨(.ofNat (nat_lit 253836561994605)),(.ofNat (nat_lit 253836562210703)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2476535338)),(.ofNat (nat_lit 2476567348)),true⟩,⟨(.ofNat (nat_lit 5159841924)),(.ofNat (nat_lit 5159873934)),true⟩,⟨(.ofNat (nat_lit 1136092545087)),(.ofNat (nat_lit 1136092577097)),true⟩,⟨(.ofNat (nat_lit 507002823624)),(.ofNat (nat_lit 507002855634)),true⟩,⟨(.ofNat (nat_lit 129852242141)),(.ofNat (nat_lit 129852274151)),true⟩,⟨(.ofNat (nat_lit 239964282185)),(.ofNat (nat_lit 239964314195)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8260876634247)),(.ofNat (nat_lit 8260876669437)),true⟩,⟨(.ofNat (nat_lit 3458005991181)),(.ofNat (nat_lit 3458006024598)),true⟩,⟨(.ofNat (nat_lit 863505123613)),(.ofNat (nat_lit 863505155982)),true⟩,⟨(.ofNat (nat_lit 1522218205063)),(.ofNat (nat_lit 1522218237725)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 234463443623908983998)),(.ofNat (nat_lit 234463443623908986719)),true⟩⟩

theorem page112 : Span 1120 1130 list112 total112 :=
  ⟨.link (by decide +kernel) Page112.sums1120 <|
    .link (by decide +kernel) Page112.sums1121 <|
    .link (by decide +kernel) Page112.sums1122 <|
    .link (by decide +kernel) Page112.sums1123 <|
    .link (by decide +kernel) Page112.sums1124 <|
    .link (by decide +kernel) Page112.sums1125 <|
    .link (by decide +kernel) Page112.sums1126 <|
    .link (by decide +kernel) Page112.sums1127 <|
    .link (by decide +kernel) Page112.sums1128 <|
    .link (by decide +kernel) Page112.sums1129 <| .nil 1130,
    by decide +kernel⟩

noncomputable def list116 : List Wide := [Page116.cells1160,Page116.cells1161,Page116.cells1162,Page116.cells1163,Page116.cells1164,Page116.cells1165,Page116.cells1166,Page116.cells1167,Page116.cells1168,Page116.cells1169]

noncomputable def total116 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 236874374132)),(.ofNat (nat_lit 236874406144)),true⟩,⟨(.ofNat (nat_lit 523694733036)),(.ofNat (nat_lit 523694765047)),true⟩,⟨(.ofNat (nat_lit 410214891139683)),(.ofNat (nat_lit 410214891171694)),true⟩,⟨(.ofNat (nat_lit 150856531663865)),(.ofNat (nat_lit 150856531695876)),true⟩,⟨(.ofNat (nat_lit 33934541995668)),(.ofNat (nat_lit 33934542027679)),true⟩,⟨(.ofNat (nat_lit 59374532736525)),(.ofNat (nat_lit 59374532768536)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3073141559146520)),(.ofNat (nat_lit 3073141560972602)),true⟩,⟨(.ofNat (nat_lit 1141475091843488)),(.ofNat (nat_lit 1141475092684232)),true⟩,⟨(.ofNat (nat_lit 257370297852974)),(.ofNat (nat_lit 257370298093859)),true⟩,⟨(.ofNat (nat_lit 440890451498291)),(.ofNat (nat_lit 440890451863150)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14990909645)),(.ofNat (nat_lit 14990941655)),true⟩,⟨(.ofNat (nat_lit 30833401073)),(.ofNat (nat_lit 30833433084)),true⟩,⟨(.ofNat (nat_lit 9283020267282)),(.ofNat (nat_lit 9283020299292)),true⟩,⟨(.ofNat (nat_lit 4458669566961)),(.ofNat (nat_lit 4458669598971)),true⟩,⟨(.ofNat (nat_lit 985700800211)),(.ofNat (nat_lit 985700832222)),true⟩,⟨(.ofNat (nat_lit 2053960594722)),(.ofNat (nat_lit 2053960626732)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 75538405771293)),(.ofNat (nat_lit 75538405839867)),true⟩,⟨(.ofNat (nat_lit 34124904992305)),(.ofNat (nat_lit 34124905041476)),true⟩,⟨(.ofNat (nat_lit 7309336386804)),(.ofNat (nat_lit 7309336422500)),true⟩,⟨(.ofNat (nat_lit 14725497108448)),(.ofNat (nat_lit 14725497147990)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 241674129521029993611)),(.ofNat (nat_lit 241674129521029996331)),true⟩⟩

theorem page116 : Span 1160 1170 list116 total116 :=
  ⟨.link (by decide +kernel) Page116.sums1160 <|
    .link (by decide +kernel) Page116.sums1161 <|
    .link (by decide +kernel) Page116.sums1162 <|
    .link (by decide +kernel) Page116.sums1163 <|
    .link (by decide +kernel) Page116.sums1164 <|
    .link (by decide +kernel) Page116.sums1165 <|
    .link (by decide +kernel) Page116.sums1166 <|
    .link (by decide +kernel) Page116.sums1167 <|
    .link (by decide +kernel) Page116.sums1168 <|
    .link (by decide +kernel) Page116.sums1169 <| .nil 1170,
    by decide +kernel⟩

noncomputable def list120 : List Wide := [Page120.cells1200,Page120.cells1201,Page120.cells1202,Page120.cells1203,Page120.cells1204,Page120.cells1205,Page120.cells1206,Page120.cells1207,Page120.cells1208,Page120.cells1209]

noncomputable def total120 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 432991528198)),(.ofNat (nat_lit 432991560210)),true⟩,⟨(.ofNat (nat_lit 963242698759)),(.ofNat (nat_lit 963242730774)),true⟩,⟨(.ofNat (nat_lit 813470470288204)),(.ofNat (nat_lit 813470470320219)),true⟩,⟨(.ofNat (nat_lit 301192693226200)),(.ofNat (nat_lit 301192693258215)),true⟩,⟨(.ofNat (nat_lit 67672091264013)),(.ofNat (nat_lit 67672091296025)),true⟩,⟨(.ofNat (nat_lit 118910036752236)),(.ofNat (nat_lit 118910036784249)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6228095213709660)),(.ofNat (nat_lit 6228095217351420)),true⟩,⟨(.ofNat (nat_lit 2319832082496383)),(.ofNat (nat_lit 2319832084156186)),true⟩,⟨(.ofNat (nat_lit 523510647021517)),(.ofNat (nat_lit 523510647474763)),true⟩,⟨(.ofNat (nat_lit 896628444674540)),(.ofNat (nat_lit 896628445376438)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 36550550990)),(.ofNat (nat_lit 36550583000)),true⟩,⟨(.ofNat (nat_lit 75295482785)),(.ofNat (nat_lit 75295514796)),true⟩,⟨(.ofNat (nat_lit 20184804245314)),(.ofNat (nat_lit 20184804277324)),true⟩,⟨(.ofNat (nat_lit 9417694396140)),(.ofNat (nat_lit 9417694428150)),true⟩,⟨(.ofNat (nat_lit 2263804218546)),(.ofNat (nat_lit 2263804250558)),true⟩,⟨(.ofNat (nat_lit 4316506357852)),(.ofNat (nat_lit 4316506389862)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 156316489834658)),(.ofNat (nat_lit 156316489936409)),true⟩,⟨(.ofNat (nat_lit 68397212708061)),(.ofNat (nat_lit 68397212771907)),true⟩,⟨(.ofNat (nat_lit 15974259659209)),(.ofNat (nat_lit 15974259698727)),true⟩,⟨(.ofNat (nat_lit 29226169835880)),(.ofNat (nat_lit 29226169881814)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 302824832414083693590)),(.ofNat (nat_lit 302824832414083696311)),true⟩⟩

theorem page120 : Span 1200 1210 list120 total120 :=
  ⟨.link (by decide +kernel) Page120.sums1200 <|
    .link (by decide +kernel) Page120.sums1201 <|
    .link (by decide +kernel) Page120.sums1202 <|
    .link (by decide +kernel) Page120.sums1203 <|
    .link (by decide +kernel) Page120.sums1204 <|
    .link (by decide +kernel) Page120.sums1205 <|
    .link (by decide +kernel) Page120.sums1206 <|
    .link (by decide +kernel) Page120.sums1207 <|
    .link (by decide +kernel) Page120.sums1208 <|
    .link (by decide +kernel) Page120.sums1209 <| .nil 1210,
    by decide +kernel⟩

noncomputable def list124 : List Wide := [Page124.cells1240,Page124.cells1241,Page124.cells1242,Page124.cells1243,Page124.cells1244,Page124.cells1245,Page124.cells1246,Page124.cells1247,Page124.cells1248,Page124.cells1249]

noncomputable def total124 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 441960860636)),(.ofNat (nat_lit 441960892648)),true⟩,⟨(.ofNat (nat_lit 1001738844094)),(.ofNat (nat_lit 1001738876107)),true⟩,⟨(.ofNat (nat_lit 1227215401928579)),(.ofNat (nat_lit 1227215401960592)),true⟩,⟨(.ofNat (nat_lit 456552671798241)),(.ofNat (nat_lit 456552671830254)),true⟩,⟨(.ofNat (nat_lit 99911935679274)),(.ofNat (nat_lit 99911935711287)),true⟩,⟨(.ofNat (nat_lit 179081298013779)),(.ofNat (nat_lit 179081298045789)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 10955127714791197)),(.ofNat (nat_lit 10955127721704080)),true⟩,⟨(.ofNat (nat_lit 4064418562895548)),(.ofNat (nat_lit 4064418565906737)),true⟩,⟨(.ofNat (nat_lit 894308251027095)),(.ofNat (nat_lit 894308251803764)),true⟩,⟨(.ofNat (nat_lit 1554580182453515)),(.ofNat (nat_lit 1554580183686280)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 89145296811)),(.ofNat (nat_lit 89145328821)),true⟩,⟨(.ofNat (nat_lit 183557965038)),(.ofNat (nat_lit 183557997049)),true⟩,⟨(.ofNat (nat_lit 59973777689216)),(.ofNat (nat_lit 59973777721226)),true⟩,⟨(.ofNat (nat_lit 28495748171886)),(.ofNat (nat_lit 28495748203898)),true⟩,⟨(.ofNat (nat_lit 6161219924314)),(.ofNat (nat_lit 6161219956325)),true⟩,⟨(.ofNat (nat_lit 12517015445609)),(.ofNat (nat_lit 12517015477619)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 487148282898043)),(.ofNat (nat_lit 487148283172090)),true⟩,⟨(.ofNat (nat_lit 217364443732902)),(.ofNat (nat_lit 217364443875768)),true⟩,⟨(.ofNat (nat_lit 45264595101297)),(.ofNat (nat_lit 45264595156367)),true⟩,⟨(.ofNat (nat_lit 89080077080737)),(.ofNat (nat_lit 89080077158351)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 255359245106459519396)),(.ofNat (nat_lit 255359245106459522116)),true⟩⟩

theorem page124 : Span 1240 1250 list124 total124 :=
  ⟨.link (by decide +kernel) Page124.sums1240 <|
    .link (by decide +kernel) Page124.sums1241 <|
    .link (by decide +kernel) Page124.sums1242 <|
    .link (by decide +kernel) Page124.sums1243 <|
    .link (by decide +kernel) Page124.sums1244 <|
    .link (by decide +kernel) Page124.sums1245 <|
    .link (by decide +kernel) Page124.sums1246 <|
    .link (by decide +kernel) Page124.sums1247 <|
    .link (by decide +kernel) Page124.sums1248 <|
    .link (by decide +kernel) Page124.sums1249 <| .nil 1250,
    by decide +kernel⟩

noncomputable def list128 : List Wide := [Page128.cells1280,Page128.cells1281,Page128.cells1282,Page128.cells1283,Page128.cells1284,Page128.cells1285,Page128.cells1286,Page128.cells1287,Page128.cells1288,Page128.cells1289]

noncomputable def total128 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 640624484150)),(.ofNat (nat_lit 640624516163)),true⟩,⟨(.ofNat (nat_lit 1399754449759)),(.ofNat (nat_lit 1399754481772)),true⟩,⟨(.ofNat (nat_lit 1041971427344552)),(.ofNat (nat_lit 1041971427376567)),true⟩,⟨(.ofNat (nat_lit 375036994978731)),(.ofNat (nat_lit 375036995010746)),true⟩,⟨(.ofNat (nat_lit 86835769601570)),(.ofNat (nat_lit 86835769633584)),true⟩,⟨(.ofNat (nat_lit 143838229740633)),(.ofNat (nat_lit 143838229772647)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6430979781344093)),(.ofNat (nat_lit 6430979784778126)),true⟩,⟨(.ofNat (nat_lit 2371285836421196)),(.ofNat (nat_lit 2371285838069384)),true⟩,⟨(.ofNat (nat_lit 552837168040041)),(.ofNat (nat_lit 552837168508890)),true⟩,⟨(.ofNat (nat_lit 906432403088879)),(.ofNat (nat_lit 906432403795973)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16403606686)),(.ofNat (nat_lit 16403638696)),true⟩,⟨(.ofNat (nat_lit 33739309082)),(.ofNat (nat_lit 33739341092)),true⟩,⟨(.ofNat (nat_lit 8566143165625)),(.ofNat (nat_lit 8566143197635)),true⟩,⟨(.ofNat (nat_lit 3674024704258)),(.ofNat (nat_lit 3674024736268)),true⟩,⟨(.ofNat (nat_lit 988910126358)),(.ofNat (nat_lit 988910158368)),true⟩,⟨(.ofNat (nat_lit 1639803805459)),(.ofNat (nat_lit 1639803837470)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 62164555569242)),(.ofNat (nat_lit 62164555625973)),true⟩,⟨(.ofNat (nat_lit 25108284068679)),(.ofNat (nat_lit 25108284111198)),true⟩,⟨(.ofNat (nat_lit 6549203982634)),(.ofNat (nat_lit 6549204017449)),true⟩,⟨(.ofNat (nat_lit 10428352603812)),(.ofNat (nat_lit 10428352640377)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 399170761531208382761)),(.ofNat (nat_lit 399170761531208385481)),true⟩⟩

theorem page128 : Span 1280 1290 list128 total128 :=
  ⟨.link (by decide +kernel) Page128.sums1280 <|
    .link (by decide +kernel) Page128.sums1281 <|
    .link (by decide +kernel) Page128.sums1282 <|
    .link (by decide +kernel) Page128.sums1283 <|
    .link (by decide +kernel) Page128.sums1284 <|
    .link (by decide +kernel) Page128.sums1285 <|
    .link (by decide +kernel) Page128.sums1286 <|
    .link (by decide +kernel) Page128.sums1287 <|
    .link (by decide +kernel) Page128.sums1288 <|
    .link (by decide +kernel) Page128.sums1289 <| .nil 1290,
    by decide +kernel⟩

noncomputable def list132 : List Wide := [Page132.cells1320,Page132.cells1321,Page132.cells1322,Page132.cells1323,Page132.cells1324,Page132.cells1325,Page132.cells1326,Page132.cells1327,Page132.cells1328,Page132.cells1329]

noncomputable def total132 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1245001613745)),(.ofNat (nat_lit 1245001645758)),true⟩,⟨(.ofNat (nat_lit 2762235977174)),(.ofNat (nat_lit 2762236009191)),true⟩,⟨(.ofNat (nat_lit 3150063364735157)),(.ofNat (nat_lit 3150063364767171)),true⟩,⟨(.ofNat (nat_lit 1134603234986152)),(.ofNat (nat_lit 1134603235018169)),true⟩,⟨(.ofNat (nat_lit 260882930921399)),(.ofNat (nat_lit 260882930953412)),true⟩,⟨(.ofNat (nat_lit 430456126872007)),(.ofNat (nat_lit 430456126904020)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 22818584185760483)),(.ofNat (nat_lit 22818584198638360)),true⟩,⟨(.ofNat (nat_lit 8363587464858928)),(.ofNat (nat_lit 8363587470721558)),true⟩,⟨(.ofNat (nat_lit 1924798693436132)),(.ofNat (nat_lit 1924798695003508)),true⟩,⟨(.ofNat (nat_lit 3157757791689105)),(.ofNat (nat_lit 3157757794107624)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 86498599614)),(.ofNat (nat_lit 86498631624)),true⟩,⟨(.ofNat (nat_lit 177766548968)),(.ofNat (nat_lit 177766580979)),true⟩,⟨(.ofNat (nat_lit 50776233347557)),(.ofNat (nat_lit 50776233379569)),true⟩,⟨(.ofNat (nat_lit 22045431603695)),(.ofNat (nat_lit 22045431635706)),true⟩,⟨(.ofNat (nat_lit 5878397697766)),(.ofNat (nat_lit 5878397729777)),true⟩,⟨(.ofNat (nat_lit 9600211721475)),(.ofNat (nat_lit 9600211753488)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 377870611140626)),(.ofNat (nat_lit 377870611330446)),true⟩,⟨(.ofNat (nat_lit 154437564030888)),(.ofNat (nat_lit 154437564130402)),true⟩,⟨(.ofNat (nat_lit 39849227062249)),(.ofNat (nat_lit 39849227112007)),true⟩,⟨(.ofNat (nat_lit 62595635153752)),(.ofNat (nat_lit 62595635213968)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 468680845819566663029)),(.ofNat (nat_lit 468680845819566665749)),true⟩⟩

theorem page132 : Span 1320 1330 list132 total132 :=
  ⟨.link (by decide +kernel) Page132.sums1320 <|
    .link (by decide +kernel) Page132.sums1321 <|
    .link (by decide +kernel) Page132.sums1322 <|
    .link (by decide +kernel) Page132.sums1323 <|
    .link (by decide +kernel) Page132.sums1324 <|
    .link (by decide +kernel) Page132.sums1325 <|
    .link (by decide +kernel) Page132.sums1326 <|
    .link (by decide +kernel) Page132.sums1327 <|
    .link (by decide +kernel) Page132.sums1328 <|
    .link (by decide +kernel) Page132.sums1329 <| .nil 1330,
    by decide +kernel⟩

noncomputable def list136 : List Wide := [Page136.cells1360,Page136.cells1361,Page136.cells1362,Page136.cells1363,Page136.cells1364,Page136.cells1365,Page136.cells1366,Page136.cells1367,Page136.cells1368,Page136.cells1369]

noncomputable def total136 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 474986357449)),(.ofNat (nat_lit 474986389462)),true⟩,⟨(.ofNat (nat_lit 1082514934501)),(.ofNat (nat_lit 1082514966511)),true⟩,⟨(.ofNat (nat_lit 1418475149287610)),(.ofNat (nat_lit 1418475149319621)),true⟩,⟨(.ofNat (nat_lit 527784554208435)),(.ofNat (nat_lit 527784554240446)),true⟩,⟨(.ofNat (nat_lit 114525158637127)),(.ofNat (nat_lit 114525158669138)),true⟩,⟨(.ofNat (nat_lit 205915455600939)),(.ofNat (nat_lit 205915455632950)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 12616142517438761)),(.ofNat (nat_lit 12616142525458933)),true⟩,⟨(.ofNat (nat_lit 4681483513653690)),(.ofNat (nat_lit 4681483517146880)),true⟩,⟨(.ofNat (nat_lit 1023899022185528)),(.ofNat (nat_lit 1023899023080097)),true⟩,⟨(.ofNat (nat_lit 1784389297452581)),(.ofNat (nat_lit 1784389298876538)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 117385980644)),(.ofNat (nat_lit 117386012657)),true⟩,⟨(.ofNat (nat_lit 241878664227)),(.ofNat (nat_lit 241878696239)),true⟩,⟨(.ofNat (nat_lit 73100726884634)),(.ofNat (nat_lit 73100726916645)),true⟩,⟨(.ofNat (nat_lit 34238576993096)),(.ofNat (nat_lit 34238577025108)),true⟩,⟨(.ofNat (nat_lit 7195006183795)),(.ofNat (nat_lit 7195006215807)),true⟩,⟨(.ofNat (nat_lit 14737667607646)),(.ofNat (nat_lit 14737667639657)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 574248436366921)),(.ofNat (nat_lit 574248436738485)),true⟩,⟨(.ofNat (nat_lit 251714550965306)),(.ofNat (nat_lit 251714551148265)),true⟩,⟨(.ofNat (nat_lit 50579071332085)),(.ofNat (nat_lit 50579071394264)),true⟩,⟨(.ofNat (nat_lit 100412716847362)),(.ofNat (nat_lit 100412716939303)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 197439813481458433816)),(.ofNat (nat_lit 197439813481458436537)),true⟩⟩

theorem page136 : Span 1360 1370 list136 total136 :=
  ⟨.link (by decide +kernel) Page136.sums1360 <|
    .link (by decide +kernel) Page136.sums1361 <|
    .link (by decide +kernel) Page136.sums1362 <|
    .link (by decide +kernel) Page136.sums1363 <|
    .link (by decide +kernel) Page136.sums1364 <|
    .link (by decide +kernel) Page136.sums1365 <|
    .link (by decide +kernel) Page136.sums1366 <|
    .link (by decide +kernel) Page136.sums1367 <|
    .link (by decide +kernel) Page136.sums1368 <|
    .link (by decide +kernel) Page136.sums1369 <| .nil 1370,
    by decide +kernel⟩

noncomputable def list140 : List Wide := [Page140.cells1400,Page140.cells1401,Page140.cells1402,Page140.cells1403,Page140.cells1404,Page140.cells1405,Page140.cells1406,Page140.cells1407,Page140.cells1408,Page140.cells1409]

noncomputable def total140 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 218770598462)),(.ofNat (nat_lit 218770630473)),true⟩,⟨(.ofNat (nat_lit 494198396001)),(.ofNat (nat_lit 494198428012)),true⟩,⟨(.ofNat (nat_lit 483250797354660)),(.ofNat (nat_lit 483250797386671)),true⟩,⟨(.ofNat (nat_lit 179730436209434)),(.ofNat (nat_lit 179730436241444)),true⟩,⟨(.ofNat (nat_lit 38628971529678)),(.ofNat (nat_lit 38628971561688)),true⟩,⟨(.ofNat (nat_lit 70302358356505)),(.ofNat (nat_lit 70302358388516)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3664167855235555)),(.ofNat (nat_lit 3664167857468438)),true⟩,⟨(.ofNat (nat_lit 1371851519558888)),(.ofNat (nat_lit 1371851520584170)),true⟩,⟨(.ofNat (nat_lit 298757650665142)),(.ofNat (nat_lit 298757650949476)),true⟩,⟨(.ofNat (nat_lit 527497170212135)),(.ofNat (nat_lit 527497170650943)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 39271912433)),(.ofNat (nat_lit 39271944444)),true⟩,⟨(.ofNat (nat_lit 81446317948)),(.ofNat (nat_lit 81446349959)),true⟩,⟨(.ofNat (nat_lit 19445722119559)),(.ofNat (nat_lit 19445722151570)),true⟩,⟨(.ofNat (nat_lit 8790900653233)),(.ofNat (nat_lit 8790900685243)),true⟩,⟨(.ofNat (nat_lit 1801230224355)),(.ofNat (nat_lit 1801230256367)),true⟩,⟨(.ofNat (nat_lit 3843357868375)),(.ofNat (nat_lit 3843357900387)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 140391737121617)),(.ofNat (nat_lit 140391737246892)),true⟩,⟨(.ofNat (nat_lit 59270040505024)),(.ofNat (nat_lit 59270040576414)),true⟩,⟨(.ofNat (nat_lit 11496409319238)),(.ofNat (nat_lit 11496409358843)),true⟩,⟨(.ofNat (nat_lit 23910505445197)),(.ofNat (nat_lit 23910505493142)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 127602025525270746787)),(.ofNat (nat_lit 127602025525270749507)),true⟩⟩

theorem page140 : Span 1400 1410 list140 total140 :=
  ⟨.link (by decide +kernel) Page140.sums1400 <|
    .link (by decide +kernel) Page140.sums1401 <|
    .link (by decide +kernel) Page140.sums1402 <|
    .link (by decide +kernel) Page140.sums1403 <|
    .link (by decide +kernel) Page140.sums1404 <|
    .link (by decide +kernel) Page140.sums1405 <|
    .link (by decide +kernel) Page140.sums1406 <|
    .link (by decide +kernel) Page140.sums1407 <|
    .link (by decide +kernel) Page140.sums1408 <|
    .link (by decide +kernel) Page140.sums1409 <| .nil 1410,
    by decide +kernel⟩

noncomputable def list144 : List Wide := [Page144.cells1440,Page144.cells1441,Page144.cells1442,Page144.cells1443,Page144.cells1444,Page144.cells1445,Page144.cells1446,Page144.cells1447,Page144.cells1448,Page144.cells1449]

noncomputable def total144 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 321890465492)),(.ofNat (nat_lit 321890497505)),true⟩,⟨(.ofNat (nat_lit 740655041583)),(.ofNat (nat_lit 740655073596)),true⟩,⟨(.ofNat (nat_lit 1065180871103950)),(.ofNat (nat_lit 1065180871135960)),true⟩,⟨(.ofNat (nat_lit 393764471642696)),(.ofNat (nat_lit 393764471674706)),true⟩,⟨(.ofNat (nat_lit 84263090775715)),(.ofNat (nat_lit 84263090807727)),true⟩,⟨(.ofNat (nat_lit 152356325043480)),(.ofNat (nat_lit 152356325075491)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9382997975670799)),(.ofNat (nat_lit 9382997981753852)),true⟩,⟨(.ofNat (nat_lit 3467033375055287)),(.ofNat (nat_lit 3467033377699115)),true⟩,⟨(.ofNat (nat_lit 750210746956425)),(.ofNat (nat_lit 750210747634877)),true⟩,⟨(.ofNat (nat_lit 1314340429984666)),(.ofNat (nat_lit 1314340431061945)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 132710704384)),(.ofNat (nat_lit 132710736396)),true⟩,⟨(.ofNat (nat_lit 273551630487)),(.ofNat (nat_lit 273551662499)),true⟩,⟨(.ofNat (nat_lit 82370794332906)),(.ofNat (nat_lit 82370794364919)),true⟩,⟨(.ofNat (nat_lit 36108380953888)),(.ofNat (nat_lit 36108380985902)),true⟩,⟨(.ofNat (nat_lit 7158789496092)),(.ofNat (nat_lit 7158789528104)),true⟩,⟨(.ofNat (nat_lit 14824686945834)),(.ofNat (nat_lit 14824686977845)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 617907491517927)),(.ofNat (nat_lit 617907492007989)),true⟩,⟨(.ofNat (nat_lit 252300389609411)),(.ofNat (nat_lit 252300389826199)),true⟩,⟨(.ofNat (nat_lit 46762648966779)),(.ofNat (nat_lit 46762649032358)),true⟩,⟨(.ofNat (nat_lit 95127117430099)),(.ofNat (nat_lit 95127117530306)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 138177284417697108449)),(.ofNat (nat_lit 138177284417697111170)),true⟩⟩

theorem page144 : Span 1440 1450 list144 total144 :=
  ⟨.link (by decide +kernel) Page144.sums1440 <|
    .link (by decide +kernel) Page144.sums1441 <|
    .link (by decide +kernel) Page144.sums1442 <|
    .link (by decide +kernel) Page144.sums1443 <|
    .link (by decide +kernel) Page144.sums1444 <|
    .link (by decide +kernel) Page144.sums1445 <|
    .link (by decide +kernel) Page144.sums1446 <|
    .link (by decide +kernel) Page144.sums1447 <|
    .link (by decide +kernel) Page144.sums1448 <|
    .link (by decide +kernel) Page144.sums1449 <| .nil 1450,
    by decide +kernel⟩

noncomputable def list148 : List Wide := [Page148.cells1480,Page148.cells1481,Page148.cells1482,Page148.cells1483,Page148.cells1484,Page148.cells1485,Page148.cells1486,Page148.cells1487,Page148.cells1488,Page148.cells1489]

noncomputable def total148 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 476447185368)),(.ofNat (nat_lit 476447217380)),true⟩,⟨(.ofNat (nat_lit 1117566319830)),(.ofNat (nat_lit 1117566351844)),true⟩,⟨(.ofNat (nat_lit 2771164512031677)),(.ofNat (nat_lit 2771164512063687)),true⟩,⟨(.ofNat (nat_lit 1009764043232075)),(.ofNat (nat_lit 1009764043264085)),true⟩,⟨(.ofNat (nat_lit 216732303214171)),(.ofNat (nat_lit 216732303246181)),true⟩,⟨(.ofNat (nat_lit 382628373136911)),(.ofNat (nat_lit 382628373168922)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 28890727615813489)),(.ofNat (nat_lit 28890727636015005)),true⟩,⟨(.ofNat (nat_lit 10499634901858692)),(.ofNat (nat_lit 10499634910210444)),true⟩,⟨(.ofNat (nat_lit 2268749868980086)),(.ofNat (nat_lit 2268749871022038)),true⟩,⟨(.ofNat (nat_lit 3908830848041807)),(.ofNat (nat_lit 3908830851322996)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 278980292877)),(.ofNat (nat_lit 278980324891)),true⟩,⟨(.ofNat (nat_lit 573931547292)),(.ofNat (nat_lit 573931579306)),true⟩,⟨(.ofNat (nat_lit 260209946819374)),(.ofNat (nat_lit 260209946851386)),true⟩,⟨(.ofNat (nat_lit 106812107650415)),(.ofNat (nat_lit 106812107682425)),true⟩,⟨(.ofNat (nat_lit 21466986379802)),(.ofNat (nat_lit 21466986411817)),true⟩,⟨(.ofNat (nat_lit 40107123210566)),(.ofNat (nat_lit 40107123242576)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2143164070139070)),(.ofNat (nat_lit 2143164071990812)),true⟩,⟨(.ofNat (nat_lit 822973938850391)),(.ofNat (nat_lit 822973939569460)),true⟩,⟨(.ofNat (nat_lit 152569473315795)),(.ofNat (nat_lit 152569473470657)),true⟩,⟨(.ofNat (nat_lit 283879845251751)),(.ofNat (nat_lit 283879845513190)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 132024494306986555975)),(.ofNat (nat_lit 132024494306986558695)),true⟩⟩

theorem page148 : Span 1480 1490 list148 total148 :=
  ⟨.link (by decide +kernel) Page148.sums1480 <|
    .link (by decide +kernel) Page148.sums1481 <|
    .link (by decide +kernel) Page148.sums1482 <|
    .link (by decide +kernel) Page148.sums1483 <|
    .link (by decide +kernel) Page148.sums1484 <|
    .link (by decide +kernel) Page148.sums1485 <|
    .link (by decide +kernel) Page148.sums1486 <|
    .link (by decide +kernel) Page148.sums1487 <|
    .link (by decide +kernel) Page148.sums1488 <|
    .link (by decide +kernel) Page148.sums1489 <| .nil 1490,
    by decide +kernel⟩

noncomputable def list152 : List Wide := [Page152.cells1520,Page152.cells1521,Page152.cells1522,Page152.cells1523,Page152.cells1524,Page152.cells1525,Page152.cells1526,Page152.cells1527,Page152.cells1528,Page152.cells1529]

noncomputable def total152 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 295576047555)),(.ofNat (nat_lit 295576079567)),true⟩,⟨(.ofNat (nat_lit 680726416359)),(.ofNat (nat_lit 680726448370)),true⟩,⟨(.ofNat (nat_lit 1067828923532967)),(.ofNat (nat_lit 1067828923564979)),true⟩,⟨(.ofNat (nat_lit 384993499808774)),(.ofNat (nat_lit 384993499840787)),true⟩,⟨(.ofNat (nat_lit 85097882112518)),(.ofNat (nat_lit 85097882144530)),true⟩,⟨(.ofNat (nat_lit 147316788748105)),(.ofNat (nat_lit 147316788780116)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9310942698910605)),(.ofNat (nat_lit 9310942704908255)),true⟩,⟨(.ofNat (nat_lit 3385734907815288)),(.ofNat (nat_lit 3385734910406177)),true⟩,⟨(.ofNat (nat_lit 750961695065972)),(.ofNat (nat_lit 750961695743194)),true⟩,⟨(.ofNat (nat_lit 1276972396426515)),(.ofNat (nat_lit 1276972397485384)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 115783632865)),(.ofNat (nat_lit 115783664875)),true⟩,⟨(.ofNat (nat_lit 237882779853)),(.ofNat (nat_lit 237882811864)),true⟩,⟨(.ofNat (nat_lit 68624677402499)),(.ofNat (nat_lit 68624677434511)),true⟩,⟨(.ofNat (nat_lit 26414969961013)),(.ofNat (nat_lit 26414969993023)),true⟩,⟨(.ofNat (nat_lit 6517794853028)),(.ofNat (nat_lit 6517794885041)),true⟩,⟨(.ofNat (nat_lit 11285003610612)),(.ofNat (nat_lit 11285003642624)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 513077422219502)),(.ofNat (nat_lit 513077422686963)),true⟩,⟨(.ofNat (nat_lit 182267575045734)),(.ofNat (nat_lit 182267575227370)),true⟩,⟨(.ofNat (nat_lit 42771376214126)),(.ofNat (nat_lit 42771376280812)),true⟩,⟨(.ofNat (nat_lit 71309253865464)),(.ofNat (nat_lit 71309253955636)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 124846049764902310812)),(.ofNat (nat_lit 124846049764902313532)),true⟩⟩

theorem page152 : Span 1520 1530 list152 total152 :=
  ⟨.link (by decide +kernel) Page152.sums1520 <|
    .link (by decide +kernel) Page152.sums1521 <|
    .link (by decide +kernel) Page152.sums1522 <|
    .link (by decide +kernel) Page152.sums1523 <|
    .link (by decide +kernel) Page152.sums1524 <|
    .link (by decide +kernel) Page152.sums1525 <|
    .link (by decide +kernel) Page152.sums1526 <|
    .link (by decide +kernel) Page152.sums1527 <|
    .link (by decide +kernel) Page152.sums1528 <|
    .link (by decide +kernel) Page152.sums1529 <| .nil 1530,
    by decide +kernel⟩

noncomputable def list156 : List Wide := [Page156.cells1560,Page156.cells1561,Page156.cells1562,Page156.cells1563,Page156.cells1564,Page156.cells1565,Page156.cells1566,Page156.cells1567,Page156.cells1568,Page156.cells1569]

noncomputable def total156 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 249358520726)),(.ofNat (nat_lit 249358552738)),true⟩,⟨(.ofNat (nat_lit 573829446987)),(.ofNat (nat_lit 573829478998)),true⟩,⟨(.ofNat (nat_lit 1003986589071582)),(.ofNat (nat_lit 1003986589103594)),true⟩,⟨(.ofNat (nat_lit 359647868188299)),(.ofNat (nat_lit 359647868220310)),true⟩,⟨(.ofNat (nat_lit 79852041003708)),(.ofNat (nat_lit 79852041035719)),true⟩,⟨(.ofNat (nat_lit 136191304868912)),(.ofNat (nat_lit 136191304900924)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8733236469047269)),(.ofNat (nat_lit 8733236474683426)),true⟩,⟨(.ofNat (nat_lit 3163331178201113)),(.ofNat (nat_lit 3163331180630378)),true⟩,⟨(.ofNat (nat_lit 703771508623575)),(.ofNat (nat_lit 703771509261315)),true⟩,⟨(.ofNat (nat_lit 1185886858407768)),(.ofNat (nat_lit 1185886859398391)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 97488692934)),(.ofNat (nat_lit 97488724946)),true⟩,⟨(.ofNat (nat_lit 200342121895)),(.ofNat (nat_lit 200342153907)),true⟩,⟨(.ofNat (nat_lit 63757068743814)),(.ofNat (nat_lit 63757068775826)),true⟩,⟨(.ofNat (nat_lit 23836650518806)),(.ofNat (nat_lit 23836650550817)),true⟩,⟨(.ofNat (nat_lit 6092243803167)),(.ofNat (nat_lit 6092243835177)),true⟩,⟨(.ofNat (nat_lit 9903938401471)),(.ofNat (nat_lit 9903938433481)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 477566380079372)),(.ofNat (nat_lit 477566380517225)),true⟩,⟨(.ofNat (nat_lit 165406857716986)),(.ofNat (nat_lit 165406857885130)),true⟩,⟨(.ofNat (nat_lit 40127115181737)),(.ofNat (nat_lit 40127115246392)),true⟩,⟨(.ofNat (nat_lit 63029797534093)),(.ofNat (nat_lit 63029797617651)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 123501087952929280007)),(.ofNat (nat_lit 123501087952929282729)),true⟩⟩

theorem page156 : Span 1560 1570 list156 total156 :=
  ⟨.link (by decide +kernel) Page156.sums1560 <|
    .link (by decide +kernel) Page156.sums1561 <|
    .link (by decide +kernel) Page156.sums1562 <|
    .link (by decide +kernel) Page156.sums1563 <|
    .link (by decide +kernel) Page156.sums1564 <|
    .link (by decide +kernel) Page156.sums1565 <|
    .link (by decide +kernel) Page156.sums1566 <|
    .link (by decide +kernel) Page156.sums1567 <|
    .link (by decide +kernel) Page156.sums1568 <|
    .link (by decide +kernel) Page156.sums1569 <| .nil 1570,
    by decide +kernel⟩

noncomputable def list160 : List Wide := [Page160.cells1600,Page160.cells1601,Page160.cells1602,Page160.cells1603,Page160.cells1604,Page160.cells1605,Page160.cells1606,Page160.cells1607,Page160.cells1608,Page160.cells1609]

noncomputable def total160 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 276629836138)),(.ofNat (nat_lit 276629868149)),true⟩,⟨(.ofNat (nat_lit 639867678444)),(.ofNat (nat_lit 639867710455)),true⟩,⟨(.ofNat (nat_lit 1124189606369598)),(.ofNat (nat_lit 1124189606401609)),true⟩,⟨(.ofNat (nat_lit 405254047184374)),(.ofNat (nat_lit 405254047216384)),true⟩,⟨(.ofNat (nat_lit 88908441240268)),(.ofNat (nat_lit 88908441272279)),true⟩,⟨(.ofNat (nat_lit 153996505077280)),(.ofNat (nat_lit 153996505109292)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9837564395846567)),(.ofNat (nat_lit 9837564402260299)),true⟩,⟨(.ofNat (nat_lit 3573901458723899)),(.ofNat (nat_lit 3573901461476600)),true⟩,⟨(.ofNat (nat_lit 787577859146692)),(.ofNat (nat_lit 787577859860531)),true⟩,⟨(.ofNat (nat_lit 1340934465718695)),(.ofNat (nat_lit 1340934466834502)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 144681833480)),(.ofNat (nat_lit 144681865491)),true⟩,⟨(.ofNat (nat_lit 297824729283)),(.ofNat (nat_lit 297824761294)),true⟩,⟨(.ofNat (nat_lit 96607300296862)),(.ofNat (nat_lit 96607300328873)),true⟩,⟨(.ofNat (nat_lit 35481038495541)),(.ofNat (nat_lit 35481038527552)),true⟩,⟨(.ofNat (nat_lit 8566324500188)),(.ofNat (nat_lit 8566324532201)),true⟩,⟨(.ofNat (nat_lit 14167807730729)),(.ofNat (nat_lit 14167807762741)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 704582597711977)),(.ofNat (nat_lit 704582598343094)),true⟩,⟨(.ofNat (nat_lit 238263383374556)),(.ofNat (nat_lit 238263383599179)),true⟩,⟨(.ofNat (nat_lit 53979430691569)),(.ofNat (nat_lit 53979430766146)),true⟩,⟨(.ofNat (nat_lit 86610829732388)),(.ofNat (nat_lit 86610829832421)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 113144109389617339665)),(.ofNat (nat_lit 113144109389617342386)),true⟩⟩

theorem page160 : Span 1600 1610 list160 total160 :=
  ⟨.link (by decide +kernel) Page160.sums1600 <|
    .link (by decide +kernel) Page160.sums1601 <|
    .link (by decide +kernel) Page160.sums1602 <|
    .link (by decide +kernel) Page160.sums1603 <|
    .link (by decide +kernel) Page160.sums1604 <|
    .link (by decide +kernel) Page160.sums1605 <|
    .link (by decide +kernel) Page160.sums1606 <|
    .link (by decide +kernel) Page160.sums1607 <|
    .link (by decide +kernel) Page160.sums1608 <|
    .link (by decide +kernel) Page160.sums1609 <| .nil 1610,
    by decide +kernel⟩

noncomputable def list164 : List Wide := [Page164.cells1640,Page164.cells1641,Page164.cells1642,Page164.cells1643,Page164.cells1644,Page164.cells1645,Page164.cells1646,Page164.cells1647,Page164.cells1648,Page164.cells1649]

noncomputable def total164 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 238189907113)),(.ofNat (nat_lit 238189939125)),true⟩,⟨(.ofNat (nat_lit 548580045877)),(.ofNat (nat_lit 548580077889)),true⟩,⟨(.ofNat (nat_lit 888842456937822)),(.ofNat (nat_lit 888842456969832)),true⟩,⟨(.ofNat (nat_lit 317780818410612)),(.ofNat (nat_lit 317780818442622)),true⟩,⟨(.ofNat (nat_lit 70103468584297)),(.ofNat (nat_lit 70103468616307)),true⟩,⟨(.ofNat (nat_lit 119715677056352)),(.ofNat (nat_lit 119715677088364)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 7328777569302090)),(.ofNat (nat_lit 7328777574007161)),true⟩,⟨(.ofNat (nat_lit 2654479517402825)),(.ofNat (nat_lit 2654479519443940)),true⟩,⟨(.ofNat (nat_lit 587937780123849)),(.ofNat (nat_lit 587937780664372)),true⟩,⟨(.ofNat (nat_lit 992425754439885)),(.ofNat (nat_lit 992425755274033)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 79236663679)),(.ofNat (nat_lit 79236695693)),true⟩,⟨(.ofNat (nat_lit 163692394029)),(.ofNat (nat_lit 163692426040)),true⟩,⟨(.ofNat (nat_lit 55971699034640)),(.ofNat (nat_lit 55971699066651)),true⟩,⟨(.ofNat (nat_lit 19115247800539)),(.ofNat (nat_lit 19115247832550)),true⟩,⟨(.ofNat (nat_lit 4868298152168)),(.ofNat (nat_lit 4868298184179)),true⟩,⟨(.ofNat (nat_lit 7368864653254)),(.ofNat (nat_lit 7368864685265)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 406456127608389)),(.ofNat (nat_lit 406456127983349)),true⟩,⟨(.ofNat (nat_lit 128112060233742)),(.ofNat (nat_lit 128112060367820)),true⟩,⟨(.ofNat (nat_lit 30469343554795)),(.ofNat (nat_lit 30469343610189)),true⟩,⟨(.ofNat (nat_lit 44760467005850)),(.ofNat (nat_lit 44760467072368)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 108717290815135482233)),(.ofNat (nat_lit 108717290815135484954)),true⟩⟩

theorem page164 : Span 1640 1650 list164 total164 :=
  ⟨.link (by decide +kernel) Page164.sums1640 <|
    .link (by decide +kernel) Page164.sums1641 <|
    .link (by decide +kernel) Page164.sums1642 <|
    .link (by decide +kernel) Page164.sums1643 <|
    .link (by decide +kernel) Page164.sums1644 <|
    .link (by decide +kernel) Page164.sums1645 <|
    .link (by decide +kernel) Page164.sums1646 <|
    .link (by decide +kernel) Page164.sums1647 <|
    .link (by decide +kernel) Page164.sums1648 <|
    .link (by decide +kernel) Page164.sums1649 <| .nil 1650,
    by decide +kernel⟩

noncomputable def list168 : List Wide := [Page168.cells1680,Page168.cells1681,Page168.cells1682,Page168.cells1683,Page168.cells1684,Page168.cells1685,Page168.cells1686,Page168.cells1687,Page168.cells1688,Page168.cells1689]

noncomputable def total168 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 336647185543)),(.ofNat (nat_lit 336647217555)),true⟩,⟨(.ofNat (nat_lit 787642415497)),(.ofNat (nat_lit 787642447508)),true⟩,⟨(.ofNat (nat_lit 1963501852749407)),(.ofNat (nat_lit 1963501852781419)),true⟩,⟨(.ofNat (nat_lit 700281115480764)),(.ofNat (nat_lit 700281115512775)),true⟩,⟨(.ofNat (nat_lit 154070716064822)),(.ofNat (nat_lit 154070716096834)),true⟩,⟨(.ofNat (nat_lit 262022453139819)),(.ofNat (nat_lit 262022453171831)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 19292936600417586)),(.ofNat (nat_lit 19292936613648847)),true⟩,⟨(.ofNat (nat_lit 6927889195688339)),(.ofNat (nat_lit 6927889201165353)),true⟩,⟨(.ofNat (nat_lit 1524430846964857)),(.ofNat (nat_lit 1524430848338965)),true⟩,⟨(.ofNat (nat_lit 2565030518283508)),(.ofNat (nat_lit 2565030520446240)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 187675623204)),(.ofNat (nat_lit 187675655216)),true⟩,⟨(.ofNat (nat_lit 386182599192)),(.ofNat (nat_lit 386182631204)),true⟩,⟨(.ofNat (nat_lit 178110276838424)),(.ofNat (nat_lit 178110276870437)),true⟩,⟨(.ofNat (nat_lit 59727630992834)),(.ofNat (nat_lit 59727631024845)),true⟩,⟨(.ofNat (nat_lit 15193508215746)),(.ofNat (nat_lit 15193508247757)),true⟩,⟨(.ofNat (nat_lit 21954181953634)),(.ofNat (nat_lit 21954181985647)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1410332247813214)),(.ofNat (nat_lit 1410332249190135)),true⟩,⟨(.ofNat (nat_lit 435471339769190)),(.ofNat (nat_lit 435471340193548)),true⟩,⟨(.ofNat (nat_lit 102887238801123)),(.ofNat (nat_lit 102887238922154)),true⟩,⟨(.ofNat (nat_lit 144967287577682)),(.ofNat (nat_lit 144967287734617)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 108316314534770403852)),(.ofNat (nat_lit 108316314534770406572)),true⟩⟩

theorem page168 : Span 1680 1690 list168 total168 :=
  ⟨.link (by decide +kernel) Page168.sums1680 <|
    .link (by decide +kernel) Page168.sums1681 <|
    .link (by decide +kernel) Page168.sums1682 <|
    .link (by decide +kernel) Page168.sums1683 <|
    .link (by decide +kernel) Page168.sums1684 <|
    .link (by decide +kernel) Page168.sums1685 <|
    .link (by decide +kernel) Page168.sums1686 <|
    .link (by decide +kernel) Page168.sums1687 <|
    .link (by decide +kernel) Page168.sums1688 <|
    .link (by decide +kernel) Page168.sums1689 <| .nil 1690,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.InTwoParts

/-! # Places 47000 to 47099

Chunks 4700 to 4709 of `mixedCut`, each in two declarations. -/
@[expose] public section
namespace Domino.Motif.Bind.Page470
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells4700 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 459636181)),(.ofNat (nat_lit 459639383)),true⟩,
      ⟨(.ofNat (nat_lit 1268397936)),(.ofNat (nat_lit 1268401138)),true⟩,
      ⟨(.ofNat (nat_lit 10398000751884)),(.ofNat (nat_lit 10398000755085)),true⟩,
      ⟨(.ofNat (nat_lit 3608331669641)),(.ofNat (nat_lit 3608331672843)),true⟩,
      ⟨(.ofNat (nat_lit 816683269649)),(.ofNat (nat_lit 816683272850)),true⟩,
      ⟨(.ofNat (nat_lit 1299242435273)),(.ofNat (nat_lit 1299242438474)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 80413463205399)),(.ofNat (nat_lit 80413463250517)),true⟩,
      ⟨(.ofNat (nat_lit 28696626084471)),(.ofNat (nat_lit 28696626106557)),true⟩,
      ⟨(.ofNat (nat_lit 6549664474052)),(.ofNat (nat_lit 6549664482239)),true⟩,
      ⟨(.ofNat (nat_lit 10492084397621)),(.ofNat (nat_lit 10492084408463)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1534)),(.ofNat (nat_lit 1666)),true⟩,
      ⟨(.negSucc (nat_lit 1429)),(.ofNat (nat_lit 1771)),true⟩,
      ⟨(.ofNat (nat_lit 288638)),(.ofNat (nat_lit 291839)),true⟩,
      ⟨(.ofNat (nat_lit 99683)),(.ofNat (nat_lit 102884)),true⟩,
      ⟨(.ofNat (nat_lit 25880)),(.ofNat (nat_lit 29081)),true⟩,
      ⟨(.ofNat (nat_lit 35228)),(.ofNat (nat_lit 38429)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 2005827)),(.ofNat (nat_lit 2009028)),true⟩,
      ⟨(.ofNat (nat_lit 680741)),(.ofNat (nat_lit 683942)),true⟩,
      ⟨(.ofNat (nat_lit 178042)),(.ofNat (nat_lit 181243)),true⟩,
      ⟨(.ofNat (nat_lit 237084)),(.ofNat (nat_lit 240285)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27497814979862588136)),(.ofNat (nat_lit 27497814979862588408)),true⟩⟩

theorem first4700 : firstAt [(nat_lit 47000),(nat_lit 47001),(nat_lit 47002),(nat_lit 47003),(nat_lit 47004)]
    [(nat_lit 12288950105977867660853049674770222040624),(nat_lit 12288950106005692303286944084432604920326),(nat_lit 12288950433042856915269407247678992815980),(nat_lit 12288950218692428003463556170426680224159),(nat_lit 12288950131486920265963909305551279018137),(nat_lit 12288950146138056177034687647400884091868),(nat_lit 12288950105961746452881971856443791220958),(nat_lit 12288950105961746452881971856443791220958),(nat_lit 12288952257778331702176063322549933980791),(nat_lit 12288950874088858589240202223861382425899),(nat_lit 12288950282675396792629313805145492362999),(nat_lit 12288950385839869535123021548675119709820)]
    [(nat_lit 10409145626913824546),(nat_lit 10409145626913824546),(nat_lit 10409145626913824546),(nat_lit 10409145626913824546),(nat_lit 10409145626913824546),(nat_lit 10409145626913824546),(nat_lit 20818291253827649092),(nat_lit 20818291253827649092),(nat_lit 1045737511611355277438776),(nat_lit 493076877675058792212850),(nat_lit 133401601443332228306104),(nat_lit 202262149219415737441778)]
    (nat_lit 10409145626913824546)
    [(nat_lit 4448667864475347584387632377228202),(nat_lit 4448667864482903910163104035716032),(nat_lit 4448667885518860090268639034639696),(nat_lit 4448667871812447543623670055157629),(nat_lit 4448667866461849509311733701919620),(nat_lit 4448667867138645039143403637677665),(nat_lit 4448667864470568526373499486042954),(nat_lit 4448667864470568526373499486042954),(nat_lit 4448668009855181380596722031507645),(nat_lit 4448667913867838010322821576864734),(nat_lit 4448667877470974694747207701748415),(nat_lit 4448667881740587176056378458462843)]
    [(nat_lit 3768168252598),(nat_lit 3768168252598),(nat_lit 3768168252598),(nat_lit 3768168252598),(nat_lit 3768168252598),(nat_lit 3768168252598),(nat_lit 7536336505196),(nat_lit 7536336505196),(nat_lit 43427045516966805),(nat_lit 15146409582823904),(nat_lit 4111973152048301),(nat_lit 5497718398952997)]
    (nat_lit 3768168252598) = true := by decide +kernel

theorem sums4700 : chunkAt [(nat_lit 47000),(nat_lit 47001),(nat_lit 47002),(nat_lit 47003),(nat_lit 47004),(nat_lit 47005),(nat_lit 47006),(nat_lit 47007),(nat_lit 47008),(nat_lit 47009)] cells4700 = true :=
  chunk_split (I := [(nat_lit 47000),(nat_lit 47001),(nat_lit 47002),(nat_lit 47003),(nat_lit 47004)]) (J := [(nat_lit 47005),(nat_lit 47006),(nat_lit 47007),(nat_lit 47008),(nat_lit 47009)]) first4700 (by decide +kernel)

noncomputable def cells4701 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 436747911)),(.ofNat (nat_lit 436751113)),true⟩,
      ⟨(.ofNat (nat_lit 1200223322)),(.ofNat (nat_lit 1200226523)),true⟩,
      ⟨(.ofNat (nat_lit 10772089677217)),(.ofNat (nat_lit 10772089680418)),true⟩,
      ⟨(.ofNat (nat_lit 3726350525509)),(.ofNat (nat_lit 3726350528711)),true⟩,
      ⟨(.ofNat (nat_lit 841265002567)),(.ofNat (nat_lit 841265005768)),true⟩,
      ⟨(.ofNat (nat_lit 1334344002420)),(.ofNat (nat_lit 1334344005621)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 82305442342878)),(.ofNat (nat_lit 82305442389440)),true⟩,
      ⟨(.ofNat (nat_lit 29321232536530)),(.ofNat (nat_lit 29321232559221)),true⟩,
      ⟨(.ofNat (nat_lit 6683172384360)),(.ofNat (nat_lit 6683172392696)),true⟩,
      ⟨(.ofNat (nat_lit 10688003347746)),(.ofNat (nat_lit 10688003358816)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1571)),(.ofNat (nat_lit 1629)),true⟩,
      ⟨(.negSucc (nat_lit 1527)),(.ofNat (nat_lit 1673)),true⟩,
      ⟨(.ofNat (nat_lit 117878)),(.ofNat (nat_lit 121079)),true⟩,
      ⟨(.ofNat (nat_lit 39760)),(.ofNat (nat_lit 42961)),true⟩,
      ⟨(.ofNat (nat_lit 9535)),(.ofNat (nat_lit 12736)),true⟩,
      ⟨(.ofNat (nat_lit 13240)),(.ofNat (nat_lit 16441)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 771048)),(.ofNat (nat_lit 774249)),true⟩,
      ⟨(.ofNat (nat_lit 259145)),(.ofNat (nat_lit 262346)),true⟩,
      ⟨(.ofNat (nat_lit 66533)),(.ofNat (nat_lit 69734)),true⟩,
      ⟨(.ofNat (nat_lit 88541)),(.ofNat (nat_lit 91742)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27145220326201789418)),(.ofNat (nat_lit 27145220326201789690)),true⟩⟩

theorem first4701 : firstAt [(nat_lit 47010),(nat_lit 47011),(nat_lit 47012),(nat_lit 47013),(nat_lit 47014)]
    [(nat_lit 12071181929430325367661515261930393073263),(nat_lit 12071181929461259559847986010390998106321),(nat_lit 12071182408502882084681556702209749040485),(nat_lit 12071182095596263373669199611002539075184),(nat_lit 12071181966870479722487561920272498643399),(nat_lit 12071181989164766656873286649800340953638),(nat_lit 12071181929412822304757705290396957621422),(nat_lit 12071181929412822304757705290396957621422),(nat_lit 12071185926735364386658242233982314743556),(nat_lit 12071183352194855139567053076675297234831),(nat_lit 12071182252177001563837614103286304230329),(nat_lit 12071182448423448551686085446525106183176)]
    [(nat_lit 10224688806513394514),(nat_lit 10224688806513394514),(nat_lit 10224688806513394514),(nat_lit 10224688806513394514),(nat_lit 10224688806513394514),(nat_lit 10224688806513394514),(nat_lit 20449377613026789028),(nat_lit 20449377613026789028),(nat_lit 2190376547334116857266656),(nat_lit 962431432661313633351345),(nat_lit 250268481272009391638887),(nat_lit 385607023215648785174788)]
    (nat_lit 10224688806513394514)
    [(nat_lit 1132398024697913813676106205782224),(nat_lit 1132398024699448076369126159206432),(nat_lit 1132398028809641939614966646204450),(nat_lit 1132398026118596253676152747911239),(nat_lit 1132398025079302575961351931688228),(nat_lit 1132398025206180776482850612616767),(nat_lit 1132398024696943457098435848737052),(nat_lit 1132398024696943457098435848737052),(nat_lit 1132398051297021187944182590703239),(nat_lit 1132398033662192657729804413555151),(nat_lit 1132398027037245938603041776320377),(nat_lit 1132398027791580371384890454060314)]
    [(nat_lit 959178436324),(nat_lit 959178436324),(nat_lit 959178436324),(nat_lit 959178436324),(nat_lit 959178436324),(nat_lit 959178436324),(nat_lit 1918356872648),(nat_lit 1918356872648),(nat_lit 7218340515826388),(nat_lit 2499374057399434),(nat_lit 674078422052927),(nat_lit 896705291963250)]
    (nat_lit 959178436324) = true := by decide +kernel

theorem sums4701 : chunkAt [(nat_lit 47010),(nat_lit 47011),(nat_lit 47012),(nat_lit 47013),(nat_lit 47014),(nat_lit 47015),(nat_lit 47016),(nat_lit 47017),(nat_lit 47018),(nat_lit 47019)] cells4701 = true :=
  chunk_split (I := [(nat_lit 47010),(nat_lit 47011),(nat_lit 47012),(nat_lit 47013),(nat_lit 47014)]) (J := [(nat_lit 47015),(nat_lit 47016),(nat_lit 47017),(nat_lit 47018),(nat_lit 47019)]) first4701 (by decide +kernel)

noncomputable def cells4702 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 412833591)),(.ofNat (nat_lit 412836793)),true⟩,
      ⟨(.ofNat (nat_lit 1126221656)),(.ofNat (nat_lit 1126224857)),true⟩,
      ⟨(.ofNat (nat_lit 9736822035586)),(.ofNat (nat_lit 9736822038787)),true⟩,
      ⟨(.ofNat (nat_lit 3355575472393)),(.ofNat (nat_lit 3355575475594)),true⟩,
      ⟨(.ofNat (nat_lit 758700349941)),(.ofNat (nat_lit 758700353142)),true⟩,
      ⟨(.ofNat (nat_lit 1194113777833)),(.ofNat (nat_lit 1194113781034)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 66108746038107)),(.ofNat (nat_lit 66108746074108)),true⟩,
      ⟨(.ofNat (nat_lit 23575522463224)),(.ofNat (nat_lit 23575522481701)),true⟩,
      ⟨(.ofNat (nat_lit 5409235040424)),(.ofNat (nat_lit 5409235047730)),true⟩,
      ⟨(.ofNat (nat_lit 8577897345226)),(.ofNat (nat_lit 8577897354665)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1574)),(.ofNat (nat_lit 1626)),true⟩,
      ⟨(.negSucc (nat_lit 1534)),(.ofNat (nat_lit 1666)),true⟩,
      ⟨(.ofNat (nat_lit 114474)),(.ofNat (nat_lit 117675)),true⟩,
      ⟨(.ofNat (nat_lit 38531)),(.ofNat (nat_lit 41732)),true⟩,
      ⟨(.ofNat (nat_lit 9187)),(.ofNat (nat_lit 12388)),true⟩,
      ⟨(.ofNat (nat_lit 12737)),(.ofNat (nat_lit 15938)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 737671)),(.ofNat (nat_lit 740872)),true⟩,
      ⟨(.ofNat (nat_lit 247679)),(.ofNat (nat_lit 250880)),true⟩,
      ⟨(.ofNat (nat_lit 63455)),(.ofNat (nat_lit 66656)),true⟩,
      ⟨(.ofNat (nat_lit 84319)),(.ofNat (nat_lit 87520)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27630291383045883410)),(.ofNat (nat_lit 27630291383045883683)),true⟩⟩

theorem first4702 : firstAt [(nat_lit 47020),(nat_lit 47021),(nat_lit 47022),(nat_lit 47023),(nat_lit 47024)]
    [(nat_lit 11946944072003489186276819036399039273476),(nat_lit 11946944072029737185031804417781252736924),(nat_lit 11946944437729840731365492600457298285892),(nat_lit 11946944198296508212180155891968178152226),(nat_lit 11946944100533601055558391953707796472075),(nat_lit 11946944117087440078082029344841717067883),(nat_lit 11946944071988393729688645114761195132637),(nat_lit 11946944071988393729688645114761195132637),(nat_lit 11946946712702235788057915762655472578180),(nat_lit 11946945013326468128408296634162761440895),(nat_lit 11946944287255729635227982957036267943756),(nat_lit 11946944414863901838553938522968356249512)]
    [(nat_lit 10119455247978621219),(nat_lit 10119455247978621219),(nat_lit 10119455247978621219),(nat_lit 10119455247978621219),(nat_lit 10119455247978621219),(nat_lit 10119455247978621219),(nat_lit 20238910495957242438),(nat_lit 20238910495957242438),(nat_lit 1349723858702787907330898),(nat_lit 617054621904761277235379),(nat_lit 164164890805702316271465),(nat_lit 250504264196772285406349)]
    (nat_lit 10119455247978621219)
    [(nat_lit 1030785287884010872384047839424246),(nat_lit 1030785287885441063694545394532343),(nat_lit 1030785291875673854160299486678793),(nat_lit 1030785289271612611315323594561043),(nat_lit 1030785288258259855059860479219338),(nat_lit 1030785288383470224560769793702886),(nat_lit 1030785287883106336575533567207586),(nat_lit 1030785287883106336575533567207586),(nat_lit 1030785313958884784063799827167399),(nat_lit 1030785296725866026452593965321671),(nat_lit 1030785290203306465917523175648051),(nat_lit 1030785290955693892162022199281455)]
    [(nat_lit 873109100382),(nat_lit 873109100382),(nat_lit 873109100382),(nat_lit 873109100382),(nat_lit 873109100382),(nat_lit 873109100382),(nat_lit 1746218200764),(nat_lit 1746218200764),(nat_lit 7213491834074992),(nat_lit 2519909075699219),(nat_lit 684264478495292),(nat_lit 911874249747093)]
    (nat_lit 873109100382) = true := by decide +kernel

theorem sums4702 : chunkAt [(nat_lit 47020),(nat_lit 47021),(nat_lit 47022),(nat_lit 47023),(nat_lit 47024),(nat_lit 47025),(nat_lit 47026),(nat_lit 47027),(nat_lit 47028),(nat_lit 47029)] cells4702 = true :=
  chunk_split (I := [(nat_lit 47020),(nat_lit 47021),(nat_lit 47022),(nat_lit 47023),(nat_lit 47024)]) (J := [(nat_lit 47025),(nat_lit 47026),(nat_lit 47027),(nat_lit 47028),(nat_lit 47029)]) first4702 (by decide +kernel)

noncomputable def cells4703 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 548723280)),(.ofNat (nat_lit 548726482)),true⟩,
      ⟨(.ofNat (nat_lit 1504263794)),(.ofNat (nat_lit 1504266995)),true⟩,
      ⟨(.ofNat (nat_lit 13911000616203)),(.ofNat (nat_lit 13911000619404)),true⟩,
      ⟨(.ofNat (nat_lit 4805680337734)),(.ofNat (nat_lit 4805680340935)),true⟩,
      ⟨(.ofNat (nat_lit 1086716726884)),(.ofNat (nat_lit 1086716730085)),true⟩,
      ⟨(.ofNat (nat_lit 1716157938843)),(.ofNat (nat_lit 1716157942044)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 99619449805304)),(.ofNat (nat_lit 99619449858599)),true⟩,
      ⟨(.ofNat (nat_lit 35527981279708)),(.ofNat (nat_lit 35527981305945)),true⟩,
      ⟨(.ofNat (nat_lit 8133563689765)),(.ofNat (nat_lit 8133563699115)),true⟩,
      ⟨(.ofNat (nat_lit 12943105895173)),(.ofNat (nat_lit 12943105907745)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1466)),(.ofNat (nat_lit 1734)),true⟩,
      ⟨(.negSucc (nat_lit 1255)),(.ofNat (nat_lit 1945)),true⟩,
      ⟨(.ofNat (nat_lit 648329)),(.ofNat (nat_lit 651530)),true⟩,
      ⟨(.ofNat (nat_lit 227424)),(.ofNat (nat_lit 230625)),true⟩,
      ⟨(.ofNat (nat_lit 61040)),(.ofNat (nat_lit 64241)),true⟩,
      ⟨(.ofNat (nat_lit 82244)),(.ofNat (nat_lit 85445)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 4670562)),(.ofNat (nat_lit 4673763)),true⟩,
      ⟨(.ofNat (nat_lit 1601101)),(.ofNat (nat_lit 1604302)),true⟩,
      ⟨(.ofNat (nat_lit 423814)),(.ofNat (nat_lit 427015)),true⟩,
      ⟨(.ofNat (nat_lit 562919)),(.ofNat (nat_lit 566120)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 28966830743453980033)),(.ofNat (nat_lit 28966830743453980305)),true⟩⟩

theorem first4703 : firstAt [(nat_lit 47030),(nat_lit 47031),(nat_lit 47032),(nat_lit 47033),(nat_lit 47034)]
    [(nat_lit 12629764419213445885699927423502443400653),(nat_lit 12629764419247674970192494548211166461458),(nat_lit 12629764931909675042759548979100075098802),(nat_lit 12629764595214191194941256409726519497672),(nat_lit 12629764458984156108681214907020555505372),(nat_lit 12629764481444404029206895570121573780896),(nat_lit 12629764419193472582639696677533053392437),(nat_lit 12629764419193472582639696677533053392437),(nat_lit 12629767601284852088010430492512849425570),(nat_lit 12629765554128983900694799971544099919878),(nat_lit 12629764680805847050286646529160858746385),(nat_lit 12629764831133002951251760178887964015227)]
    [(nat_lit 10697826579116943819),(nat_lit 10697826579116943819),(nat_lit 10697826579116943819),(nat_lit 10697826579116943819),(nat_lit 10697826579116943819),(nat_lit 10697826579116943819),(nat_lit 21395653158233887638),(nat_lit 21395653158233887638),(nat_lit 1511753965433653825471171),(nat_lit 724067646915424718996037),(nat_lit 197360424497806329311047),(nat_lit 297999295721671587469414)]
    (nat_lit 10697826579116943819)
    [(nat_lit 2030718054669628103634303497159728),(nat_lit 2030718054673985838523444528312209),(nat_lit 2030718069489611636641646709209263),(nat_lit 2030718059793926577613241944573596),(nat_lit 2030718056046559284396399397730511),(nat_lit 2030718056496122494695901473649187),(nat_lit 2030718054666872019731002516590201),(nat_lit 2030718054666872019731002516590201),(nat_lit 2030718154424649497751393215298131),(nat_lit 2030718088335733475161735322203966),(nat_lit 2030718063468836996357958658189692),(nat_lit 2030718066268401891823494588751587)]
    [(nat_lit 1720085098887),(nat_lit 1720085098887),(nat_lit 1720085098887),(nat_lit 1720085098887),(nat_lit 1720085098887),(nat_lit 1720085098887),(nat_lit 3440170197774),(nat_lit 3440170197774),(nat_lit 28382066925936841),(nat_lit 9820491449638491),(nat_lit 2646116720478305),(nat_lit 3501919081989664)]
    (nat_lit 1720085098887) = true := by decide +kernel

theorem sums4703 : chunkAt [(nat_lit 47030),(nat_lit 47031),(nat_lit 47032),(nat_lit 47033),(nat_lit 47034),(nat_lit 47035),(nat_lit 47036),(nat_lit 47037),(nat_lit 47038),(nat_lit 47039)] cells4703 = true :=
  chunk_split (I := [(nat_lit 47030),(nat_lit 47031),(nat_lit 47032),(nat_lit 47033),(nat_lit 47034)]) (J := [(nat_lit 47035),(nat_lit 47036),(nat_lit 47037),(nat_lit 47038),(nat_lit 47039)]) first4703 (by decide +kernel)

noncomputable def cells4704 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 548714103)),(.ofNat (nat_lit 548717305)),true⟩,
      ⟨(.ofNat (nat_lit 1533670237)),(.ofNat (nat_lit 1533673438)),true⟩,
      ⟨(.ofNat (nat_lit 14216407769140)),(.ofNat (nat_lit 14216407772342)),true⟩,
      ⟨(.ofNat (nat_lit 4969377387594)),(.ofNat (nat_lit 4969377390795)),true⟩,
      ⟨(.ofNat (nat_lit 1124394062944)),(.ofNat (nat_lit 1124394066146)),true⟩,
      ⟨(.ofNat (nat_lit 1808094457246)),(.ofNat (nat_lit 1808094460447)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 128117604032743)),(.ofNat (nat_lit 128117604106803)),true⟩,
      ⟨(.ofNat (nat_lit 45712125633547)),(.ofNat (nat_lit 45712125667540)),true⟩,
      ⟨(.ofNat (nat_lit 10365201652633)),(.ofNat (nat_lit 10365201663790)),true⟩,
      ⟨(.ofNat (nat_lit 16758232880171)),(.ofNat (nat_lit 16758232895683)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1489)),(.ofNat (nat_lit 1711)),true⟩,
      ⟨(.negSucc (nat_lit 1314)),(.ofNat (nat_lit 1886)),true⟩,
      ⟨(.ofNat (nat_lit 473000)),(.ofNat (nat_lit 476201)),true⟩,
      ⟨(.ofNat (nat_lit 172364)),(.ofNat (nat_lit 175565)),true⟩,
      ⟨(.ofNat (nat_lit 47230)),(.ofNat (nat_lit 50431)),true⟩,
      ⟨(.ofNat (nat_lit 65328)),(.ofNat (nat_lit 68529)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 3766629)),(.ofNat (nat_lit 3769830)),true⟩,
      ⟨(.ofNat (nat_lit 1335106)),(.ofNat (nat_lit 1338307)),true⟩,
      ⟨(.ofNat (nat_lit 361944)),(.ofNat (nat_lit 365145)),true⟩,
      ⟨(.ofNat (nat_lit 489454)),(.ofNat (nat_lit 492655)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27649512553190181192)),(.ofNat (nat_lit 27649512553190181464)),true⟩⟩

theorem first4704 : firstAt [(nat_lit 47040),(nat_lit 47041),(nat_lit 47042),(nat_lit 47043),(nat_lit 47044)]
    [(nat_lit 11969232931565862048532682338865403778100),(nat_lit 11969232931597087488168788663747345181555),(nat_lit 11969233311505914154749133020824497532284),(nat_lit 11969233064267874982486541896282214035473),(nat_lit 11969232961695369605256131354169307975918),(nat_lit 11969232979787293983376633426979802940768),(nat_lit 11969232931548280120337459720979362404848),(nat_lit 11969232931548280120337459720979362404848),(nat_lit 11969236082946564501574101487117852180626),(nat_lit 11969234058271501981318019285021042131081),(nat_lit 11969233188522800202298944940481458807235),(nat_lit 11969233345026906921164572574764412832322)]
    [(nat_lit 10138334646382568976),(nat_lit 10138334646382568976),(nat_lit 10138334646382568976),(nat_lit 10138334646382568976),(nat_lit 10138334646382568976),(nat_lit 10138334646382568976),(nat_lit 20276669292765137952),(nat_lit 20276669292765137952),(nat_lit 1658954441764529890187173),(nat_lit 738831687249040448447074),(nat_lit 193799776736447241662473),(nat_lit 298126500508924068192999)]
    (nat_lit 10138334646382568976)
    [(nat_lit 4609422208559670393932044783307039),(nat_lit 4609422208566621638043349775848103),(nat_lit 4609422223738970960528024483714102),(nat_lit 4609422214119881193478805924118558),(nat_lit 4609422210116502618226604013907238),(nat_lit 4609422210700331893604006220294485),(nat_lit 4609422208555274024603001381341196),(nat_lit 4609422208555274024603001381341196),(nat_lit 4609422319831110978766885703414090),(nat_lit 4609422247916546029661225256840405),(nat_lit 4609422219228841122490144097510852),(nat_lit 4609422222984547068000861278928500)]
    [(nat_lit 3904332478452),(nat_lit 3904332478452),(nat_lit 3904332478452),(nat_lit 3904332478452),(nat_lit 3904332478452),(nat_lit 3904332478452),(nat_lit 7808664956904),(nat_lit 7808664956904),(nat_lit 35897481602953185),(nat_lit 13129889931126261),(nat_lit 3685010116359155),(nat_lit 5022032270118697)]
    (nat_lit 3904332478452) = true := by decide +kernel

theorem sums4704 : chunkAt [(nat_lit 47040),(nat_lit 47041),(nat_lit 47042),(nat_lit 47043),(nat_lit 47044),(nat_lit 47045),(nat_lit 47046),(nat_lit 47047),(nat_lit 47048),(nat_lit 47049)] cells4704 = true :=
  chunk_split (I := [(nat_lit 47040),(nat_lit 47041),(nat_lit 47042),(nat_lit 47043),(nat_lit 47044)]) (J := [(nat_lit 47045),(nat_lit 47046),(nat_lit 47047),(nat_lit 47048),(nat_lit 47049)]) first4704 (by decide +kernel)

noncomputable def cells4705 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 571422173)),(.ofNat (nat_lit 571425374)),true⟩,
      ⟨(.ofNat (nat_lit 1609583136)),(.ofNat (nat_lit 1609586337)),true⟩,
      ⟨(.ofNat (nat_lit 15107625926317)),(.ofNat (nat_lit 15107625929518)),true⟩,
      ⟨(.ofNat (nat_lit 5307518182024)),(.ofNat (nat_lit 5307518185226)),true⟩,
      ⟨(.ofNat (nat_lit 1202291809038)),(.ofNat (nat_lit 1202291812239)),true⟩,
      ⟨(.ofNat (nat_lit 1946341161562)),(.ofNat (nat_lit 1946341164763)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 143401903505299)),(.ofNat (nat_lit 143401903589868)),true⟩,
      ⟨(.ofNat (nat_lit 51250292307438)),(.ofNat (nat_lit 51250292345596)),true⟩,
      ⟨(.ofNat (nat_lit 11603281266588)),(.ofNat (nat_lit 11603281278752)),true⟩,
      ⟨(.ofNat (nat_lit 18855631332809)),(.ofNat (nat_lit 18855631349944)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 899)),(.ofNat (nat_lit 2301)),true⟩,
      ⟨(.ofNat (nat_lit 226)),(.ofNat (nat_lit 3427)),true⟩,
      ⟨(.ofNat (nat_lit 5027839)),(.ofNat (nat_lit 5031040)),true⟩,
      ⟨(.ofNat (nat_lit 1912846)),(.ofNat (nat_lit 1916047)),true⟩,
      ⟨(.ofNat (nat_lit 542394)),(.ofNat (nat_lit 545595)),true⟩,
      ⟨(.ofNat (nat_lit 762715)),(.ofNat (nat_lit 765916)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 49310271)),(.ofNat (nat_lit 49313472)),true⟩,
      ⟨(.ofNat (nat_lit 18184692)),(.ofNat (nat_lit 18187893)),true⟩,
      ⟨(.ofNat (nat_lit 5032485)),(.ofNat (nat_lit 5035686)),true⟩,
      ⟨(.ofNat (nat_lit 6967318)),(.ofNat (nat_lit 6970519)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27559616849069790375)),(.ofNat (nat_lit 27559616849069790647)),true⟩⟩

theorem first4705 : firstAt [(nat_lit 47050),(nat_lit 47051),(nat_lit 47052),(nat_lit 47053),(nat_lit 47054)]
    [(nat_lit 11783065012215028729507277525853614994500),(nat_lit 11783065012249207531574599260374107048538),(nat_lit 11783065454357014998347413924626718537505),(nat_lit 11783065167609675139508494501498882894666),(nat_lit 11783065047460388116739416988966384293821),(nat_lit 11783065069252757728326465305122903893291),(nat_lit 11783065012196116576945838705552647794462),(nat_lit 11783065012196116576945838705552647794462),(nat_lit 11783069093479408674119282587512606529016),(nat_lit 11783066472567618185560900936198245196352),(nat_lit 11783065343576884361683531466577102182745),(nat_lit 11783065550194577076849104156461863470194)]
    [(nat_lit 9980644284969504994),(nat_lit 9980644284969504994),(nat_lit 9980644284969504994),(nat_lit 9980644284969504994),(nat_lit 9980644284969504994),(nat_lit 9980644284969504994),(nat_lit 19961288569939009988),(nat_lit 19961288569939009988),(nat_lit 2275714149442776595096571),(nat_lit 985778206814019821150561),(nat_lit 254096213332719158072641),(nat_lit 394343334170440315996062)]
    (nat_lit 9980644284969504994)
    [(nat_lit 2363764985361439976843550173218772303),(nat_lit 2363764985361449811750666569412123977),(nat_lit 2363764985526086794592924435047583882),(nat_lit 2363764985424083565767889904126799583),(nat_lit 2363764985379226239295862233864482042),(nat_lit 2363764985386419002500636353706907692),(nat_lit 2363764985361434544934015305396573522),(nat_lit 2363764985361434544934015305396573522),(nat_lit 2363764987269832408379835454163255553),(nat_lit 2363764986068767284370358923769646280),(nat_lit 2363764985558034582628291124775430073),(nat_lit 2363764985634395309101547085161520774)]
    [(nat_lit 2002186822167214),(nat_lit 2002186822167214),(nat_lit 2002186822167214),(nat_lit 2002186822167214),(nat_lit 2002186822167214),(nat_lit 2002186822167214),(nat_lit 4004373644334428),(nat_lit 4004373644334428),(nat_lit 712016416705767220),(nat_lit 271008674742729854),(nat_lit 79390206704578841),(nat_lit 109537530431485774)]
    (nat_lit 2002186822167214) = true := by decide +kernel

theorem sums4705 : chunkAt [(nat_lit 47050),(nat_lit 47051),(nat_lit 47052),(nat_lit 47053),(nat_lit 47054),(nat_lit 47055),(nat_lit 47056),(nat_lit 47057),(nat_lit 47058),(nat_lit 47059)] cells4705 = true :=
  chunk_split (I := [(nat_lit 47050),(nat_lit 47051),(nat_lit 47052),(nat_lit 47053),(nat_lit 47054)]) (J := [(nat_lit 47055),(nat_lit 47056),(nat_lit 47057),(nat_lit 47058),(nat_lit 47059)]) first4705 (by decide +kernel)

noncomputable def cells4706 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 405737857)),(.ofNat (nat_lit 405741058)),true⟩,
      ⟨(.ofNat (nat_lit 1146384694)),(.ofNat (nat_lit 1146387895)),true⟩,
      ⟨(.ofNat (nat_lit 11342287135476)),(.ofNat (nat_lit 11342287138677)),true⟩,
      ⟨(.ofNat (nat_lit 3993376270201)),(.ofNat (nat_lit 3993376273402)),true⟩,
      ⟨(.ofNat (nat_lit 900595409250)),(.ofNat (nat_lit 900595412451)),true⟩,
      ⟨(.ofNat (nat_lit 1470020287936)),(.ofNat (nat_lit 1470020291138)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 118167524110837)),(.ofNat (nat_lit 118167524185116)),true⟩,
      ⟨(.ofNat (nat_lit 42167451842770)),(.ofNat (nat_lit 42167451875759)),true⟩,
      ⟨(.ofNat (nat_lit 9489633472275)),(.ofNat (nat_lit 9489633482985)),true⟩,
      ⟨(.ofNat (nat_lit 15514511927936)),(.ofNat (nat_lit 15514511942895)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1557)),(.ofNat (nat_lit 1643)),true⟩,
      ⟨(.negSucc (nat_lit 1490)),(.ofNat (nat_lit 1710)),true⟩,
      ⟨(.ofNat (nat_lit 222751)),(.ofNat (nat_lit 225952)),true⟩,
      ⟨(.ofNat (nat_lit 84506)),(.ofNat (nat_lit 87707)),true⟩,
      ⟨(.ofNat (nat_lit 22857)),(.ofNat (nat_lit 26058)),true⟩,
      ⟨(.ofNat (nat_lit 33073)),(.ofNat (nat_lit 36274)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 2093193)),(.ofNat (nat_lit 2096394)),true⟩,
      ⟨(.ofNat (nat_lit 773772)),(.ofNat (nat_lit 776973)),true⟩,
      ⟨(.ofNat (nat_lit 212631)),(.ofNat (nat_lit 215832)),true⟩,
      ⟨(.ofNat (nat_lit 296098)),(.ofNat (nat_lit 299299)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22682176615737324822)),(.ofNat (nat_lit 22682176615737325095)),true⟩⟩

theorem first4706 : firstAt [(nat_lit 47060),(nat_lit 47061),(nat_lit 47062),(nat_lit 47063),(nat_lit 47064)]
    [(nat_lit 10284396158462729075179337484262492101043),(nat_lit 10284396158494449434283851348183096727326),(nat_lit 10284396761151477683343220028918189209095),(nat_lit 10284396370035786326857972114672137903654),(nat_lit 10284396206000708696779542252983011583760),(nat_lit 10284396235968270467066844741429480645258),(nat_lit 10284396158445472908844222526288946361401),(nat_lit 10284396158445472908844222526288946361401),(nat_lit 10284402700219786046650008166073081127472),(nat_lit 10284398486149718594509276137516989505847),(nat_lit 10284396680550815104751801571132440374790),(nat_lit 10284397011899526058441548073090252500325)]
    [(nat_lit 8711222388818873287),(nat_lit 8711222388818873287),(nat_lit 8711222388818873287),(nat_lit 8711222388818873287),(nat_lit 8711222388818873287),(nat_lit 8711222388818873287),(nat_lit 17422444777637746574),(nat_lit 17422444777637746574),(nat_lit 4031580616287086434424711),(nat_lit 1671060693181315072333099),(nat_lit 418269628857248781357999),(nat_lit 655949093825198627783231)]
    (nat_lit 8711222388818873287)
    [(nat_lit 1887817975197271393115113863075300),(nat_lit 1887817975200986902765290694870807),(nat_lit 1887817989820393109305842475493881),(nat_lit 1887817980773054415740733105885174),(nat_lit 1887817976779806022468633877405412),(nat_lit 1887817977423923451400564908133567),(nat_lit 1887817975194921489644608813829007),(nat_lit 1887817975194921489644608813829007),(nat_lit 1887818114792188963501410824869247),(nat_lit 1887818026676922648162531927256009),(nat_lit 1887817989428769741686680599791224),(nat_lit 1887817994874040601432549217167133)]
    [(nat_lit 1599044023409),(nat_lit 1599044023409),(nat_lit 1599044023409),(nat_lit 1599044023409),(nat_lit 1599044023409),(nat_lit 1599044023409),(nat_lit 3198088046818),(nat_lit 3198088046818),(nat_lit 67338258784073361),(nat_lit 25567445194844104),(nat_lit 7250879771530920),(nat_lit 10072741222559232)]
    (nat_lit 1599044023409) = true := by decide +kernel

theorem sums4706 : chunkAt [(nat_lit 47060),(nat_lit 47061),(nat_lit 47062),(nat_lit 47063),(nat_lit 47064),(nat_lit 47065),(nat_lit 47066),(nat_lit 47067),(nat_lit 47068),(nat_lit 47069)] cells4706 = true :=
  chunk_split (I := [(nat_lit 47060),(nat_lit 47061),(nat_lit 47062),(nat_lit 47063),(nat_lit 47064)]) (J := [(nat_lit 47065),(nat_lit 47066),(nat_lit 47067),(nat_lit 47068),(nat_lit 47069)]) first4706 (by decide +kernel)

noncomputable def cells4707 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 452201259)),(.ofNat (nat_lit 452204460)),true⟩,
      ⟨(.ofNat (nat_lit 1280615286)),(.ofNat (nat_lit 1280618487)),true⟩,
      ⟨(.ofNat (nat_lit 11108313507338)),(.ofNat (nat_lit 11108313510539)),true⟩,
      ⟨(.ofNat (nat_lit 3930201375291)),(.ofNat (nat_lit 3930201378493)),true⟩,
      ⟨(.ofNat (nat_lit 888974001167)),(.ofNat (nat_lit 888974004368)),true⟩,
      ⟨(.ofNat (nat_lit 1457901888841)),(.ofNat (nat_lit 1457901892042)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 112871924596237)),(.ofNat (nat_lit 112871924666133)),true⟩,
      ⟨(.ofNat (nat_lit 40439432576823)),(.ofNat (nat_lit 40439432608235)),true⟩,
      ⟨(.ofNat (nat_lit 9123783521228)),(.ofNat (nat_lit 9123783531577)),true⟩,
      ⟨(.ofNat (nat_lit 14958289741479)),(.ofNat (nat_lit 14958289755879)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 141)),(.ofNat (nat_lit 3342)),true⟩,
      ⟨(.ofNat (nat_lit 3193)),(.ofNat (nat_lit 6394)),true⟩,
      ⟨(.ofNat (nat_lit 48222919)),(.ofNat (nat_lit 48226120)),true⟩,
      ⟨(.ofNat (nat_lit 19280320)),(.ofNat (nat_lit 19283521)),true⟩,
      ⟨(.ofNat (nat_lit 5446809)),(.ofNat (nat_lit 5450010)),true⟩,
      ⟨(.ofNat (nat_lit 8033602)),(.ofNat (nat_lit 8036803)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 579647301)),(.ofNat (nat_lit 579650503)),true⟩,
      ⟨(.ofNat (nat_lit 224889456)),(.ofNat (nat_lit 224892657)),true⟩,
      ⟨(.ofNat (nat_lit 62325273)),(.ofNat (nat_lit 62328474)),true⟩,
      ⟨(.ofNat (nat_lit 90494428)),(.ofNat (nat_lit 90497629)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24482299598927877105)),(.ofNat (nat_lit 24482299598927877377)),true⟩⟩

theorem first4707 : firstAt [(nat_lit 47070),(nat_lit 47071),(nat_lit 47072),(nat_lit 47073),(nat_lit 47074)]
    [(nat_lit 10286831298687242287928246065013005943046),(nat_lit 10286831298714011354081276835406312381189),(nat_lit 10286831601688188935043093900260559929394),(nat_lit 10286831406041969236911743920506939083241),(nat_lit 10286831323038736692485219760894621763322),(nat_lit 10286831338601726050833250631089333000583),(nat_lit 10286831298672525087505910372061015248400),(nat_lit 10286831298672525087505910372061015248400),(nat_lit 10286834214827044063033561580463825938597),(nat_lit 10286832346344012512121477850940524388147),(nat_lit 10286831536049729670514158432376605876476),(nat_lit 10286831687327241761078596400267355065018)]
    [(nat_lit 8713285032822370800),(nat_lit 8713285032822370800),(nat_lit 8713285032822370800),(nat_lit 8713285032822370800),(nat_lit 8713285032822370800),(nat_lit 8713285032822370800),(nat_lit 17426570065644741600),(nat_lit 17426570065644741600),(nat_lit 1661180914852877278487177),(nat_lit 714122051028998747975569),(nat_lit 182863595501665148944448),(nat_lit 285555243987497288007782)]
    (nat_lit 8713285032822370800)
    [(nat_lit 2487216062835467998420578793880296),(nat_lit 2487216062838759917731436400318549),(nat_lit 2487216069473370804967725379384716),(nat_lit 2487216065499858936766038742281971),(nat_lit 2487216063588370829834187877539403),(nat_lit 2487216063961000926289132202332342),(nat_lit 2487216062833385998010662186243680),(nat_lit 2487216062833385998010662186243680),(nat_lit 2487216119034643567985288579380021),(nat_lit 2487216084407906769438316795425876),(nat_lit 2487216068768500861321732641316736),(nat_lit 2487216071449572033561048191316765)]
    [(nat_lit 2106753952160),(nat_lit 2106753952160),(nat_lit 2106753952160),(nat_lit 2106753952160),(nat_lit 2106753952160),(nat_lit 2106753952160),(nat_lit 4213507904320),(nat_lit 4213507904320),(nat_lit 22980365690086135),(nat_lit 9168928157919078),(nat_lit 2592458319529009),(nat_lit 3799612137069903)]
    (nat_lit 2106753952160) = true := by decide +kernel

theorem sums4707 : chunkAt [(nat_lit 47070),(nat_lit 47071),(nat_lit 47072),(nat_lit 47073),(nat_lit 47074),(nat_lit 47075),(nat_lit 47076),(nat_lit 47077),(nat_lit 47078),(nat_lit 47079)] cells4707 = true :=
  chunk_split (I := [(nat_lit 47070),(nat_lit 47071),(nat_lit 47072),(nat_lit 47073),(nat_lit 47074)]) (J := [(nat_lit 47075),(nat_lit 47076),(nat_lit 47077),(nat_lit 47078),(nat_lit 47079)]) first4707 (by decide +kernel)

noncomputable def cells4708 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 335843086)),(.ofNat (nat_lit 335846287)),true⟩,
      ⟨(.ofNat (nat_lit 943598949)),(.ofNat (nat_lit 943602151)),true⟩,
      ⟨(.ofNat (nat_lit 6416747862835)),(.ofNat (nat_lit 6416747866037)),true⟩,
      ⟨(.ofNat (nat_lit 2276653449518)),(.ofNat (nat_lit 2276653452719)),true⟩,
      ⟨(.ofNat (nat_lit 518541459123)),(.ofNat (nat_lit 518541462324)),true⟩,
      ⟨(.ofNat (nat_lit 847374357853)),(.ofNat (nat_lit 847374361054)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 59228152188409)),(.ofNat (nat_lit 59228152224545)),true⟩,
      ⟨(.ofNat (nat_lit 21320805052237)),(.ofNat (nat_lit 21320805069761)),true⟩,
      ⟨(.ofNat (nat_lit 4847433057807)),(.ofNat (nat_lit 4847433064702)),true⟩,
      ⟨(.ofNat (nat_lit 7919055383944)),(.ofNat (nat_lit 7919055392897)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1501)),(.ofNat (nat_lit 1699)),true⟩,
      ⟨(.negSucc (nat_lit 1345)),(.ofNat (nat_lit 1855)),true⟩,
      ⟨(.ofNat (nat_lit 251399)),(.ofNat (nat_lit 254600)),true⟩,
      ⟨(.ofNat (nat_lit 99730)),(.ofNat (nat_lit 102931)),true⟩,
      ⟨(.ofNat (nat_lit 27148)),(.ofNat (nat_lit 30349)),true⟩,
      ⟨(.ofNat (nat_lit 40937)),(.ofNat (nat_lit 44138)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1927000)),(.ofNat (nat_lit 1930201)),true⟩,
      ⟨(.ofNat (nat_lit 733572)),(.ofNat (nat_lit 736773)),true⟩,
      ⟨(.ofNat (nat_lit 200239)),(.ofNat (nat_lit 203440)),true⟩,
      ⟨(.ofNat (nat_lit 288356)),(.ofNat (nat_lit 291557)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24189754540151782945)),(.ofNat (nat_lit 24189754540151783217)),true⟩⟩

theorem first4708 : firstAt [(nat_lit 47080),(nat_lit 47081),(nat_lit 47082),(nat_lit 47083),(nat_lit 47084)]
    [(nat_lit 10673995156084230771579500657677851827951),(nat_lit 10673995156105845922778327968958755515276),(nat_lit 10673995373620842427889009157686708033355),(nat_lit 10673995233270153845517313245297371087217),(nat_lit 10673995173656114400090886273480748188783),(nat_lit 10673995184819037014267298558367368492738),(nat_lit 10673995156072283812343285462265724844070),(nat_lit 10673995156072283812343285462265724844070),(nat_lit 10673997160833823307134478755681777472296),(nat_lit 10673995877837508739488679938141015181332),(nat_lit 10673995320189292141089938713873806153105),(nat_lit 10673995424222400885062355661212467229446)]
    [(nat_lit 9041225576026032090),(nat_lit 9041225576026032090),(nat_lit 9041225576026032090),(nat_lit 9041225576026032090),(nat_lit 9041225576026032090),(nat_lit 9041225576026032090),(nat_lit 18082451152052064180),(nat_lit 18082451152052064180),(nat_lit 1116425247299855971982576),(nat_lit 485532334945851856133703),(nat_lit 125249239090262622323889),(nat_lit 195008732995903147832580)]
    (nat_lit 9041225576026032090)
    [(nat_lit 5142030362395174396818355560532400),(nat_lit 5142030362400181955224587165332080),(nat_lit 5142030369772903644039606020029460),(nat_lit 5142030365350057982654534766657574),(nat_lit 5142030363230944211764021042403270),(nat_lit 5142030363636817730932173104875036),(nat_lit 5142030362392007326889037867727944),(nat_lit 5142030362392007326889037867727944),(nat_lit 5142030417177870170771741354644154),(nat_lit 5142030383258673071393573822300240),(nat_lit 5142030368115068906144785018332046),(nat_lit 5142030370624402811278584409822792)]
    [(nat_lit 4355469132728),(nat_lit 4355469132728),(nat_lit 4355469132728),(nat_lit 4355469132728),(nat_lit 4355469132728),(nat_lit 4355469132728),(nat_lit 8710938265456),(nat_lit 8710938265456),(nat_lit 18687666206143248),(nat_lit 7435092625926590),(nat_lit 2106853685972948),(nat_lit 3059562871101538)]
    (nat_lit 4355469132728) = true := by decide +kernel

theorem sums4708 : chunkAt [(nat_lit 47080),(nat_lit 47081),(nat_lit 47082),(nat_lit 47083),(nat_lit 47084),(nat_lit 47085),(nat_lit 47086),(nat_lit 47087),(nat_lit 47088),(nat_lit 47089)] cells4708 = true :=
  chunk_split (I := [(nat_lit 47080),(nat_lit 47081),(nat_lit 47082),(nat_lit 47083),(nat_lit 47084)]) (J := [(nat_lit 47085),(nat_lit 47086),(nat_lit 47087),(nat_lit 47088),(nat_lit 47089)]) first4708 (by decide +kernel)

noncomputable def cells4709 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 546170948)),(.ofNat (nat_lit 546174150)),true⟩,
      ⟨(.ofNat (nat_lit 1553809004)),(.ofNat (nat_lit 1553812206)),true⟩,
      ⟨(.ofNat (nat_lit 15794880745223)),(.ofNat (nat_lit 15794880748425)),true⟩,
      ⟨(.ofNat (nat_lit 5584645014678)),(.ofNat (nat_lit 5584645017879)),true⟩,
      ⟨(.ofNat (nat_lit 1262197469698)),(.ofNat (nat_lit 1262197472899)),true⟩,
      ⟨(.ofNat (nat_lit 2067086974120)),(.ofNat (nat_lit 2067086977322)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 163716594193838)),(.ofNat (nat_lit 163716594295046)),true⟩,
      ⟨(.ofNat (nat_lit 58587936844188)),(.ofNat (nat_lit 58587936888606)),true⟩,
      ⟨(.ofNat (nat_lit 13197756651582)),(.ofNat (nat_lit 13197756665186)),true⟩,
      ⟨(.ofNat (nat_lit 21629788284922)),(.ofNat (nat_lit 21629788304432)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9083)),(.ofNat (nat_lit 12284)),true⟩,
      ⟨(.ofNat (nat_lit 32441)),(.ofNat (nat_lit 35642)),true⟩,
      ⟨(.ofNat (nat_lit 755654797)),(.ofNat (nat_lit 755657998)),true⟩,
      ⟨(.ofNat (nat_lit 300895615)),(.ofNat (nat_lit 300898816)),true⟩,
      ⟨(.ofNat (nat_lit 85199515)),(.ofNat (nat_lit 85202716)),true⟩,
      ⟨(.ofNat (nat_lit 123821076)),(.ofNat (nat_lit 123824277)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 9023596078)),(.ofNat (nat_lit 9023599283)),true⟩,
      ⟨(.ofNat (nat_lit 3488540966)),(.ofNat (nat_lit 3488544169)),true⟩,
      ⟨(.ofNat (nat_lit 968331603)),(.ofNat (nat_lit 968334804)),true⟩,
      ⟨(.ofNat (nat_lit 1388642735)),(.ofNat (nat_lit 1388645936)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25630806937630534769)),(.ofNat (nat_lit 25630806937630535041)),true⟩⟩

theorem first4709 : firstAt [(nat_lit 47090),(nat_lit 47091),(nat_lit 47092),(nat_lit 47093),(nat_lit 47094)]
    [(nat_lit 11121219301815413672256501630782226164145),(nat_lit 11121219301851468090888187507797677137791),(nat_lit 11121219865319828050892833125648288384077),(nat_lit 11121219500986275281171380294097145014694),(nat_lit 11121219346785238980974390373170837091766),(nat_lit 11121219375509451415286784302348807276934),(nat_lit 11121219301795881006848433198330506469783),(nat_lit 11121219301795881006848433198330506469783),(nat_lit 11121225187528417335320721823292231279457),(nat_lit 11121221407417108118118325217926093887115),(nat_lit 11121219775885936386551141132396932404680),(nat_lit 11121220079024997998933692455994035445755)]
    [(nat_lit 9420039162261577321),(nat_lit 9420039162261577321),(nat_lit 9420039162261577321),(nat_lit 9420039162261577321),(nat_lit 9420039162261577321),(nat_lit 9420039162261577321),(nat_lit 18840078324523154642),(nat_lit 18840078324523154642),(nat_lit 3536783713381919982804491),(nat_lit 1484789993148659167651095),(nat_lit 374365299627846060124039),(nat_lit 587128193769837860719448)]
    (nat_lit 9420039162261577321)
    [(nat_lit 89447211022972873809701760764819295162),(nat_lit 89447211022973140677537196332958521095),(nat_lit 89447211029222733815190009368930250763),(nat_lit 89447211025462236322940975552914547705),(nat_lit 89447211023677520968546616943149720073),(nat_lit 89447211023998520846132071427459155875),(nat_lit 89447211022972732025355402256497092082),(nat_lit 89447211022972732025355402256497092082),(nat_lit 89447211098395516853150405483088279663),(nat_lit 89447211052147370445998319720813153918),(nat_lit 89447211031071710972476219328740641296),(nat_lit 89447211034601824540376975143577529661)]
    [(nat_lit 75764734776465934),(nat_lit 75764734776465934),(nat_lit 75764734776465934),(nat_lit 75764734776465934),(nat_lit 75764734776465934),(nat_lit 75764734776465934),(nat_lit 151529469552931868),(nat_lit 151529469552931868),(nat_lit 31263992055023153985),(nat_lit 12415741540774729460),(nat_lit 3566022688145258857),(nat_lit 5144209764213923939)]
    (nat_lit 75764734776465934) = true := by decide +kernel

theorem sums4709 : chunkAt [(nat_lit 47090),(nat_lit 47091),(nat_lit 47092),(nat_lit 47093),(nat_lit 47094),(nat_lit 47095),(nat_lit 47096),(nat_lit 47097),(nat_lit 47098),(nat_lit 47099)] cells4709 = true :=
  chunk_split (I := [(nat_lit 47090),(nat_lit 47091),(nat_lit 47092),(nat_lit 47093),(nat_lit 47094)]) (J := [(nat_lit 47095),(nat_lit 47096),(nat_lit 47097),(nat_lit 47098),(nat_lit 47099)]) first4709 (by decide +kernel)

end Domino.Motif.Bind.Page470

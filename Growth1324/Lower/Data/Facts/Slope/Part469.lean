module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.InTwoParts

/-! # Places 46900 to 46999

Chunks 4690 to 4699 of `mixedCut`, each in two declarations. -/
@[expose] public section
namespace Domino.Motif.Bind.Page469
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells4690 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 447000951)),(.ofNat (nat_lit 447004152)),true⟩,
      ⟨(.ofNat (nat_lit 1255141198)),(.ofNat (nat_lit 1255144399)),true⟩,
      ⟨(.ofNat (nat_lit 10665032549397)),(.ofNat (nat_lit 10665032552598)),true⟩,
      ⟨(.ofNat (nat_lit 3738107207292)),(.ofNat (nat_lit 3738107210494)),true⟩,
      ⟨(.ofNat (nat_lit 845148720896)),(.ofNat (nat_lit 845148724098)),true⟩,
      ⟨(.ofNat (nat_lit 1369524069769)),(.ofNat (nat_lit 1369524072970)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 98605612335555)),(.ofNat (nat_lit 98605612394308)),true⟩,
      ⟨(.ofNat (nat_lit 35219694119463)),(.ofNat (nat_lit 35219694146648)),true⟩,
      ⟨(.ofNat (nat_lit 7975154571312)),(.ofNat (nat_lit 7975154580682)),true⟩,
      ⟨(.ofNat (nat_lit 12962619817032)),(.ofNat (nat_lit 12962619829816)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1527)),(.ofNat (nat_lit 1673)),true⟩,
      ⟨(.negSucc (nat_lit 1412)),(.ofNat (nat_lit 1788)),true⟩,
      ⟨(.ofNat (nat_lit 280833)),(.ofNat (nat_lit 284034)),true⟩,
      ⟨(.ofNat (nat_lit 103426)),(.ofNat (nat_lit 106627)),true⟩,
      ⟨(.ofNat (nat_lit 27786)),(.ofNat (nat_lit 30987)),true⟩,
      ⟨(.ofNat (nat_lit 40050)),(.ofNat (nat_lit 43251)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 2298198)),(.ofNat (nat_lit 2301399)),true⟩,
      ⟨(.ofNat (nat_lit 825255)),(.ofNat (nat_lit 828456)),true⟩,
      ⟨(.ofNat (nat_lit 222990)),(.ofNat (nat_lit 226191)),true⟩,
      ⟨(.ofNat (nat_lit 310928)),(.ofNat (nat_lit 314129)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24691189746455019826)),(.ofNat (nat_lit 24691189746455020098)),true⟩⟩

theorem first4690 : firstAt [(nat_lit 46900),(nat_lit 46901),(nat_lit 46902),(nat_lit 46903),(nat_lit 46904)]
    [(nat_lit 11626415108781418054185432944043358033861),(nat_lit 11626415108818070222709876432275541482256),(nat_lit 11626415647861453885563076218863539265622),(nat_lit 11626415297190810141213253804951541012991),(nat_lit 11626415151291646129827056147507845972510),(nat_lit 11626415177475442445597573660628243336912),(nat_lit 11626415108761145190358966768907700187182),(nat_lit 11626415108761145190358966768907700187182),(nat_lit 11626420080832026090149780791618461932143),(nat_lit 11626416881611733667118500536507671354091),(nat_lit 11626415509839723116467940312345617036046),(nat_lit 11626415759505002397599255369872853924381)]
    [(nat_lit 9847956655575879634),(nat_lit 9847956655575879634),(nat_lit 9847956655575879634),(nat_lit 9847956655575879634),(nat_lit 9847956655575879634),(nat_lit 9847956655575879634),(nat_lit 19695913311151759268),(nat_lit 19695913311151759268),(nat_lit 2803216960721733509435401),(nat_lit 1209203060559079076570345),(nat_lit 310961347754565054804515),(nat_lit 482503528583990635855167)]
    (nat_lit 9847956655575879634)
    [(nat_lit 3218081395155670677881469689150885),(nat_lit 3218081395161155797146876032982735),(nat_lit 3218081410534978061911525132271218),(nat_lit 3218081400778093387321883849901292),(nat_lit 3218081396720001303800903999059807),(nat_lit 3218081397340372388726587757225926),(nat_lit 3218081395152201570809766807654720),(nat_lit 3218081395152201570809766807654720),(nat_lit 3218081520504270980681561645844370),(nat_lit 3218081439622967521459123852809815),(nat_lit 3218081407187096181945826459481332),(nat_lit 3218081411703929143796884785549818)]
    [(nat_lit 2725820968640),(nat_lit 2725820968640),(nat_lit 2725820968640),(nat_lit 2725820968640),(nat_lit 2725820968640),(nat_lit 2725820968640),(nat_lit 5451641937280),(nat_lit 5451641937280),(nat_lit 48435207480480137),(nat_lit 17715137884270812),(nat_lit 4939899305854590),(nat_lit 6850851030422023)]
    (nat_lit 2725820968640) = true := by decide +kernel

theorem sums4690 : chunkAt [(nat_lit 46900),(nat_lit 46901),(nat_lit 46902),(nat_lit 46903),(nat_lit 46904),(nat_lit 46905),(nat_lit 46906),(nat_lit 46907),(nat_lit 46908),(nat_lit 46909)] cells4690 = true :=
  chunk_split (I := [(nat_lit 46900),(nat_lit 46901),(nat_lit 46902),(nat_lit 46903),(nat_lit 46904)]) (J := [(nat_lit 46905),(nat_lit 46906),(nat_lit 46907),(nat_lit 46908),(nat_lit 46909)]) first4690 (by decide +kernel)

noncomputable def cells4691 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 420838907)),(.ofNat (nat_lit 420842108)),true⟩,
      ⟨(.ofNat (nat_lit 1191681408)),(.ofNat (nat_lit 1191684609)),true⟩,
      ⟨(.ofNat (nat_lit 11361513725259)),(.ofNat (nat_lit 11361513728461)),true⟩,
      ⟨(.ofNat (nat_lit 4000334305796)),(.ofNat (nat_lit 4000334308997)),true⟩,
      ⟨(.ofNat (nat_lit 903210465601)),(.ofNat (nat_lit 903210468802)),true⟩,
      ⟨(.ofNat (nat_lit 1474982532232)),(.ofNat (nat_lit 1474982535433)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 115435590382004)),(.ofNat (nat_lit 115435590453964)),true⟩,
      ⟨(.ofNat (nat_lit 41227207844827)),(.ofNat (nat_lit 41227207877012)),true⟩,
      ⟨(.ofNat (nat_lit 9290394313516)),(.ofNat (nat_lit 9290394324051)),true⟩,
      ⟨(.ofNat (nat_lit 15195576148312)),(.ofNat (nat_lit 15195576162991)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 532)),(.ofNat (nat_lit 2668)),true⟩,
      ⟨(.ofNat (nat_lit 1155)),(.ofNat (nat_lit 4356)),true⟩,
      ⟨(.ofNat (nat_lit 4981708)),(.ofNat (nat_lit 4984909)),true⟩,
      ⟨(.ofNat (nat_lit 1930789)),(.ofNat (nat_lit 1933990)),true⟩,
      ⟨(.ofNat (nat_lit 545825)),(.ofNat (nat_lit 549026)),true⟩,
      ⟨(.ofNat (nat_lit 792759)),(.ofNat (nat_lit 795960)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 45331618)),(.ofNat (nat_lit 45334819)),true⟩,
      ⟨(.ofNat (nat_lit 16935741)),(.ofNat (nat_lit 16938942)),true⟩,
      ⟨(.ofNat (nat_lit 4663354)),(.ofNat (nat_lit 4666555)),true⟩,
      ⟨(.ofNat (nat_lit 6628036)),(.ofNat (nat_lit 6631237)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23742270692863139035)),(.ofNat (nat_lit 23742270692863139308)),true⟩⟩

theorem first4691 : firstAt [(nat_lit 46910),(nat_lit 46911),(nat_lit 46912),(nat_lit 46913),(nat_lit 46914)]
    [(nat_lit 10051487699206188263312603166521856033534),(nat_lit 10051487699228143391954132367010223282350),(nat_lit 10051487941774481597481289624512423844548),(nat_lit 10051487784757976153827366774124301910110),(nat_lit 10051487718631037824058054880095427192641),(nat_lit 10051487730843317784891511149206375774273),(nat_lit 10051487699194046852048447526129988818480),(nat_lit 10051487699194046852048447526129988818480),(nat_lit 10051489935256132482257640626142520874368),(nat_lit 10051488501058732915991911757697922372172),(nat_lit 10051487881228199814474898810656941482022),(nat_lit 10051487995935102291582177876374945502627)]
    [(nat_lit 8513941250138679760),(nat_lit 8513941250138679760),(nat_lit 8513941250138679760),(nat_lit 8513941250138679760),(nat_lit 8513941250138679760),(nat_lit 8513941250138679760),(nat_lit 17027882500277359520),(nat_lit 17027882500277359520),(nat_lit 1253340636106313624919159),(nat_lit 543143514653117240896421),(nat_lit 139941711395688991644844),(nat_lit 217680329835460287183460)]
    (nat_lit 8513941250138679760)
    [(nat_lit 10134798924710850133730674609565641),(nat_lit 10134798924723068090751373876601802),(nat_lit 10134798950296309534261773184673614),(nat_lit 10134798934639770139458873016449440),(nat_lit 10134798927517922366818853897947589),(nat_lit 10134798928810007400466906536143485),(nat_lit 10134798924703122790159252485440883),(nat_lit 10134798924703122790159252485440883),(nat_lit 10134799135910578291490153215268887),(nat_lit 10134799003391579359468586608862663),(nat_lit 10134798946318338758595267548617227),(nat_lit 10134798955482315678677312638767281)]
    [(nat_lit 8584508603021),(nat_lit 8584508603021),(nat_lit 8584508603021),(nat_lit 8584508603021),(nat_lit 8584508603021),(nat_lit 8584508603021),(nat_lit 17169017206042),(nat_lit 17169017206042),(nat_lit 84581808946656087),(nat_lit 32690401831062930),(nat_lit 9244173354810800),(nat_lit 13290844272108221)]
    (nat_lit 8584508603021) = true := by decide +kernel

theorem sums4691 : chunkAt [(nat_lit 46910),(nat_lit 46911),(nat_lit 46912),(nat_lit 46913),(nat_lit 46914),(nat_lit 46915),(nat_lit 46916),(nat_lit 46917),(nat_lit 46918),(nat_lit 46919)] cells4691 = true :=
  chunk_split (I := [(nat_lit 46910),(nat_lit 46911),(nat_lit 46912),(nat_lit 46913),(nat_lit 46914)]) (J := [(nat_lit 46915),(nat_lit 46916),(nat_lit 46917),(nat_lit 46918),(nat_lit 46919)]) first4691 (by decide +kernel)

noncomputable def cells4692 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 396017255)),(.ofNat (nat_lit 396020456)),true⟩,
      ⟨(.ofNat (nat_lit 1128271950)),(.ofNat (nat_lit 1128275152)),true⟩,
      ⟨(.ofNat (nat_lit 10518042657255)),(.ofNat (nat_lit 10518042660456)),true⟩,
      ⟨(.ofNat (nat_lit 3725196113900)),(.ofNat (nat_lit 3725196117101)),true⟩,
      ⟨(.ofNat (nat_lit 840468232699)),(.ofNat (nat_lit 840468235900)),true⟩,
      ⟨(.ofNat (nat_lit 1385126616905)),(.ofNat (nat_lit 1385126620106)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 110495507902282)),(.ofNat (nat_lit 110495507972264)),true⟩,
      ⟨(.ofNat (nat_lit 39577213057495)),(.ofNat (nat_lit 39577213088711)),true⟩,
      ⟨(.ofNat (nat_lit 8904808167157)),(.ofNat (nat_lit 8904808177412)),true⟩,
      ⟨(.ofNat (nat_lit 14651805871738)),(.ofNat (nat_lit 14651805886030)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1136)),(.ofNat (nat_lit 2064)),true⟩,
      ⟨(.negSucc (nat_lit 403)),(.ofNat (nat_lit 2797)),true⟩,
      ⟨(.ofNat (nat_lit 1530577)),(.ofNat (nat_lit 1533778)),true⟩,
      ⟨(.ofNat (nat_lit 620908)),(.ofNat (nat_lit 624109)),true⟩,
      ⟨(.ofNat (nat_lit 173514)),(.ofNat (nat_lit 176715)),true⟩,
      ⟨(.ofNat (nat_lit 264598)),(.ofNat (nat_lit 267799)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 13101420)),(.ofNat (nat_lit 13104621)),true⟩,
      ⟨(.ofNat (nat_lit 5082006)),(.ofNat (nat_lit 5085207)),true⟩,
      ⟨(.ofNat (nat_lit 1388811)),(.ofNat (nat_lit 1392012)),true⟩,
      ⟨(.ofNat (nat_lit 2050679)),(.ofNat (nat_lit 2053880)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21744498302195768201)),(.ofNat (nat_lit 21744498302195768474)),true⟩⟩

theorem first4692 : firstAt [(nat_lit 46920),(nat_lit 46921),(nat_lit 46922),(nat_lit 46923),(nat_lit 46924)]
    [(nat_lit 9059491413370408383429119407504588845581),(nat_lit 9059491413396672948492596135102001758368),(nat_lit 9059491789000106737499324446464451808367),(nat_lit 9059491546388560567585103652570066952943),(nat_lit 9059491443356016922101187497259973015403),(nat_lit 9059491462836545163187601415755407394246),(nat_lit 9059491413356207610175121443549273880313),(nat_lit 9059491413356207610175121443549273880313),(nat_lit 9059495376446676886144565408823171581506),(nat_lit 9059492832681156127732244767223320364755),(nat_lit 9059491732601904133260073450769119575826),(nat_lit 9059491938891968161400219775625237851894)]
    [(nat_lit 7673687712480135431),(nat_lit 7673687712480135431),(nat_lit 7673687712480135431),(nat_lit 7673687712480135431),(nat_lit 7673687712480135431),(nat_lit 7673687712480135431),(nat_lit 15347375424960270862),(nat_lit 15347375424960270862),(nat_lit 2400840090783174251396047),(nat_lit 1006170166550455713705094),(nat_lit 253192588480354387465900),(nat_lit 398231706311314079881524)]
    (nat_lit 7673687712480135431)
    [(nat_lit 41558452456135033440209980124452160),(nat_lit 41558452456177545324100042859666100),(nat_lit 41558452538298041860520476489461587),(nat_lit 41558452489533932672682020542582768),(nat_lit 41558452465506194932303324603179820),(nat_lit 41558452470443542857400242653181694),(nat_lit 41558452456108146462958213135811175),(nat_lit 41558452456108146462958213135811175),(nat_lit 41558453138766643834093632550475125),(nat_lit 41558452720849086764353684460637762),(nat_lit 41558452528432222149217132129097948),(nat_lit 41558452563116670706980716717867971)]
    [(nat_lit 35201378467225),(nat_lit 35201378467225),(nat_lit 35201378467225),(nat_lit 35201378467225),(nat_lit 35201378467225),(nat_lit 35201378467225),(nat_lit 70402756934450),(nat_lit 70402756934450),(nat_lit 279635487422754563),(nat_lit 112887183884367821),(nat_lit 31637881985931934),(nat_lit 47333857619663997)]
    (nat_lit 35201378467225) = true := by decide +kernel

theorem sums4692 : chunkAt [(nat_lit 46920),(nat_lit 46921),(nat_lit 46922),(nat_lit 46923),(nat_lit 46924),(nat_lit 46925),(nat_lit 46926),(nat_lit 46927),(nat_lit 46928),(nat_lit 46929)] cells4692 = true :=
  chunk_split (I := [(nat_lit 46920),(nat_lit 46921),(nat_lit 46922),(nat_lit 46923),(nat_lit 46924)]) (J := [(nat_lit 46925),(nat_lit 46926),(nat_lit 46927),(nat_lit 46928),(nat_lit 46929)]) first4692 (by decide +kernel)

noncomputable def cells4693 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 479409004)),(.ofNat (nat_lit 479412205)),true⟩,
      ⟨(.ofNat (nat_lit 1374311365)),(.ofNat (nat_lit 1374314566)),true⟩,
      ⟨(.ofNat (nat_lit 17152570354171)),(.ofNat (nat_lit 17152570357372)),true⟩,
      ⟨(.ofNat (nat_lit 6056883973395)),(.ofNat (nat_lit 6056883976597)),true⟩,
      ⟨(.ofNat (nat_lit 1360813406193)),(.ofNat (nat_lit 1360813409394)),true⟩,
      ⟨(.ofNat (nat_lit 2240000357347)),(.ofNat (nat_lit 2240000360549)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 193683146787871)),(.ofNat (nat_lit 193683146914113)),true⟩,
      ⟨(.ofNat (nat_lit 69086561036375)),(.ofNat (nat_lit 69086561090154)),true⟩,
      ⟨(.ofNat (nat_lit 15461696339753)),(.ofNat (nat_lit 15461696355515)),true⟩,
      ⟨(.ofNat (nat_lit 25448811433886)),(.ofNat (nat_lit 25448811456905)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 126)),(.ofNat (nat_lit 3327)),true⟩,
      ⟨(.ofNat (nat_lit 3351)),(.ofNat (nat_lit 6552)),true⟩,
      ⟨(.ofNat (nat_lit 108605404)),(.ofNat (nat_lit 108608605)),true⟩,
      ⟨(.ofNat (nat_lit 43791183)),(.ofNat (nat_lit 43794384)),true⟩,
      ⟨(.ofNat (nat_lit 12308139)),(.ofNat (nat_lit 12311340)),true⟩,
      ⟨(.ofNat (nat_lit 18281200)),(.ofNat (nat_lit 18284401)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1382296636)),(.ofNat (nat_lit 1382299838)),true⟩,
      ⟨(.ofNat (nat_lit 541576817)),(.ofNat (nat_lit 541580018)),true⟩,
      ⟨(.ofNat (nat_lit 149513437)),(.ofNat (nat_lit 149516638)),true⟩,
      ⟨(.ofNat (nat_lit 219026479)),(.ofNat (nat_lit 219029681)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23820458000294570313)),(.ofNat (nat_lit 23820458000294570585)),true⟩⟩

theorem first4693 : firstAt [(nat_lit 46930),(nat_lit 46931),(nat_lit 46932),(nat_lit 46933),(nat_lit 46934)]
    [(nat_lit 10035500762778872663554853853959604705322),(nat_lit 10035500762805402725980963467061027558879),(nat_lit 10035501149260491427314582221683048912985),(nat_lit 10035500899722244133580087530009366330669),(nat_lit 10035500793707201376906115341015289547211),(nat_lit 10035500813681876153615679038152510379657),(nat_lit 10035500762764524452791294112566993715403),(nat_lit 10035500762764524452791294112566993715403),(nat_lit 10035504780681723222201257208282720988583),(nat_lit 10035502202434696131957751145271980623836),(nat_lit 10035501086914428979751295931657447806344),(nat_lit 10035501295624838065833998384639610607292)]
    [(nat_lit 8500399788257214261),(nat_lit 8500399788257214261),(nat_lit 8500399788257214261),(nat_lit 8500399788257214261),(nat_lit 8500399788257214261),(nat_lit 8500399788257214261),(nat_lit 17000799576514428522),(nat_lit 17000799576514428522),(nat_lit 2418984677964467242863555),(nat_lit 1016741906858153330274815),(nat_lit 256356320734586769414625),(nat_lit 402628678961271262907421)]
    (nat_lit 8500399788257214261)
    [(nat_lit 15997071228447110564393688311129288373),(nat_lit 15997071228447135054326186007670847409),(nat_lit 15997071229230895980960316985504833400),(nat_lit 15997071228763342788090803916330753158),(nat_lit 15997071228536020140085682478695755989),(nat_lit 15997071228579509981733113280254511299),(nat_lit 15997071228447098838168710663246633691),(nat_lit 15997071228447098838168710663246633691),(nat_lit 15997071237985608942478528741310885945),(nat_lit 15997071232182027852862936943582960766),(nat_lit 15997071229477801629986488655273422357),(nat_lit 15997071229959926861336122387508928927)]
    [(nat_lit 13550046390068517),(nat_lit 13550046390068517),(nat_lit 13550046390068517),(nat_lit 13550046390068517),(nat_lit 13550046390068517),(nat_lit 13550046390068517),(nat_lit 27100092780137034),(nat_lit 27100092780137034),(nat_lit 3973024410685592590),(nat_lit 1610276772031830448),(nat_lit 459084244399381984),(nat_lit 677481543371859149)]
    (nat_lit 13550046390068517) = true := by decide +kernel

theorem sums4693 : chunkAt [(nat_lit 46930),(nat_lit 46931),(nat_lit 46932),(nat_lit 46933),(nat_lit 46934),(nat_lit 46935),(nat_lit 46936),(nat_lit 46937),(nat_lit 46938),(nat_lit 46939)] cells4693 = true :=
  chunk_split (I := [(nat_lit 46930),(nat_lit 46931),(nat_lit 46932),(nat_lit 46933),(nat_lit 46934)]) (J := [(nat_lit 46935),(nat_lit 46936),(nat_lit 46937),(nat_lit 46938),(nat_lit 46939)]) first4693 (by decide +kernel)

noncomputable def cells4694 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 341157732)),(.ofNat (nat_lit 341160933)),true⟩,
      ⟨(.ofNat (nat_lit 952950884)),(.ofNat (nat_lit 952954085)),true⟩,
      ⟨(.ofNat (nat_lit 8047097453501)),(.ofNat (nat_lit 8047097456703)),true⟩,
      ⟨(.ofNat (nat_lit 2806534052510)),(.ofNat (nat_lit 2806534055712)),true⟩,
      ⟨(.ofNat (nat_lit 633878855391)),(.ofNat (nat_lit 633878858592)),true⟩,
      ⟨(.ofNat (nat_lit 1019802444163)),(.ofNat (nat_lit 1019802447364)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 70635623862497)),(.ofNat (nat_lit 70635623904869)),true⟩,
      ⟨(.ofNat (nat_lit 25185773604640)),(.ofNat (nat_lit 25185773624919)),true⟩,
      ⟨(.ofNat (nat_lit 5709898016181)),(.ofNat (nat_lit 5709898023804)),true⟩,
      ⟨(.ofNat (nat_lit 9232803582270)),(.ofNat (nat_lit 9232803592310)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1595)),(.ofNat (nat_lit 1605)),true⟩,
      ⟨(.negSucc (nat_lit 1587)),(.ofNat (nat_lit 1613)),true⟩,
      ⟨(.ofNat (nat_lit 16434)),(.ofNat (nat_lit 19635)),true⟩,
      ⟨(.ofNat (nat_lit 4960)),(.ofNat (nat_lit 8161)),true⟩,
      ⟨(.ofNat (nat_lit 225)),(.ofNat (nat_lit 3426)),true⟩,
      ⟨(.ofNat (nat_lit 934)),(.ofNat (nat_lit 4135)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 137084)),(.ofNat (nat_lit 140285)),true⟩,
      ⟨(.ofNat (nat_lit 47291)),(.ofNat (nat_lit 50492)),true⟩,
      ⟨(.ofNat (nat_lit 11597)),(.ofNat (nat_lit 14798)),true⟩,
      ⟨(.ofNat (nat_lit 16434)),(.ofNat (nat_lit 19635)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21822904404131598467)),(.ofNat (nat_lit 21822904404131598739)),true⟩⟩

theorem first4694 : firstAt [(nat_lit 46940),(nat_lit 46941),(nat_lit 46942),(nat_lit 46943),(nat_lit 46944)]
    [(nat_lit 9971613589621752388390500822188259425468),(nat_lit 9971613589645551940726889014475457266490),(nat_lit 9971613882581162690520026962949584930184),(nat_lit 9971613691679562718653886597014514106722),(nat_lit 9971613612675264067116434951571776226951),(nat_lit 9971613626651229003556313585171342465270),(nat_lit 9971613589608424659185223964816318505136),(nat_lit 9971613589608424659185223964816318505136),(nat_lit 9971616069654423655622786253951816266285),(nat_lit 9971614474217112724794697498160822090611),(nat_lit 9971613790540511985289762811534997125948),(nat_lit 9971613913880186494432966534525849738782)]
    [(nat_lit 8446285247687057232),(nat_lit 8446285247687057232),(nat_lit 8446285247687057232),(nat_lit 8446285247687057232),(nat_lit 8446285247687057232),(nat_lit 8446285247687057232),(nat_lit 16892570495374114464),(nat_lit 16892570495374114464),(nat_lit 1348476992330699579515170),(nat_lit 593900121412395983507042),(nat_lit 154746711444298844152239),(nat_lit 238692241093484299137693)]
    (nat_lit 8446285247687057232)
    [(nat_lit 272567733763543462682106337666103),(nat_lit 272567733763841546854803209749846),(nat_lit 272567734428653410113242933558739),(nat_lit 272567734004105842551074980433179),(nat_lit 272567733830181040207170323075968),(nat_lit 272567733856011707427088777260609),(nat_lit 272567733763354936988890264280088),(nat_lit 272567733763354936988890264280088),(nat_lit 272567738816780142438638213843743),(nat_lit 272567735535795634332599907951474),(nat_lit 272567734240362601884450407946642),(nat_lit 272567734414416030035299466183044)]
    [(nat_lit 230873850856),(nat_lit 230873850856),(nat_lit 230873850856),(nat_lit 230873850856),(nat_lit 230873850856),(nat_lit 230873850856),(nat_lit 461747701712),(nat_lit 461747701712),(nat_lit 1769368355090665),(nat_lit 640326073845468),(nat_lit 177984306038761),(nat_lit 245246117638905)]
    (nat_lit 230873850856) = true := by decide +kernel

theorem sums4694 : chunkAt [(nat_lit 46940),(nat_lit 46941),(nat_lit 46942),(nat_lit 46943),(nat_lit 46944),(nat_lit 46945),(nat_lit 46946),(nat_lit 46947),(nat_lit 46948),(nat_lit 46949)] cells4694 = true :=
  chunk_split (I := [(nat_lit 46940),(nat_lit 46941),(nat_lit 46942),(nat_lit 46943),(nat_lit 46944)]) (J := [(nat_lit 46945),(nat_lit 46946),(nat_lit 46947),(nat_lit 46948),(nat_lit 46949)]) first4694 (by decide +kernel)

noncomputable def cells4695 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 341676241)),(.ofNat (nat_lit 341679442)),true⟩,
      ⟨(.ofNat (nat_lit 952427465)),(.ofNat (nat_lit 952430666)),true⟩,
      ⟨(.ofNat (nat_lit 8414272014231)),(.ofNat (nat_lit 8414272017433)),true⟩,
      ⟨(.ofNat (nat_lit 2930673479796)),(.ofNat (nat_lit 2930673482998)),true⟩,
      ⟨(.ofNat (nat_lit 661602465190)),(.ofNat (nat_lit 661602468391)),true⟩,
      ⟨(.ofNat (nat_lit 1061956881286)),(.ofNat (nat_lit 1061956884488)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 73107356678392)),(.ofNat (nat_lit 73107356721861)),true⟩,
      ⟨(.ofNat (nat_lit 26052962262817)),(.ofNat (nat_lit 26052962283618)),true⟩,
      ⟨(.ofNat (nat_lit 5907218170097)),(.ofNat (nat_lit 5907218177862)),true⟩,
      ⟨(.ofNat (nat_lit 9536543322420)),(.ofNat (nat_lit 9536543332670)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1542)),(.ofNat (nat_lit 1658)),true⟩,
      ⟨(.negSucc (nat_lit 1452)),(.ofNat (nat_lit 1748)),true⟩,
      ⟨(.ofNat (nat_lit 210386)),(.ofNat (nat_lit 213587)),true⟩,
      ⟨(.ofNat (nat_lit 72812)),(.ofNat (nat_lit 76013)),true⟩,
      ⟨(.ofNat (nat_lit 18684)),(.ofNat (nat_lit 21885)),true⟩,
      ⟨(.ofNat (nat_lit 25921)),(.ofNat (nat_lit 29122)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1477684)),(.ofNat (nat_lit 1480885)),true⟩,
      ⟨(.ofNat (nat_lit 503424)),(.ofNat (nat_lit 506625)),true⟩,
      ⟨(.ofNat (nat_lit 131881)),(.ofNat (nat_lit 135082)),true⟩,
      ⟨(.ofNat (nat_lit 177409)),(.ofNat (nat_lit 180610)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21203077128660400527)),(.ofNat (nat_lit 21203077128660400799)),true⟩⟩

theorem first4695 : firstAt [(nat_lit 46950),(nat_lit 46951),(nat_lit 46952),(nat_lit 46953),(nat_lit 46954)]
    [(nat_lit 9494380287191401234475571038135164485779),(nat_lit 9494380287215547588465632396487574552897),(nat_lit 9494380604127419077852563823011494386376),(nat_lit 9494380397392912908600829741184154172113),(nat_lit 9494380312065249636110634844077915408752),(nat_lit 9494380327022194885254526905824487136177),(nat_lit 9494380287177829382261642943387129434403),(nat_lit 9494380287177829382261642943387129434403),(nat_lit 9494382925216420154509205928759121348599),(nat_lit 9494381227469886236562818760974735196703),(nat_lit 9494380500809587805219555027471158784290),(nat_lit 9494380631163352820849351879206411344346)]
    [(nat_lit 8042052917001367261),(nat_lit 8042052917001367261),(nat_lit 8042052917001367261),(nat_lit 8042052917001367261),(nat_lit 8042052917001367261),(nat_lit 8042052917001367261),(nat_lit 16084105834002734522),(nat_lit 16084105834002734522),(nat_lit 1418486734208924160569507),(nat_lit 627565253970534860016360),(nat_lit 163953439886830031494694),(nat_lit 252423015790031347049746)]
    (nat_lit 8042052917001367261)
    [(nat_lit 4656380268424649716813997326301924),(nat_lit 4656380268431185268888973612199460),(nat_lit 4656380283794394242961216038996832),(nat_lit 4656380273816743851850241799574024),(nat_lit 4656380269891460706240865770320667),(nat_lit 4656380270416059644183276396590311),(nat_lit 4656380268420516255203323736462631),(nat_lit 4656380268420516255203323736462631),(nat_lit 4656380375716678069018661097300669),(nat_lit 4656380305049079455138162982952950),(nat_lit 4656380278101440751864937951810954),(nat_lit 4656380281402698184707330310586086)]
    [(nat_lit 3944107502297),(nat_lit 3944107502297),(nat_lit 3944107502297),(nat_lit 3944107502297),(nat_lit 3944107502297),(nat_lit 3944107502297),(nat_lit 7888215004594),(nat_lit 7888215004594),(nat_lit 32488081124497062),(nat_lit 11399272519872305),(nat_lit 3112260601392884),(nat_lit 4204879150257603)]
    (nat_lit 3944107502297) = true := by decide +kernel

theorem sums4695 : chunkAt [(nat_lit 46950),(nat_lit 46951),(nat_lit 46952),(nat_lit 46953),(nat_lit 46954),(nat_lit 46955),(nat_lit 46956),(nat_lit 46957),(nat_lit 46958),(nat_lit 46959)] cells4695 = true :=
  chunk_split (I := [(nat_lit 46950),(nat_lit 46951),(nat_lit 46952),(nat_lit 46953),(nat_lit 46954)]) (J := [(nat_lit 46955),(nat_lit 46956),(nat_lit 46957),(nat_lit 46958),(nat_lit 46959)]) first4695 (by decide +kernel)

noncomputable def cells4696 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 464680200)),(.ofNat (nat_lit 464683402)),true⟩,
      ⟨(.ofNat (nat_lit 1283421301)),(.ofNat (nat_lit 1283424502)),true⟩,
      ⟨(.ofNat (nat_lit 10252354781921)),(.ofNat (nat_lit 10252354785123)),true⟩,
      ⟨(.ofNat (nat_lit 3557870554213)),(.ofNat (nat_lit 3557870557414)),true⟩,
      ⟨(.ofNat (nat_lit 804575490590)),(.ofNat (nat_lit 804575493791)),true⟩,
      ⟨(.ofNat (nat_lit 1282260603801)),(.ofNat (nat_lit 1282260607002)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 79854777462397)),(.ofNat (nat_lit 79854777507281)),true⟩,
      ⟨(.ofNat (nat_lit 28485687377825)),(.ofNat (nat_lit 28485687399785)),true⟩,
      ⟨(.ofNat (nat_lit 6496532851695)),(.ofNat (nat_lit 6496532859846)),true⟩,
      ⟨(.ofNat (nat_lit 10417611926278)),(.ofNat (nat_lit 10417611937068)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1463)),(.ofNat (nat_lit 1737)),true⟩,
      ⟨(.negSucc (nat_lit 1248)),(.ofNat (nat_lit 1952)),true⟩,
      ⟨(.ofNat (nat_lit 514219)),(.ofNat (nat_lit 517420)),true⟩,
      ⟨(.ofNat (nat_lit 180920)),(.ofNat (nat_lit 184121)),true⟩,
      ⟨(.ofNat (nat_lit 48355)),(.ofNat (nat_lit 51556)),true⟩,
      ⟨(.ofNat (nat_lit 66313)),(.ofNat (nat_lit 69514)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 3544873)),(.ofNat (nat_lit 3548074)),true⟩,
      ⟨(.ofNat (nat_lit 1218621)),(.ofNat (nat_lit 1221822)),true⟩,
      ⟨(.ofNat (nat_lit 322351)),(.ofNat (nat_lit 325552)),true⟩,
      ⟨(.ofNat (nat_lit 433826)),(.ofNat (nat_lit 437027)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27351279235105679302)),(.ofNat (nat_lit 27351279235105679574)),true⟩⟩

theorem first4696 : firstAt [(nat_lit 46960),(nat_lit 46961),(nat_lit 46962),(nat_lit 46963),(nat_lit 46964)]
    [(nat_lit 11856103830525960144289550484542465012030),(nat_lit 11856103830553616713865475275212904647001),(nat_lit 11856104165663764537007714631263602218974),(nat_lit 11856103946478869183949999056130116889553),(nat_lit 11856103856731364180675305503725641718031),(nat_lit 11856103872126571643923141896459139493594),(nat_lit 11856103830510136975655952406311711628380),(nat_lit 11856103830510136975655952406311711628380),(nat_lit 11856106288571196800373798903772761371395),(nat_lit 11856104707250285137007450921373459340175),(nat_lit 11856104030961656958506133344775833526574),(nat_lit 11856104150696869786451063520134092369165)]
    [(nat_lit 10042510570510001060),(nat_lit 10042510570510001060),(nat_lit 10042510570510001060),(nat_lit 10042510570510001060),(nat_lit 10042510570510001060),(nat_lit 10042510570510001060),(nat_lit 20085021141020002120),(nat_lit 20085021141020002120),(nat_lit 1256761191767964224067324),(nat_lit 573904396304337027925629),(nat_lit 152648974544616593837758),(nat_lit 233192902733568939655395)]
    (nat_lit 10042510570510001060)
    [(nat_lit 3008455437814980286715643821592972),(nat_lit 3008455437819925532501217514085787),(nat_lit 3008455451194248360049655234148372),(nat_lit 3008455442412073147130291194054784),(nat_lit 3008455439041394845584178029222152),(nat_lit 3008455439457622952014890700891760),(nat_lit 3008455437811852626897107934040179),(nat_lit 3008455437811852626897107934040179),(nat_lit 3008455520620778105544448489374540),(nat_lit 3008455465578345446399802577765397),(nat_lit 3008455445016771607954398999859838),(nat_lit 3008455447386139499762023188012574)]
    [(nat_lit 2548260876173),(nat_lit 2548260876173),(nat_lit 2548260876173),(nat_lit 2548260876173),(nat_lit 2548260876173),(nat_lit 2548260876173),(nat_lit 5096521752346),(nat_lit 5096521752346),(nat_lit 20583864139325161),(nat_lit 7084801180811483),(nat_lit 1898990773772880),(nat_lit 2540861239396760)]
    (nat_lit 2548260876173) = true := by decide +kernel

theorem sums4696 : chunkAt [(nat_lit 46960),(nat_lit 46961),(nat_lit 46962),(nat_lit 46963),(nat_lit 46964),(nat_lit 46965),(nat_lit 46966),(nat_lit 46967),(nat_lit 46968),(nat_lit 46969)] cells4696 = true :=
  chunk_split (I := [(nat_lit 46960),(nat_lit 46961),(nat_lit 46962),(nat_lit 46963),(nat_lit 46964)]) (J := [(nat_lit 46965),(nat_lit 46966),(nat_lit 46967),(nat_lit 46968),(nat_lit 46969)]) first4696 (by decide +kernel)

noncomputable def cells4697 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 387549649)),(.ofNat (nat_lit 387552850)),true⟩,
      ⟨(.ofNat (nat_lit 1088898752)),(.ofNat (nat_lit 1088901954)),true⟩,
      ⟨(.ofNat (nat_lit 9360132289339)),(.ofNat (nat_lit 9360132292540)),true⟩,
      ⟨(.ofNat (nat_lit 3283462433168)),(.ofNat (nat_lit 3283462436370)),true⟩,
      ⟨(.ofNat (nat_lit 743138263602)),(.ofNat (nat_lit 743138266803)),true⟩,
      ⟨(.ofNat (nat_lit 1203068770834)),(.ofNat (nat_lit 1203068774035)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 87430514233947)),(.ofNat (nat_lit 87430514286609)),true⟩,
      ⟨(.ofNat (nat_lit 31232398829980)),(.ofNat (nat_lit 31232398854488)),true⟩,
      ⟨(.ofNat (nat_lit 7073091807157)),(.ofNat (nat_lit 7073091815832)),true⟩,
      ⟨(.ofNat (nat_lit 11490007858645)),(.ofNat (nat_lit 11490007870349)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1542)),(.ofNat (nat_lit 1658)),true⟩,
      ⟨(.negSucc (nat_lit 1451)),(.ofNat (nat_lit 1749)),true⟩,
      ⟨(.ofNat (nat_lit 276175)),(.ofNat (nat_lit 279376)),true⟩,
      ⟨(.ofNat (nat_lit 101453)),(.ofNat (nat_lit 104654)),true⟩,
      ⟨(.ofNat (nat_lit 27425)),(.ofNat (nat_lit 30626)),true⟩,
      ⟨(.ofNat (nat_lit 38846)),(.ofNat (nat_lit 42047)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 2394187)),(.ofNat (nat_lit 2397388)),true⟩,
      ⟨(.ofNat (nat_lit 858854)),(.ofNat (nat_lit 862055)),true⟩,
      ⟨(.ofNat (nat_lit 233703)),(.ofNat (nat_lit 236904)),true⟩,
      ⟨(.ofNat (nat_lit 321110)),(.ofNat (nat_lit 324311)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23235848539713726157)),(.ofNat (nat_lit 23235848539713726429)),true⟩⟩

theorem first4697 : firstAt [(nat_lit 46970),(nat_lit 46971),(nat_lit 46972),(nat_lit 46973),(nat_lit 46974)]
    [(nat_lit 10682008873126428098877626251012539544543),(nat_lit 10682008873156959478884067924451923522541),(nat_lit 10682009310831710583364503798345359311341),(nat_lit 10682009026340122717535949441526778875760),(nat_lit 10682008907737475141459045747203729453252),(nat_lit 10682008929066735056009539971569069869801),(nat_lit 10682008873109556011910061389893444706903),(nat_lit 10682008873109556011910061389893444706903),(nat_lit 10682012967125932584312999662923312648778),(nat_lit 10682010333569230335797967557705495835998),(nat_lit 10682009203538866606775450018486959782590),(nat_lit 10682009409317723072780098486446143890533)]
    [(nat_lit 9048013458386574761),(nat_lit 9048013458386574761),(nat_lit 9048013458386574761),(nat_lit 9048013458386574761),(nat_lit 9048013458386574761),(nat_lit 9048013458386574761),(nat_lit 18096026916773149522),(nat_lit 18096026916773149522),(nat_lit 2322813405976655170610810),(nat_lit 999015935579365973343575),(nat_lit 256441300059355775316037),(nat_lit 398165070206191432748856)]
    (nat_lit 9048013458386574761)
    [(nat_lit 3676936104547204255959646804568753),(nat_lit 3676936104553484898049173760800523),(nat_lit 3676936124282798835030314451941542),(nat_lit 3676936111855847066083264894372904),(nat_lit 3676936106602122070579030569580886),(nat_lit 3676936107408708091250583619054166),(nat_lit 3676936104543232014184521581376231),(nat_lit 3676936104543232014184521581376231),(nat_lit 3676936275555411921890409926079264),(nat_lit 3676936165907247034796469820852936),(nat_lit 3676936121321234520492604346017014),(nat_lit 3676936127536002044765274532066114)]
    [(nat_lit 3114486025497),(nat_lit 3114486025497),(nat_lit 3114486025497),(nat_lit 3114486025497),(nat_lit 3114486025497),(nat_lit 3114486025497),(nat_lit 6228972050994),(nat_lit 6228972050994),(nat_lit 72259796408958286),(nat_lit 26707798105103781),(nat_lit 7511704340491007),(nat_lit 10362655371838512)]
    (nat_lit 3114486025497) = true := by decide +kernel

theorem sums4697 : chunkAt [(nat_lit 46970),(nat_lit 46971),(nat_lit 46972),(nat_lit 46973),(nat_lit 46974),(nat_lit 46975),(nat_lit 46976),(nat_lit 46977),(nat_lit 46978),(nat_lit 46979)] cells4697 = true :=
  chunk_split (I := [(nat_lit 46970),(nat_lit 46971),(nat_lit 46972),(nat_lit 46973),(nat_lit 46974)]) (J := [(nat_lit 46975),(nat_lit 46976),(nat_lit 46977),(nat_lit 46978),(nat_lit 46979)]) first4697 (by decide +kernel)

noncomputable def cells4698 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 434152232)),(.ofNat (nat_lit 434155433)),true⟩,
      ⟨(.ofNat (nat_lit 1224207796)),(.ofNat (nat_lit 1224210997)),true⟩,
      ⟨(.ofNat (nat_lit 12660418176804)),(.ofNat (nat_lit 12660418180006)),true⟩,
      ⟨(.ofNat (nat_lit 4438076267635)),(.ofNat (nat_lit 4438076270836)),true⟩,
      ⟨(.ofNat (nat_lit 1001171274770)),(.ofNat (nat_lit 1001171277971)),true⟩,
      ⟨(.ofNat (nat_lit 1623338560171)),(.ofNat (nat_lit 1623338563373)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 125216511210803)),(.ofNat (nat_lit 125216511287963)),true⟩,
      ⟨(.ofNat (nat_lit 44638550599081)),(.ofNat (nat_lit 44638550633575)),true⟩,
      ⟨(.ofNat (nat_lit 10063448280630)),(.ofNat (nat_lit 10063448291773)),true⟩,
      ⟨(.ofNat (nat_lit 16387981744389)),(.ofNat (nat_lit 16387981759981)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 134)),(.ofNat (nat_lit 3066)),true⟩,
      ⟨(.ofNat (nat_lit 2182)),(.ofNat (nat_lit 5383)),true⟩,
      ⟨(.ofNat (nat_lit 7621339)),(.ofNat (nat_lit 7624540)),true⟩,
      ⟨(.ofNat (nat_lit 2927656)),(.ofNat (nat_lit 2930857)),true⟩,
      ⟨(.ofNat (nat_lit 830862)),(.ofNat (nat_lit 834063)),true⟩,
      ⟨(.ofNat (nat_lit 1183968)),(.ofNat (nat_lit 1187169)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 70173624)),(.ofNat (nat_lit 70176825)),true⟩,
      ⟨(.ofNat (nat_lit 26023964)),(.ofNat (nat_lit 26027165)),true⟩,
      ⟨(.ofNat (nat_lit 7188353)),(.ofNat (nat_lit 7191554)),true⟩,
      ⟨(.ofNat (nat_lit 10048262)),(.ofNat (nat_lit 10051463)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24665281810718741880)),(.ofNat (nat_lit 24665281810718742152)),true⟩⟩

theorem first4698 : firstAt [(nat_lit 46980),(nat_lit 46981),(nat_lit 46982),(nat_lit 46983),(nat_lit 46984)]
    [(nat_lit 10741541200487414307925189790780782465579),(nat_lit 10741541200514244878852809384873092339373),(nat_lit 10741541561432747740962709386387636146018),(nat_lit 10741541327495877335774128414601965142106),(nat_lit 10741541229262594562058131053440802957064),(nat_lit 10741541247216836575967800528485631885789),(nat_lit 10741541200472664904020243171069870338868),(nat_lit 10741541200472664904020243171069870338868),(nat_lit 10741544638912235040468583074967459762228),(nat_lit 10741542430425478065337705617777046305324),(nat_lit 10741541478943884995561903872451236843543),(nat_lit 10741541653866877823377647318408888031905)]
    [(nat_lit 9098439301089856716),(nat_lit 9098439301089856716),(nat_lit 9098439301089856716),(nat_lit 9098439301089856716),(nat_lit 9098439301089856716),(nat_lit 9098439301089856716),(nat_lit 18196878602179713432),(nat_lit 18196878602179713432),(nat_lit 1963875811851631378332993),(nat_lit 842714973860796587740309),(nat_lit 215861816230506071721852),(nat_lit 335995621349541606881554)]
    (nat_lit 9098439301089856716)
    [(nat_lit 36659611118569388278429767620125800),(nat_lit 36659611118616702660952249473588775),(nat_lit 36659611235564750292320259017995203),(nat_lit 36659611163542527757841094406675447),(nat_lit 36659611131331572720003299522618264),(nat_lit 36659611136808975766726673291199489),(nat_lit 36659611118539463922902478140443659),(nat_lit 36659611118539463922902478140443659),(nat_lit 36659612099525473160486053555595655),(nat_lit 36659611481311620266897365681627050),(nat_lit 36659611218509338477157538160617499),(nat_lit 36659611258330262728244771968843792)]
    [(nat_lit 31051898450933),(nat_lit 31051898450933),(nat_lit 31051898450933),(nat_lit 31051898450933),(nat_lit 31051898450933),(nat_lit 31051898450933),(nat_lit 62103796901866),(nat_lit 62103796901866),(nat_lit 402024903579816616),(nat_lit 153957236326265208),(nat_lit 43675810365227043),(nat_lit 61556530040390609)]
    (nat_lit 31051898450933) = true := by decide +kernel

theorem sums4698 : chunkAt [(nat_lit 46980),(nat_lit 46981),(nat_lit 46982),(nat_lit 46983),(nat_lit 46984),(nat_lit 46985),(nat_lit 46986),(nat_lit 46987),(nat_lit 46988),(nat_lit 46989)] cells4698 = true :=
  chunk_split (I := [(nat_lit 46980),(nat_lit 46981),(nat_lit 46982),(nat_lit 46983),(nat_lit 46984)]) (J := [(nat_lit 46985),(nat_lit 46986),(nat_lit 46987),(nat_lit 46988),(nat_lit 46989)]) first4698 (by decide +kernel)

noncomputable def cells4699 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 353517913)),(.ofNat (nat_lit 353521114)),true⟩,
      ⟨(.ofNat (nat_lit 974657869)),(.ofNat (nat_lit 974661070)),true⟩,
      ⟨(.ofNat (nat_lit 8026269002907)),(.ofNat (nat_lit 8026269006109)),true⟩,
      ⟨(.ofNat (nat_lit 2781292411973)),(.ofNat (nat_lit 2781292415174)),true⟩,
      ⟨(.ofNat (nat_lit 628401645540)),(.ofNat (nat_lit 628401648741)),true⟩,
      ⟨(.ofNat (nat_lit 998991493980)),(.ofNat (nat_lit 998991497181)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 61752259752434)),(.ofNat (nat_lit 61752259787776)),true⟩,
      ⟨(.ofNat (nat_lit 22013061392347)),(.ofNat (nat_lit 22013061410047)),true⟩,
      ⟨(.ofNat (nat_lit 5019353688789)),(.ofNat (nat_lit 5019353695821)),true⟩,
      ⟨(.ofNat (nat_lit 8033828637545)),(.ofNat (nat_lit 8033828646612)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1591)),(.ofNat (nat_lit 1609)),true⟩,
      ⟨(.negSucc (nat_lit 1578)),(.ofNat (nat_lit 1622)),true⟩,
      ⟨(.ofNat (nat_lit 30136)),(.ofNat (nat_lit 33337)),true⟩,
      ⟨(.ofNat (nat_lit 9487)),(.ofNat (nat_lit 12688)),true⟩,
      ⟨(.ofNat (nat_lit 1408)),(.ofNat (nat_lit 4609)),true⟩,
      ⟨(.ofNat (nat_lit 2442)),(.ofNat (nat_lit 5643)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 210744)),(.ofNat (nat_lit 213945)),true⟩,
      ⟨(.ofNat (nat_lit 70664)),(.ofNat (nat_lit 73865)),true⟩,
      ⟨(.ofNat (nat_lit 17430)),(.ofNat (nat_lit 20631)),true⟩,
      ⟨(.ofNat (nat_lit 23738)),(.ofNat (nat_lit 26939)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23821354540254849021)),(.ofNat (nat_lit 23821354540254849293)),true⟩⟩

theorem first4699 : firstAt [(nat_lit 46990),(nat_lit 46991),(nat_lit 46992),(nat_lit 46993),(nat_lit 46994)]
    [(nat_lit 10246639946012482365387702102405700671581),(nat_lit 10246639946035700250815850478104299096323),(nat_lit 10246640250066783362106293194918438603448),(nat_lit 10246640051296408736491812061572815363340),(nat_lit 10246639969776760727328852345379276203555),(nat_lit 10246639983782548541110173374092014563893),(nat_lit 10246639945999263678481231361732374059678),(nat_lit 10246639945999263678481231361732374059678),(nat_lit 10246642269237551609450588996055013356022),(nat_lit 10246640773988487377778094976575310609722),(nat_lit 10246640134788099990595369554848960575370),(nat_lit 10246640248045881461544685892913193626914)]
    [(nat_lit 8679241632913401186),(nat_lit 8679241632913401186),(nat_lit 8679241632913401186),(nat_lit 8679241632913401186),(nat_lit 8679241632913401186),(nat_lit 8679241632913401186),(nat_lit 17358483265826802372),(nat_lit 17358483265826802372),(nat_lit 1207337236069384770169356),(nat_lit 545461671824809151027093),(nat_lit 144227186794492072029162),(nat_lit 220745502156828526605124)]
    (nat_lit 8679241632913401186)
    [(nat_lit 213601569075466146893653263053020),(nat_lit 213601569075718347833834256881856),(nat_lit 213601569744159752706759870373951),(nat_lit 213601569310837500384919200582362),(nat_lit 213601569139678053669306327858028),(nat_lit 213601569162028648068090264293950),(nat_lit 213601569075306640413918350044416),(nat_lit 213601569075306640413918350044416),(nat_lit 213601573871695029847465090197540),(nat_lit 213601570719316726370816987509607),(nat_lit 213601569511292109292159142761656),(nat_lit 213601569656910250767746152608186)]
    [(nat_lit 180927566592),(nat_lit 180927566592),(nat_lit 180927566592),(nat_lit 180927566592),(nat_lit 180927566592),(nat_lit 180927566592),(nat_lit 361855133184),(nat_lit 361855133184),(nat_lit 1532071315179703),(nat_lit 540146323580389),(nat_lit 147949688775270),(nat_lit 198668776339359)]
    (nat_lit 180927566592) = true := by decide +kernel

theorem sums4699 : chunkAt [(nat_lit 46990),(nat_lit 46991),(nat_lit 46992),(nat_lit 46993),(nat_lit 46994),(nat_lit 46995),(nat_lit 46996),(nat_lit 46997),(nat_lit 46998),(nat_lit 46999)] cells4699 = true :=
  chunk_split (I := [(nat_lit 46990),(nat_lit 46991),(nat_lit 46992),(nat_lit 46993),(nat_lit 46994)]) (J := [(nat_lit 46995),(nat_lit 46996),(nat_lit 46997),(nat_lit 46998),(nat_lit 46999)]) first4699 (by decide +kernel)

end Domino.Motif.Bind.Page469

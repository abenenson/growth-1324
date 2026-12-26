module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.InTwoParts

/-! # Places 44600 to 44699

Chunks 4460 to 4469 of `mixedCut`, each in two declarations. -/
@[expose] public section
namespace Domino.Motif.Bind.Page446
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells4460 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 328930455)),(.ofNat (nat_lit 328933656)),true⟩,
      ⟨(.ofNat (nat_lit 941181325)),(.ofNat (nat_lit 941184526)),true⟩,
      ⟨(.ofNat (nat_lit 9366039218021)),(.ofNat (nat_lit 9366039221222)),true⟩,
      ⟨(.ofNat (nat_lit 3385505362029)),(.ofNat (nat_lit 3385505365230)),true⟩,
      ⟨(.ofNat (nat_lit 734796496083)),(.ofNat (nat_lit 734796499284)),true⟩,
      ⟨(.ofNat (nat_lit 1279875246696)),(.ofNat (nat_lit 1279875249898)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 111881158436354)),(.ofNat (nat_lit 111881158514216)),true⟩,
      ⟨(.ofNat (nat_lit 40503636611319)),(.ofNat (nat_lit 40503636645036)),true⟩,
      ⟨(.ofNat (nat_lit 8827227053284)),(.ofNat (nat_lit 8827227063874)),true⟩,
      ⟨(.ofNat (nat_lit 15119295943637)),(.ofNat (nat_lit 15119295958805)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 134358)),(.ofNat (nat_lit 137559)),true⟩,
      ⟨(.ofNat (nat_lit 377860)),(.ofNat (nat_lit 381061)),true⟩,
      ⟨(.ofNat (nat_lit 2594544037)),(.ofNat (nat_lit 2594547238)),true⟩,
      ⟨(.ofNat (nat_lit 1292191711)),(.ofNat (nat_lit 1292194912)),true⟩,
      ⟨(.ofNat (nat_lit 267931768)),(.ofNat (nat_lit 267934969)),true⟩,
      ⟨(.ofNat (nat_lit 588317684)),(.ofNat (nat_lit 588320885)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 32067369869)),(.ofNat (nat_lit 32067373092)),true⟩,
      ⟨(.ofNat (nat_lit 15409460480)),(.ofNat (nat_lit 15409463692)),true⟩,
      ⟨(.ofNat (nat_lit 3130629245)),(.ofNat (nat_lit 3130632449)),true⟩,
      ⟨(.ofNat (nat_lit 6767190479)),(.ofNat (nat_lit 6767193685)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 19271998741927141835)),(.ofNat (nat_lit 19271998741927142107)),true⟩⟩

theorem first4460 : firstAt [(nat_lit 44600),(nat_lit 44601),(nat_lit 44602),(nat_lit 44603),(nat_lit 44604)]
    [(nat_lit 8440885041246043513678991809637758691330),(nat_lit 8440885041272425595436553906312226347205),(nat_lit 8440885543923593690551772976856942773284),(nat_lit 8440885222509731115960752465175596535271),(nat_lit 8440885080479540059266290215103349698046),(nat_lit 8440885109596680956131417537195289274608),(nat_lit 8440885041232010766131287538383025751114),(nat_lit 8440885041232010766131287538383025751114),(nat_lit 8440891424048385630500162498079510387354),(nat_lit 8440887344266514189024210785334834792979),(nat_lit 8440885541847298025598377513003978544373),(nat_lit 8440885898537064666700555610090609894024)]
    [(nat_lit 7149707733909486518),(nat_lit 7149707733909486518),(nat_lit 7149707733909486518),(nat_lit 7149707733909486518),(nat_lit 7149707733909486518),(nat_lit 7149707733909486518),(nat_lit 14299415467818973036),(nat_lit 14299415467818973036),(nat_lit 4407783663243685863030806),(nat_lit 1778293486666641542647971),(nat_lit 426557293575822128944035),(nat_lit 693016199548250515610641)]
    (nat_lit 7149707733909486518)
    [(nat_lit 77043040525659067144735693854408662212),(nat_lit 77043040525677013277950490104093455636),(nat_lit 77043040717060321957851149883728791641),(nat_lit 77043040620980715954560762069020852353),(nat_lit 77043040545415613901635097105275382655),(nat_lit 77043040569052360377713735240299628767),(nat_lit 77043040525649048538625097781709526922),(nat_lit 77043040525649048538625097781709526922),(nat_lit 77043042891525736166086570648585672222),(nat_lit 77043041662540974743582170699281856975),(nat_lit 77043040756621676750750671709804049344),(nat_lit 77043041024925553287979392653275582908)]
    [(nat_lit 65257993681873014),(nat_lit 65257993681873014),(nat_lit 65257993681873014),(nat_lit 65257993681873014),(nat_lit 65257993681873014),(nat_lit 65257993681873014),(nat_lit 130515987363746028),(nat_lit 130515987363746028),(nat_lit 1624065890350061109859),(nat_lit 801319304907510393835),(nat_lit 164231193971083659575),(nat_lit 357027356236684949678)]
    (nat_lit 65257993681873014) = true := by decide +kernel

theorem sums4460 : chunkAt [(nat_lit 44600),(nat_lit 44601),(nat_lit 44602),(nat_lit 44603),(nat_lit 44604),(nat_lit 44605),(nat_lit 44606),(nat_lit 44607),(nat_lit 44608),(nat_lit 44609)] cells4460 = true :=
  chunk_split (I := [(nat_lit 44600),(nat_lit 44601),(nat_lit 44602),(nat_lit 44603),(nat_lit 44604)]) (J := [(nat_lit 44605),(nat_lit 44606),(nat_lit 44607),(nat_lit 44608),(nat_lit 44609)]) first4460 (by decide +kernel)

noncomputable def cells4461 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 314133482)),(.ofNat (nat_lit 314136683)),true⟩,
      ⟨(.ofNat (nat_lit 893178836)),(.ofNat (nat_lit 893182037)),true⟩,
      ⟨(.ofNat (nat_lit 7348448296027)),(.ofNat (nat_lit 7348448299228)),true⟩,
      ⟨(.ofNat (nat_lit 2658533061026)),(.ofNat (nat_lit 2658533064227)),true⟩,
      ⟨(.ofNat (nat_lit 580454151256)),(.ofNat (nat_lit 580454154457)),true⟩,
      ⟨(.ofNat (nat_lit 1002477182222)),(.ofNat (nat_lit 1002477185423)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 76451341565628)),(.ofNat (nat_lit 76451341615045)),true⟩,
      ⟨(.ofNat (nat_lit 27846928588014)),(.ofNat (nat_lit 27846928610807)),true⟩,
      ⟨(.ofNat (nat_lit 6114346186377)),(.ofNat (nat_lit 6114346194452)),true⟩,
      ⟨(.ofNat (nat_lit 10421581591799)),(.ofNat (nat_lit 10421581602802)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 673)),(.ofNat (nat_lit 2527)),true⟩,
      ⟨(.ofNat (nat_lit 791)),(.ofNat (nat_lit 3992)),true⟩,
      ⟨(.ofNat (nat_lit 3440688)),(.ofNat (nat_lit 3443889)),true⟩,
      ⟨(.ofNat (nat_lit 1615158)),(.ofNat (nat_lit 1618359)),true⟩,
      ⟨(.ofNat (nat_lit 361851)),(.ofNat (nat_lit 365052)),true⟩,
      ⟨(.ofNat (nat_lit 717915)),(.ofNat (nat_lit 721116)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 32480790)),(.ofNat (nat_lit 32483991)),true⟩,
      ⟨(.ofNat (nat_lit 14637603)),(.ofNat (nat_lit 14640804)),true⟩,
      ⟨(.ofNat (nat_lit 3191758)),(.ofNat (nat_lit 3194959)),true⟩,
      ⟨(.ofNat (nat_lit 6213297)),(.ofNat (nat_lit 6216498)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 18061064634695347018)),(.ofNat (nat_lit 18061064634695347290)),true⟩⟩

theorem first4461 : firstAt [(nat_lit 44610),(nat_lit 44611),(nat_lit 44612),(nat_lit 44613),(nat_lit 44614)]
    [(nat_lit 8188792322342303127134334580427981232699),(nat_lit 8188792322365797648588541842510715192076),(nat_lit 8188792620021861597114380551840646331183),(nat_lit 8188792429937581416660988230873634663973),(nat_lit 8188792345812021530137842349956815042328),(nat_lit 8188792362830533866092434557351900149040),(nat_lit 8188792322329525289251411503675828155625),(nat_lit 8188792322329525289251411503675828155625),(nat_lit 8188795381676113987628966050355187219140),(nat_lit 8188793436760512257674432044361905832599),(nat_lit 8188792567011755034367961667204951857303),(nat_lit 8188792739154648654334117029186877067815)]
    [(nat_lit 6936176895236164375),(nat_lit 6936176895236164375),(nat_lit 6936176895236164375),(nat_lit 6936176895236164375),(nat_lit 6936176895236164375),(nat_lit 6936176895236164375),(nat_lit 13872353790472328750),(nat_lit 13872353790472328750),(nat_lit 1840097993347728127564721),(nat_lit 781972492391078474641068),(nat_lit 194841799757398447905419),(nat_lit 311608955814977122216393)]
    (nat_lit 6936176895236164375)
    [(nat_lit 15588225044092779351472158547700016),(nat_lit 15588225044109957868785762559883618),(nat_lit 15588225083566137487402950136262820),(nat_lit 15588225062735605273289825309224206),(nat_lit 15588225048247209406826223307520808),(nat_lit 15588225052466745743661210322586910),(nat_lit 15588225044081914662294085047512496),(nat_lit 15588225044081914662294085047512496),(nat_lit 15588225418082428626261539511656222),(nat_lit 15588225213601110877843576163644682),(nat_lit 15588225080833072799751240010279480),(nat_lit 15588225116771353520920249246477522)]
    [(nat_lit 13203740201552),(nat_lit 13203740201552),(nat_lit 13203740201552),(nat_lit 13203740201552),(nat_lit 13203740201552),(nat_lit 13203740201552),(nat_lit 26407480403104),(nat_lit 26407480403104),(nat_lit 181167659021610692),(nat_lit 85239013231018664),(nat_lit 18946903908947276),(nat_lit 37746762305172886)]
    (nat_lit 13203740201552) = true := by decide +kernel

theorem sums4461 : chunkAt [(nat_lit 44610),(nat_lit 44611),(nat_lit 44612),(nat_lit 44613),(nat_lit 44614),(nat_lit 44615),(nat_lit 44616),(nat_lit 44617),(nat_lit 44618),(nat_lit 44619)] cells4461 = true :=
  chunk_split (I := [(nat_lit 44610),(nat_lit 44611),(nat_lit 44612),(nat_lit 44613),(nat_lit 44614)]) (J := [(nat_lit 44615),(nat_lit 44616),(nat_lit 44617),(nat_lit 44618),(nat_lit 44619)]) first4461 (by decide +kernel)

noncomputable def cells4462 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 387518938)),(.ofNat (nat_lit 387522139)),true⟩,
      ⟨(.ofNat (nat_lit 1087476647)),(.ofNat (nat_lit 1087479848)),true⟩,
      ⟨(.ofNat (nat_lit 7198455253174)),(.ofNat (nat_lit 7198455256375)),true⟩,
      ⟨(.ofNat (nat_lit 2611094868708)),(.ofNat (nat_lit 2611094871909)),true⟩,
      ⟨(.ofNat (nat_lit 569929722279)),(.ofNat (nat_lit 569929725480)),true⟩,
      ⟨(.ofNat (nat_lit 982732599693)),(.ofNat (nat_lit 982732602895)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 66237660376765)),(.ofNat (nat_lit 66237660417223)),true⟩,
      ⟨(.ofNat (nat_lit 24299858587906)),(.ofNat (nat_lit 24299858607432)),true⟩,
      ⟨(.ofNat (nat_lit 5348754518451)),(.ofNat (nat_lit 5348754525794)),true⟩,
      ⟨(.ofNat (nat_lit 9119769543237)),(.ofNat (nat_lit 9119769553020)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1535)),(.ofNat (nat_lit 1665)),true⟩,
      ⟨(.negSucc (nat_lit 1434)),(.ofNat (nat_lit 1766)),true⟩,
      ⟨(.ofNat (nat_lit 185984)),(.ofNat (nat_lit 189185)),true⟩,
      ⟨(.ofNat (nat_lit 83577)),(.ofNat (nat_lit 86778)),true⟩,
      ⟨(.ofNat (nat_lit 17450)),(.ofNat (nat_lit 20651)),true⟩,
      ⟨(.ofNat (nat_lit 35090)),(.ofNat (nat_lit 38291)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1547566)),(.ofNat (nat_lit 1550767)),true⟩,
      ⟨(.ofNat (nat_lit 674104)),(.ofNat (nat_lit 677305)),true⟩,
      ⟨(.ofNat (nat_lit 144571)),(.ofNat (nat_lit 147772)),true⟩,
      ⟨(.ofNat (nat_lit 276146)),(.ofNat (nat_lit 279347)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22877928368901801132)),(.ofNat (nat_lit 22877928368901801404)),true⟩⟩

theorem first4462 : firstAt [(nat_lit 44620),(nat_lit 44621),(nat_lit 44622),(nat_lit 44623),(nat_lit 44624)]
    [(nat_lit 9799298932074225260094165166705863976929),(nat_lit 9799298932099656784801600082294484165196),(nat_lit 9799299191996437989491334553224931681064),(nat_lit 9799299026290225085165782029139637890199),(nat_lit 9799298952600450298001612232425883968641),(nat_lit 9799298967399946236484938617688413450263),(nat_lit 9799298932060058510260340430833625049986),(nat_lit 9799298932060058510260340430833625049986),(nat_lit 9799301228889391521136720778164441934482),(nat_lit 9799299776003407240918735942227811271503),(nat_lit 9799299117827950405883189813985566460057),(nat_lit 9799299248541994392347392865626135453431)]
    [(nat_lit 8300329055448749182),(nat_lit 8300329055448749182),(nat_lit 8300329055448749182),(nat_lit 8300329055448749182),(nat_lit 8300329055448749182),(nat_lit 8300329055448749182),(nat_lit 16600658110897498364),(nat_lit 16600658110897498364),(nat_lit 1266704910468461674871275),(nat_lit 560828363798571919516860),(nat_lit 143125106016141098498192),(nat_lit 226803350217115630129842)]
    (nat_lit 8300329055448749182)
    [(nat_lit 3415402906760701056210795645917363),(nat_lit 3415402906765220188814369368068572),(nat_lit 3415402915105252952238760435987477),(nat_lit 3415402910511300446309237551548199),(nat_lit 3415402907594877263444710839679513),(nat_lit 3415402908356090357541560474603768),(nat_lit 3415402906757842895046319682358756),(nat_lit 3415402906757842895046319682358756),(nat_lit 3415402974068242272005425526388521),(nat_lit 3415402935853587922638602227810480),(nat_lit 3415402913030459260674778731427687),(nat_lit 3415402918591655623550153769331453)]
    [(nat_lit 2892958790172),(nat_lit 2892958790172),(nat_lit 2892958790172),(nat_lit 2892958790172),(nat_lit 2892958790172),(nat_lit 2892958790172),(nat_lit 5785917580344),(nat_lit 5785917580344),(nat_lit 25267020025653027),(nat_lit 11357030466789812),(nat_lit 2530505919970747),(nat_lit 4809666536687050)]
    (nat_lit 2892958790172) = true := by decide +kernel

theorem sums4462 : chunkAt [(nat_lit 44620),(nat_lit 44621),(nat_lit 44622),(nat_lit 44623),(nat_lit 44624),(nat_lit 44625),(nat_lit 44626),(nat_lit 44627),(nat_lit 44628),(nat_lit 44629)] cells4462 = true :=
  chunk_split (I := [(nat_lit 44620),(nat_lit 44621),(nat_lit 44622),(nat_lit 44623),(nat_lit 44624)]) (J := [(nat_lit 44625),(nat_lit 44626),(nat_lit 44627),(nat_lit 44628),(nat_lit 44629)]) first4462 (by decide +kernel)

noncomputable def cells4463 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 327760651)),(.ofNat (nat_lit 327763852)),true⟩,
      ⟨(.ofNat (nat_lit 934507249)),(.ofNat (nat_lit 934510450)),true⟩,
      ⟨(.ofNat (nat_lit 7324733811365)),(.ofNat (nat_lit 7324733814566)),true⟩,
      ⟨(.ofNat (nat_lit 2659636630012)),(.ofNat (nat_lit 2659636633213)),true⟩,
      ⟨(.ofNat (nat_lit 580595185157)),(.ofNat (nat_lit 580595188358)),true⟩,
      ⟨(.ofNat (nat_lit 1009981229149)),(.ofNat (nat_lit 1009981232350)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 77597678470532)),(.ofNat (nat_lit 77597678520957)),true⟩,
      ⟨(.ofNat (nat_lit 28306310772453)),(.ofNat (nat_lit 28306310795623)),true⟩,
      ⟨(.ofNat (nat_lit 6211802583009)),(.ofNat (nat_lit 6211802591164)),true⟩,
      ⟨(.ofNat (nat_lit 10631778743289)),(.ofNat (nat_lit 10631778754445)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1050)),(.ofNat (nat_lit 4251)),true⟩,
      ⟨(.ofNat (nat_lit 5240)),(.ofNat (nat_lit 8441)),true⟩,
      ⟨(.ofNat (nat_lit 8358197)),(.ofNat (nat_lit 8361398)),true⟩,
      ⟨(.ofNat (nat_lit 3977334)),(.ofNat (nat_lit 3980535)),true⟩,
      ⟨(.ofNat (nat_lit 886288)),(.ofNat (nat_lit 889489)),true⟩,
      ⟨(.ofNat (nat_lit 1792820)),(.ofNat (nat_lit 1796021)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 76086642)),(.ofNat (nat_lit 76089843)),true⟩,
      ⟨(.ofNat (nat_lit 34636189)),(.ofNat (nat_lit 34639390)),true⟩,
      ⟨(.ofNat (nat_lit 7496258)),(.ofNat (nat_lit 7499459)),true⟩,
      ⟨(.ofNat (nat_lit 14851935)),(.ofNat (nat_lit 14855136)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 19137323225302852221)),(.ofNat (nat_lit 19137323225302852493)),true⟩⟩

theorem first4463 : firstAt [(nat_lit 44630),(nat_lit 44631),(nat_lit 44632),(nat_lit 44633),(nat_lit 44634)]
    [(nat_lit 9874484223133262332758206024606422367813),(nat_lit 9874484223162323323491388835164411071303),(nat_lit 9874484592129815970245998775791219497277),(nat_lit 9874484356874530376461845274662203767764),(nat_lit 9874484252327600591176454044348147517210),(nat_lit 9874484273750509881425152647613610628487),(nat_lit 9874484223117560810688652703564594667981),(nat_lit 9874484223117560810688652703564594667981),(nat_lit 9874488132259495115344849062807686424394),(nat_lit 9874485647552207917879888312500187023771),(nat_lit 9874484535790288408736500447212016141121),(nat_lit 9874484757107440008543803255592701137389)]
    [(nat_lit 8364013474123357747),(nat_lit 8364013474123357747),(nat_lit 8364013474123357747),(nat_lit 8364013474123357747),(nat_lit 8364013474123357747),(nat_lit 8364013474123357747),(nat_lit 16728026948246715494),(nat_lit 16728026948246715494),(nat_lit 2380245438645953286816381),(nat_lit 1005704624832962487741380),(nat_lit 249549916859663036365522),(nat_lit 400229965867047437869116)]
    (nat_lit 8364013474123357747)
    [(nat_lit 139858626722534231134412474638995269),(nat_lit 139858626722711970630887637501970621),(nat_lit 139858627106502467596894787787173496),(nat_lit 139858626902978500372588442603053674),(nat_lit 139858626762979134998309227072536675),(nat_lit 139858626802841644012510665172053745),(nat_lit 139858626722421818383834174423356336),(nat_lit 139858626722421818383834174423356336),(nat_lit 139858630227024142849376751795006546),(nat_lit 139858628301155813805424753497003507),(nat_lit 139858627066148858694786982179457144),(nat_lit 139858627392331283381908910091035469)]
    [(nat_lit 118464864791632),(nat_lit 118464864791632),(nat_lit 118464864791632),(nat_lit 118464864791632),(nat_lit 118464864791632),(nat_lit 118464864791632),(nat_lit 236929729583264),(nat_lit 236929729583264),(nat_lit 1616991222965613751),(nat_lit 756491098730404320),(nat_lit 169172924324019736),(nat_lit 331756507043581869)]
    (nat_lit 118464864791632) = true := by decide +kernel

theorem sums4463 : chunkAt [(nat_lit 44630),(nat_lit 44631),(nat_lit 44632),(nat_lit 44633),(nat_lit 44634),(nat_lit 44635),(nat_lit 44636),(nat_lit 44637),(nat_lit 44638),(nat_lit 44639)] cells4463 = true :=
  chunk_split (I := [(nat_lit 44630),(nat_lit 44631),(nat_lit 44632),(nat_lit 44633),(nat_lit 44634)]) (J := [(nat_lit 44635),(nat_lit 44636),(nat_lit 44637),(nat_lit 44638),(nat_lit 44639)]) first4463 (by decide +kernel)

noncomputable def cells4464 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 310450860)),(.ofNat (nat_lit 310454061)),true⟩,
      ⟨(.ofNat (nat_lit 887879958)),(.ofNat (nat_lit 887883159)),true⟩,
      ⟨(.ofNat (nat_lit 7036864189429)),(.ofNat (nat_lit 7036864192630)),true⟩,
      ⟨(.ofNat (nat_lit 2561921025117)),(.ofNat (nat_lit 2561921028318)),true⟩,
      ⟨(.ofNat (nat_lit 558970862568)),(.ofNat (nat_lit 558970865769)),true⟩,
      ⟨(.ofNat (nat_lit 976801850578)),(.ofNat (nat_lit 976801853780)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 75632137809767)),(.ofNat (nat_lit 75632137859453)),true⟩,
      ⟨(.ofNat (nat_lit 27607188577297)),(.ofNat (nat_lit 27607188600091)),true⟩,
      ⟨(.ofNat (nat_lit 6052808431466)),(.ofNat (nat_lit 6052808439513)),true⟩,
      ⟨(.ofNat (nat_lit 10384881711599)),(.ofNat (nat_lit 10384881722597)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 14)),(.ofNat (nat_lit 3186)),true⟩,
      ⟨(.ofNat (nat_lit 2492)),(.ofNat (nat_lit 5693)),true⟩,
      ⟨(.ofNat (nat_lit 5455618)),(.ofNat (nat_lit 5458819)),true⟩,
      ⟨(.ofNat (nat_lit 2634065)),(.ofNat (nat_lit 2637266)),true⟩,
      ⟨(.ofNat (nat_lit 581591)),(.ofNat (nat_lit 584792)),true⟩,
      ⟨(.ofNat (nat_lit 1191803)),(.ofNat (nat_lit 1195004)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 49763925)),(.ofNat (nat_lit 49767126)),true⟩,
      ⟨(.ofNat (nat_lit 22949930)),(.ofNat (nat_lit 22953131)),true⟩,
      ⟨(.ofNat (nat_lit 4924475)),(.ofNat (nat_lit 4927676)),true⟩,
      ⟨(.ofNat (nat_lit 9879238)),(.ofNat (nat_lit 9882439)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 19840281502730686789)),(.ofNat (nat_lit 19840281502730687061)),true⟩⟩

theorem first4464 : firstAt [(nat_lit 44640),(nat_lit 44641),(nat_lit 44642),(nat_lit 44643),(nat_lit 44644)]
    [(nat_lit 8028106135321919015394623712386265796883),(nat_lit 8028106135340073992299986890697611755813),(nat_lit 8028106333287103960441877463216669052001),(nat_lit 8028106207504299237128626735893981804543),(nat_lit 8028106151068793219579658881779428879894),(nat_lit 8028106162898299025856287629912751714374),(nat_lit 8028106135312105876925105528551468831314),(nat_lit 8028106135312105876925105528551468831314),(nat_lit 8028108211132580806714733118403326742252),(nat_lit 8028106894650815737502966298094125163522),(nat_lit 8028106301931486039529012113684323110244),(nat_lit 8028106421587922946216606998161747027507)]
    [(nat_lit 6800070400663743918),(nat_lit 6800070400663743918),(nat_lit 6800070400663743918),(nat_lit 6800070400663743918),(nat_lit 6800070400663743918),(nat_lit 6800070400663743918),(nat_lit 13600140801327487836),(nat_lit 13600140801327487836),(nat_lit 1255395663882815420334129),(nat_lit 532931209948997573735566),(nat_lit 132377891014489045716120),(nat_lit 212860642473663676828048)]
    (nat_lit 6800070400663743918)
    [(nat_lit 14619003231320635109997963749030352),(nat_lit 14619003231334929596352982757829347),(nat_lit 14619003256846888878932019213682475),(nat_lit 14619003243671145220199387121134395),(nat_lit 14619003234047092117649505590689031),(nat_lit 14619003236947607076007811050781083),(nat_lit 14619003231311594449024508415426774),(nat_lit 14619003231311594449024508415426774),(nat_lit 14619003458683029091367972526883993),(nat_lit 14619003336233889583059380473511333),(nat_lit 14619003253832477657670088864712378),(nat_lit 14619003276680449091319885367404900)]
    [(nat_lit 12382777392938),(nat_lit 12382777392938),(nat_lit 12382777392938),(nat_lit 12382777392938),(nat_lit 12382777392938),(nat_lit 12382777392938),(nat_lit 24765554785876),(nat_lit 24765554785876),(nat_lit 103743298537130668),(nat_lit 49809409916286981),(nat_lit 10946301922996391),(nat_lit 22192359063538300)]
    (nat_lit 12382777392938) = true := by decide +kernel

theorem sums4464 : chunkAt [(nat_lit 44640),(nat_lit 44641),(nat_lit 44642),(nat_lit 44643),(nat_lit 44644),(nat_lit 44645),(nat_lit 44646),(nat_lit 44647),(nat_lit 44648),(nat_lit 44649)] cells4464 = true :=
  chunk_split (I := [(nat_lit 44640),(nat_lit 44641),(nat_lit 44642),(nat_lit 44643),(nat_lit 44644)]) (J := [(nat_lit 44645),(nat_lit 44646),(nat_lit 44647),(nat_lit 44648),(nat_lit 44649)]) first4464 (by decide +kernel)

noncomputable def cells4465 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 432042943)),(.ofNat (nat_lit 432046144)),true⟩,
      ⟨(.ofNat (nat_lit 1220149219)),(.ofNat (nat_lit 1220152421)),true⟩,
      ⟨(.ofNat (nat_lit 10604433216162)),(.ofNat (nat_lit 10604433219363)),true⟩,
      ⟨(.ofNat (nat_lit 3829698492738)),(.ofNat (nat_lit 3829698495939)),true⟩,
      ⟨(.ofNat (nat_lit 834413786189)),(.ofNat (nat_lit 834413789390)),true⟩,
      ⟨(.ofNat (nat_lit 1435213179352)),(.ofNat (nat_lit 1435213182554)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 109690008346060)),(.ofNat (nat_lit 109690008416279)),true⟩,
      ⟨(.ofNat (nat_lit 39915940159461)),(.ofNat (nat_lit 39915940190987)),true⟩,
      ⟨(.ofNat (nat_lit 8751658355120)),(.ofNat (nat_lit 8751658365351)),true⟩,
      ⟨(.ofNat (nat_lit 14888974376790)),(.ofNat (nat_lit 14888974391237)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1277)),(.ofNat (nat_lit 1923)),true⟩,
      ⟨(.negSucc (nat_lit 768)),(.ofNat (nat_lit 2432)),true⟩,
      ⟨(.ofNat (nat_lit 1613571)),(.ofNat (nat_lit 1616772)),true⟩,
      ⟨(.ofNat (nat_lit 773230)),(.ofNat (nat_lit 776431)),true⟩,
      ⟨(.ofNat (nat_lit 169746)),(.ofNat (nat_lit 172947)),true⟩,
      ⟨(.ofNat (nat_lit 346193)),(.ofNat (nat_lit 349394)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 16641626)),(.ofNat (nat_lit 16644827)),true⟩,
      ⟨(.ofNat (nat_lit 7678800)),(.ofNat (nat_lit 7682001)),true⟩,
      ⟨(.ofNat (nat_lit 1651266)),(.ofNat (nat_lit 1654467)),true⟩,
      ⟨(.ofNat (nat_lit 3301661)),(.ofNat (nat_lit 3304862)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22756113136545243791)),(.ofNat (nat_lit 22756113136545244063)),true⟩⟩

theorem first4465 : firstAt [(nat_lit 44650),(nat_lit 44651),(nat_lit 44652),(nat_lit 44653),(nat_lit 44654)]
    [(nat_lit 9706560866269490118055401162490131976240),(nat_lit 9706560866300851287263366571599051118481),(nat_lit 9706561359066523612223925401685194718784),(nat_lit 9706561043993338044981458818288290541630),(nat_lit 9706560904955426518705789704538651852990),(nat_lit 9706560932971933459665011366577347587083),(nat_lit 9706560866252530039445687965778557895955),(nat_lit 9706560866252530039445687965778557895955),(nat_lit 9706566379077257600452731007103270510690),(nat_lit 9706562864701494516952217710553219712531),(nat_lit 9706561303549263458065926054613348735822),(nat_lit 9706561610802134890897930372189751656337)]
    [(nat_lit 8221776858245135085),(nat_lit 8221776858245135085),(nat_lit 8221776858245135085),(nat_lit 8221776858245135085),(nat_lit 8221776858245135085),(nat_lit 8221776858245135085),(nat_lit 16443553716490270170),(nat_lit 16443553716490270170),(nat_lit 3515948967509147161118657),(nat_lit 1459147745841733720819683),(nat_lit 357864867176653483058348),(nat_lit 575245760469103039463053)]
    (nat_lit 8221776858245135085)
    [(nat_lit 23534535515931255938110950193550926),(nat_lit 23534535515965336759055631489609750),(nat_lit 23534535628409064878867463709934017),(nat_lit 23534535570114360979550100534408723),(nat_lit 23534535527890294854964229889092630),(nat_lit 23534535540333726332643225553665872),(nat_lit 23534535515909701253299418066173746),(nat_lit 23534535515909701253299418066173746),(nat_lit 23534536691287596898022463144503823),(nat_lit 23534536060113990014387775921951699),(nat_lit 23534535633016699415439545722118094),(nat_lit 23534535750668858060782861730016891)]
    [(nat_lit 19934526980302),(nat_lit 19934526980302),(nat_lit 19934526980302),(nat_lit 19934526980302),(nat_lit 19934526980302),(nat_lit 19934526980302),(nat_lit 39869053960604),(nat_lit 39869053960604),(nat_lit 650048943713441463),(nat_lit 311211391365362828),(nat_lit 68247718302377209),(nat_lit 137596675104862414)]
    (nat_lit 19934526980302) = true := by decide +kernel

theorem sums4465 : chunkAt [(nat_lit 44650),(nat_lit 44651),(nat_lit 44652),(nat_lit 44653),(nat_lit 44654),(nat_lit 44655),(nat_lit 44656),(nat_lit 44657),(nat_lit 44658),(nat_lit 44659)] cells4465 = true :=
  chunk_split (I := [(nat_lit 44650),(nat_lit 44651),(nat_lit 44652),(nat_lit 44653),(nat_lit 44654)]) (J := [(nat_lit 44655),(nat_lit 44656),(nat_lit 44657),(nat_lit 44658),(nat_lit 44659)]) first4465 (by decide +kernel)

noncomputable def cells4466 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 409258151)),(.ofNat (nat_lit 409261352)),true⟩,
      ⟨(.ofNat (nat_lit 1158884818)),(.ofNat (nat_lit 1158888019)),true⟩,
      ⟨(.ofNat (nat_lit 9546488019616)),(.ofNat (nat_lit 9546488022817)),true⟩,
      ⟨(.ofNat (nat_lit 3453119516871)),(.ofNat (nat_lit 3453119520072)),true⟩,
      ⟨(.ofNat (nat_lit 754511049809)),(.ofNat (nat_lit 754511053010)),true⟩,
      ⟨(.ofNat (nat_lit 1297351564228)),(.ofNat (nat_lit 1297351567429)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 96113396583541)),(.ofNat (nat_lit 96113396643634)),true⟩,
      ⟨(.ofNat (nat_lit 35052234037011)),(.ofNat (nat_lit 35052234064529)),true⟩,
      ⟨(.ofNat (nat_lit 7705734991573)),(.ofNat (nat_lit 7705735000858)),true⟩,
      ⟨(.ofNat (nat_lit 13101010530432)),(.ofNat (nat_lit 13101010543337)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 446)),(.ofNat (nat_lit 2754)),true⟩,
      ⟨(.ofNat (nat_lit 1377)),(.ofNat (nat_lit 4578)),true⟩,
      ⟨(.ofNat (nat_lit 4602457)),(.ofNat (nat_lit 4605658)),true⟩,
      ⟨(.ofNat (nat_lit 2140036)),(.ofNat (nat_lit 2143237)),true⟩,
      ⟨(.ofNat (nat_lit 482761)),(.ofNat (nat_lit 485962)),true⟩,
      ⟨(.ofNat (nat_lit 936524)),(.ofNat (nat_lit 939725)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 43094453)),(.ofNat (nat_lit 43097654)),true⟩,
      ⟨(.ofNat (nat_lit 19255927)),(.ofNat (nat_lit 19259128)),true⟩,
      ⟨(.ofNat (nat_lit 4220426)),(.ofNat (nat_lit 4223627)),true⟩,
      ⟨(.ofNat (nat_lit 8057183)),(.ofNat (nat_lit 8060384)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22586950471254424834)),(.ofNat (nat_lit 22586950471254425106)),true⟩⟩

theorem first4466 : firstAt [(nat_lit 44660),(nat_lit 44661),(nat_lit 44662),(nat_lit 44663),(nat_lit 44664)]
    [(nat_lit 9815759000235626679664148591732096678727),(nat_lit 9815759000261977761765730180310958828840),(nat_lit 9815759302519049919951630102438047307372),(nat_lit 9815759109736790028276873291037129918104),(nat_lit 9815759024168411834261859410135616953211),(nat_lit 9815759041441126420092704204896170239978),(nat_lit 9815759000221185939327778802422834447260),(nat_lit 9815759000221185939327778802422834447260),(nat_lit 9815761946368039751296792991492349168128),(nat_lit 9815760077295389975923066140904939794402),(nat_lit 9815759237289328369464494720772225940980),(nat_lit 9815759403610075752257906187412278628468)]
    [(nat_lit 8314271275495275620),(nat_lit 8314271275495275620),(nat_lit 8314271275495275620),(nat_lit 8314271275495275620),(nat_lit 8314271275495275620),(nat_lit 8314271275495275620),(nat_lit 16628542550990551240),(nat_lit 16628542550990551240),(nat_lit 1704115041084211017599488),(nat_lit 735804875901919801591688),(nat_lit 185220935559025345914896),(nat_lit 294944548512107340500420)]
    (nat_lit 8314271275495275620)
    [(nat_lit 8700309333175814236528862283121253),(nat_lit 8700309333187026245237147101715748),(nat_lit 8700309355882976365281165647148837),(nat_lit 8700309343579770529817720422282252),(nat_lit 8700309335519884213568086926881602),(nat_lit 8700309337676389467510085835348892),(nat_lit 8700309333168723112927106378592654),(nat_lit 8700309333168723112927106378592654),(nat_lit 8700309529570519584896364034373528),(nat_lit 8700309419549559754057747467160699),(nat_lit 8700309352037892331972976480002905),(nat_lit 8700309368818900980724916883070063)]
    [(nat_lit 7369448656498),(nat_lit 7369448656498),(nat_lit 7369448656498),(nat_lit 7369448656498),(nat_lit 7369448656498),(nat_lit 7369448656498),(nat_lit 14738897312996),(nat_lit 14738897312996),(nat_lit 82481544584190601),(nat_lit 37670051887195702),(nat_lit 8484567102005410),(nat_lit 16112733194609945)]
    (nat_lit 7369448656498) = true := by decide +kernel

theorem sums4466 : chunkAt [(nat_lit 44660),(nat_lit 44661),(nat_lit 44662),(nat_lit 44663),(nat_lit 44664),(nat_lit 44665),(nat_lit 44666),(nat_lit 44667),(nat_lit 44668),(nat_lit 44669)] cells4466 = true :=
  chunk_split (I := [(nat_lit 44660),(nat_lit 44661),(nat_lit 44662),(nat_lit 44663),(nat_lit 44664)]) (J := [(nat_lit 44665),(nat_lit 44666),(nat_lit 44667),(nat_lit 44668),(nat_lit 44669)]) first4466 (by decide +kernel)

noncomputable def cells4467 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 391605416)),(.ofNat (nat_lit 391608617)),true⟩,
      ⟨(.ofNat (nat_lit 1091345200)),(.ofNat (nat_lit 1091348401)),true⟩,
      ⟨(.ofNat (nat_lit 7905210647534)),(.ofNat (nat_lit 7905210650735)),true⟩,
      ⟨(.ofNat (nat_lit 2861020950282)),(.ofNat (nat_lit 2861020953483)),true⟩,
      ⟨(.ofNat (nat_lit 623428321439)),(.ofNat (nat_lit 623428324640)),true⟩,
      ⟨(.ofNat (nat_lit 1065164406404)),(.ofNat (nat_lit 1065164409605)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 68175104635725)),(.ofNat (nat_lit 68175104675989)),true⟩,
      ⟨(.ofNat (nat_lit 25048221211983)),(.ofNat (nat_lit 25048221231692)),true⟩,
      ⟨(.ofNat (nat_lit 5515569295336)),(.ofNat (nat_lit 5515569302767)),true⟩,
      ⟨(.ofNat (nat_lit 9353864849441)),(.ofNat (nat_lit 9353864859317)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1508)),(.ofNat (nat_lit 1692)),true⟩,
      ⟨(.negSucc (nat_lit 1364)),(.ofNat (nat_lit 1836)),true⟩,
      ⟨(.ofNat (nat_lit 282144)),(.ofNat (nat_lit 285345)),true⟩,
      ⟨(.ofNat (nat_lit 122659)),(.ofNat (nat_lit 125860)),true⟩,
      ⟨(.ofNat (nat_lit 25861)),(.ofNat (nat_lit 29062)),true⟩,
      ⟨(.ofNat (nat_lit 48963)),(.ofNat (nat_lit 52164)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 2103048)),(.ofNat (nat_lit 2106249)),true⟩,
      ⟨(.ofNat (nat_lit 886762)),(.ofNat (nat_lit 889963)),true⟩,
      ⟨(.ofNat (nat_lit 188148)),(.ofNat (nat_lit 191349)),true⟩,
      ⟨(.ofNat (nat_lit 345373)),(.ofNat (nat_lit 348574)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23657125083674335468)),(.ofNat (nat_lit 23657125083674335740)),true⟩⟩

theorem first4467 : firstAt [(nat_lit 44670),(nat_lit 44671),(nat_lit 44672),(nat_lit 44673),(nat_lit 44674)]
    [(nat_lit 9745146671075142050551004959430512861097),(nat_lit 9745146671097942056333472089677956066072),(nat_lit 9745146902147358628641381878058557879328),(nat_lit 9745146754851630326343021984218222799015),(nat_lit 9745146689348422391840133658098493378187),(nat_lit 9745146702372852826502626481778427679111),(nat_lit 9745146671062387326795812138283309723603),(nat_lit 9745146671062387326795812138283309723603),(nat_lit 9745148640537362400880474642774858222804),(nat_lit 9745147395974766712124600218611994499593),(nat_lit 9745146830880711541029053253697810574968),(nat_lit 9745146942455241753202196169868592029567)]
    [(nat_lit 8254460306215407661),(nat_lit 8254460306215407661),(nat_lit 8254460306215407661),(nat_lit 8254460306215407661),(nat_lit 8254460306215407661),(nat_lit 8254460306215407661),(nat_lit 16508920612430815322),(nat_lit 16508920612430815322),(nat_lit 1057432040071286287052745),(nat_lit 473736576255060701117460),(nat_lit 121787117578270323510428),(nat_lit 192151645555706756825477)]
    (nat_lit 8254460306215407661)
    [(nat_lit 5280717012735145855407778202892632),(nat_lit 5280717012742566346531457587587984),(nat_lit 5280717026488475589563657849838094),(nat_lit 5280717018720227829879617755569731),(nat_lit 5280717014047879146221149226295737),(nat_lit 5280717015150109766711869806363239),(nat_lit 5280717012730452707095227124173507),(nat_lit 5280717012730452707095227124173507),(nat_lit 5280717110549947283429046357342734),(nat_lit 5280717053724650168163627844857889),(nat_lit 5280717021432096997952969413978978),(nat_lit 5280717028601578885601013844020023)]
    [(nat_lit 4472941294909),(nat_lit 4472941294909),(nat_lit 4472941294909),(nat_lit 4472941294909),(nat_lit 4472941294909),(nat_lit 4472941294909),(nat_lit 8945882589818),(nat_lit 8945882589818),(nat_lit 29860519184128809),(nat_lit 13003377505458233),(nat_lit 2867052376822725),(nat_lit 5246184967476032)]
    (nat_lit 4472941294909) = true := by decide +kernel

theorem sums4467 : chunkAt [(nat_lit 44670),(nat_lit 44671),(nat_lit 44672),(nat_lit 44673),(nat_lit 44674),(nat_lit 44675),(nat_lit 44676),(nat_lit 44677),(nat_lit 44678),(nat_lit 44679)] cells4467 = true :=
  chunk_split (I := [(nat_lit 44670),(nat_lit 44671),(nat_lit 44672),(nat_lit 44673),(nat_lit 44674)]) (J := [(nat_lit 44675),(nat_lit 44676),(nat_lit 44677),(nat_lit 44678),(nat_lit 44679)]) first4467 (by decide +kernel)

noncomputable def cells4468 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 514028965)),(.ofNat (nat_lit 514032166)),true⟩,
      ⟨(.ofNat (nat_lit 1427104413)),(.ofNat (nat_lit 1427107614)),true⟩,
      ⟨(.ofNat (nat_lit 10928899019748)),(.ofNat (nat_lit 10928899022949)),true⟩,
      ⟨(.ofNat (nat_lit 3957439701426)),(.ofNat (nat_lit 3957439704627)),true⟩,
      ⟨(.ofNat (nat_lit 860983012822)),(.ofNat (nat_lit 860983016023)),true⟩,
      ⟨(.ofNat (nat_lit 1469963767951)),(.ofNat (nat_lit 1469963771152)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 91849097754640)),(.ofNat (nat_lit 91849097807278)),true⟩,
      ⟨(.ofNat (nat_lit 33791648377791)),(.ofNat (nat_lit 33791648403127)),true⟩,
      ⟨(.ofNat (nat_lit 7438723051972)),(.ofNat (nat_lit 7438723060860)),true⟩,
      ⟨(.ofNat (nat_lit 12612098848710)),(.ofNat (nat_lit 12612098860872)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1505)),(.ofNat (nat_lit 1695)),true⟩,
      ⟨(.negSucc (nat_lit 1355)),(.ofNat (nat_lit 1845)),true⟩,
      ⟨(.ofNat (nat_lit 290912)),(.ofNat (nat_lit 294113)),true⟩,
      ⟨(.ofNat (nat_lit 127172)),(.ofNat (nat_lit 130373)),true⟩,
      ⟨(.ofNat (nat_lit 26983)),(.ofNat (nat_lit 30184)),true⟩,
      ⟨(.ofNat (nat_lit 51021)),(.ofNat (nat_lit 54222)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 2139855)),(.ofNat (nat_lit 2143056)),true⟩,
      ⟨(.ofNat (nat_lit 905260)),(.ofNat (nat_lit 908461)),true⟩,
      ⟨(.ofNat (nat_lit 192701)),(.ofNat (nat_lit 195902)),true⟩,
      ⟨(.ofNat (nat_lit 353342)),(.ofNat (nat_lit 356543)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 26757505928739489328)),(.ofNat (nat_lit 26757505928739489600)),true⟩⟩

theorem first4468 : firstAt [(nat_lit 44680),(nat_lit 44681),(nat_lit 44682),(nat_lit 44683),(nat_lit 44684)]
    [(nat_lit 11697131003717268167210750458851203202619),(nat_lit 11697131003746032664329340724076798247865),(nat_lit 11697131298604459115649982487034524826213),(nat_lit 11697131110912128347505751888537403113382),(nat_lit 11697131026893125223123151007663559822891),(nat_lit 11697131043295806171993569583071060278890),(nat_lit 11697131003700679526960522612229135438318),(nat_lit 11697131003700679526960522612229135438318),(nat_lit 11697133024407326784392650247828273344242),(nat_lit 11697131757244860924061000829738369176664),(nat_lit 11697131169637126493935501599695609634131),(nat_lit 11697131285639573996551562501618885340207)]
    [(nat_lit 9907855348484238866),(nat_lit 9907855348484238866),(nat_lit 9907855348484238866),(nat_lit 9907855348484238866),(nat_lit 9907855348484238866),(nat_lit 9907855348484238866),(nat_lit 19815710696968477732),(nat_lit 19815710696968477732),(nat_lit 979776164533977327158030),(nat_lit 467227626217526543607450),(nat_lit 123822684512748730306917),(nat_lit 192883347668105506651072)]
    (nat_lit 9907855348484238866)
    [(nat_lit 3164136785870794653375470109467210),(nat_lit 3164136785876186002230334845142781),(nat_lit 3164136797264872569545854012428961),(nat_lit 3164136790794993014420738290047177),(nat_lit 3164136786945023439050902204260312),(nat_lit 3164136787827236057081250872015894),(nat_lit 3164136785867384852142123024813327),(nat_lit 3164136785867384852142123024813327),(nat_lit 3164136865086304282627431991337278),(nat_lit 3164136818859591597825399444312907),(nat_lit 3164136792833328453529655724420150),(nat_lit 3164136798473412050919478601589778)]
    [(nat_lit 2680128107249),(nat_lit 2680128107249),(nat_lit 2680128107249),(nat_lit 2680128107249),(nat_lit 2680128107249),(nat_lit 2680128107249),(nat_lit 5360256214498),(nat_lit 5360256214498),(nat_lit 22965201108266171),(nat_lit 9928782331628259),(nat_lit 2174560905987109),(nat_lit 3942014822432571)]
    (nat_lit 2680128107249) = true := by decide +kernel

theorem sums4468 : chunkAt [(nat_lit 44680),(nat_lit 44681),(nat_lit 44682),(nat_lit 44683),(nat_lit 44684),(nat_lit 44685),(nat_lit 44686),(nat_lit 44687),(nat_lit 44688),(nat_lit 44689)] cells4468 = true :=
  chunk_split (I := [(nat_lit 44680),(nat_lit 44681),(nat_lit 44682),(nat_lit 44683),(nat_lit 44684)]) (J := [(nat_lit 44685),(nat_lit 44686),(nat_lit 44687),(nat_lit 44688),(nat_lit 44689)]) first4468 (by decide +kernel)

noncomputable def cells4469 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 501271569)),(.ofNat (nat_lit 501274770)),true⟩,
      ⟨(.ofNat (nat_lit 1422111190)),(.ofNat (nat_lit 1422114391)),true⟩,
      ⟨(.ofNat (nat_lit 11970972548430)),(.ofNat (nat_lit 11970972551632)),true⟩,
      ⟨(.ofNat (nat_lit 4335125031675)),(.ofNat (nat_lit 4335125034876)),true⟩,
      ⟨(.ofNat (nat_lit 948106360619)),(.ofNat (nat_lit 948106363820)),true⟩,
      ⟨(.ofNat (nat_lit 1632888752414)),(.ofNat (nat_lit 1632888755615)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 123074761205384)),(.ofNat (nat_lit 123074761281780)),true⟩,
      ⟨(.ofNat (nat_lit 44876090083047)),(.ofNat (nat_lit 44876090117419)),true⟩,
      ⟨(.ofNat (nat_lit 9867030269459)),(.ofNat (nat_lit 9867030280441)),true⟩,
      ⟨(.ofNat (nat_lit 16785304289930)),(.ofNat (nat_lit 16785304305556)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 874)),(.ofNat (nat_lit 2326)),true⟩,
      ⟨(.ofNat (nat_lit 273)),(.ofNat (nat_lit 3474)),true⟩,
      ⟨(.ofNat (nat_lit 2110801)),(.ofNat (nat_lit 2114002)),true⟩,
      ⟨(.ofNat (nat_lit 983505)),(.ofNat (nat_lit 986706)),true⟩,
      ⟨(.ofNat (nat_lit 221194)),(.ofNat (nat_lit 224395)),true⟩,
      ⟨(.ofNat (nat_lit 431197)),(.ofNat (nat_lit 434398)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 17993017)),(.ofNat (nat_lit 17996218)),true⟩,
      ⟨(.ofNat (nat_lit 8023638)),(.ofNat (nat_lit 8026839)),true⟩,
      ⟨(.ofNat (nat_lit 1753267)),(.ofNat (nat_lit 1756468)),true⟩,
      ⟨(.ofNat (nat_lit 3348260)),(.ofNat (nat_lit 3351461)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24277871472485933380)),(.ofNat (nat_lit 24277871472485933652)),true⟩⟩

theorem first4469 : firstAt [(nat_lit 44690),(nat_lit 44691),(nat_lit 44692),(nat_lit 44693),(nat_lit 44694)]
    [(nat_lit 10515525416336425932526428472725396398956),(nat_lit 10515525416365471848120342821524826770589),(nat_lit 10515525727617586341480339519693226565232),(nat_lit 10515525529429116673330038051533428226499),(nat_lit 10515525441095610866088017361313362474581),(nat_lit 10515525459043665971577062918115318881439),(nat_lit 10515525416320450035741764259130787085087),(nat_lit 10515525416320450035741764259130787085087),(nat_lit 10515528399878012984412927735836279195256),(nat_lit 10515526509745005769802734747014300914666),(nat_lit 10515525657329130783175374475588697881788),(nat_lit 10515525826823702407299174057445245135865)]
    [(nat_lit 8906996485313414369),(nat_lit 8906996485313414369),(nat_lit 8906996485313414369),(nat_lit 8906996485313414369),(nat_lit 8906996485313414369),(nat_lit 8906996485313414369),(nat_lit 17813992970626828738),(nat_lit 17813992970626828738),(nat_lit 1695997983470653602180726),(nat_lit 737209377779008020190169),(nat_lit 186311916345573879128481),(nat_lit 296418248541004804320762)]
    (nat_lit 8906996485313414369)
    [(nat_lit 37168780065830819864729516324657646),(nat_lit 37168780065884144580760952138711809),(nat_lit 37168780169549770507360803322097413),(nat_lit 37168780113787628097639251242108975),(nat_lit 37168780076686784496302774875796761),(nat_lit 37168780086670323929534445879437780),(nat_lit 37168780065797094226235836538103117),(nat_lit 37168780065797094226235836538103117),(nat_lit 37168780948638134581328102887415086),(nat_lit 37168780456774145883994175847492137),(nat_lit 37168780151521254844187043951400656),(nat_lit 37168780227572601729250115578240147)]
    [(nat_lit 31483181324979),(nat_lit 31483181324979),(nat_lit 31483181324979),(nat_lit 31483181324979),(nat_lit 31483181324979),(nat_lit 31483181324979),(nat_lit 62966362649958),(nat_lit 62966362649958),(nat_lit 363450173001011780),(nat_lit 167383159344324832),(nat_lit 37862736978719807),(nat_lit 71734087483255064)]
    (nat_lit 31483181324979) = true := by decide +kernel

theorem sums4469 : chunkAt [(nat_lit 44690),(nat_lit 44691),(nat_lit 44692),(nat_lit 44693),(nat_lit 44694),(nat_lit 44695),(nat_lit 44696),(nat_lit 44697),(nat_lit 44698),(nat_lit 44699)] cells4469 = true :=
  chunk_split (I := [(nat_lit 44690),(nat_lit 44691),(nat_lit 44692),(nat_lit 44693),(nat_lit 44694)]) (J := [(nat_lit 44695),(nat_lit 44696),(nat_lit 44697),(nat_lit 44698),(nat_lit 44699)]) first4469 (by decide +kernel)

end Domino.Motif.Bind.Page446

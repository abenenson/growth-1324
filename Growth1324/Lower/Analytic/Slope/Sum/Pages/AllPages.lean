module

public import Growth1324.Lower.Data.Facts.Spans.Part000
public import Growth1324.Lower.Data.Facts.Spans.Part004
public import Growth1324.Lower.Data.Facts.Spans.Part008
public import Growth1324.Lower.Data.Facts.Spans.Part013
public import Growth1324.Lower.Data.Facts.Spans.Part016
public import Growth1324.Lower.Data.Facts.Spans.Part001
public import Growth1324.Lower.Data.Facts.Spans.Part005
public import Growth1324.Lower.Data.Facts.Spans.Part009
public import Growth1324.Lower.Data.Facts.Spans.Part002
public import Growth1324.Lower.Data.Facts.Spans.Part006
public import Growth1324.Lower.Data.Facts.Spans.Part010
public import Growth1324.Lower.Data.Facts.Spans.Part014
public import Growth1324.Lower.Data.Facts.Spans.Part003
public import Growth1324.Lower.Data.Facts.Spans.Part007
public import Growth1324.Lower.Data.Facts.Spans.Part011
public import Growth1324.Lower.Data.Facts.Spans.Part015
public import Growth1324.Lower.Data.Facts.Spans.Part012

/-! # All pages in 16 blocks

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def listB00 : List Wide :=
  list000++(list001++(list002++(list003++(list004++(list005++(list006++(list007++(list008++(list009++(list010++(list011++(list012++(list013++(list014++(list015++(list016++(list017++(list018++(list019++(list020++(list021++(list022++(list023++(list024++(list025++(list026++(list027++(list028++(list029++(list030++(list031++(list032++(list033++(list034++(list035++(list036++(list037++(list038++(list039++(list040++(list041++(list042))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB00 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 496848694953686396)),(.ofNat (nat_lit 496848694955062649)),true⟩,⟨(.ofNat (nat_lit 317221372226037526)),(.ofNat (nat_lit 317221372227413795)),true⟩,⟨(.ofNat (nat_lit 11956367525194993874)),(.ofNat (nat_lit 11956367525196370126)),true⟩,⟨(.ofNat (nat_lit 4332171738690374280)),(.ofNat (nat_lit 4332171738691750540)),true⟩,⟨(.ofNat (nat_lit 929975884731310302)),(.ofNat (nat_lit 929975884732686549)),true⟩,⟨(.ofNat (nat_lit 1598543780407658371)),(.ofNat (nat_lit 1598543780409034627)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688269)),(.ofNat (nat_lit 688270)),true⟩,⟨(.negSucc (nat_lit 688269)),(.ofNat (nat_lit 688270)),true⟩,⟨(.ofNat (nat_lit 37869698813074053162)),(.ofNat (nat_lit 37869698844906705433)),true⟩,⟨(.ofNat (nat_lit 14547197612442518738)),(.ofNat (nat_lit 14547197628809982717)),true⟩,⟨(.ofNat (nat_lit 3267059495962309935)),(.ofNat (nat_lit 3267059500600205122)),true⟩,⟨(.ofNat (nat_lit 5593897549228315024)),(.ofNat (nat_lit 5593897556361371283)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 24766193746698240)),(.ofNat (nat_lit 24766193748074412)),true⟩,⟨(.ofNat (nat_lit 20430413824066548)),(.ofNat (nat_lit 20430413825442719)),true⟩,⟨(.ofNat (nat_lit 474526497791525303)),(.ofNat (nat_lit 474526497792901478)),true⟩,⟨(.ofNat (nat_lit 184321615493603836)),(.ofNat (nat_lit 184321615494980016)),true⟩,⟨(.ofNat (nat_lit 43548118457055124)),(.ofNat (nat_lit 43548118458431302)),true⟩,⟨(.ofNat (nat_lit 69910375786644249)),(.ofNat (nat_lit 69910375788020424)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688269)),(.ofNat (nat_lit 688270)),true⟩,⟨(.negSucc (nat_lit 688269)),(.ofNat (nat_lit 688270)),true⟩,⟨(.ofNat (nat_lit 2393165642510583603)),(.ofNat (nat_lit 2393165644306278427)),true⟩,⟨(.ofNat (nat_lit 800413416776922466)),(.ofNat (nat_lit 800413417381825611)),true⟩,⟨(.ofNat (nat_lit 168902583217206699)),(.ofNat (nat_lit 168902583366022366)),true⟩,⟨(.ofNat (nat_lit 267943426959879729)),(.ofNat (nat_lit 267943427186770678)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 14211586501710147976556)),(.ofNat (nat_lit 14211586501710148093506)),true⟩⟩

theorem block00 : Span 0 430 listB00 totalB00 :=
  have h := page000.next <|
    page001.next <|
    page002.next <|
    page003.next <|
    page004.next <|
    page005.next <|
    page006.next <|
    page007.next <|
    page008.next <|
    page009.next <|
    page010.next <|
    page011.next <|
    page012.next <|
    page013.next <|
    page014.next <|
    page015.next <|
    page016.next <|
    page017.next <|
    page018.next <|
    page019.next <|
    page020.next <|
    page021.next <|
    page022.next <|
    page023.next <|
    page024.next <|
    page025.next <|
    page026.next <|
    page027.next <|
    page028.next <|
    page029.next <|
    page030.next <|
    page031.next <|
    page032.next <|
    page033.next <|
    page034.next <|
    page035.next <|
    page036.next <|
    page037.next <|
    page038.next <|
    page039.next <|
    page040.next <|
    page041.next <| page042
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB01 : List Wide :=
  list043++(list044++(list045++(list046++(list047++(list048++(list049++(list050++(list051++(list052++(list053++(list054++(list055++(list056++(list057++(list058++(list059++(list060++(list061++(list062++(list063++(list064++(list065++(list066++(list067++(list068++(list069++(list070++(list071++(list072++(list073++(list074++(list075++(list076++(list077++(list078++(list079++(list080++(list081++(list082++(list083++(list084++(list085))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB01 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 79511330865206)),(.ofNat (nat_lit 79511332241724)),true⟩,⟨(.ofNat (nat_lit 166042715439356)),(.ofNat (nat_lit 166042716815886)),true⟩,⟨(.ofNat (nat_lit 142907997537788867)),(.ofNat (nat_lit 142907997539165403)),true⟩,⟨(.ofNat (nat_lit 52118557165425383)),(.ofNat (nat_lit 52118557166801919)),true⟩,⟨(.ofNat (nat_lit 11477123448851451)),(.ofNat (nat_lit 11477123450227991)),true⟩,⟨(.ofNat (nat_lit 20028509149610992)),(.ofNat (nat_lit 20028509150987526)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 1210689825573374707)),(.ofNat (nat_lit 1210689826381796887)),true⟩,⟨(.ofNat (nat_lit 442752551639214109)),(.ofNat (nat_lit 442752551984694909)),true⟩,⟨(.ofNat (nat_lit 97657257797366159)),(.ofNat (nat_lit 97657257884648684)),true⟩,⟨(.ofNat (nat_lit 166798467162609963)),(.ofNat (nat_lit 166798467301021074)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 30681183409609)),(.ofNat (nat_lit 30681184786090)),true⟩,⟨(.ofNat (nat_lit 57674569202095)),(.ofNat (nat_lit 57674570578581)),true⟩,⟨(.ofNat (nat_lit 12697300296337706)),(.ofNat (nat_lit 12697300297714195)),true⟩,⟨(.ofNat (nat_lit 4807893712763340)),(.ofNat (nat_lit 4807893714139819)),true⟩,⟨(.ofNat (nat_lit 1126536022881595)),(.ofNat (nat_lit 1126536024258087)),true⟩,⟨(.ofNat (nat_lit 1881684220962078)),(.ofNat (nat_lit 1881684222338555)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 94570057970295885)),(.ofNat (nat_lit 94570058053289226)),true⟩,⟨(.ofNat (nat_lit 32558049293045586)),(.ofNat (nat_lit 32558049320669234)),true⟩,⟨(.ofNat (nat_lit 7048513925113101)),(.ofNat (nat_lit 7048513932015364)),true⟩,⟨(.ofNat (nat_lit 11412292472943546)),(.ofNat (nat_lit 11412292483056195)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 10494646541155555164534)),(.ofNat (nat_lit 10494646541155555281519)),true⟩⟩

theorem block01 : Span 430 860 listB01 totalB01 :=
  have h := page043.next <|
    page044.next <|
    page045.next <|
    page046.next <|
    page047.next <|
    page048.next <|
    page049.next <|
    page050.next <|
    page051.next <|
    page052.next <|
    page053.next <|
    page054.next <|
    page055.next <|
    page056.next <|
    page057.next <|
    page058.next <|
    page059.next <|
    page060.next <|
    page061.next <|
    page062.next <|
    page063.next <|
    page064.next <|
    page065.next <|
    page066.next <|
    page067.next <|
    page068.next <|
    page069.next <|
    page070.next <|
    page071.next <|
    page072.next <|
    page073.next <|
    page074.next <|
    page075.next <|
    page076.next <|
    page077.next <|
    page078.next <|
    page079.next <|
    page080.next <|
    page081.next <|
    page082.next <|
    page083.next <|
    page084.next <| page085
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB02 : List Wide :=
  list086++(list087++(list088++(list089++(list090++(list091++(list092++(list093++(list094++(list095++(list096++(list097++(list098++(list099++(list100++(list101++(list102++(list103++(list104++(list105++(list106++(list107++(list108++(list109++(list110++(list111++(list112++(list113++(list114++(list115++(list116++(list117++(list118++(list119++(list120++(list121++(list122++(list123++(list124++(list125++(list126++(list127++(list128))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB02 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19009950500993)),(.ofNat (nat_lit 19009951877552)),true⟩,⟨(.ofNat (nat_lit 41923735896298)),(.ofNat (nat_lit 41923737272839)),true⟩,⟨(.ofNat (nat_lit 30596866413892223)),(.ofNat (nat_lit 30596866415268777)),true⟩,⟨(.ofNat (nat_lit 11423963973490543)),(.ofNat (nat_lit 11423963974867097)),true⟩,⟨(.ofNat (nat_lit 2522118237188823)),(.ofNat (nat_lit 2522118238565379)),true⟩,⟨(.ofNat (nat_lit 4522419937223996)),(.ofNat (nat_lit 4522419938600559)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 219102520104034404)),(.ofNat (nat_lit 219102520230959564)),true⟩,⟨(.ofNat (nat_lit 82459288533355336)),(.ofNat (nat_lit 82459288592278565)),true⟩,⟨(.ofNat (nat_lit 18344370325156753)),(.ofNat (nat_lit 18344370341401186)),true⟩,⟨(.ofNat (nat_lit 32022265593498079)),(.ofNat (nat_lit 32022265618677570)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1326724690653)),(.ofNat (nat_lit 1326726067102)),true⟩,⟨(.ofNat (nat_lit 2734746754993)),(.ofNat (nat_lit 2734748131447)),true⟩,⟨(.ofNat (nat_lit 769925552520478)),(.ofNat (nat_lit 769925553896921)),true⟩,⟨(.ofNat (nat_lit 371025398679632)),(.ofNat (nat_lit 371025400056079)),true⟩,⟨(.ofNat (nat_lit 74401186477352)),(.ofNat (nat_lit 74401187853806)),true⟩,⟨(.ofNat (nat_lit 164493947827538)),(.ofNat (nat_lit 164493949203983)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 6062511067718575)),(.ofNat (nat_lit 6062511072302794)),true⟩,⟨(.ofNat (nat_lit 2743318986559646)),(.ofNat (nat_lit 2743318989419700)),true⟩,⟨(.ofNat (nat_lit 522957193221389)),(.ofNat (nat_lit 522957194873727)),true⟩,⟨(.ofNat (nat_lit 1130584537050640)),(.ofNat (nat_lit 1130584539036471)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 12633359632409643080518)),(.ofNat (nat_lit 12633359632409643197498)),true⟩⟩

theorem block02 : Span 860 1290 listB02 totalB02 :=
  have h := page086.next <|
    page087.next <|
    page088.next <|
    page089.next <|
    page090.next <|
    page091.next <|
    page092.next <|
    page093.next <|
    page094.next <|
    page095.next <|
    page096.next <|
    page097.next <|
    page098.next <|
    page099.next <|
    page100.next <|
    page101.next <|
    page102.next <|
    page103.next <|
    page104.next <|
    page105.next <|
    page106.next <|
    page107.next <|
    page108.next <|
    page109.next <|
    page110.next <|
    page111.next <|
    page112.next <|
    page113.next <|
    page114.next <|
    page115.next <|
    page116.next <|
    page117.next <|
    page118.next <|
    page119.next <|
    page120.next <|
    page121.next <|
    page122.next <|
    page123.next <|
    page124.next <|
    page125.next <|
    page126.next <|
    page127.next <| page128
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB03 : List Wide :=
  list129++(list130++(list131++(list132++(list133++(list134++(list135++(list136++(list137++(list138++(list139++(list140++(list141++(list142++(list143++(list144++(list145++(list146++(list147++(list148++(list149++(list150++(list151++(list152++(list153++(list154++(list155++(list156++(list157++(list158++(list159++(list160++(list161++(list162++(list163++(list164++(list165++(list166++(list167++(list168++(list169++(list170++(list171))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB03 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16396967947139)),(.ofNat (nat_lit 16396969323650)),true⟩,⟨(.ofNat (nat_lit 37479037517176)),(.ofNat (nat_lit 37479038893687)),true⟩,⟨(.ofNat (nat_lit 63034765668157097)),(.ofNat (nat_lit 63034765669533596)),true⟩,⟨(.ofNat (nat_lit 22807382039926108)),(.ofNat (nat_lit 22807382041302613)),true⟩,⟨(.ofNat (nat_lit 5010655692078279)),(.ofNat (nat_lit 5010655693454776)),true⟩,⟨(.ofNat (nat_lit 8670603966315890)),(.ofNat (nat_lit 8670603967692387)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 585770545023845021)),(.ofNat (nat_lit 585770545415884252)),true⟩,⟨(.ofNat (nat_lit 212797772443783668)),(.ofNat (nat_lit 212797772609448402)),true⟩,⟨(.ofNat (nat_lit 46824888472516264)),(.ofNat (nat_lit 46824888514576126)),true⟩,⟨(.ofNat (nat_lit 79646145030229387)),(.ofNat (nat_lit 79646145096586895)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5325403395422)),(.ofNat (nat_lit 5325404771927)),true⟩,⟨(.ofNat (nat_lit 10963122260808)),(.ofNat (nat_lit 10963123637310)),true⟩,⟨(.ofNat (nat_lit 4362866561818274)),(.ofNat (nat_lit 4362866563194764)),true⟩,⟨(.ofNat (nat_lit 1668835369896588)),(.ofNat (nat_lit 1668835371273069)),true⟩,⟨(.ofNat (nat_lit 383010208885952)),(.ofNat (nat_lit 383010210262455)),true⟩,⟨(.ofNat (nat_lit 651538320203382)),(.ofNat (nat_lit 651538321579879)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 35116909157581303)),(.ofNat (nat_lit 35116909189939046)),true⟩,⟨(.ofNat (nat_lit 12444388088525812)),(.ofNat (nat_lit 12444388100342307)),true⟩,⟨(.ofNat (nat_lit 2664214326187127)),(.ofNat (nat_lit 2664214329735921)),true⟩,⟨(.ofNat (nat_lit 4434995792349244)),(.ofNat (nat_lit 4434995797301645)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 7099186352572002781972)),(.ofNat (nat_lit 7099186352572002898957)),true⟩⟩

theorem block03 : Span 1290 1720 listB03 totalB03 :=
  have h := page129.next <|
    page130.next <|
    page131.next <|
    page132.next <|
    page133.next <|
    page134.next <|
    page135.next <|
    page136.next <|
    page137.next <|
    page138.next <|
    page139.next <|
    page140.next <|
    page141.next <|
    page142.next <|
    page143.next <|
    page144.next <|
    page145.next <|
    page146.next <|
    page147.next <|
    page148.next <|
    page149.next <|
    page150.next <|
    page151.next <|
    page152.next <|
    page153.next <|
    page154.next <|
    page155.next <|
    page156.next <|
    page157.next <|
    page158.next <|
    page159.next <|
    page160.next <|
    page161.next <|
    page162.next <|
    page163.next <|
    page164.next <|
    page165.next <|
    page166.next <|
    page167.next <|
    page168.next <|
    page169.next <|
    page170.next <| page171
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB04 : List Wide :=
  list172++(list173++(list174++(list175++(list176++(list177++(list178++(list179++(list180++(list181++(list182++(list183++(list184++(list185++(list186++(list187++(list188++(list189++(list190++(list191++(list192++(list193++(list194++(list195++(list196++(list197++(list198++(list199++(list200++(list201++(list202++(list203++(list204++(list205++(list206++(list207++(list208++(list209++(list210++(list211++(list212++(list213++(list214))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB04 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4960359145571)),(.ofNat (nat_lit 4960360522115)),true⟩,⟨(.ofNat (nat_lit 11949395429682)),(.ofNat (nat_lit 11949396806231)),true⟩,⟨(.ofNat (nat_lit 27353103179229864)),(.ofNat (nat_lit 27353103180606407)),true⟩,⟨(.ofNat (nat_lit 9954794909331173)),(.ofNat (nat_lit 9954794910707706)),true⟩,⟨(.ofNat (nat_lit 2160923439361544)),(.ofNat (nat_lit 2160923440738065)),true⟩,⟨(.ofNat (nat_lit 3802460469045664)),(.ofNat (nat_lit 3802460470422204)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 288141521784818549)),(.ofNat (nat_lit 288141521988773322)),true⟩,⟨(.ofNat (nat_lit 104409372433342518)),(.ofNat (nat_lit 104409372517413562)),true⟩,⟨(.ofNat (nat_lit 22743791847582847)),(.ofNat (nat_lit 22743791869011003)),true⟩,⟨(.ofNat (nat_lit 39001491411541319)),(.ofNat (nat_lit 39001491445181137)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1011049754401)),(.ofNat (nat_lit 1011051130846)),true⟩,⟨(.ofNat (nat_lit 2099413314181)),(.ofNat (nat_lit 2099414690632)),true⟩,⟨(.ofNat (nat_lit 1615241531456702)),(.ofNat (nat_lit 1615241532833152)),true⟩,⟨(.ofNat (nat_lit 534563891861244)),(.ofNat (nat_lit 534563893237693)),true⟩,⟨(.ofNat (nat_lit 127397397005435)),(.ofNat (nat_lit 127397398381887)),true⟩,⟨(.ofNat (nat_lit 183935928168383)),(.ofNat (nat_lit 183935929544838)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 14815794214866479)),(.ofNat (nat_lit 14815794232486182)),true⟩,⟨(.ofNat (nat_lit 4515071149026925)),(.ofNat (nat_lit 4515071155000234)),true⟩,⟨(.ofNat (nat_lit 987517568032240)),(.ofNat (nat_lit 987517570374592)),true⟩,⟨(.ofNat (nat_lit 1412953320648289)),(.ofNat (nat_lit 1412953323358692)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 10905769132897109191658)),(.ofNat (nat_lit 10905769132897109308644)),true⟩⟩

theorem block04 : Span 1720 2150 listB04 totalB04 :=
  have h := page172.next <|
    page173.next <|
    page174.next <|
    page175.next <|
    page176.next <|
    page177.next <|
    page178.next <|
    page179.next <|
    page180.next <|
    page181.next <|
    page182.next <|
    page183.next <|
    page184.next <|
    page185.next <|
    page186.next <|
    page187.next <|
    page188.next <|
    page189.next <|
    page190.next <|
    page191.next <|
    page192.next <|
    page193.next <|
    page194.next <|
    page195.next <|
    page196.next <|
    page197.next <|
    page198.next <|
    page199.next <|
    page200.next <|
    page201.next <|
    page202.next <|
    page203.next <|
    page204.next <|
    page205.next <|
    page206.next <|
    page207.next <|
    page208.next <|
    page209.next <|
    page210.next <|
    page211.next <|
    page212.next <|
    page213.next <| page214
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB05 : List Wide :=
  list215++(list216++(list217++(list218++(list219++(list220++(list221++(list222++(list223++(list224++(list225++(list226++(list227++(list228++(list229++(list230++(list231++(list232++(list233++(list234++(list235++(list236++(list237++(list238++(list239++(list240++(list241++(list242++(list243++(list244++(list245++(list246++(list247++(list248++(list249++(list250++(list251++(list252++(list253++(list254++(list255++(list256++(list257))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB05 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3705371665327)),(.ofNat (nat_lit 3705373041869)),true⟩,⟨(.ofNat (nat_lit 8940627285549)),(.ofNat (nat_lit 8940628662098)),true⟩,⟨(.ofNat (nat_lit 15610625478284134)),(.ofNat (nat_lit 15610625479660677)),true⟩,⟨(.ofNat (nat_lit 5670725964198619)),(.ofNat (nat_lit 5670725965575166)),true⟩,⟨(.ofNat (nat_lit 1270219956215698)),(.ofNat (nat_lit 1270219957592262)),true⟩,⟨(.ofNat (nat_lit 2178290522137462)),(.ofNat (nat_lit 2178290523514002)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 130219421790837167)),(.ofNat (nat_lit 130219421869317136)),true⟩,⟨(.ofNat (nat_lit 47785727078308154)),(.ofNat (nat_lit 47785727113556922)),true⟩,⟨(.ofNat (nat_lit 10717026238412718)),(.ofNat (nat_lit 10717026248431583)),true⟩,⟨(.ofNat (nat_lit 18130532078703436)),(.ofNat (nat_lit 18130532093796142)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 141037419881)),(.ofNat (nat_lit 141038796334)),true⟩,⟨(.ofNat (nat_lit 315778289125)),(.ofNat (nat_lit 315779665574)),true⟩,⟨(.ofNat (nat_lit 213702105729871)),(.ofNat (nat_lit 213702107106318)),true⟩,⟨(.ofNat (nat_lit 99288212490131)),(.ofNat (nat_lit 99288213866566)),true⟩,⟨(.ofNat (nat_lit 20451501480255)),(.ofNat (nat_lit 20451502856698)),true⟩,⟨(.ofNat (nat_lit 42233469565337)),(.ofNat (nat_lit 42233470941782)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 1942273237806047)),(.ofNat (nat_lit 1942273240386127)),true⟩,⟨(.ofNat (nat_lit 855308766013822)),(.ofNat (nat_lit 855308767929877)),true⟩,⟨(.ofNat (nat_lit 168367898754686)),(.ofNat (nat_lit 168367900233633)),true⟩,⟨(.ofNat (nat_lit 341703483290991)),(.ofNat (nat_lit 341703484881025)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 11766778695530325506796)),(.ofNat (nat_lit 11766778695530325623773)),true⟩⟩

theorem block05 : Span 2150 2580 listB05 totalB05 :=
  have h := page215.next <|
    page216.next <|
    page217.next <|
    page218.next <|
    page219.next <|
    page220.next <|
    page221.next <|
    page222.next <|
    page223.next <|
    page224.next <|
    page225.next <|
    page226.next <|
    page227.next <|
    page228.next <|
    page229.next <|
    page230.next <|
    page231.next <|
    page232.next <|
    page233.next <|
    page234.next <|
    page235.next <|
    page236.next <|
    page237.next <|
    page238.next <|
    page239.next <|
    page240.next <|
    page241.next <|
    page242.next <|
    page243.next <|
    page244.next <|
    page245.next <|
    page246.next <|
    page247.next <|
    page248.next <|
    page249.next <|
    page250.next <|
    page251.next <|
    page252.next <|
    page253.next <|
    page254.next <|
    page255.next <|
    page256.next <| page257
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB06 : List Wide :=
  list258++(list259++(list260++(list261++(list262++(list263++(list264++(list265++(list266++(list267++(list268++(list269++(list270++(list271++(list272++(list273++(list274++(list275++(list276++(list277++(list278++(list279++(list280++(list281++(list282++(list283++(list284++(list285++(list286++(list287++(list288++(list289++(list290++(list291++(list292++(list293++(list294++(list295++(list296++(list297++(list298++(list299++(list300))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB06 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2451615352418)),(.ofNat (nat_lit 2451616728893)),true⟩,⟨(.ofNat (nat_lit 6219355475995)),(.ofNat (nat_lit 6219356852471)),true⟩,⟨(.ofNat (nat_lit 27948857725623741)),(.ofNat (nat_lit 27948857727000210)),true⟩,⟨(.ofNat (nat_lit 10042182450569136)),(.ofNat (nat_lit 10042182451945618)),true⟩,⟨(.ofNat (nat_lit 2180862299828961)),(.ofNat (nat_lit 2180862301205434)),true⟩,⟨(.ofNat (nat_lit 3776591846537183)),(.ofNat (nat_lit 3776591847913659)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 315399444408281351)),(.ofNat (nat_lit 315399444632476127)),true⟩,⟨(.ofNat (nat_lit 113390461363714670)),(.ofNat (nat_lit 113390461455354742)),true⟩,⟨(.ofNat (nat_lit 24694855176221958)),(.ofNat (nat_lit 24694855199387783)),true⟩,⟨(.ofNat (nat_lit 42007247169938977)),(.ofNat (nat_lit 42007247206367695)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 754695895409)),(.ofNat (nat_lit 754697271898)),true⟩,⟨(.ofNat (nat_lit 1686683248017)),(.ofNat (nat_lit 1686684624500)),true⟩,⟨(.ofNat (nat_lit 1527193627363976)),(.ofNat (nat_lit 1527193628740453)),true⟩,⟨(.ofNat (nat_lit 568479270735199)),(.ofNat (nat_lit 568479272111682)),true⟩,⟨(.ofNat (nat_lit 128178430692119)),(.ofNat (nat_lit 128178432068605)),true⟩,⟨(.ofNat (nat_lit 214523478039293)),(.ofNat (nat_lit 214523479415779)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 14086091232292055)),(.ofNat (nat_lit 14086091247903935)),true⟩,⟨(.ofNat (nat_lit 4898467146983289)),(.ofNat (nat_lit 4898467153086577)),true⟩,⟨(.ofNat (nat_lit 1035048284339869)),(.ofNat (nat_lit 1035048286688577)),true⟩,⟨(.ofNat (nat_lit 1706682782690437)),(.ofNat (nat_lit 1706682785650626)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 4529592056883983708589)),(.ofNat (nat_lit 4529592056883983825581)),true⟩⟩

theorem block06 : Span 2580 3010 listB06 totalB06 :=
  have h := page258.next <|
    page259.next <|
    page260.next <|
    page261.next <|
    page262.next <|
    page263.next <|
    page264.next <|
    page265.next <|
    page266.next <|
    page267.next <|
    page268.next <|
    page269.next <|
    page270.next <|
    page271.next <|
    page272.next <|
    page273.next <|
    page274.next <|
    page275.next <|
    page276.next <|
    page277.next <|
    page278.next <|
    page279.next <|
    page280.next <|
    page281.next <|
    page282.next <|
    page283.next <|
    page284.next <|
    page285.next <|
    page286.next <|
    page287.next <|
    page288.next <|
    page289.next <|
    page290.next <|
    page291.next <|
    page292.next <|
    page293.next <|
    page294.next <|
    page295.next <|
    page296.next <|
    page297.next <|
    page298.next <|
    page299.next <| page300
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB07 : List Wide :=
  list301++(list302++(list303++(list304++(list305++(list306++(list307++(list308++(list309++(list310++(list311++(list312++(list313++(list314++(list315++(list316++(list317++(list318++(list319++(list320++(list321++(list322++(list323++(list324++(list325++(list326++(list327++(list328++(list329++(list330++(list331++(list332++(list333++(list334++(list335++(list336++(list337++(list338++(list339++(list340++(list341++(list342++(list343))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB07 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1014712929365)),(.ofNat (nat_lit 1014714305890)),true⟩,⟨(.ofNat (nat_lit 2671593272504)),(.ofNat (nat_lit 2671594649005)),true⟩,⟨(.ofNat (nat_lit 16164359491366059)),(.ofNat (nat_lit 16164359492742577)),true⟩,⟨(.ofNat (nat_lit 5809204460592476)),(.ofNat (nat_lit 5809204461968988)),true⟩,⟨(.ofNat (nat_lit 1257257135435589)),(.ofNat (nat_lit 1257257136812103)),true⟩,⟨(.ofNat (nat_lit 2184013528936630)),(.ofNat (nat_lit 2184013530313128)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 197673405224681966)),(.ofNat (nat_lit 197673405371171187)),true⟩,⟨(.ofNat (nat_lit 70860568075889209)),(.ofNat (nat_lit 70860568134977786)),true⟩,⟨(.ofNat (nat_lit 15373856144491402)),(.ofNat (nat_lit 15373856159628525)),true⟩,⟨(.ofNat (nat_lit 26186999357910288)),(.ofNat (nat_lit 26186999381495599)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 206822552665)),(.ofNat (nat_lit 206823929113)),true⟩,⟨(.ofNat (nat_lit 464842633834)),(.ofNat (nat_lit 464844010277)),true⟩,⟨(.ofNat (nat_lit 745536493220050)),(.ofNat (nat_lit 745536494596494)),true⟩,⟨(.ofNat (nat_lit 241079359123749)),(.ofNat (nat_lit 241079360500195)),true⟩,⟨(.ofNat (nat_lit 56826746861558)),(.ofNat (nat_lit 56826748238008)),true⟩,⟨(.ofNat (nat_lit 80293420455542)),(.ofNat (nat_lit 80293421831989)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688428)),(.ofNat (nat_lit 688429)),true⟩,⟨(.negSucc (nat_lit 688428)),(.ofNat (nat_lit 688429)),true⟩,⟨(.ofNat (nat_lit 7540507209621936)),(.ofNat (nat_lit 7540507219908006)),true⟩,⟨(.ofNat (nat_lit 2267830952734446)),(.ofNat (nat_lit 2267830956628724)),true⟩,⟨(.ofNat (nat_lit 492884425701741)),(.ofNat (nat_lit 492884427603516)),true⟩,⟨(.ofNat (nat_lit 694897505716831)),(.ofNat (nat_lit 694897507816976)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 7777458886015305588696)),(.ofNat (nat_lit 7777458886015305705678)),true⟩⟩

theorem block07 : Span 3010 3440 listB07 totalB07 :=
  have h := page301.next <|
    page302.next <|
    page303.next <|
    page304.next <|
    page305.next <|
    page306.next <|
    page307.next <|
    page308.next <|
    page309.next <|
    page310.next <|
    page311.next <|
    page312.next <|
    page313.next <|
    page314.next <|
    page315.next <|
    page316.next <|
    page317.next <|
    page318.next <|
    page319.next <|
    page320.next <|
    page321.next <|
    page322.next <|
    page323.next <|
    page324.next <|
    page325.next <|
    page326.next <|
    page327.next <|
    page328.next <|
    page329.next <|
    page330.next <|
    page331.next <|
    page332.next <|
    page333.next <|
    page334.next <|
    page335.next <|
    page336.next <|
    page337.next <|
    page338.next <|
    page339.next <|
    page340.next <|
    page341.next <|
    page342.next <| page343
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB08 : List Wide :=
  list344++(list345++(list346++(list347++(list348++(list349++(list350++(list351++(list352++(list353++(list354++(list355++(list356++(list357++(list358++(list359++(list360++(list361++(list362++(list363++(list364++(list365++(list366++(list367++(list368++(list369++(list370++(list371++(list372++(list373++(list374++(list375++(list376++(list377++(list378++(list379++(list380++(list381++(list382++(list383++(list384++(list385++(list386))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB08 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 704371110699)),(.ofNat (nat_lit 704372487233)),true⟩,⟨(.ofNat (nat_lit 1855447497205)),(.ofNat (nat_lit 1855448873737)),true⟩,⟨(.ofNat (nat_lit 7553553019550749)),(.ofNat (nat_lit 7553553020927266)),true⟩,⟨(.ofNat (nat_lit 2721414808987744)),(.ofNat (nat_lit 2721414810364280)),true⟩,⟨(.ofNat (nat_lit 606960505834247)),(.ofNat (nat_lit 606960507210770)),true⟩,⟨(.ofNat (nat_lit 1032981786068390)),(.ofNat (nat_lit 1032981787444913)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 73398081316414900)),(.ofNat (nat_lit 73398081362893758)),true⟩,⟨(.ofNat (nat_lit 26650654100080167)),(.ofNat (nat_lit 26650654120627517)),true⟩,⟨(.ofNat (nat_lit 5943950214478321)),(.ofNat (nat_lit 5943950220662600)),true⟩,⟨(.ofNat (nat_lit 10006234088292826)),(.ofNat (nat_lit 10006234097317609)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8983407507)),(.ofNat (nat_lit 8984783945)),true⟩,⟨(.ofNat (nat_lit 21728939305)),(.ofNat (nat_lit 21730315742)),true⟩,⟨(.ofNat (nat_lit 31094187300802)),(.ofNat (nat_lit 31094188677247)),true⟩,⟨(.ofNat (nat_lit 14142706761757)),(.ofNat (nat_lit 14142708138195)),true⟩,⟨(.ofNat (nat_lit 3295620757521)),(.ofNat (nat_lit 3295622133956)),true⟩,⟨(.ofNat (nat_lit 6067767105754)),(.ofNat (nat_lit 6067768482194)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 318414710215255)),(.ofNat (nat_lit 318414711786745)),true⟩,⟨(.ofNat (nat_lit 138216237612025)),(.ofNat (nat_lit 138216239075065)),true⟩,⟨(.ofNat (nat_lit 31275783944900)),(.ofNat (nat_lit 31275785340762)),true⟩,⟨(.ofNat (nat_lit 56226748364289)),(.ofNat (nat_lit 56226749775966)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 9671814925126955005651)),(.ofNat (nat_lit 9671814925126955122627)),true⟩⟩

theorem block08 : Span 3440 3870 listB08 totalB08 :=
  have h := page344.next <|
    page345.next <|
    page346.next <|
    page347.next <|
    page348.next <|
    page349.next <|
    page350.next <|
    page351.next <|
    page352.next <|
    page353.next <|
    page354.next <|
    page355.next <|
    page356.next <|
    page357.next <|
    page358.next <|
    page359.next <|
    page360.next <|
    page361.next <|
    page362.next <|
    page363.next <|
    page364.next <|
    page365.next <|
    page366.next <|
    page367.next <|
    page368.next <|
    page369.next <|
    page370.next <|
    page371.next <|
    page372.next <|
    page373.next <|
    page374.next <|
    page375.next <|
    page376.next <|
    page377.next <|
    page378.next <|
    page379.next <|
    page380.next <|
    page381.next <|
    page382.next <|
    page383.next <|
    page384.next <|
    page385.next <| page386
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB09 : List Wide :=
  list387++(list388++(list389++(list390++(list391++(list392++(list393++(list394++(list395++(list396++(list397++(list398++(list399++(list400++(list401++(list402++(list403++(list404++(list405++(list406++(list407++(list408++(list409++(list410++(list411++(list412++(list413++(list414++(list415++(list416++(list417++(list418++(list419++(list420++(list421++(list422++(list423++(list424++(list425++(list426++(list427++(list428++(list429))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB09 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 475392880843)),(.ofNat (nat_lit 475394257308)),true⟩,⟨(.ofNat (nat_lit 1316737794492)),(.ofNat (nat_lit 1316739170952)),true⟩,⟨(.ofNat (nat_lit 15184577791670640)),(.ofNat (nat_lit 15184577793047111)),true⟩,⟨(.ofNat (nat_lit 5406255229784012)),(.ofNat (nat_lit 5406255231160470)),true⟩,⟨(.ofNat (nat_lit 1170183938205141)),(.ofNat (nat_lit 1170183939581602)),true⟩,⟨(.ofNat (nat_lit 2009473340377517)),(.ofNat (nat_lit 2009473341753989)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 199372651486561976)),(.ofNat (nat_lit 199372651636373820)),true⟩,⟨(.ofNat (nat_lit 71005610649593602)),(.ofNat (nat_lit 71005610709431428)),true⟩,⟨(.ofNat (nat_lit 15399260310465162)),(.ofNat (nat_lit 15399260325700802)),true⟩,⟨(.ofNat (nat_lit 26063198314086962)),(.ofNat (nat_lit 26063198337832365)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 94198338985)),(.ofNat (nat_lit 94199715452)),true⟩,⟨(.ofNat (nat_lit 227205829362)),(.ofNat (nat_lit 227207205825)),true⟩,⟨(.ofNat (nat_lit 504281472431030)),(.ofNat (nat_lit 504281473807490)),true⟩,⟨(.ofNat (nat_lit 179949712163730)),(.ofNat (nat_lit 179949713540197)),true⟩,⟨(.ofNat (nat_lit 40701611767725)),(.ofNat (nat_lit 40701613144185)),true⟩,⟨(.ofNat (nat_lit 65425693871451)),(.ofNat (nat_lit 65425695247914)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 5349745993002484)),(.ofNat (nat_lit 5349746000550685)),true⟩,⟨(.ofNat (nat_lit 1792424912507383)),(.ofNat (nat_lit 1792424915861679)),true⟩,⟨(.ofNat (nat_lit 381226594614805)),(.ofNat (nat_lit 381226596400162)),true⟩,⟨(.ofNat (nat_lit 606182284986531)),(.ofNat (nat_lit 606182287006081)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 3668057370418868759468)),(.ofNat (nat_lit 3668057370418868876449)),true⟩⟩

theorem block09 : Span 3870 4300 listB09 totalB09 :=
  have h := page387.next <|
    page388.next <|
    page389.next <|
    page390.next <|
    page391.next <|
    page392.next <|
    page393.next <|
    page394.next <|
    page395.next <|
    page396.next <|
    page397.next <|
    page398.next <|
    page399.next <|
    page400.next <|
    page401.next <|
    page402.next <|
    page403.next <|
    page404.next <|
    page405.next <|
    page406.next <|
    page407.next <|
    page408.next <|
    page409.next <|
    page410.next <|
    page411.next <|
    page412.next <|
    page413.next <|
    page414.next <|
    page415.next <|
    page416.next <|
    page417.next <|
    page418.next <|
    page419.next <|
    page420.next <|
    page421.next <|
    page422.next <|
    page423.next <|
    page424.next <|
    page425.next <|
    page426.next <|
    page427.next <|
    page428.next <| page429
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB10 : List Wide :=
  list430++(list431++(list432++(list433++(list434++(list435++(list436++(list437++(list438++(list439++(list440++(list441++(list442++(list443++(list444++(list445++(list446++(list447++(list448++(list449++(list450++(list451++(list452++(list453++(list454++(list455++(list456++(list457++(list458++(list459++(list460++(list461++(list462++(list463++(list464++(list465++(list466++(list467++(list468++(list469++(list470++(list471++(list472))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB10 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 198482830004)),(.ofNat (nat_lit 198484206505)),true⟩,⟨(.ofNat (nat_lit 567744067778)),(.ofNat (nat_lit 567745444268)),true⟩,⟨(.ofNat (nat_lit 8525927875501684)),(.ofNat (nat_lit 8525927876878181)),true⟩,⟨(.ofNat (nat_lit 3030781538389100)),(.ofNat (nat_lit 3030781539765600)),true⟩,⟨(.ofNat (nat_lit 659242211058413)),(.ofNat (nat_lit 659242212434898)),true⟩,⟨(.ofNat (nat_lit 1125584958298063)),(.ofNat (nat_lit 1125584959674558)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 116116961973545421)),(.ofNat (nat_lit 116116962062400664)),true⟩,⟨(.ofNat (nat_lit 41291717909868871)),(.ofNat (nat_lit 41291717945456786)),true⟩,⟨(.ofNat (nat_lit 8976104817698752)),(.ofNat (nat_lit 8976104827161789)),true⟩,⟨(.ofNat (nat_lit 15146285117344766)),(.ofNat (nat_lit 15146285131772973)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 21386604018)),(.ofNat (nat_lit 21387980457)),true⟩,⟨(.ofNat (nat_lit 51800246833)),(.ofNat (nat_lit 51801623271)),true⟩,⟨(.ofNat (nat_lit 201808609417060)),(.ofNat (nat_lit 201808610793508)),true⟩,⟨(.ofNat (nat_lit 63805149962965)),(.ofNat (nat_lit 63805151339408)),true⟩,⟨(.ofNat (nat_lit 14910870162780)),(.ofNat (nat_lit 14910871539229)),true⟩,⟨(.ofNat (nat_lit 20564027503480)),(.ofNat (nat_lit 20564028879920)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.negSucc (nat_lit 688429)),(.ofNat (nat_lit 688430)),true⟩,⟨(.ofNat (nat_lit 2319274061324231)),(.ofNat (nat_lit 2319274065713363)),true⟩,⟨(.ofNat (nat_lit 686185030661573)),(.ofNat (nat_lit 686185032882013)),true⟩,⟨(.ofNat (nat_lit 148725578221548)),(.ofNat (nat_lit 148725579773705)),true⟩,⟨(.ofNat (nat_lit 205446775973171)),(.ofNat (nat_lit 205446777588262)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 6871417217873516511187)),(.ofNat (nat_lit 6871417217873516628175)),true⟩⟩

theorem block10 : Span 4300 4730 listB10 totalB10 :=
  have h := page430.next <|
    page431.next <|
    page432.next <|
    page433.next <|
    page434.next <|
    page435.next <|
    page436.next <|
    page437.next <|
    page438.next <|
    page439.next <|
    page440.next <|
    page441.next <|
    page442.next <|
    page443.next <|
    page444.next <|
    page445.next <|
    page446.next <|
    page447.next <|
    page448.next <|
    page449.next <|
    page450.next <|
    page451.next <|
    page452.next <|
    page453.next <|
    page454.next <|
    page455.next <|
    page456.next <|
    page457.next <|
    page458.next <|
    page459.next <|
    page460.next <|
    page461.next <|
    page462.next <|
    page463.next <|
    page464.next <|
    page465.next <|
    page466.next <|
    page467.next <|
    page468.next <|
    page469.next <|
    page470.next <|
    page471.next <| page472
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB11 : List Wide :=
  list473++(list474++(list475++(list476++(list477++(list478++(list479++(list480++(list481++(list482++(list483++(list484++(list485++(list486++(list487++(list488++(list489++(list490++(list491++(list492++(list493++(list494++(list495++(list496++(list497++(list498++(list499++(list500++(list501++(list502++(list503++(list504++(list505++(list506++(list507++(list508++(list509++(list510++(list511++(list512++(list513++(list514++(list515))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB11 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 103389364525)),(.ofNat (nat_lit 103390695533)),true⟩,⟨(.ofNat (nat_lit 309813843502)),(.ofNat (nat_lit 309815174518)),true⟩,⟨(.ofNat (nat_lit 9906891156015443)),(.ofNat (nat_lit 9906891157346463)),true⟩,⟨(.ofNat (nat_lit 3498507682187660)),(.ofNat (nat_lit 3498507683518677)),true⟩,⟨(.ofNat (nat_lit 754996108146560)),(.ofNat (nat_lit 754996109477567)),true⟩,⟨(.ofNat (nat_lit 1286199049100035)),(.ofNat (nat_lit 1286199050431049)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 665700)),(.ofNat (nat_lit 665701)),true⟩,⟨(.negSucc (nat_lit 665700)),(.ofNat (nat_lit 665701)),true⟩,⟨(.ofNat (nat_lit 153338698135863437)),(.ofNat (nat_lit 153338698259724439)),true⟩,⟨(.ofNat (nat_lit 54145528831842614)),(.ofNat (nat_lit 54145528880093236)),true⟩,⟨(.ofNat (nat_lit 11695290391854772)),(.ofNat (nat_lit 11695290404096416)),true⟩,⟨(.ofNat (nat_lit 19700657793986628)),(.ofNat (nat_lit 19700657812993121)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10450500725)),(.ofNat (nat_lit 10451831724)),true⟩,⟨(.ofNat (nat_lit 27071506105)),(.ofNat (nat_lit 27072837113)),true⟩,⟨(.ofNat (nat_lit 180779149921380)),(.ofNat (nat_lit 180779151252376)),true⟩,⟨(.ofNat (nat_lit 61297625330804)),(.ofNat (nat_lit 61297626661811)),true⟩,⟨(.ofNat (nat_lit 13858072738065)),(.ofNat (nat_lit 13858074069075)),true⟩,⟨(.ofNat (nat_lit 21048366830388)),(.ofNat (nat_lit 21048368161389)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 665700)),(.ofNat (nat_lit 665701)),true⟩,⟨(.negSucc (nat_lit 665700)),(.ofNat (nat_lit 665701)),true⟩,⟨(.ofNat (nat_lit 2261933527613133)),(.ofNat (nat_lit 2261933531944284)),true⟩,⟨(.ofNat (nat_lit 720925468197899)),(.ofNat (nat_lit 720925470441431)),true⟩,⟨(.ofNat (nat_lit 153512925542768)),(.ofNat (nat_lit 153512927062429)),true⟩,⟨(.ofNat (nat_lit 231448896078959)),(.ofNat (nat_lit 231448897690491)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 3400932851708486209692)),(.ofNat (nat_lit 3400932851708486322819)),true⟩⟩

theorem block11 : Span 4730 5151 listB11 totalB11 :=
  have h := page473.next <|
    page474.next <|
    page475.next <|
    page476.next <|
    page477.next <|
    page478.next <|
    page479.next <|
    page480.next <|
    page481.next <|
    page482.next <|
    page483.next <|
    page484.next <|
    page485.next <|
    page486.next <|
    page487.next <|
    page488.next <|
    page489.next <|
    page490.next <|
    page491.next <|
    page492.next <|
    page493.next <|
    page494.next <|
    page495.next <|
    page496.next <|
    page497.next <|
    page498.next <|
    page499.next <|
    page500.next <|
    page501.next <|
    page502.next <|
    page503.next <|
    page504.next <|
    page505.next <|
    page506.next <|
    page507.next <|
    page508.next <|
    page509.next <|
    page510.next <|
    page511.next <|
    page512.next <|
    page513.next <|
    page514.next <| page515
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB12 : List Wide :=
  list516++(list517++(list518++(list519++(list520++(list521++(list522++(list523++(list524++(list525++(list526++(list527++(list528++(list529++(list530++(list531++(list532++(list533++(list534++(list535++(list536++(list537++(list538++(list539++(list540++(list541++(list542++(list543++(list544++(list545++(list546++(list547++(list548++(list549++(list550++(list551++(list552++(list553++(list554++(list555++(list556++(list557++(list558))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB12 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12870503389)),(.ofNat (nat_lit 12871191843)),true⟩,⟨(.ofNat (nat_lit 40412806954)),(.ofNat (nat_lit 40413495408)),true⟩,⟨(.ofNat (nat_lit 1472674610088183)),(.ofNat (nat_lit 1472674610776636)),true⟩,⟨(.ofNat (nat_lit 524521304891098)),(.ofNat (nat_lit 524521305579560)),true⟩,⟨(.ofNat (nat_lit 113629622937698)),(.ofNat (nat_lit 113629623626155)),true⟩,⟨(.ofNat (nat_lit 195302201755416)),(.ofNat (nat_lit 195302202443871)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.ofNat (nat_lit 21582556745101501)),(.ofNat (nat_lit 21582556761733651)),true⟩,⟨(.ofNat (nat_lit 7690949874780208)),(.ofNat (nat_lit 7690949881710371)),true⟩,⟨(.ofNat (nat_lit 1668990928300291)),(.ofNat (nat_lit 1668990930459818)),true⟩,⟨(.ofNat (nat_lit 2830226623860689)),(.ofNat (nat_lit 2830226626939126)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 57319168)),(.ofNat (nat_lit 58007598)),true⟩,⟨(.ofNat (nat_lit 159852136)),(.ofNat (nat_lit 160540566)),true⟩,⟨(.ofNat (nat_lit 1948817283803)),(.ofNat (nat_lit 1948817972235)),true⟩,⟨(.ofNat (nat_lit 903446828112)),(.ofNat (nat_lit 903447516545)),true⟩,⟨(.ofNat (nat_lit 178625479570)),(.ofNat (nat_lit 178626168003)),true⟩,⟨(.ofNat (nat_lit 373613029705)),(.ofNat (nat_lit 373613718137)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.ofNat (nat_lit 27553689323883)),(.ofNat (nat_lit 27553690036183)),true⟩,⟨(.ofNat (nat_lit 12331558642602)),(.ofNat (nat_lit 12331559341805)),true⟩,⟨(.ofNat (nat_lit 2350174328054)),(.ofNat (nat_lit 2350175018476)),true⟩,⟨(.ofNat (nat_lit 4895403359868)),(.ofNat (nat_lit 4895404052524)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 2556379722534820193809)),(.ofNat (nat_lit 2556379722534820252517)),true⟩⟩

theorem block12 : Span 5151 5581 listB12 totalB12 :=
  have h := page516.next <|
    page517.next <|
    page518.next <|
    page519.next <|
    page520.next <|
    page521.next <|
    page522.next <|
    page523.next <|
    page524.next <|
    page525.next <|
    page526.next <|
    page527.next <|
    page528.next <|
    page529.next <|
    page530.next <|
    page531.next <|
    page532.next <|
    page533.next <|
    page534.next <|
    page535.next <|
    page536.next <|
    page537.next <|
    page538.next <|
    page539.next <|
    page540.next <|
    page541.next <|
    page542.next <|
    page543.next <|
    page544.next <|
    page545.next <|
    page546.next <|
    page547.next <|
    page548.next <|
    page549.next <|
    page550.next <|
    page551.next <|
    page552.next <|
    page553.next <|
    page554.next <|
    page555.next <|
    page556.next <|
    page557.next <| page558
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB13 : List Wide :=
  list559++(list560++(list561++(list562++(list563++(list564++(list565++(list566++(list567++(list568++(list569++(list570++(list571++(list572++(list573++(list574++(list575++(list576++(list577++(list578++(list579++(list580++(list581++(list582++(list583++(list584++(list585++(list586++(list587++(list588++(list589++(list590++(list591++(list592++(list593++(list594++(list595++(list596++(list597++(list598++(list599++(list600++(list601))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB13 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9609024897)),(.ofNat (nat_lit 9609713347)),true⟩,⟨(.ofNat (nat_lit 30980853847)),(.ofNat (nat_lit 30981542296)),true⟩,⟨(.ofNat (nat_lit 2377968627373416)),(.ofNat (nat_lit 2377968628061862)),true⟩,⟨(.ofNat (nat_lit 837069173063654)),(.ofNat (nat_lit 837069173752101)),true⟩,⟨(.ofNat (nat_lit 179683743835578)),(.ofNat (nat_lit 179683744524018)),true⟩,⟨(.ofNat (nat_lit 306337051477275)),(.ofNat (nat_lit 306337052165717)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.ofNat (nat_lit 40585392360954356)),(.ofNat (nat_lit 40585392395121777)),true⟩,⟨(.ofNat (nat_lit 14289229197872657)),(.ofNat (nat_lit 14289229211239231)),true⟩,⟨(.ofNat (nat_lit 3074479652591904)),(.ofNat (nat_lit 3074479656197738)),true⟩,⟨(.ofNat (nat_lit 5183360914469704)),(.ofNat (nat_lit 5183360919906277)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 437792620)),(.ofNat (nat_lit 438481054)),true⟩,⟨(.ofNat (nat_lit 1213111423)),(.ofNat (nat_lit 1213799859)),true⟩,⟨(.ofNat (nat_lit 18445242125999)),(.ofNat (nat_lit 18445242814440)),true⟩,⟨(.ofNat (nat_lit 6642533401485)),(.ofNat (nat_lit 6642534089922)),true⟩,⟨(.ofNat (nat_lit 1444278068851)),(.ofNat (nat_lit 1444278757285)),true⟩,⟨(.ofNat (nat_lit 2374028453425)),(.ofNat (nat_lit 2374029141859)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.ofNat (nat_lit 260496381277587)),(.ofNat (nat_lit 260496382326803)),true⟩,⟨(.ofNat (nat_lit 89167914371211)),(.ofNat (nat_lit 89167915179064)),true⟩,⟨(.ofNat (nat_lit 18421513599126)),(.ofNat (nat_lit 18421514311749)),true⟩,⟨(.ofNat (nat_lit 30124279256576)),(.ofNat (nat_lit 30124279984230)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 1433594058314555172984)),(.ofNat (nat_lit 1433594058314555231667)),true⟩⟩

theorem block13 : Span 5581 6011 listB13 totalB13 :=
  have h := page559.next <|
    page560.next <|
    page561.next <|
    page562.next <|
    page563.next <|
    page564.next <|
    page565.next <|
    page566.next <|
    page567.next <|
    page568.next <|
    page569.next <|
    page570.next <|
    page571.next <|
    page572.next <|
    page573.next <|
    page574.next <|
    page575.next <|
    page576.next <|
    page577.next <|
    page578.next <|
    page579.next <|
    page580.next <|
    page581.next <|
    page582.next <|
    page583.next <|
    page584.next <|
    page585.next <|
    page586.next <|
    page587.next <|
    page588.next <|
    page589.next <|
    page590.next <|
    page591.next <|
    page592.next <|
    page593.next <|
    page594.next <|
    page595.next <|
    page596.next <|
    page597.next <|
    page598.next <|
    page599.next <|
    page600.next <| page601
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB14 : List Wide :=
  list602++(list603++(list604++(list605++(list606++(list607++(list608++(list609++(list610++(list611++(list612++(list613++(list614++(list615++(list616++(list617++(list618++(list619++(list620++(list621++(list622++(list623++(list624++(list625++(list626++(list627++(list628++(list629++(list630++(list631++(list632++(list633++(list634++(list635++(list636++(list637++(list638++(list639++(list640++(list641++(list642++(list643++(list644))))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB14 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 5967105533)),(.ofNat (nat_lit 5967793977)),true⟩,⟨(.ofNat (nat_lit 19736629155)),(.ofNat (nat_lit 19737317598)),true⟩,⟨(.ofNat (nat_lit 2682810416550572)),(.ofNat (nat_lit 2682810417239015)),true⟩,⟨(.ofNat (nat_lit 937103028081749)),(.ofNat (nat_lit 937103028770186)),true⟩,⟨(.ofNat (nat_lit 201486851621866)),(.ofNat (nat_lit 201486852310310)),true⟩,⟨(.ofNat (nat_lit 339913379418733)),(.ofNat (nat_lit 339913380107180)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.ofNat (nat_lit 49633298856767095)),(.ofNat (nat_lit 49633298900469345)),true⟩,⟨(.ofNat (nat_lit 17367478477578189)),(.ofNat (nat_lit 17367478494308217)),true⟩,⟨(.ofNat (nat_lit 3735391198002559)),(.ofNat (nat_lit 3735391202352324)),true⟩,⟨(.ofNat (nat_lit 6261463596384488)),(.ofNat (nat_lit 6261463603024489)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 391342046)),(.ofNat (nat_lit 392030483)),true⟩,⟨(.ofNat (nat_lit 1084581965)),(.ofNat (nat_lit 1085270400)),true⟩,⟨(.ofNat (nat_lit 23514014004742)),(.ofNat (nat_lit 23514014693177)),true⟩,⟨(.ofNat (nat_lit 7233623806503)),(.ofNat (nat_lit 7233624494934)),true⟩,⟨(.ofNat (nat_lit 1677565120171)),(.ofNat (nat_lit 1677565808605)),true⟩,⟨(.ofNat (nat_lit 2268917893088)),(.ofNat (nat_lit 2268918581523)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.negSucc (nat_lit 344429)),(.ofNat (nat_lit 344430)),true⟩,⟨(.ofNat (nat_lit 342104450507190)),(.ofNat (nat_lit 342104451717707)),true⟩,⟨(.ofNat (nat_lit 99063201485440)),(.ofNat (nat_lit 99063202319374)),true⟩,⟨(.ofNat (nat_lit 21538057255196)),(.ofNat (nat_lit 21538057974148)),true⟩,⟨(.ofNat (nat_lit 29086831619956)),(.ofNat (nat_lit 29086832349421)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 1418876399776703837630)),(.ofNat (nat_lit 1418876399776703896333)),true⟩⟩

theorem block14 : Span 6011 6441 listB14 totalB14 :=
  have h := page602.next <|
    page603.next <|
    page604.next <|
    page605.next <|
    page606.next <|
    page607.next <|
    page608.next <|
    page609.next <|
    page610.next <|
    page611.next <|
    page612.next <|
    page613.next <|
    page614.next <|
    page615.next <|
    page616.next <|
    page617.next <|
    page618.next <|
    page619.next <|
    page620.next <|
    page621.next <|
    page622.next <|
    page623.next <|
    page624.next <|
    page625.next <|
    page626.next <|
    page627.next <|
    page628.next <|
    page629.next <|
    page630.next <|
    page631.next <|
    page632.next <|
    page633.next <|
    page634.next <|
    page635.next <|
    page636.next <|
    page637.next <|
    page638.next <|
    page639.next <|
    page640.next <|
    page641.next <|
    page642.next <|
    page643.next <| page644
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

noncomputable def listB15 : List Wide :=
  list645++(list646++(list647++(list648++(list649++(list650++(list651++(list652++(list653++(list654++(list655++(list656++(list657++(list658++(list659++(list660++(list661++(list662++(list663++(list664++(list665++(list666++(list667++(list668++(list669++(list670++(list671++(list672++(list673++(list674++(list675++(list676++(list677++(list678++(list679++(list680++(list681++(list682++(list683++(list684++(list685++(list686)))))))))))))))))))))))))))))))))))))))))

noncomputable def totalB15 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 999632439)),(.ofNat (nat_lit 1000302305)),true⟩,⟨(.ofNat (nat_lit 3539576451)),(.ofNat (nat_lit 3540246317)),true⟩,⟨(.ofNat (nat_lit 1609072335790127)),(.ofNat (nat_lit 1609072336459993)),true⟩,⟨(.ofNat (nat_lit 558338562113949)),(.ofNat (nat_lit 558338562783814)),true⟩,⟨(.ofNat (nat_lit 119451457267017)),(.ofNat (nat_lit 119451457936882)),true⟩,⟨(.ofNat (nat_lit 200796673259091)),(.ofNat (nat_lit 200796673928959)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 335138)),(.ofNat (nat_lit 335139)),true⟩,⟨(.negSucc (nat_lit 335138)),(.ofNat (nat_lit 335139)),true⟩,⟨(.ofNat (nat_lit 34786749460563035)),(.ofNat (nat_lit 34786749493970625)),true⟩,⟨(.ofNat (nat_lit 12099842561036511)),(.ofNat (nat_lit 12099842573685025)),true⟩,⟨(.ofNat (nat_lit 2591237580264679)),(.ofNat (nat_lit 2591237583626696)),true⟩,⟨(.ofNat (nat_lit 4335277055660326)),(.ofNat (nat_lit 4335277060723395)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 40844310)),(.ofNat (nat_lit 41514172)),true⟩,⟨(.ofNat (nat_lit 121235768)),(.ofNat (nat_lit 121905632)),true⟩,⟨(.ofNat (nat_lit 7023317810281)),(.ofNat (nat_lit 7023318480142)),true⟩,⟨(.ofNat (nat_lit 2219387328039)),(.ofNat (nat_lit 2219387997904)),true⟩,⟨(.ofNat (nat_lit 503435674696)),(.ofNat (nat_lit 503436344559)),true⟩,⟨(.ofNat (nat_lit 713337982669)),(.ofNat (nat_lit 713338652529)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 335138)),(.ofNat (nat_lit 335139)),true⟩,⟨(.negSucc (nat_lit 335138)),(.ofNat (nat_lit 335139)),true⟩,⟨(.ofNat (nat_lit 117643951981473)),(.ofNat (nat_lit 117643952845176)),true⟩,⟨(.ofNat (nat_lit 35136981931342)),(.ofNat (nat_lit 35136982657202)),true⟩,⟨(.ofNat (nat_lit 7536159988585)),(.ofNat (nat_lit 7536160670141)),true⟩,⟨(.ofNat (nat_lit 10639638572520)),(.ofNat (nat_lit 10639639258798)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 753845231270744368085)),(.ofNat (nat_lit 753845231270744425218)),true⟩⟩

theorem block15 : Span 6441 6860 listB15 totalB15 :=
  have h := page645.next <|
    page646.next <|
    page647.next <|
    page648.next <|
    page649.next <|
    page650.next <|
    page651.next <|
    page652.next <|
    page653.next <|
    page654.next <|
    page655.next <|
    page656.next <|
    page657.next <|
    page658.next <|
    page659.next <|
    page660.next <|
    page661.next <|
    page662.next <|
    page663.next <|
    page664.next <|
    page665.next <|
    page666.next <|
    page667.next <|
    page668.next <|
    page669.next <|
    page670.next <|
    page671.next <|
    page672.next <|
    page673.next <|
    page674.next <|
    page675.next <|
    page676.next <|
    page677.next <|
    page678.next <|
    page679.next <|
    page680.next <|
    page681.next <|
    page682.next <|
    page683.next <|
    page684.next <|
    page685.next <| page686
  ⟨h.chain,h.sum.trans (by decide +kernel)⟩

end Domino.Motif.Bind.Spans

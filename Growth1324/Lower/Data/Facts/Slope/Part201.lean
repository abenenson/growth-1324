module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Places 20100 to 20199

Chunks 2010 to 2019 of `mixedCut`. -/
@[expose] public section
namespace Domino.Motif.Bind.Page201
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells2010 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6729399410)),(.ofNat (nat_lit 6729402611)),true⟩,
      ⟨(.ofNat (nat_lit 16838732439)),(.ofNat (nat_lit 16838735640)),true⟩,
      ⟨(.ofNat (nat_lit 46181405551845)),(.ofNat (nat_lit 46181405555046)),true⟩,
      ⟨(.ofNat (nat_lit 17143754474078)),(.ofNat (nat_lit 17143754477279)),true⟩,
      ⟨(.ofNat (nat_lit 3669511954892)),(.ofNat (nat_lit 3669511958093)),true⟩,
      ⟨(.ofNat (nat_lit 6699707919050)),(.ofNat (nat_lit 6699707922251)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 483640319953118)),(.ofNat (nat_lit 483640320273078)),true⟩,
      ⟨(.ofNat (nat_lit 178375678895836)),(.ofNat (nat_lit 178375679032216)),true⟩,
      ⟨(.ofNat (nat_lit 38564483698874)),(.ofNat (nat_lit 38564483734514)),true⟩,
      ⟨(.ofNat (nat_lit 67923077921476)),(.ofNat (nat_lit 67923077977730)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1623997266)),(.ofNat (nat_lit 1624000468)),true⟩,
      ⟨(.ofNat (nat_lit 3632578926)),(.ofNat (nat_lit 3632582127)),true⟩,
      ⟨(.ofNat (nat_lit 2151917809322)),(.ofNat (nat_lit 2151917812523)),true⟩,
      ⟨(.ofNat (nat_lit 1072330580176)),(.ofNat (nat_lit 1072330583377)),true⟩,
      ⟨(.ofNat (nat_lit 206271796755)),(.ofNat (nat_lit 206271799956)),true⟩,
      ⟨(.ofNat (nat_lit 483647643651)),(.ofNat (nat_lit 483647646852)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 19701954206416)),(.ofNat (nat_lit 19701954220387)),true⟩,
      ⟨(.ofNat (nat_lit 9290213620296)),(.ofNat (nat_lit 9290213628695)),true⟩,
      ⟨(.ofNat (nat_lit 1728758032506)),(.ofNat (nat_lit 1728758036669)),true⟩,
      ⟨(.ofNat (nat_lit 3950207372814)),(.ofNat (nat_lit 3950207378231)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 13619176818312222943)),(.ofNat (nat_lit 13619176818312223216)),true⟩⟩

theorem sums2010 : chunkAt [(nat_lit 20100),(nat_lit 20101),(nat_lit 20102),(nat_lit 20103),(nat_lit 20104),(nat_lit 20105),(nat_lit 20106),(nat_lit 20107),(nat_lit 20108),(nat_lit 20109)] cells2010 = true := by decide +kernel

noncomputable def cells2011 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 5504003080)),(.ofNat (nat_lit 5504006281)),true⟩,
      ⟨(.ofNat (nat_lit 13614355480)),(.ofNat (nat_lit 13614358681)),true⟩,
      ⟨(.ofNat (nat_lit 27484467557707)),(.ofNat (nat_lit 27484467560908)),true⟩,
      ⟨(.ofNat (nat_lit 10293452616236)),(.ofNat (nat_lit 10293452619438)),true⟩,
      ⟨(.ofNat (nat_lit 2204303131344)),(.ofNat (nat_lit 2204303134545)),true⟩,
      ⟨(.ofNat (nat_lit 4054015027450)),(.ofNat (nat_lit 4054015030651)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 250373222405113)),(.ofNat (nat_lit 250373222560512)),true⟩,
      ⟨(.ofNat (nat_lit 93442364386226)),(.ofNat (nat_lit 93442364455820)),true⟩,
      ⟨(.ofNat (nat_lit 20255392867457)),(.ofNat (nat_lit 20255392887183)),true⟩,
      ⟨(.ofNat (nat_lit 35927706335186)),(.ofNat (nat_lit 35927706365261)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 829591475)),(.ofNat (nat_lit 829594676)),true⟩,
      ⟨(.ofNat (nat_lit 1861848927)),(.ofNat (nat_lit 1861852128)),true⟩,
      ⟨(.ofNat (nat_lit 808407604148)),(.ofNat (nat_lit 808407607349)),true⟩,
      ⟨(.ofNat (nat_lit 399916077086)),(.ofNat (nat_lit 399916080287)),true⟩,
      ⟨(.ofNat (nat_lit 78231273017)),(.ofNat (nat_lit 78231276219)),true⟩,
      ⟨(.ofNat (nat_lit 179932266345)),(.ofNat (nat_lit 179932269546)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 6500758957031)),(.ofNat (nat_lit 6500758963255)),true⟩,
      ⟨(.ofNat (nat_lit 3029557273710)),(.ofNat (nat_lit 3029557278357)),true⟩,
      ⟨(.ofNat (nat_lit 571573966393)),(.ofNat (nat_lit 571573969865)),true⟩,
      ⟨(.ofNat (nat_lit 1278859176589)),(.ofNat (nat_lit 1278859180402)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 13416096791091802756)),(.ofNat (nat_lit 13416096791091803028)),true⟩⟩

theorem sums2011 : chunkAt [(nat_lit 20110),(nat_lit 20111),(nat_lit 20112),(nat_lit 20113),(nat_lit 20114),(nat_lit 20115),(nat_lit 20116),(nat_lit 20117),(nat_lit 20118),(nat_lit 20119)] cells2011 = true := by decide +kernel

noncomputable def cells2012 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6185299134)),(.ofNat (nat_lit 6185302335)),true⟩,
      ⟨(.ofNat (nat_lit 15342698170)),(.ofNat (nat_lit 15342701371)),true⟩,
      ⟨(.ofNat (nat_lit 32334212198002)),(.ofNat (nat_lit 32334212201203)),true⟩,
      ⟨(.ofNat (nat_lit 12096626667859)),(.ofNat (nat_lit 12096626671060)),true⟩,
      ⟨(.ofNat (nat_lit 2591673961742)),(.ofNat (nat_lit 2591673964943)),true⟩,
      ⟨(.ofNat (nat_lit 4758160989255)),(.ofNat (nat_lit 4758160992456)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 298829187425184)),(.ofNat (nat_lit 298829187610914)),true⟩,
      ⟨(.ofNat (nat_lit 111353908723169)),(.ofNat (nat_lit 111353908805713)),true⟩,
      ⟨(.ofNat (nat_lit 24139067617205)),(.ofNat (nat_lit 24139067640121)),true⟩,
      ⟨(.ofNat (nat_lit 42744435603030)),(.ofNat (nat_lit 42744435638285)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 837588892)),(.ofNat (nat_lit 837592093)),true⟩,
      ⟨(.ofNat (nat_lit 1872727307)),(.ofNat (nat_lit 1872730508)),true⟩,
      ⟨(.ofNat (nat_lit 813918162164)),(.ofNat (nat_lit 813918165365)),true⟩,
      ⟨(.ofNat (nat_lit 402307179936)),(.ofNat (nat_lit 402307183137)),true⟩,
      ⟨(.ofNat (nat_lit 78847327883)),(.ofNat (nat_lit 78847331084)),true⟩,
      ⟨(.ofNat (nat_lit 180507766523)),(.ofNat (nat_lit 180507769724)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 6592166051856)),(.ofNat (nat_lit 6592166058162)),true⟩,
      ⟨(.ofNat (nat_lit 3069053817174)),(.ofNat (nat_lit 3069053821857)),true⟩,
      ⟨(.ofNat (nat_lit 579720242761)),(.ofNat (nat_lit 579720246240)),true⟩,
      ⟨(.ofNat (nat_lit 1291142233566)),(.ofNat (nat_lit 1291142237393)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 13867835443516938704)),(.ofNat (nat_lit 13867835443516938976)),true⟩⟩

theorem sums2012 : chunkAt [(nat_lit 20120),(nat_lit 20121),(nat_lit 20122),(nat_lit 20123),(nat_lit 20124),(nat_lit 20125),(nat_lit 20126),(nat_lit 20127),(nat_lit 20128),(nat_lit 20129)] cells2012 = true := by decide +kernel

noncomputable def cells2013 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6926646353)),(.ofNat (nat_lit 6926649554)),true⟩,
      ⟨(.ofNat (nat_lit 17378237556)),(.ofNat (nat_lit 17378240758)),true⟩,
      ⟨(.ofNat (nat_lit 50281466222899)),(.ofNat (nat_lit 50281466226100)),true⟩,
      ⟨(.ofNat (nat_lit 18642167821628)),(.ofNat (nat_lit 18642167824829)),true⟩,
      ⟨(.ofNat (nat_lit 3994037819538)),(.ofNat (nat_lit 3994037822739)),true⟩,
      ⟨(.ofNat (nat_lit 7259694753414)),(.ofNat (nat_lit 7259694756615)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 526379423085503)),(.ofNat (nat_lit 526379423433748)),true⟩,
      ⟨(.ofNat (nat_lit 193918875004875)),(.ofNat (nat_lit 193918875153012)),true⟩,
      ⟨(.ofNat (nat_lit 41944938075928)),(.ofNat (nat_lit 41944938114437)),true⟩,
      ⟨(.ofNat (nat_lit 73648777827050)),(.ofNat (nat_lit 73648777887879)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1990125141)),(.ofNat (nat_lit 1990128342)),true⟩,
      ⟨(.ofNat (nat_lit 4450339055)),(.ofNat (nat_lit 4450342256)),true⟩,
      ⟨(.ofNat (nat_lit 2707666421923)),(.ofNat (nat_lit 2707666425124)),true⟩,
      ⟨(.ofNat (nat_lit 1331197361044)),(.ofNat (nat_lit 1331197364245)),true⟩,
      ⟨(.ofNat (nat_lit 258219209652)),(.ofNat (nat_lit 258219212853)),true⟩,
      ⟨(.ofNat (nat_lit 588773639148)),(.ofNat (nat_lit 588773642349)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 24456280775317)),(.ofNat (nat_lit 24456280791778)),true⟩,
      ⟨(.ofNat (nat_lit 11376743249806)),(.ofNat (nat_lit 11376743259309)),true⟩,
      ⟨(.ofNat (nat_lit 2128596848533)),(.ofNat (nat_lit 2128596852904)),true⟩,
      ⟨(.ofNat (nat_lit 4738560107181)),(.ofNat (nat_lit 4738560113006)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 13069756112842129178)),(.ofNat (nat_lit 13069756112842129450)),true⟩⟩

theorem sums2013 : chunkAt [(nat_lit 20130),(nat_lit 20131),(nat_lit 20132),(nat_lit 20133),(nat_lit 20134),(nat_lit 20135),(nat_lit 20136),(nat_lit 20137),(nat_lit 20138),(nat_lit 20139)] cells2013 = true := by decide +kernel

noncomputable def cells2014 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 5110118539)),(.ofNat (nat_lit 5110121740)),true⟩,
      ⟨(.ofNat (nat_lit 12676211466)),(.ofNat (nat_lit 12676214667)),true⟩,
      ⟨(.ofNat (nat_lit 27367021615107)),(.ofNat (nat_lit 27367021618308)),true⟩,
      ⟨(.ofNat (nat_lit 10255021760602)),(.ofNat (nat_lit 10255021763803)),true⟩,
      ⟨(.ofNat (nat_lit 2195284954546)),(.ofNat (nat_lit 2195284957747)),true⟩,
      ⟨(.ofNat (nat_lit 4031082332929)),(.ofNat (nat_lit 4031082336130)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 247965855192184)),(.ofNat (nat_lit 247965855346334)),true⟩,
      ⟨(.ofNat (nat_lit 92522134253199)),(.ofNat (nat_lit 92522134322226)),true⟩,
      ⟨(.ofNat (nat_lit 20047979488213)),(.ofNat (nat_lit 20047979507795)),true⟩,
      ⟨(.ofNat (nat_lit 35504271572477)),(.ofNat (nat_lit 35504271602275)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 626299247)),(.ofNat (nat_lit 626302448)),true⟩,
      ⟨(.ofNat (nat_lit 1410565533)),(.ofNat (nat_lit 1410568734)),true⟩,
      ⟨(.ofNat (nat_lit 751198317686)),(.ofNat (nat_lit 751198320887)),true⟩,
      ⟨(.ofNat (nat_lit 367966399205)),(.ofNat (nat_lit 367966402406)),true⟩,
      ⟨(.ofNat (nat_lit 71651375064)),(.ofNat (nat_lit 71651378265)),true⟩,
      ⟨(.ofNat (nat_lit 162048546365)),(.ofNat (nat_lit 162048549566)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 6225867759626)),(.ofNat (nat_lit 6225867765819)),true⟩,
      ⟨(.ofNat (nat_lit 2880097897750)),(.ofNat (nat_lit 2880097902368)),true⟩,
      ⟨(.ofNat (nat_lit 540441087069)),(.ofNat (nat_lit 540441090534)),true⟩,
      ⟨(.ofNat (nat_lit 1193413469518)),(.ofNat (nat_lit 1193413473307)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 12249040110220142560)),(.ofNat (nat_lit 12249040110220142832)),true⟩⟩

theorem sums2014 : chunkAt [(nat_lit 20140),(nat_lit 20141),(nat_lit 20142),(nat_lit 20143),(nat_lit 20144),(nat_lit 20145),(nat_lit 20146),(nat_lit 20147),(nat_lit 20148),(nat_lit 20149)] cells2014 = true := by decide +kernel

noncomputable def cells2015 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6962799183)),(.ofNat (nat_lit 6962802385)),true⟩,
      ⟨(.ofNat (nat_lit 17533019122)),(.ofNat (nat_lit 17533022323)),true⟩,
      ⟨(.ofNat (nat_lit 54491819492802)),(.ofNat (nat_lit 54491819496003)),true⟩,
      ⟨(.ofNat (nat_lit 20185423837357)),(.ofNat (nat_lit 20185423840558)),true⟩,
      ⟨(.ofNat (nat_lit 4325538376100)),(.ofNat (nat_lit 4325538379301)),true⟩,
      ⟨(.ofNat (nat_lit 7843253237080)),(.ofNat (nat_lit 7843253240281)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 573131989042604)),(.ofNat (nat_lit 573131989422299)),true⟩,
      ⟨(.ofNat (nat_lit 210966876142212)),(.ofNat (nat_lit 210966876303345)),true⟩,
      ⟨(.ofNat (nat_lit 45628896687492)),(.ofNat (nat_lit 45628896729141)),true⟩,
      ⟨(.ofNat (nat_lit 79994108795408)),(.ofNat (nat_lit 79994108861319)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2478658612)),(.ofNat (nat_lit 2478661813)),true⟩,
      ⟨(.ofNat (nat_lit 5537172449)),(.ofNat (nat_lit 5537175650)),true⟩,
      ⟨(.ofNat (nat_lit 3409718989908)),(.ofNat (nat_lit 3409718993109)),true⟩,
      ⟨(.ofNat (nat_lit 1666375245321)),(.ofNat (nat_lit 1666375248522)),true⟩,
      ⟨(.ofNat (nat_lit 323488770686)),(.ofNat (nat_lit 323488773887)),true⟩,
      ⟨(.ofNat (nat_lit 728448334960)),(.ofNat (nat_lit 728448338161)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 30316544911159)),(.ofNat (nat_lit 30316544930622)),true⟩,
      ⟨(.ofNat (nat_lit 14021549816479)),(.ofNat (nat_lit 14021549827367)),true⟩,
      ⟨(.ofNat (nat_lit 2620435115276)),(.ofNat (nat_lit 2620435119900)),true⟩,
      ⟨(.ofNat (nat_lit 5775297658338)),(.ofNat (nat_lit 5775297664703)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 11953983937772900140)),(.ofNat (nat_lit 11953983937772900412)),true⟩⟩

theorem sums2015 : chunkAt [(nat_lit 20150),(nat_lit 20151),(nat_lit 20152),(nat_lit 20153),(nat_lit 20154),(nat_lit 20155),(nat_lit 20156),(nat_lit 20157),(nat_lit 20158),(nat_lit 20159)] cells2015 = true := by decide +kernel

noncomputable def cells2016 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10362881159)),(.ofNat (nat_lit 10362884360)),true⟩,
      ⟨(.ofNat (nat_lit 26440685541)),(.ofNat (nat_lit 26440688742)),true⟩,
      ⟨(.ofNat (nat_lit 125046941892478)),(.ofNat (nat_lit 125046941895679)),true⟩,
      ⟨(.ofNat (nat_lit 45887009526030)),(.ofNat (nat_lit 45887009529231)),true⟩,
      ⟨(.ofNat (nat_lit 9833997285828)),(.ofNat (nat_lit 9833997289029)),true⟩,
      ⟨(.ofNat (nat_lit 17635529876572)),(.ofNat (nat_lit 17635529879774)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1490067601812971)),(.ofNat (nat_lit 1490067602861773)),true⟩,
      ⟨(.ofNat (nat_lit 542916367226800)),(.ofNat (nat_lit 542916367655847)),true⟩,
      ⟨(.ofNat (nat_lit 117190941686549)),(.ofNat (nat_lit 117190941791603)),true⟩,
      ⟨(.ofNat (nat_lit 203853383059341)),(.ofNat (nat_lit 203853383229179)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4709349688)),(.ofNat (nat_lit 4709352889)),true⟩,
      ⟨(.ofNat (nat_lit 10517694596)),(.ofNat (nat_lit 10517697798)),true⟩,
      ⟨(.ofNat (nat_lit 8821193763049)),(.ofNat (nat_lit 8821193766250)),true⟩,
      ⟨(.ofNat (nat_lit 4289959214392)),(.ofNat (nat_lit 4289959217593)),true⟩,
      ⟨(.ofNat (nat_lit 827985540255)),(.ofNat (nat_lit 827985543457)),true⟩,
      ⟨(.ofNat (nat_lit 1851558473967)),(.ofNat (nat_lit 1851558477169)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 85679056482306)),(.ofNat (nat_lit 85679056536252)),true⟩,
      ⟨(.ofNat (nat_lit 39594398267659)),(.ofNat (nat_lit 39594398294780)),true⟩,
      ⟨(.ofNat (nat_lit 7363254778238)),(.ofNat (nat_lit 7363254785844)),true⟩,
      ⟨(.ofNat (nat_lit 16179955893360)),(.ofNat (nat_lit 16179955906328)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 12635471720981872248)),(.ofNat (nat_lit 12635471720981872520)),true⟩⟩

theorem sums2016 : chunkAt [(nat_lit 20160),(nat_lit 20161),(nat_lit 20162),(nat_lit 20163),(nat_lit 20164),(nat_lit 20165),(nat_lit 20166),(nat_lit 20167),(nat_lit 20168),(nat_lit 20169)] cells2016 = true := by decide +kernel

noncomputable def cells2017 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 5130098360)),(.ofNat (nat_lit 5130101562)),true⟩,
      ⟨(.ofNat (nat_lit 12355496967)),(.ofNat (nat_lit 12355500168)),true⟩,
      ⟨(.ofNat (nat_lit 12107058402606)),(.ofNat (nat_lit 12107058405807)),true⟩,
      ⟨(.ofNat (nat_lit 4587921089105)),(.ofNat (nat_lit 4587921092306)),true⟩,
      ⟨(.ofNat (nat_lit 984197063654)),(.ofNat (nat_lit 984197066855)),true⟩,
      ⟨(.ofNat (nat_lit 1857845939557)),(.ofNat (nat_lit 1857845942758)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 91130887518088)),(.ofNat (nat_lit 91130887571430)),true⟩,
      ⟨(.ofNat (nat_lit 34723155459246)),(.ofNat (nat_lit 34723155485678)),true⟩,
      ⟨(.ofNat (nat_lit 7562414361516)),(.ofNat (nat_lit 7562414370688)),true⟩,
      ⟨(.ofNat (nat_lit 13740005922801)),(.ofNat (nat_lit 13740005935741)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2145)),(.ofNat (nat_lit 5346)),true⟩,
      ⟨(.ofNat (nat_lit 6740)),(.ofNat (nat_lit 9941)),true⟩,
      ⟨(.ofNat (nat_lit 1502713)),(.ofNat (nat_lit 1505914)),true⟩,
      ⟨(.ofNat (nat_lit 764870)),(.ofNat (nat_lit 768071)),true⟩,
      ⟨(.ofNat (nat_lit 153114)),(.ofNat (nat_lit 156315)),true⟩,
      ⟨(.ofNat (nat_lit 381726)),(.ofNat (nat_lit 384927)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 10038976)),(.ofNat (nat_lit 10042177)),true⟩,
      ⟨(.ofNat (nat_lit 4781910)),(.ofNat (nat_lit 4785111)),true⟩,
      ⟨(.ofNat (nat_lit 933847)),(.ofNat (nat_lit 937048)),true⟩,
      ⟨(.ofNat (nat_lit 2219967)),(.ofNat (nat_lit 2223168)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22346420542446223433)),(.ofNat (nat_lit 22346420542446223705)),true⟩⟩

theorem sums2017 : chunkAt [(nat_lit 20170),(nat_lit 20171),(nat_lit 20172),(nat_lit 20173),(nat_lit 20174),(nat_lit 20175),(nat_lit 20176),(nat_lit 20177),(nat_lit 20178),(nat_lit 20179)] cells2017 = true := by decide +kernel

noncomputable def cells2018 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6079547193)),(.ofNat (nat_lit 6079550394)),true⟩,
      ⟨(.ofNat (nat_lit 14443916003)),(.ofNat (nat_lit 14443919205)),true⟩,
      ⟨(.ofNat (nat_lit 11303679017930)),(.ofNat (nat_lit 11303679021131)),true⟩,
      ⟨(.ofNat (nat_lit 4318941077114)),(.ofNat (nat_lit 4318941080315)),true⟩,
      ⟨(.ofNat (nat_lit 921802322226)),(.ofNat (nat_lit 921802325427)),true⟩,
      ⟨(.ofNat (nat_lit 1760547572626)),(.ofNat (nat_lit 1760547575827)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 75035325933216)),(.ofNat (nat_lit 75035325975558)),true⟩,
      ⟨(.ofNat (nat_lit 28989596807504)),(.ofNat (nat_lit 28989596829525)),true⟩,
      ⟨(.ofNat (nat_lit 6299013399935)),(.ofNat (nat_lit 6299013408057)),true⟩,
      ⟨(.ofNat (nat_lit 11596614365596)),(.ofNat (nat_lit 11596614376793)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1148487)),(.ofNat (nat_lit 1151688)),true⟩,
      ⟨(.ofNat (nat_lit 2814077)),(.ofNat (nat_lit 2817278)),true⟩,
      ⟨(.ofNat (nat_lit 867905466)),(.ofNat (nat_lit 867908667)),true⟩,
      ⟨(.ofNat (nat_lit 426512851)),(.ofNat (nat_lit 426516052)),true⟩,
      ⟨(.ofNat (nat_lit 85757265)),(.ofNat (nat_lit 85760466)),true⟩,
      ⟨(.ofNat (nat_lit 205414961)),(.ofNat (nat_lit 205418162)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 5574076065)),(.ofNat (nat_lit 5574079267)),true⟩,
      ⟨(.ofNat (nat_lit 2584216820)),(.ofNat (nat_lit 2584220022)),true⟩,
      ⟨(.ofNat (nat_lit 502038346)),(.ofNat (nat_lit 502041548)),true⟩,
      ⟨(.ofNat (nat_lit 1167554468)),(.ofNat (nat_lit 1167557669)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27570615065067058301)),(.ofNat (nat_lit 27570615065067058573)),true⟩⟩

theorem sums2018 : chunkAt [(nat_lit 20180),(nat_lit 20181),(nat_lit 20182),(nat_lit 20183),(nat_lit 20184),(nat_lit 20185),(nat_lit 20186),(nat_lit 20187),(nat_lit 20188),(nat_lit 20189)] cells2018 = true := by decide +kernel

noncomputable def cells2019 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 7603335342)),(.ofNat (nat_lit 7603338543)),true⟩,
      ⟨(.ofNat (nat_lit 18464850799)),(.ofNat (nat_lit 18464854000)),true⟩,
      ⟨(.ofNat (nat_lit 22189846700382)),(.ofNat (nat_lit 22189846703584)),true⟩,
      ⟨(.ofNat (nat_lit 8395904740395)),(.ofNat (nat_lit 8395904743597)),true⟩,
      ⟨(.ofNat (nat_lit 1793553837058)),(.ofNat (nat_lit 1793553840259)),true⟩,
      ⟨(.ofNat (nat_lit 3389860712336)),(.ofNat (nat_lit 3389860715538)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 181340852294152)),(.ofNat (nat_lit 181340852401342)),true⟩,
      ⟨(.ofNat (nat_lit 68683088803350)),(.ofNat (nat_lit 68683088853581)),true⟩,
      ⟨(.ofNat (nat_lit 14886462359920)),(.ofNat (nat_lit 14886462375028)),true⟩,
      ⟨(.ofNat (nat_lit 27021656939427)),(.ofNat (nat_lit 27021656962141)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 15469304)),(.ofNat (nat_lit 15472505)),true⟩,
      ⟨(.ofNat (nat_lit 35431432)),(.ofNat (nat_lit 35434633)),true⟩,
      ⟨(.ofNat (nat_lit 13517398154)),(.ofNat (nat_lit 13517401355)),true⟩,
      ⟨(.ofNat (nat_lit 7074824190)),(.ofNat (nat_lit 7074827391)),true⟩,
      ⟨(.ofNat (nat_lit 1357016924)),(.ofNat (nat_lit 1357020125)),true⟩,
      ⟨(.ofNat (nat_lit 3516639827)),(.ofNat (nat_lit 3516643028)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 114000552717)),(.ofNat (nat_lit 114000555968)),true⟩,
      ⟨(.ofNat (nat_lit 56418376985)),(.ofNat (nat_lit 56418380212)),true⟩,
      ⟨(.ofNat (nat_lit 10540814758)),(.ofNat (nat_lit 10540817964)),true⟩,
      ⟨(.ofNat (nat_lit 26460818363)),(.ofNat (nat_lit 26460821577)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 29291110921465160021)),(.ofNat (nat_lit 29291110921465160294)),true⟩⟩

theorem sums2019 : chunkAt [(nat_lit 20190),(nat_lit 20191),(nat_lit 20192),(nat_lit 20193),(nat_lit 20194),(nat_lit 20195),(nat_lit 20196),(nat_lit 20197),(nat_lit 20198),(nat_lit 20199)] cells2019 = true := by decide +kernel

end Domino.Motif.Bind.Page201

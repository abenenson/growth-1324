module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.InTwoParts

/-! # Places 46700 to 46799

Chunks 4670 to 4679 of `mixedCut`, each in two declarations. -/
@[expose] public section
namespace Domino.Motif.Bind.Page467
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells4670 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 324836768)),(.ofNat (nat_lit 324839969)),true⟩,
      ⟨(.ofNat (nat_lit 913010224)),(.ofNat (nat_lit 913013425)),true⟩,
      ⟨(.ofNat (nat_lit 7700113812147)),(.ofNat (nat_lit 7700113815348)),true⟩,
      ⟨(.ofNat (nat_lit 2699896835900)),(.ofNat (nat_lit 2699896839101)),true⟩,
      ⟨(.ofNat (nat_lit 609173084061)),(.ofNat (nat_lit 609173087263)),true⟩,
      ⟨(.ofNat (nat_lit 992117780448)),(.ofNat (nat_lit 992117783649)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 73357956469767)),(.ofNat (nat_lit 73357956515403)),true⟩,
      ⟨(.ofNat (nat_lit 26185892866642)),(.ofNat (nat_lit 26185892887979)),true⟩,
      ⟨(.ofNat (nat_lit 5913905325524)),(.ofNat (nat_lit 5913905333357)),true⟩,
      ⟨(.ofNat (nat_lit 9650995564871)),(.ofNat (nat_lit 9650995575295)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1582)),(.ofNat (nat_lit 1618)),true⟩,
      ⟨(.negSucc (nat_lit 1554)),(.ofNat (nat_lit 1646)),true⟩,
      ⟨(.ofNat (nat_lit 61550)),(.ofNat (nat_lit 64751)),true⟩,
      ⟨(.ofNat (nat_lit 22600)),(.ofNat (nat_lit 25801)),true⟩,
      ⟨(.ofNat (nat_lit 5190)),(.ofNat (nat_lit 8391)),true⟩,
      ⟨(.ofNat (nat_lit 8460)),(.ofNat (nat_lit 11661)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 542934)),(.ofNat (nat_lit 546135)),true⟩,
      ⟨(.ofNat (nat_lit 199534)),(.ofNat (nat_lit 202735)),true⟩,
      ⟨(.ofNat (nat_lit 53265)),(.ofNat (nat_lit 56466)),true⟩,
      ⟨(.ofNat (nat_lit 77811)),(.ofNat (nat_lit 81012)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 19590359841565406089)),(.ofNat (nat_lit 19590359841565406361)),true⟩⟩

theorem first4670 : firstAt [(nat_lit 46700),(nat_lit 46701),(nat_lit 46702),(nat_lit 46703),(nat_lit 46704)]
    [(nat_lit 7581693321789810396625264874241372635018),(nat_lit 7581693321810414576282358375316791406182),(nat_lit 7581693642388381649253592614202891233697),(nat_lit 7581693434397493755697817139844062681952),(nat_lit 7581693347123458884767437803903760948642),(nat_lit 7581693363230467140399516613068679437533),(nat_lit 7581693321778597291746464710359650824944),(nat_lit 7581693321778597291746464710359650824944),(nat_lit 7581696627098044171666508983664496075315),(nat_lit 7581694500153768426328225183649644137602),(nat_lit 7581693586716291433508694723400179251463),(nat_lit 7581693755652045496923479330825677587413)]
    [(nat_lit 6421944039524371728),(nat_lit 6421944039524371728),(nat_lit 6421944039524371728),(nat_lit 6421944039524371728),(nat_lit 6421944039524371728),(nat_lit 6421944039524371728),(nat_lit 12843888079048743456),(nat_lit 12843888079048743456),(nat_lit 1993667512058083668272538),(nat_lit 836239299449753529297214),(nat_lit 210906006944585317394432),(nat_lit 330530779868623029676636)]
    (nat_lit 6421944039524371728)
    [(nat_lit 1501481044808811617431915329424494),(nat_lit 1501481044810442892369400423523938),(nat_lit 1501481048724730498858570849790760),(nat_lit 1501481046311708400716700005778734),(nat_lit 1501481045229915731453050630633616),(nat_lit 1501481045433705131629718311434176),(nat_lit 1501481044807779904693182118778490),(nat_lit 1501481044807779904693182118778490),(nat_lit 1501481079216873806101891352397320),(nat_lit 1501481057544741251790542912271230),(nat_lit 1501481048284958778501133913348108),(nat_lit 1501481049845445983861028393129988)]
    [(nat_lit 1271803914630),(nat_lit 1271803914630),(nat_lit 1271803914630),(nat_lit 1271803914630),(nat_lit 1271803914630),(nat_lit 1271803914630),(nat_lit 2543607829260),(nat_lit 2543607829260),(nat_lit 14948740982820412),(nat_lit 5725284246230856),(nat_lit 1605504020645798),(nat_lit 2353609267777586)]
    (nat_lit 1271803914630) = true := by decide +kernel

theorem sums4670 : chunkAt [(nat_lit 46700),(nat_lit 46701),(nat_lit 46702),(nat_lit 46703),(nat_lit 46704),(nat_lit 46705),(nat_lit 46706),(nat_lit 46707),(nat_lit 46708),(nat_lit 46709)] cells4670 = true :=
  chunk_split (I := [(nat_lit 46700),(nat_lit 46701),(nat_lit 46702),(nat_lit 46703),(nat_lit 46704)]) (J := [(nat_lit 46705),(nat_lit 46706),(nat_lit 46707),(nat_lit 46708),(nat_lit 46709)]) first4670 (by decide +kernel)

noncomputable def cells4671 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 342599461)),(.ofNat (nat_lit 342602663)),true⟩,
      ⟨(.ofNat (nat_lit 972895120)),(.ofNat (nat_lit 972898321)),true⟩,
      ⟨(.ofNat (nat_lit 8927387586803)),(.ofNat (nat_lit 8927387590004)),true⟩,
      ⟨(.ofNat (nat_lit 3147434256958)),(.ofNat (nat_lit 3147434260159)),true⟩,
      ⟨(.ofNat (nat_lit 709354239820)),(.ofNat (nat_lit 709354243022)),true⟩,
      ⟨(.ofNat (nat_lit 1165494589318)),(.ofNat (nat_lit 1165494592519)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 91498178061211)),(.ofNat (nat_lit 91498178119148)),true⟩,
      ⟨(.ofNat (nat_lit 32703041361267)),(.ofNat (nat_lit 32703041387515)),true⟩,
      ⟨(.ofNat (nat_lit 7361102388902)),(.ofNat (nat_lit 7361102397927)),true⟩,
      ⟨(.ofNat (nat_lit 12087390164075)),(.ofNat (nat_lit 12087390176413)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 580)),(.ofNat (nat_lit 2620)),true⟩,
      ⟨(.ofNat (nat_lit 1297)),(.ofNat (nat_lit 4498)),true⟩,
      ⟨(.ofNat (nat_lit 40212249)),(.ofNat (nat_lit 40215450)),true⟩,
      ⟨(.ofNat (nat_lit 15825721)),(.ofNat (nat_lit 15828922)),true⟩,
      ⟨(.ofNat (nat_lit 4443100)),(.ofNat (nat_lit 4446301)),true⟩,
      ⟨(.ofNat (nat_lit 6638606)),(.ofNat (nat_lit 6641807)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 490184520)),(.ofNat (nat_lit 490187721)),true⟩,
      ⟨(.ofNat (nat_lit 187610885)),(.ofNat (nat_lit 187614086)),true⟩,
      ⟨(.ofNat (nat_lit 51695182)),(.ofNat (nat_lit 51698383)),true⟩,
      ⟨(.ofNat (nat_lit 76110930)),(.ofNat (nat_lit 76114132)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 18932842224916544122)),(.ofNat (nat_lit 18932842224916544394)),true⟩⟩

theorem first4671 : firstAt [(nat_lit 46710),(nat_lit 46711),(nat_lit 46712),(nat_lit 46713),(nat_lit 46714)]
    [(nat_lit 9384608395396421864011590720783057698830),(nat_lit 9384608395422169816899402723963621153005),(nat_lit 9384608733946882327774394725265627443154),(nat_lit 9384608514602903966826986376159206855841),(nat_lit 9384608422296026139252764653941054007071),(nat_lit 9384608439473774005855606920328007665900),(nat_lit 9384608395382350074068735488941493057056),(nat_lit 9384608395382350074068735488941493057056),(nat_lit 9384611725350512331205621293780267302229),(nat_lit 9384609586158963845801564371413918554397),(nat_lit 9384608664114912178617026589766049372799),(nat_lit 9384608835622688251405131942494578349406)]
    [(nat_lit 7949072507968162272),(nat_lit 7949072507968162272),(nat_lit 7949072507968162272),(nat_lit 7949072507968162272),(nat_lit 7949072507968162272),(nat_lit 7949072507968162272),(nat_lit 15898145015936324544),(nat_lit 15898145015936324544),(nat_lit 1941621864459746908160287),(nat_lit 826272964574817602937398),(nat_lit 210352094255500280420443),(nat_lit 328982717800878065302861)]
    (nat_lit 7949072507968162272)
    [(nat_lit 10007462448340128569337377857576602850),(nat_lit 10007462448340206238543105381341580849),(nat_lit 10007462449053898066774661652899112402),(nat_lit 10007462448620642718949768896508208338),(nat_lit 10007462448418883533026993946561625456),(nat_lit 10007462448457888010021384007536002233),(nat_lit 10007462448340081989947000610070749828),(nat_lit 10007462448340081989947000610070749828),(nat_lit 10007462456662828161395171657304971453),(nat_lit 10007462451518258376673903742233848527),(nat_lit 10007462449215056785478164784222566474),(nat_lit 10007462449627620912211169754693804777)]
    [(nat_lit 8476650412154236),(nat_lit 8476650412154236),(nat_lit 8476650412154236),(nat_lit 8476650412154236),(nat_lit 8476650412154236),(nat_lit 8476650412154236),(nat_lit 16953300824308472),(nat_lit 16953300824308472),(nat_lit 3483468785532319570),(nat_lit 1375399238428138907),(nat_lit 385923777797029404),(nat_lit 573178734754680528)]
    (nat_lit 8476650412154236) = true := by decide +kernel

theorem sums4671 : chunkAt [(nat_lit 46710),(nat_lit 46711),(nat_lit 46712),(nat_lit 46713),(nat_lit 46714),(nat_lit 46715),(nat_lit 46716),(nat_lit 46717),(nat_lit 46718),(nat_lit 46719)] cells4671 = true :=
  chunk_split (I := [(nat_lit 46710),(nat_lit 46711),(nat_lit 46712),(nat_lit 46713),(nat_lit 46714)]) (J := [(nat_lit 46715),(nat_lit 46716),(nat_lit 46717),(nat_lit 46718),(nat_lit 46719)]) first4671 (by decide +kernel)

noncomputable def cells4672 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 246262644)),(.ofNat (nat_lit 246265846)),true⟩,
      ⟨(.ofNat (nat_lit 701811060)),(.ofNat (nat_lit 701814261)),true⟩,
      ⟨(.ofNat (nat_lit 6183740787543)),(.ofNat (nat_lit 6183740790745)),true⟩,
      ⟨(.ofNat (nat_lit 2194237178704)),(.ofNat (nat_lit 2194237181906)),true⟩,
      ⟨(.ofNat (nat_lit 494759815159)),(.ofNat (nat_lit 494759818360)),true⟩,
      ⟨(.ofNat (nat_lit 818957737158)),(.ofNat (nat_lit 818957740359)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 64982733128563)),(.ofNat (nat_lit 64982733171125)),true⟩,
      ⟨(.ofNat (nat_lit 23301278477225)),(.ofNat (nat_lit 23301278496942)),true⟩,
      ⟨(.ofNat (nat_lit 5239746713282)),(.ofNat (nat_lit 5239746720639)),true⟩,
      ⟨(.ofNat (nat_lit 8645466253894)),(.ofNat (nat_lit 8645466263639)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1008930)),(.ofNat (nat_lit 1012131)),true⟩,
      ⟨(.ofNat (nat_lit 2606979)),(.ofNat (nat_lit 2610180)),true⟩,
      ⟨(.ofNat (nat_lit 3004656122)),(.ofNat (nat_lit 3004659323)),true⟩,
      ⟨(.ofNat (nat_lit 1232921960)),(.ofNat (nat_lit 1232925161)),true⟩,
      ⟨(.ofNat (nat_lit 344741397)),(.ofNat (nat_lit 344744598)),true⟩,
      ⟨(.ofNat (nat_lit 533834359)),(.ofNat (nat_lit 533837560)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 25220351797)),(.ofNat (nat_lit 25220355008)),true⟩,
      ⟨(.ofNat (nat_lit 9863687276)),(.ofNat (nat_lit 9863690481)),true⟩,
      ⟨(.ofNat (nat_lit 2681695220)),(.ofNat (nat_lit 2681698422)),true⟩,
      ⟨(.ofNat (nat_lit 4026483691)),(.ofNat (nat_lit 4026486894)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 17125536591380699405)),(.ofNat (nat_lit 17125536591380699677)),true⟩⟩

theorem first4672 : firstAt [(nat_lit 46720),(nat_lit 46721),(nat_lit 46722),(nat_lit 46723),(nat_lit 46724)]
    [(nat_lit 7695928702730718977046523827689819014081),(nat_lit 7695928702749040649281391191618795121223),(nat_lit 7695928947740592124276433397924439782969),(nat_lit 7695928789661044879440059054872866086507),(nat_lit 7695928722319113880935986806156289628054),(nat_lit 7695928735179015190535049780830149776332),(nat_lit 7695928702720809919625170333556609250129),(nat_lit 7695928702720809919625170333556609250129),(nat_lit 7695931277276024455695554726244120735282),(nat_lit 7695929625924220845261565964582264161233),(nat_lit 7695928910306142892022901920822995943662),(nat_lit 7695929045340936184966948592077142939635)]
    [(nat_lit 6518705170924571823),(nat_lit 6518705170924571823),(nat_lit 6518705170924571823),(nat_lit 6518705170924571823),(nat_lit 6518705170924571823),(nat_lit 6518705170924571823),(nat_lit 13037410341849143646),(nat_lit 13037410341849143646),(nat_lit 1559733348459200326824631),(nat_lit 654495899666525916533871),(nat_lit 164695694064024235331428),(nat_lit 259398079923127328891140)]
    (nat_lit 6518705170924571823)
    [(nat_lit 157891818995575688879094743103980122876),(nat_lit 157891818995693557037633054370563258946),(nat_lit 157891819215653412402096096116649734470),(nat_lit 157891819085841406798655901556077090509),(nat_lit 157891819020762084408811098680695040957),(nat_lit 157891819034621801662920026232614019901),(nat_lit 157891818995501146537121150761548363357),(nat_lit 157891818995501146537121150761548363357),(nat_lit 157891820837469727568643958351303288293),(nat_lit 157891819715808569997045482940964915746),(nat_lit 157891819191320154857171816779042444981),(nat_lit 157891819289516500171787533725254714989)]
    [(nat_lit 133739572791101859),(nat_lit 133739572791101859),(nat_lit 133739572791101859),(nat_lit 133739572791101859),(nat_lit 133739572791101859),(nat_lit 133739572791101859),(nat_lit 267479145582203718),(nat_lit 267479145582203718),(nat_lit 757980733956769091877),(nat_lit 308652906067953777261),(nat_lit 86023832310772038610),(nat_lit 130540632722203203923)]
    (nat_lit 133739572791101859) = true := by decide +kernel

theorem sums4672 : chunkAt [(nat_lit 46720),(nat_lit 46721),(nat_lit 46722),(nat_lit 46723),(nat_lit 46724),(nat_lit 46725),(nat_lit 46726),(nat_lit 46727),(nat_lit 46728),(nat_lit 46729)] cells4672 = true :=
  chunk_split (I := [(nat_lit 46720),(nat_lit 46721),(nat_lit 46722),(nat_lit 46723),(nat_lit 46724)]) (J := [(nat_lit 46725),(nat_lit 46726),(nat_lit 46727),(nat_lit 46728),(nat_lit 46729)]) first4672 (by decide +kernel)

noncomputable def cells4673 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 324258940)),(.ofNat (nat_lit 324262142)),true⟩,
      ⟨(.ofNat (nat_lit 927308800)),(.ofNat (nat_lit 927312002)),true⟩,
      ⟨(.ofNat (nat_lit 10503429402334)),(.ofNat (nat_lit 10503429405535)),true⟩,
      ⟨(.ofNat (nat_lit 3709028500940)),(.ofNat (nat_lit 3709028504141)),true⟩,
      ⟨(.ofNat (nat_lit 832711093037)),(.ofNat (nat_lit 832711096238)),true⟩,
      ⟨(.ofNat (nat_lit 1374186069732)),(.ofNat (nat_lit 1374186072933)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 116799398498249)),(.ofNat (nat_lit 116799398575236)),true⟩,
      ⟨(.ofNat (nat_lit 41686915190818)),(.ofNat (nat_lit 41686915224446)),true⟩,
      ⟨(.ofNat (nat_lit 9330637693475)),(.ofNat (nat_lit 9330637704246)),true⟩,
      ⟨(.ofNat (nat_lit 15381514676995)),(.ofNat (nat_lit 15381514692145)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2593)),(.ofNat (nat_lit 5794)),true⟩,
      ⟨(.ofNat (nat_lit 9948)),(.ofNat (nat_lit 13149)),true⟩,
      ⟨(.ofNat (nat_lit 154307917)),(.ofNat (nat_lit 154311118)),true⟩,
      ⟨(.ofNat (nat_lit 62914091)),(.ofNat (nat_lit 62917292)),true⟩,
      ⟨(.ofNat (nat_lit 17534436)),(.ofNat (nat_lit 17537637)),true⟩,
      ⟨(.ofNat (nat_lit 26664660)),(.ofNat (nat_lit 26667861)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1933381068)),(.ofNat (nat_lit 1933384270)),true⟩,
      ⟨(.ofNat (nat_lit 764858184)),(.ofNat (nat_lit 764861385)),true⟩,
      ⟨(.ofNat (nat_lit 209458051)),(.ofNat (nat_lit 209461252)),true⟩,
      ⟨(.ofNat (nat_lit 313602602)),(.ofNat (nat_lit 313605803)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 18584416737816080992)),(.ofNat (nat_lit 18584416737816081265)),true⟩⟩

theorem first4673 : firstAt [(nat_lit 46730),(nat_lit 46731),(nat_lit 46732),(nat_lit 46733),(nat_lit 46734)]
    [(nat_lit 7621104752485897891670771848680789705138),(nat_lit 7621104752503959684392474690784245539679),(nat_lit 7621105037121893955137406414831058128179),(nat_lit 7621104853392521920961587884383962780240),(nat_lit 7621104775202809114941600637289269360965),(nat_lit 7621104790060636595524138620590541821292),(nat_lit 7621104752476200430919755393945493547183),(nat_lit 7621104752476200430919755393945493547183),(nat_lit 7621107826721272427734499681927322768816),(nat_lit 7621105853168528710886309137068400574875),(nat_lit 7621104999509112500476674883498114977012),(nat_lit 7621105160009005483076235148326693597401)]
    [(nat_lit 6455326819823671121),(nat_lit 6455326819823671121),(nat_lit 6455326819823671121),(nat_lit 6455326819823671121),(nat_lit 6455326819823671121),(nat_lit 6455326819823671121),(nat_lit 12910653639647342242),(nat_lit 12910653639647342242),(nat_lit 1894630912152977382201201),(nat_lit 788971871926089813111720),(nat_lit 197528464346160799166879),(nat_lit 311390204273903917966795)]
    (nat_lit 6455326819823671121)
    [(nat_lit 87437810513300802472993450621562506659),(nat_lit 87437810513301144316109331712342025137),(nat_lit 87437810520125064521175288814332294338),(nat_lit 87437810516083362907985730800678750145),(nat_lit 87437810514076286000030882618199972595),(nat_lit 87437810514480533836205267705158209113),(nat_lit 87437810513300607348173421312971620803),(nat_lit 87437810513300607348173421312971620803),(nat_lit 87437810598477529486437358165045830833),(nat_lit 87437810546996177939006995513916859762),(nat_lit 87437810522528361114643128539174162191),(nat_lit 87437810527119428881870836949215091261)]
    [(nat_lit 74062706340544061),(nat_lit 74062706340544061),(nat_lit 74062706340544061),(nat_lit 74062706340544061),(nat_lit 74062706340544061),(nat_lit 74062706340544061),(nat_lit 148125412681088122),(nat_lit 148125412681088122),(nat_lit 38814991574694669546),(nat_lit 15777518858896453672),(nat_lit 4452687484428869295),(nat_lit 6644233660826246468)]
    (nat_lit 74062706340544061) = true := by decide +kernel

theorem sums4673 : chunkAt [(nat_lit 46730),(nat_lit 46731),(nat_lit 46732),(nat_lit 46733),(nat_lit 46734),(nat_lit 46735),(nat_lit 46736),(nat_lit 46737),(nat_lit 46738),(nat_lit 46739)] cells4673 = true :=
  chunk_split (I := [(nat_lit 46730),(nat_lit 46731),(nat_lit 46732),(nat_lit 46733),(nat_lit 46734)]) (J := [(nat_lit 46735),(nat_lit 46736),(nat_lit 46737),(nat_lit 46738),(nat_lit 46739)]) first4673 (by decide +kernel)

noncomputable def cells4674 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 373071068)),(.ofNat (nat_lit 373074269)),true⟩,
      ⟨(.ofNat (nat_lit 1046438314)),(.ofNat (nat_lit 1046441516)),true⟩,
      ⟨(.ofNat (nat_lit 7898478169691)),(.ofNat (nat_lit 7898478172892)),true⟩,
      ⟨(.ofNat (nat_lit 2771314662528)),(.ofNat (nat_lit 2771314665729)),true⟩,
      ⟨(.ofNat (nat_lit 625908308977)),(.ofNat (nat_lit 625908312178)),true⟩,
      ⟨(.ofNat (nat_lit 1020008797678)),(.ofNat (nat_lit 1020008800879)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 72273317068132)),(.ofNat (nat_lit 72273317112198)),true⟩,
      ⟨(.ofNat (nat_lit 25843311375748)),(.ofNat (nat_lit 25843311396616)),true⟩,
      ⟨(.ofNat (nat_lit 5849216022076)),(.ofNat (nat_lit 5849216029821)),true⟩,
      ⟨(.ofNat (nat_lit 9544947570811)),(.ofNat (nat_lit 9544947581086)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1333)),(.ofNat (nat_lit 1867)),true⟩,
      ⟨(.negSucc (nat_lit 913)),(.ofNat (nat_lit 2287)),true⟩,
      ⟨(.ofNat (nat_lit 978044)),(.ofNat (nat_lit 981245)),true⟩,
      ⟨(.ofNat (nat_lit 368951)),(.ofNat (nat_lit 372152)),true⟩,
      ⟨(.ofNat (nat_lit 101531)),(.ofNat (nat_lit 104732)),true⟩,
      ⟨(.ofNat (nat_lit 150164)),(.ofNat (nat_lit 153365)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 8181795)),(.ofNat (nat_lit 8184996)),true⟩,
      ⟨(.ofNat (nat_lit 2991384)),(.ofNat (nat_lit 2994585)),true⟩,
      ⟨(.ofNat (nat_lit 808362)),(.ofNat (nat_lit 811563)),true⟩,
      ⟨(.ofNat (nat_lit 1166951)),(.ofNat (nat_lit 1170152)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22683358992808791208)),(.ofNat (nat_lit 22683358992808791480)),true⟩⟩

theorem first4674 : firstAt [(nat_lit 46740),(nat_lit 46741),(nat_lit 46742),(nat_lit 46743),(nat_lit 46744)]
    [(nat_lit 9606363822092970157967915025913033695960),(nat_lit 9606363822117757764674507042557593235608),(nat_lit 9606364114858556231827933436999463095203),(nat_lit 9606363924503020129678805310229580762625),(nat_lit 9606363845199389720535928955758834077348),(nat_lit 9606363859611551272125668124322812987332),(nat_lit 9606363822079163062147935694957492963059),(nat_lit 9606363822079163062147935694957492963059),(nat_lit 9606366414444815063129909222584989058984),(nat_lit 9606364748215049740283008737469925133575),(nat_lit 9606364031905047873549147750783140281152),(nat_lit 9606364163508361963617277779249332528401)]
    [(nat_lit 8136906660612798733),(nat_lit 8136906660612798733),(nat_lit 8136906660612798733),(nat_lit 8136906660612798733),(nat_lit 8136906660612798733),(nat_lit 8136906660612798733),(nat_lit 16273813321225597466),(nat_lit 16273813321225597466),(nat_lit 1444754977502752392783149),(nat_lit 629092537481097300382346),(nat_lit 162596386636930271010058),(nat_lit 252368482192581814772481)]
    (nat_lit 8136906660612798733)
    [(nat_lit 5011414408079854925766729736246762),(nat_lit 5011414408086471368445687773549818),(nat_lit 5011414421069384683312852485001471),(nat_lit 5011414412750778921709494471312694),(nat_lit 5011414409350313290194260638088007),(nat_lit 5011414409893436568594175482656417),(nat_lit 5011414408075670304251913386516655),(nat_lit 5011414408075670304251913386516655),(nat_lit 5011414499080912943573891875722970),(nat_lit 5011414439827580095710990448843201),(nat_lit 5011414416470469740986278079995027),(nat_lit 5011414419854995124295972839321297)]
    [(nat_lit 4244833115985),(nat_lit 4244833115985),(nat_lit 4244833115985),(nat_lit 4244833115985),(nat_lit 4244833115985),(nat_lit 4244833115985),(nat_lit 8489666231970),(nat_lit 8489666231970),(nat_lit 27650241010229999),(nat_lit 9952288862297232),(nat_lit 2716599811311682),(nat_lit 3863308764877883)]
    (nat_lit 4244833115985) = true := by decide +kernel

theorem sums4674 : chunkAt [(nat_lit 46740),(nat_lit 46741),(nat_lit 46742),(nat_lit 46743),(nat_lit 46744),(nat_lit 46745),(nat_lit 46746),(nat_lit 46747),(nat_lit 46748),(nat_lit 46749)] cells4674 = true :=
  chunk_split (I := [(nat_lit 46740),(nat_lit 46741),(nat_lit 46742),(nat_lit 46743),(nat_lit 46744)]) (J := [(nat_lit 46745),(nat_lit 46746),(nat_lit 46747),(nat_lit 46748),(nat_lit 46749)]) first4674 (by decide +kernel)

noncomputable def cells4675 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 391544987)),(.ofNat (nat_lit 391548188)),true⟩,
      ⟨(.ofNat (nat_lit 1102709776)),(.ofNat (nat_lit 1102712977)),true⟩,
      ⟨(.ofNat (nat_lit 9383981616307)),(.ofNat (nat_lit 9383981619508)),true⟩,
      ⟨(.ofNat (nat_lit 3297168979897)),(.ofNat (nat_lit 3297168983098)),true⟩,
      ⟨(.ofNat (nat_lit 743645645950)),(.ofNat (nat_lit 743645649151)),true⟩,
      ⟨(.ofNat (nat_lit 1214642352312)),(.ofNat (nat_lit 1214642355513)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 90314385669341)),(.ofNat (nat_lit 90314385725231)),true⟩,
      ⟨(.ofNat (nat_lit 32276082302529)),(.ofNat (nat_lit 32276082328196)),true⟩,
      ⟨(.ofNat (nat_lit 7283293698774)),(.ofNat (nat_lit 7283293707700)),true⟩,
      ⟨(.ofNat (nat_lit 11913671351049)),(.ofNat (nat_lit 11913671363194)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 692)),(.ofNat (nat_lit 2508)),true⟩,
      ⟨(.ofNat (nat_lit 741)),(.ofNat (nat_lit 3942)),true⟩,
      ⟨(.ofNat (nat_lit 4015847)),(.ofNat (nat_lit 4019048)),true⟩,
      ⟨(.ofNat (nat_lit 1584451)),(.ofNat (nat_lit 1587652)),true⟩,
      ⟨(.ofNat (nat_lit 442314)),(.ofNat (nat_lit 445515)),true⟩,
      ⟨(.ofNat (nat_lit 668728)),(.ofNat (nat_lit 671929)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 37142247)),(.ofNat (nat_lit 37145448)),true⟩,
      ⟨(.ofNat (nat_lit 14125570)),(.ofNat (nat_lit 14128771)),true⟩,
      ⟨(.ofNat (nat_lit 3850203)),(.ofNat (nat_lit 3853404)),true⟩,
      ⟨(.ofNat (nat_lit 5685685)),(.ofNat (nat_lit 5688886)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23492903484347441825)),(.ofNat (nat_lit 23492903484347442097)),true⟩⟩

theorem first4675 : firstAt [(nat_lit 46750),(nat_lit 46751),(nat_lit 46752),(nat_lit 46753),(nat_lit 46754)]
    [(nat_lit 10435248394361745081676494638932605638114),(nat_lit 10435248394390784088767427791321440980696),(nat_lit 10435248822523050755313285305264065002474),(nat_lit 10435248545249592329125620677197356940728),(nat_lit 10435248428321685780417249049702713905535),(nat_lit 10435248450180940301083545725580173682212),(nat_lit 10435248394345976719189133557946051404269),(nat_lit 10435248394345976719189133557946051404269),(nat_lit 10435252820702784597678004619463149874552),(nat_lit 10435249975678274349061690360468876741422),(nat_lit 10435248749877992405730776226683951295816),(nat_lit 10435248978474408411795467524228939217362)]
    [(nat_lit 8838999202793578003),(nat_lit 8838999202793578003),(nat_lit 8838999202793578003),(nat_lit 8838999202793578003),(nat_lit 8838999202793578003),(nat_lit 8838999202793578003),(nat_lit 17677998405587156006),(nat_lit 17677998405587156006),(nat_lit 2676730755773965066350770),(nat_lit 1123199368530574475594703),(nat_lit 283089484675782103475132),(nat_lit 444540124000030677378432)]
    (nat_lit 8838999202793578003)
    [(nat_lit 80181696965146505448027753041821893),(nat_lit 80181696965245874984967153873911249),(nat_lit 80181697248345393927078398315515230),(nat_lit 80181697077388009443119960121395446),(nat_lit 80181696996549903349291031823270360),(nat_lit 80181697012724673213341058069836588),(nat_lit 80181696965083658398293936628044678),(nat_lit 80181696965083658398293936628044678),(nat_lit 80181699613731282784775329580901315),(nat_lit 80181697975441144593881820498141649),(nat_lit 80181697240823459582137674464980090),(nat_lit 80181697372941990366679155859307910)]
    [(nat_lit 67916539096186),(nat_lit 67916539096186),(nat_lit 67916539096186),(nat_lit 67916539096186),(nat_lit 67916539096186),(nat_lit 67916539096186),(nat_lit 135833078192372),(nat_lit 135833078192372),(nat_lit 1266974404629595166),(nat_lit 500023934727878756),(nat_lit 139697137769746227),(nat_lit 208769119121514153)]
    (nat_lit 67916539096186) = true := by decide +kernel

theorem sums4675 : chunkAt [(nat_lit 46750),(nat_lit 46751),(nat_lit 46752),(nat_lit 46753),(nat_lit 46754),(nat_lit 46755),(nat_lit 46756),(nat_lit 46757),(nat_lit 46758),(nat_lit 46759)] cells4675 = true :=
  chunk_split (I := [(nat_lit 46750),(nat_lit 46751),(nat_lit 46752),(nat_lit 46753),(nat_lit 46754)]) (J := [(nat_lit 46755),(nat_lit 46756),(nat_lit 46757),(nat_lit 46758),(nat_lit 46759)]) first4675 (by decide +kernel)

noncomputable def cells4676 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 433546173)),(.ofNat (nat_lit 433549374)),true⟩,
      ⟨(.ofNat (nat_lit 1199281685)),(.ofNat (nat_lit 1199284887)),true⟩,
      ⟨(.ofNat (nat_lit 9224676336049)),(.ofNat (nat_lit 9224676339251)),true⟩,
      ⟨(.ofNat (nat_lit 3212648240423)),(.ofNat (nat_lit 3212648243624)),true⟩,
      ⟨(.ofNat (nat_lit 726421524480)),(.ofNat (nat_lit 726421527682)),true⟩,
      ⟨(.ofNat (nat_lit 1167084520921)),(.ofNat (nat_lit 1167084524122)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 73713535889552)),(.ofNat (nat_lit 73713535931888)),true⟩,
      ⟨(.ofNat (nat_lit 26346054332141)),(.ofNat (nat_lit 26346054352822)),true⟩,
      ⟨(.ofNat (nat_lit 6000807874590)),(.ofNat (nat_lit 6000807882378)),true⟩,
      ⟨(.ofNat (nat_lit 9686126736273)),(.ofNat (nat_lit 9686126746540)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1549)),(.ofNat (nat_lit 1651)),true⟩,
      ⟨(.negSucc (nat_lit 1469)),(.ofNat (nat_lit 1731)),true⟩,
      ⟨(.ofNat (nat_lit 201647)),(.ofNat (nat_lit 204848)),true⟩,
      ⟨(.ofNat (nat_lit 71697)),(.ofNat (nat_lit 74898)),true⟩,
      ⟨(.ofNat (nat_lit 18411)),(.ofNat (nat_lit 21612)),true⟩,
      ⟨(.ofNat (nat_lit 26593)),(.ofNat (nat_lit 29794)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1474027)),(.ofNat (nat_lit 1477228)),true⟩,
      ⟨(.ofNat (nat_lit 516726)),(.ofNat (nat_lit 519927)),true⟩,
      ⟨(.ofNat (nat_lit 136050)),(.ofNat (nat_lit 139251)),true⟩,
      ⟨(.ofNat (nat_lit 190130)),(.ofNat (nat_lit 193331)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27117902632286549404)),(.ofNat (nat_lit 27117902632286549676)),true⟩⟩

theorem first4676 : firstAt [(nat_lit 46760),(nat_lit 46761),(nat_lit 46762),(nat_lit 46763),(nat_lit 46764)]
    [(nat_lit 11084624729511585314503927442066849047865),(nat_lit 11084624729539424854333418160745985238515),(nat_lit 11084625088468970183670906956934355545192),(nat_lit 11084624854982788410957559179566476151503),(nat_lit 11084624757826226950131578259095498136034),(nat_lit 11084624775344583013716476886344132253391),(nat_lit 11084624729496060019063327567536066693510),(nat_lit 11084624729496060019063327567536066693510),(nat_lit 11084627901945282934274984586411587110379),(nat_lit 11084625862452079165736701375331301064991),(nat_lit 11084624986216891629541035155459395276305),(nat_lit 11084625146444834977001123885827963500331)]
    [(nat_lit 9389042353832949370),(nat_lit 9389042353832949370),(nat_lit 9389042353832949370),(nat_lit 9389042353832949370),(nat_lit 9389042353832949370),(nat_lit 9389042353832949370),(nat_lit 18778084707665898740),(nat_lit 18778084707665898740),(nat_lit 1765604996261149100627411),(nat_lit 768841316209690530128225),(nat_lit 198743467828527248631843),(nat_lit 308165357398742611810058)]
    (nat_lit 9389042353832949370)
    [(nat_lit 1326868145944144337954206432574664),(nat_lit 1326868145945857374446041765537557),(nat_lit 1326868150286175339999373940920381),(nat_lit 1326868147584337796127509988719965),(nat_lit 1326868146401577011645946369659376),(nat_lit 1326868146610401442523863384880690),(nat_lit 1326868145943060914473225565972748),(nat_lit 1326868145943060914473225565972748),(nat_lit 1326868182807214724570655248037577),(nat_lit 1326868159408878692686066424384175),(nat_lit 1326868149599000674259198629179994),(nat_lit 1326868151164250666782596614220461)]
    [(nat_lit 1123901036276),(nat_lit 1123901036276),(nat_lit 1123901036276),(nat_lit 1123901036276),(nat_lit 1123901036276),(nat_lit 1123901036276),(nat_lit 2247802072552),(nat_lit 2247802072552),(nat_lit 15245889641397861),(nat_lit 5757239697979389),(nat_lit 1607919929090394),(nat_lit 2321102573546781)]
    (nat_lit 1123901036276) = true := by decide +kernel

theorem sums4676 : chunkAt [(nat_lit 46760),(nat_lit 46761),(nat_lit 46762),(nat_lit 46763),(nat_lit 46764),(nat_lit 46765),(nat_lit 46766),(nat_lit 46767),(nat_lit 46768),(nat_lit 46769)] cells4676 = true :=
  chunk_split (I := [(nat_lit 46760),(nat_lit 46761),(nat_lit 46762),(nat_lit 46763),(nat_lit 46764)]) (J := [(nat_lit 46765),(nat_lit 46766),(nat_lit 46767),(nat_lit 46768),(nat_lit 46769)]) first4676 (by decide +kernel)

noncomputable def cells4677 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 443731872)),(.ofNat (nat_lit 443735074)),true⟩,
      ⟨(.ofNat (nat_lit 1242433563)),(.ofNat (nat_lit 1242436765)),true⟩,
      ⟨(.ofNat (nat_lit 9825776204082)),(.ofNat (nat_lit 9825776207283)),true⟩,
      ⟨(.ofNat (nat_lit 3446975382968)),(.ofNat (nat_lit 3446975386169)),true⟩,
      ⟨(.ofNat (nat_lit 779584731085)),(.ofNat (nat_lit 779584734286)),true⟩,
      ⟨(.ofNat (nat_lit 1265914561050)),(.ofNat (nat_lit 1265914564251)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 88637285761602)),(.ofNat (nat_lit 88637285814046)),true⟩,
      ⟨(.ofNat (nat_lit 31704803729301)),(.ofNat (nat_lit 31704803753913)),true⟩,
      ⟨(.ofNat (nat_lit 7187144851868)),(.ofNat (nat_lit 7187144860597)),true⟩,
      ⟨(.ofNat (nat_lit 11696274011177)),(.ofNat (nat_lit 11696274022962)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1461)),(.ofNat (nat_lit 1739)),true⟩,
      ⟨(.negSucc (nat_lit 1243)),(.ofNat (nat_lit 1957)),true⟩,
      ⟨(.ofNat (nat_lit 572121)),(.ofNat (nat_lit 575322)),true⟩,
      ⟨(.ofNat (nat_lit 213620)),(.ofNat (nat_lit 216821)),true⟩,
      ⟨(.ofNat (nat_lit 58456)),(.ofNat (nat_lit 61657)),true⟩,
      ⟨(.ofNat (nat_lit 84918)),(.ofNat (nat_lit 88119)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 4799620)),(.ofNat (nat_lit 4802821)),true⟩,
      ⟨(.ofNat (nat_lit 1740393)),(.ofNat (nat_lit 1743594)),true⟩,
      ⟨(.ofNat (nat_lit 470623)),(.ofNat (nat_lit 473824)),true⟩,
      ⟨(.ofNat (nat_lit 666730)),(.ofNat (nat_lit 669931)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25632679515894636493)),(.ofNat (nat_lit 25632679515894636765)),true⟩⟩

theorem first4677 : firstAt [(nat_lit 46770),(nat_lit 46771),(nat_lit 46772),(nat_lit 46773),(nat_lit 46774)]
    [(nat_lit 12064274635511830417955539874813120443066),(nat_lit 12064274635544649125643205079624150120650),(nat_lit 12064275031371816723401907855873854365520),(nat_lit 12064274774073779091956186133744268641280),(nat_lit 12064274666862979158687956124279140726105),(nat_lit 12064274686216594916354040046661904425985),(nat_lit 12064274635493497266018372610503507433737),(nat_lit 12064274635493497266018372610503507433737),(nat_lit 12064278039587214590500228563614774809481),(nat_lit 12064275853244428498311802688350421483011),(nat_lit 12064274912244219794281391632933032797435),(nat_lit 12064275084329144031256343635228070711550)]
    [(nat_lit 10218838100987356919),(nat_lit 10218838100987356919),(nat_lit 10218838100987356919),(nat_lit 10218838100987356919),(nat_lit 10218838100987356919),(nat_lit 10218838100987356919),(nat_lit 20437676201974713838),(nat_lit 20437676201974713838),(nat_lit 1840142557011242072789798),(nat_lit 810613833650214342738173),(nat_lit 211066000619530982305085),(nat_lit 326439705254696894725675)]
    (nat_lit 10218838100987356919)
    [(nat_lit 3546733159697057099248998661342150),(nat_lit 3546733159702200429176661377950590),(nat_lit 3546733170982378766564305487648136),(nat_lit 3546733163853504442411622637329641),(nat_lit 3546733160846357671287586450139591),(nat_lit 3546733161335982430830199071117124),(nat_lit 3546733159693804159547595651043740),(nat_lit 3546733159693804159547595651043740),(nat_lit 3546733244746891825387916073874029),(nat_lit 3546733189992061824200287090739727),(nat_lit 3546733167829641494395882562031317),(nat_lit 3546733171086931552620606065125740)]
    [(nat_lit 3004199841380),(nat_lit 3004199841380),(nat_lit 3004199841380),(nat_lit 3004199841380),(nat_lit 3004199841380),(nat_lit 3004199841380),(nat_lit 6008399682760),(nat_lit 6008399682760),(nat_lit 28992312534658599),(nat_lit 10670316430198372),(nat_lit 2958665823878653),(nat_lit 4185251754403391)]
    (nat_lit 3004199841380) = true := by decide +kernel

theorem sums4677 : chunkAt [(nat_lit 46770),(nat_lit 46771),(nat_lit 46772),(nat_lit 46773),(nat_lit 46774),(nat_lit 46775),(nat_lit 46776),(nat_lit 46777),(nat_lit 46778),(nat_lit 46779)] cells4677 = true :=
  chunk_split (I := [(nat_lit 46770),(nat_lit 46771),(nat_lit 46772),(nat_lit 46773),(nat_lit 46774)]) (J := [(nat_lit 46775),(nat_lit 46776),(nat_lit 46777),(nat_lit 46778),(nat_lit 46779)]) first4677 (by decide +kernel)

noncomputable def cells4678 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 463741460)),(.ofNat (nat_lit 463744662)),true⟩,
      ⟨(.ofNat (nat_lit 1313496466)),(.ofNat (nat_lit 1313499668)),true⟩,
      ⟨(.ofNat (nat_lit 12108807311566)),(.ofNat (nat_lit 12108807314768)),true⟩,
      ⟨(.ofNat (nat_lit 4269465303867)),(.ofNat (nat_lit 4269465307068)),true⟩,
      ⟨(.ofNat (nat_lit 963241828600)),(.ofNat (nat_lit 963241831802)),true⟩,
      ⟨(.ofNat (nat_lit 1579388704176)),(.ofNat (nat_lit 1579388707377)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 122965302078316)),(.ofNat (nat_lit 122965302154678)),true⟩,
      ⟨(.ofNat (nat_lit 43961182869677)),(.ofNat (nat_lit 43961182903745)),true⟩,
      ⟨(.ofNat (nat_lit 9902231174273)),(.ofNat (nat_lit 9902231185284)),true⟩,
      ⟨(.ofNat (nat_lit 16239868204261)),(.ofNat (nat_lit 16239868219702)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 462)),(.ofNat (nat_lit 2738)),true⟩,
      ⟨(.ofNat (nat_lit 1335)),(.ofNat (nat_lit 4536)),true⟩,
      ⟨(.ofNat (nat_lit 5280613)),(.ofNat (nat_lit 5283814)),true⟩,
      ⟨(.ofNat (nat_lit 2071476)),(.ofNat (nat_lit 2074677)),true⟩,
      ⟨(.ofNat (nat_lit 581105)),(.ofNat (nat_lit 584306)),true⟩,
      ⟨(.ofNat (nat_lit 865427)),(.ofNat (nat_lit 868628)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 48687157)),(.ofNat (nat_lit 48690358)),true⟩,
      ⟨(.ofNat (nat_lit 18399323)),(.ofNat (nat_lit 18402524)),true⟩,
      ⟨(.ofNat (nat_lit 5032280)),(.ofNat (nat_lit 5035481)),true⟩,
      ⟨(.ofNat (nat_lit 7327088)),(.ofNat (nat_lit 7330289)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25384785368620857686)),(.ofNat (nat_lit 25384785368620857958)),true⟩⟩

theorem first4678 : firstAt [(nat_lit 46780),(nat_lit 46781),(nat_lit 46782),(nat_lit 46783),(nat_lit 46784)]
    [(nat_lit 10796966740623361607859587798614145246918),(nat_lit 10796966740650642332110905863903182647132),(nat_lit 10796967061972105316340535369846804143274),(nat_lit 10796966854079932816947311849408320254107),(nat_lit 10796966766293595344009425391853286300833),(nat_lit 10796966782700455739696294481601600427967),(nat_lit 10796966740608363769994115489642749078520),(nat_lit 10796966740608363769994115489642749078520),(nat_lit 10796969820258459831901647889256346777745),(nat_lit 10796967844670439799823017934315163039919),(nat_lit 10796966990379927632014001976473399649405),(nat_lit 10796967149737369711195835195830586501361)]
    [(nat_lit 9145386559704159240),(nat_lit 9145386559704159240),(nat_lit 9145386559704159240),(nat_lit 9145386559704159240),(nat_lit 9145386559704159240),(nat_lit 9145386559704159240),(nat_lit 18290773119408318480),(nat_lit 18290773119408318480),(nat_lit 1763832773706834153598865),(nat_lit 756901001335139497264805),(nat_lit 193651433048848514210271),(nat_lit 302473907148651748362882)]
    (nat_lit 9145386559704159240)
    [(nat_lit 6425632252370155452120782019723801),(nat_lit 6425632252378333283380858590009267),(nat_lit 6425632269667224566119102467739550),(nat_lit 6425632259165840329906450970289887),(nat_lit 6425632254276214031607405629350063),(nat_lit 6425632255226324316021007778983225),(nat_lit 6425632252364983318046335406024139),(nat_lit 6425632252364983318046335406024139),(nat_lit 6425632398197632886663789405195175),(nat_lit 6425632307351649303320909627363274),(nat_lit 6425632267371624512620175845819657),(nat_lit 6425632274270137159569215032631639)]
    [(nat_lit 5442722224693),(nat_lit 5442722224693),(nat_lit 5442722224693),(nat_lit 5442722224693),(nat_lit 5442722224693),(nat_lit 5442722224693),(nat_lit 10885444449386),(nat_lit 10885444449386),(nat_lit 59994868208144583),(nat_lit 23473527945486704),(nat_lit 6586076838778630),(nat_lit 9717036998938412)]
    (nat_lit 5442722224693) = true := by decide +kernel

theorem sums4678 : chunkAt [(nat_lit 46780),(nat_lit 46781),(nat_lit 46782),(nat_lit 46783),(nat_lit 46784),(nat_lit 46785),(nat_lit 46786),(nat_lit 46787),(nat_lit 46788),(nat_lit 46789)] cells4678 = true :=
  chunk_split (I := [(nat_lit 46780),(nat_lit 46781),(nat_lit 46782),(nat_lit 46783),(nat_lit 46784)]) (J := [(nat_lit 46785),(nat_lit 46786),(nat_lit 46787),(nat_lit 46788),(nat_lit 46789)]) first4678 (by decide +kernel)

noncomputable def cells4679 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 386648356)),(.ofNat (nat_lit 386651557)),true⟩,
      ⟨(.ofNat (nat_lit 1099254046)),(.ofNat (nat_lit 1099257247)),true⟩,
      ⟨(.ofNat (nat_lit 8782901121439)),(.ofNat (nat_lit 8782901124640)),true⟩,
      ⟨(.ofNat (nat_lit 3120935754117)),(.ofNat (nat_lit 3120935757318)),true⟩,
      ⟨(.ofNat (nat_lit 704319762107)),(.ofNat (nat_lit 704319765308)),true⟩,
      ⟨(.ofNat (nat_lit 1168017887340)),(.ofNat (nat_lit 1168017890541)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 90132305740694)),(.ofNat (nat_lit 90132305797648)),true⟩,
      ⟨(.ofNat (nat_lit 32376086083916)),(.ofNat (nat_lit 32376086109828)),true⟩,
      ⟨(.ofNat (nat_lit 7291029736098)),(.ofNat (nat_lit 7291029745039)),true⟩,
      ⟨(.ofNat (nat_lit 12041725354959)),(.ofNat (nat_lit 12041725367192)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 367)),(.ofNat (nat_lit 2833)),true⟩,
      ⟨(.ofNat (nat_lit 1580)),(.ofNat (nat_lit 4781)),true⟩,
      ⟨(.ofNat (nat_lit 4441534)),(.ofNat (nat_lit 4444735)),true⟩,
      ⟨(.ofNat (nat_lit 1830661)),(.ofNat (nat_lit 1833862)),true⟩,
      ⟨(.ofNat (nat_lit 507253)),(.ofNat (nat_lit 510454)),true⟩,
      ⟨(.ofNat (nat_lit 797163)),(.ofNat (nat_lit 800364)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 40331792)),(.ofNat (nat_lit 40334993)),true⟩,
      ⟨(.ofNat (nat_lit 15901142)),(.ofNat (nat_lit 15904343)),true⟩,
      ⟨(.ofNat (nat_lit 4304346)),(.ofNat (nat_lit 4307547)),true⟩,
      ⟨(.ofNat (nat_lit 6560823)),(.ofNat (nat_lit 6564024)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22500474014410119880)),(.ofNat (nat_lit 22500474014410120152)),true⟩⟩

theorem first4679 : firstAt [(nat_lit 46790),(nat_lit 46791),(nat_lit 46792),(nat_lit 46793),(nat_lit 46794)]
    [(nat_lit 9550878391749793029777043128382345404188),(nat_lit 9550878391774171833351199873366835865285),(nat_lit 9550878660242633505913274721671293352792),(nat_lit 9550878487264512621585822411121506484269),(nat_lit 9550878413333196047709218032487524561906),(nat_lit 9550878427573833573402958112818591296651),(nat_lit 9550878391736511680901874016799339229650),(nat_lit 9550878391736511680901874016799339229650),(nat_lit 9550881058727743322710171955692974360431),(nat_lit 9550879351538709864506979254203191774646),(nat_lit 9550878608402234166506580090900615990364),(nat_lit 9550878749555749062646691115793009404737)]
    [(nat_lit 8089908673019989550),(nat_lit 8089908673019989550),(nat_lit 8089908673019989550),(nat_lit 8089908673019989550),(nat_lit 8089908673019989550),(nat_lit 8089908673019989550),(nat_lit 16179817346039979100),(nat_lit 16179817346039979100),(nat_lit 1556432665616814323379682),(nat_lit 663951962474046989377338),(nat_lit 168835286239361754044791),(nat_lit 265286924804788933960353)]
    (nat_lit 8089908673019989550)
    [(nat_lit 42396462067459136148661530188164852),(nat_lit 42396462067502180813611828596478208),(nat_lit 42396462144165023943143420579842909),(nat_lit 42396462099105669817409576155468449),(nat_lit 42396462076229447460209590918819784),(nat_lit 42396462081284378663708357574880041),(nat_lit 42396462067431912209814400038265836),(nat_lit 42396462067431912209814400038265836),(nat_lit 42396462699824239739790632264879019),(nat_lit 42396462315878075757906354132283317),(nat_lit 42396462134546365869144686144887594),(nat_lit 42396462169708683916785876414748536)]
    [(nat_lit 35911200218132),(nat_lit 35911200218132),(nat_lit 35911200218132),(nat_lit 35911200218132),(nat_lit 35911200218132),(nat_lit 35911200218132),(nat_lit 71822400436264),(nat_lit 71822400436264),(nat_lit 257164455565651520),(nat_lit 105340139406177738),(nat_lit 29168488576427849),(nat_lit 45003104344845056)]
    (nat_lit 35911200218132) = true := by decide +kernel

theorem sums4679 : chunkAt [(nat_lit 46790),(nat_lit 46791),(nat_lit 46792),(nat_lit 46793),(nat_lit 46794),(nat_lit 46795),(nat_lit 46796),(nat_lit 46797),(nat_lit 46798),(nat_lit 46799)] cells4679 = true :=
  chunk_split (I := [(nat_lit 46790),(nat_lit 46791),(nat_lit 46792),(nat_lit 46793),(nat_lit 46794)]) (J := [(nat_lit 46795),(nat_lit 46796),(nat_lit 46797),(nat_lit 46798),(nat_lit 46799)]) first4679 (by decide +kernel)

end Domino.Motif.Bind.Page467

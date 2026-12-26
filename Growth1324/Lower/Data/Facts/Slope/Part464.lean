module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.InTwoParts

/-! # Places 46400 to 46499

Chunks 4640 to 4649 of `mixedCut`, each in two declarations. -/
@[expose] public section
namespace Domino.Motif.Bind.Page464
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells4640 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 286752458)),(.ofNat (nat_lit 286755659)),true⟩,
      ⟨(.ofNat (nat_lit 817396226)),(.ofNat (nat_lit 817399427)),true⟩,
      ⟨(.ofNat (nat_lit 6662011383423)),(.ofNat (nat_lit 6662011386624)),true⟩,
      ⟨(.ofNat (nat_lit 2371879111765)),(.ofNat (nat_lit 2371879114966)),true⟩,
      ⟨(.ofNat (nat_lit 532241052097)),(.ofNat (nat_lit 532241055299)),true⟩,
      ⟨(.ofNat (nat_lit 891880539118)),(.ofNat (nat_lit 891880542319)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 70328778185580)),(.ofNat (nat_lit 70328778231673)),true⟩,
      ⟨(.ofNat (nat_lit 25275482525183)),(.ofNat (nat_lit 25275482546372)),true⟩,
      ⟨(.ofNat (nat_lit 5664756361941)),(.ofNat (nat_lit 5664756369655)),true⟩,
      ⟨(.ofNat (nat_lit 9425425537640)),(.ofNat (nat_lit 9425425547983)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1268)),(.ofNat (nat_lit 1932)),true⟩,
      ⟨(.negSucc (nat_lit 743)),(.ofNat (nat_lit 2457)),true⟩,
      ⟨(.ofNat (nat_lit 966054)),(.ofNat (nat_lit 969255)),true⟩,
      ⟨(.ofNat (nat_lit 403962)),(.ofNat (nat_lit 407163)),true⟩,
      ⟨(.ofNat (nat_lit 107961)),(.ofNat (nat_lit 111162)),true⟩,
      ⟨(.ofNat (nat_lit 179974)),(.ofNat (nat_lit 183175)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 8279792)),(.ofNat (nat_lit 8282993)),true⟩,
      ⟨(.ofNat (nat_lit 3308796)),(.ofNat (nat_lit 3311997)),true⟩,
      ⟨(.ofNat (nat_lit 869816)),(.ofNat (nat_lit 873017)),true⟩,
      ⟨(.ofNat (nat_lit 1398159)),(.ofNat (nat_lit 1401360)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 18935704462579973409)),(.ofNat (nat_lit 18935704462579973681)),true⟩⟩

theorem first4640 : firstAt [(nat_lit 46400),(nat_lit 46401),(nat_lit 46402),(nat_lit 46403),(nat_lit 46404)]
    [(nat_lit 8547255794845414453648433333935949163782),(nat_lit 8547255794867740001797507938298620236593),(nat_lit 8547256094797092507519351771167110494556),(nat_lit 8547255901380233650648866889692474085035),(nat_lit 8547255818730928134636440849035714296542),(nat_lit 8547255834767682485494238942640307311454),(nat_lit 8547255794833361518892675932826119426644),(nat_lit 8547255794833361518892675932826119426644),(nat_lit 8547258987818931541747073239418153291575),(nat_lit 8547256940400912494570286798525187973914),(nat_lit 8547256051466239135283247635700724736373),(nat_lit 8547256221138747670856785512107035050745)]
    [(nat_lit 7239807266834099628),(nat_lit 7239807266834099628),(nat_lit 7239807266834099628),(nat_lit 7239807266834099628),(nat_lit 7239807266834099628),(nat_lit 7239807266834099628),(nat_lit 14479614533668199256),(nat_lit 14479614533668199256),(nat_lit 1957640242394704344800208),(nat_lit 818533669340717304740315),(nat_lit 205098536798958636421443),(nat_lit 324415411833990142907943)]
    (nat_lit 7239807266834099628)
    [(nat_lit 19305711088119032274918405732169917),(nat_lit 19305711088138612677858966326784052),(nat_lit 19305711125585958095678071595268541),(nat_lit 19305711103506860032245355875836652),(nat_lit 19305711092301135473786682844824312),(nat_lit 19305711094909864589772593235735612),(nat_lit 19305711088106648494188449546137977),(nat_lit 19305711088106648494188449546137977),(nat_lit 19305711403972516955820613721358785),(nat_lit 19305711212097134384019751840021255),(nat_lit 19305711120965261523772833797637290),(nat_lit 19305711139879367961931265862659873)]
    [(nat_lit 16352573361799),(nat_lit 16352573361799),(nat_lit 16352573361799),(nat_lit 16352573361799),(nat_lit 16352573361799),(nat_lit 16352573361799),(nat_lit 32705146723598),(nat_lit 32705146723598),(nat_lit 132518115099012989),(nat_lit 54150277019664551),(nat_lit 14703100691081458),(nat_lit 23502397395846097)]
    (nat_lit 16352573361799) = true := by decide +kernel

theorem sums4640 : chunkAt [(nat_lit 46400),(nat_lit 46401),(nat_lit 46402),(nat_lit 46403),(nat_lit 46404),(nat_lit 46405),(nat_lit 46406),(nat_lit 46407),(nat_lit 46408),(nat_lit 46409)] cells4640 = true :=
  chunk_split (I := [(nat_lit 46400),(nat_lit 46401),(nat_lit 46402),(nat_lit 46403),(nat_lit 46404)]) (J := [(nat_lit 46405),(nat_lit 46406),(nat_lit 46407),(nat_lit 46408),(nat_lit 46409)]) first4640 (by decide +kernel)

noncomputable def cells4641 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 317232304)),(.ofNat (nat_lit 317235506)),true⟩,
      ⟨(.ofNat (nat_lit 912399090)),(.ofNat (nat_lit 912402291)),true⟩,
      ⟨(.ofNat (nat_lit 9675037458925)),(.ofNat (nat_lit 9675037462126)),true⟩,
      ⟨(.ofNat (nat_lit 3443537715508)),(.ofNat (nat_lit 3443537718709)),true⟩,
      ⟨(.ofNat (nat_lit 769674491985)),(.ofNat (nat_lit 769674495186)),true⟩,
      ⟨(.ofNat (nat_lit 1292082017186)),(.ofNat (nat_lit 1292082020387)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 110582923344479)),(.ofNat (nat_lit 110582923418557)),true⟩,
      ⟨(.ofNat (nat_lit 39634121463984)),(.ofNat (nat_lit 39634121496327)),true⟩,
      ⟨(.ofNat (nat_lit 8836329309530)),(.ofNat (nat_lit 8836329319939)),true⟩,
      ⟨(.ofNat (nat_lit 14728690371459)),(.ofNat (nat_lit 14728690386122)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2289)),(.ofNat (nat_lit 5490)),true⟩,
      ⟨(.ofNat (nat_lit 8928)),(.ofNat (nat_lit 12129)),true⟩,
      ⟨(.ofNat (nat_lit 99741451)),(.ofNat (nat_lit 99744652)),true⟩,
      ⟨(.ofNat (nat_lit 42306123)),(.ofNat (nat_lit 42309324)),true⟩,
      ⟨(.ofNat (nat_lit 11323578)),(.ofNat (nat_lit 11326779)),true⟩,
      ⟨(.ofNat (nat_lit 18685829)),(.ofNat (nat_lit 18689030)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1240825409)),(.ofNat (nat_lit 1240828611)),true⟩,
      ⟨(.ofNat (nat_lit 509611129)),(.ofNat (nat_lit 509614330)),true⟩,
      ⟨(.ofNat (nat_lit 134238458)),(.ofNat (nat_lit 134241659)),true⟩,
      ⟨(.ofNat (nat_lit 217602098)),(.ofNat (nat_lit 217605299)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 19451774337255863444)),(.ofNat (nat_lit 19451774337255863716)),true⟩⟩

theorem first4641 : firstAt [(nat_lit 46410),(nat_lit 46411),(nat_lit 46412),(nat_lit 46413),(nat_lit 46414)]
    [(nat_lit 7526761836777091869726310531884655290267),(nat_lit 7526761836791469453787897461281188132714),(nat_lit 7526762008011403098918651639079814885713),(nat_lit 7526761897959117576839546930904009390268),(nat_lit 7526761850515551404843413949371743479442),(nat_lit 7526761859875664427378482432210500885276),(nat_lit 7526761836769326081264759038051225384091),(nat_lit 7526761836769326081264759038051225384091),(nat_lit 7526763626232327849174850866004347779854),(nat_lit 7526762481489259863456684779409214053469),(nat_lit 7526761981359020528792935007194766080933),(nat_lit 7526762077801183352751045608887583345059)]
    [(nat_lit 6375415261879913317),(nat_lit 6375415261879913317),(nat_lit 6375415261879913317),(nat_lit 6375415261879913317),(nat_lit 6375415261879913317),(nat_lit 6375415261879913317),(nat_lit 12750830523759826634),(nat_lit 12750830523759826634),(nat_lit 1083969017631197443755616),(nat_lit 456311712974462299684958),(nat_lit 114650612639871957634392),(nat_lit 181535651782038650190346)]
    (nat_lit 6375415261879913317)
    [(nat_lit 9780274917893157484811211323345610),(nat_lit 9780274917901280203195124065316113),(nat_lit 9780274932317394126068726930734296),(nat_lit 9780274924041586036267034490044423),(nat_lit 9780274919541261053954764419294013),(nat_lit 9780274920652140474009241428148745),(nat_lit 9780274917888020207309184461269488),(nat_lit 9780274917888020207309184461269488),(nat_lit 9780275039960637786953831191806728),(nat_lit 9780274967393938414763936599083237),(nat_lit 9780274930848047676086558084873559),(nat_lit 9780274938864600130915434227311744)]
    [(nat_lit 8284215088656),(nat_lit 8284215088656),(nat_lit 8284215088656),(nat_lit 8284215088656),(nat_lit 8284215088656),(nat_lit 8284215088656),(nat_lit 16568430177312),(nat_lit 16568430177312),(nat_lit 52673109472920736),(nat_lit 22272238024502186),(nat_lit 5954935905594467),(nat_lit 9761067945410327)]
    (nat_lit 8284215088656) = true := by decide +kernel

theorem sums4641 : chunkAt [(nat_lit 46410),(nat_lit 46411),(nat_lit 46412),(nat_lit 46413),(nat_lit 46414),(nat_lit 46415),(nat_lit 46416),(nat_lit 46417),(nat_lit 46418),(nat_lit 46419)] cells4641 = true :=
  chunk_split (I := [(nat_lit 46410),(nat_lit 46411),(nat_lit 46412),(nat_lit 46413),(nat_lit 46414)]) (J := [(nat_lit 46415),(nat_lit 46416),(nat_lit 46417),(nat_lit 46418),(nat_lit 46419)]) first4641 (by decide +kernel)

noncomputable def cells4642 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 345630134)),(.ofNat (nat_lit 345633335)),true⟩,
      ⟨(.ofNat (nat_lit 967767675)),(.ofNat (nat_lit 967770876)),true⟩,
      ⟨(.ofNat (nat_lit 6936580772575)),(.ofNat (nat_lit 6936580775777)),true⟩,
      ⟨(.ofNat (nat_lit 2440362811656)),(.ofNat (nat_lit 2440362814857)),true⟩,
      ⟨(.ofNat (nat_lit 550175653525)),(.ofNat (nat_lit 550175656726)),true⟩,
      ⟨(.ofNat (nat_lit 901743598330)),(.ofNat (nat_lit 901743601531)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 62281084861215)),(.ofNat (nat_lit 62281084899263)),true⟩,
      ⟨(.ofNat (nat_lit 22332057805732)),(.ofNat (nat_lit 22332057824094)),true⟩,
      ⟨(.ofNat (nat_lit 5051338918444)),(.ofNat (nat_lit 5051338925554)),true⟩,
      ⟨(.ofNat (nat_lit 8277515414307)),(.ofNat (nat_lit 8277515423599)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1538)),(.ofNat (nat_lit 1662)),true⟩,
      ⟨(.negSucc (nat_lit 1440)),(.ofNat (nat_lit 1760)),true⟩,
      ⟨(.ofNat (nat_lit 183466)),(.ofNat (nat_lit 186667)),true⟩,
      ⟨(.ofNat (nat_lit 66928)),(.ofNat (nat_lit 70129)),true⟩,
      ⟨(.ofNat (nat_lit 16862)),(.ofNat (nat_lit 20063)),true⟩,
      ⟨(.ofNat (nat_lit 25815)),(.ofNat (nat_lit 29016)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1310162)),(.ofNat (nat_lit 1313363)),true⟩,
      ⟨(.ofNat (nat_lit 468629)),(.ofNat (nat_lit 471830)),true⟩,
      ⟨(.ofNat (nat_lit 121302)),(.ofNat (nat_lit 124503)),true⟩,
      ⟨(.ofNat (nat_lit 177856)),(.ofNat (nat_lit 181057)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22117749776901031850)),(.ofNat (nat_lit 22117749776901032122)),true⟩⟩

theorem first4642 : firstAt [(nat_lit 46420),(nat_lit 46421),(nat_lit 46422),(nat_lit 46423),(nat_lit 46424)]
    [(nat_lit 8828771587702869391793823862244544648037),(nat_lit 8828771587725110951065541038547026402846),(nat_lit 8828771858292128691607162788685295970192),(nat_lit 8828771682943425274008955168618484840356),(nat_lit 8828771609128012481535301369460465795554),(nat_lit 8828771622912239562845652477358694542673),(nat_lit 8828771587690610167832316351963974453649),(nat_lit 8828771587690610167832316351963974453649),(nat_lit 8828774136790848456567692542791230376967),(nat_lit 8828772500608889756947064711688393644469),(nat_lit 8828771793583563121150235135606374522178),(nat_lit 8828771925784657911928961527052932763585)]
    [(nat_lit 7478260418556606063),(nat_lit 7478260418556606063),(nat_lit 7478260418556606063),(nat_lit 7478260418556606063),(nat_lit 7478260418556606063),(nat_lit 7478260418556606063),(nat_lit 14956520837113212126),(nat_lit 14956520837113212126),(nat_lit 1465028115488855924022961),(nat_lit 629376257429614914193629),(nat_lit 160973592280130547863535),(nat_lit 251634677422664748346670)]
    (nat_lit 7478260418556606063)
    [(nat_lit 278239598877602363730827288763420),(nat_lit 278239598877882078558116238344814),(nat_lit 278239599447374332528218350912887),(nat_lit 278239599097035767490868407669746),(nat_lit 278239598937504004816447793467707),(nat_lit 278239598969190798582856756706132),(nat_lit 278239598877425455875492685904040),(nat_lit 278239598877425455875492685904040),(nat_lit 278239603545331425631949157583195),(nat_lit 278239600612671171686152420801605),(nat_lit 278239599338731799912960799107565),(nat_lit 278239599567295760005895387966376)]
    [(nat_lit 235678107480),(nat_lit 235678107480),(nat_lit 235678107480),(nat_lit 235678107480),(nat_lit 235678107480),(nat_lit 235678107480),(nat_lit 471356214960),(nat_lit 471356214960),(nat_lit 1829039194168377),(nat_lit 704541852974377),(nat_lit 192778496159754),(nat_lit 292262457969898)]
    (nat_lit 235678107480) = true := by decide +kernel

theorem sums4642 : chunkAt [(nat_lit 46420),(nat_lit 46421),(nat_lit 46422),(nat_lit 46423),(nat_lit 46424),(nat_lit 46425),(nat_lit 46426),(nat_lit 46427),(nat_lit 46428),(nat_lit 46429)] cells4642 = true :=
  chunk_split (I := [(nat_lit 46420),(nat_lit 46421),(nat_lit 46422),(nat_lit 46423),(nat_lit 46424)]) (J := [(nat_lit 46425),(nat_lit 46426),(nat_lit 46427),(nat_lit 46428),(nat_lit 46429)]) first4642 (by decide +kernel)

noncomputable def cells4643 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 417790648)),(.ofNat (nat_lit 417793849)),true⟩,
      ⟨(.ofNat (nat_lit 1180111063)),(.ofNat (nat_lit 1180114264)),true⟩,
      ⟨(.ofNat (nat_lit 10036946463289)),(.ofNat (nat_lit 10036946466490)),true⟩,
      ⟨(.ofNat (nat_lit 3542863191755)),(.ofNat (nat_lit 3542863194956)),true⟩,
      ⟨(.ofNat (nat_lit 796969175642)),(.ofNat (nat_lit 796969178843)),true⟩,
      ⟨(.ofNat (nat_lit 1314240696096)),(.ofNat (nat_lit 1314240699298)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 98911400590715)),(.ofNat (nat_lit 98911400652204)),true⟩,
      ⟨(.ofNat (nat_lit 35438046780335)),(.ofNat (nat_lit 35438046808300)),true⟩,
      ⟨(.ofNat (nat_lit 7975222598335)),(.ofNat (nat_lit 7975222607819)),true⟩,
      ⟨(.ofNat (nat_lit 13134967895659)),(.ofNat (nat_lit 13134967908720)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 495)),(.ofNat (nat_lit 2705)),true⟩,
      ⟨(.ofNat (nat_lit 1251)),(.ofNat (nat_lit 4452)),true⟩,
      ⟨(.ofNat (nat_lit 4743593)),(.ofNat (nat_lit 4746794)),true⟩,
      ⟨(.ofNat (nat_lit 1913980)),(.ofNat (nat_lit 1917181)),true⟩,
      ⟨(.ofNat (nat_lit 524069)),(.ofNat (nat_lit 527270)),true⟩,
      ⟨(.ofNat (nat_lit 824901)),(.ofNat (nat_lit 828102)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 44046776)),(.ofNat (nat_lit 44049977)),true⟩,
      ⟨(.ofNat (nat_lit 17112207)),(.ofNat (nat_lit 17115408)),true⟩,
      ⟨(.ofNat (nat_lit 4576499)),(.ofNat (nat_lit 4579700)),true⟩,
      ⟨(.ofNat (nat_lit 7034402)),(.ofNat (nat_lit 7037603)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24366262352632699993)),(.ofNat (nat_lit 24366262352632700265)),true⟩⟩

theorem first4643 : firstAt [(nat_lit 46430),(nat_lit 46431),(nat_lit 46432),(nat_lit 46433),(nat_lit 46434)]
    [(nat_lit 10429187911933925710872830580144371365199),(nat_lit 10429187911960855907946395565968500857745),(nat_lit 10429188244062717406190426259684271529613),(nat_lit 10429188029398450869559388976224275900973),(nat_lit 10429187938378836728558303765546697866168),(nat_lit 10429187955652830502806837232783110216148),(nat_lit 10429187911919203186300867368209905756029),(nat_lit 10429187911919203186300867368209905756029),(nat_lit 10429191169395092436435969696903623202276),(nat_lit 10429189080620928513113126118825010672369),(nat_lit 10429188175216812378368887427932880258658),(nat_lit 10429188346009980507151933373701843022096)]
    [(nat_lit 8833865774501845123),(nat_lit 8833865774501845123),(nat_lit 8833865774501845123),(nat_lit 8833865774501845123),(nat_lit 8833865774501845123),(nat_lit 8833865774501845123),(nat_lit 17667731549003690246),(nat_lit 17667731549003690246),(nat_lit 1900075207206772207708593),(nat_lit 810325517616042358604523),(nat_lit 206112107681119562497970),(nat_lit 323399268649033285547220)]
    (nat_lit 8833865774501845123)
    [(nat_lit 5920878008874162417055490296766801),(nat_lit 5920878008881358866949660347948314),(nat_lit 5920878024990068468714847739328851),(nat_lit 5920878015233351819195818341105477),(nat_lit 5920878010617617174437470331623997),(nat_lit 5920878011579128366242107813448322),(nat_lit 5920878008869610965390270363686678),(nat_lit 5920878008869610965390270363686678),(nat_lit 5920878147739443052314633716231585),(nat_lit 5920878061592218289153670552996781),(nat_lit 5920878022953980009863515041898379),(nat_lit 5920878030198296847033116662050825)]
    [(nat_lit 5015178750186),(nat_lit 5015178750186),(nat_lit 5015178750186),(nat_lit 5015178750186),(nat_lit 5015178750186),(nat_lit 5015178750186),(nat_lit 10030357500372),(nat_lit 10030357500372),(nat_lit 58649653876231793),(nat_lit 23067912681384803),(nat_lit 6326292453149430),(nat_lit 9696330499997028)]
    (nat_lit 5015178750186) = true := by decide +kernel

theorem sums4643 : chunkAt [(nat_lit 46430),(nat_lit 46431),(nat_lit 46432),(nat_lit 46433),(nat_lit 46434),(nat_lit 46435),(nat_lit 46436),(nat_lit 46437),(nat_lit 46438),(nat_lit 46439)] cells4643 = true :=
  chunk_split (I := [(nat_lit 46430),(nat_lit 46431),(nat_lit 46432),(nat_lit 46433),(nat_lit 46434)]) (J := [(nat_lit 46435),(nat_lit 46436),(nat_lit 46437),(nat_lit 46438),(nat_lit 46439)]) first4643 (by decide +kernel)

noncomputable def cells4644 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 405560894)),(.ofNat (nat_lit 405564095)),true⟩,
      ⟨(.ofNat (nat_lit 1128109237)),(.ofNat (nat_lit 1128112439)),true⟩,
      ⟨(.ofNat (nat_lit 8596851851258)),(.ofNat (nat_lit 8596851854459)),true⟩,
      ⟨(.ofNat (nat_lit 3014585773421)),(.ofNat (nat_lit 3014585776622)),true⟩,
      ⟨(.ofNat (nat_lit 680197548505)),(.ofNat (nat_lit 680197551706)),true⟩,
      ⟨(.ofNat (nat_lit 1106160811068)),(.ofNat (nat_lit 1106160814270)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 72477073044731)),(.ofNat (nat_lit 72477073087272)),true⟩,
      ⟨(.ofNat (nat_lit 25990177964707)),(.ofNat (nat_lit 25990177985282)),true⟩,
      ⟨(.ofNat (nat_lit 5896685854531)),(.ofNat (nat_lit 5896685862253)),true⟩,
      ⟨(.ofNat (nat_lit 9609463572560)),(.ofNat (nat_lit 9609463582770)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1584)),(.ofNat (nat_lit 1616)),true⟩,
      ⟨(.negSucc (nat_lit 1559)),(.ofNat (nat_lit 1641)),true⟩,
      ⟨(.ofNat (nat_lit 55120)),(.ofNat (nat_lit 58321)),true⟩,
      ⟨(.ofNat (nat_lit 19201)),(.ofNat (nat_lit 22402)),true⟩,
      ⟨(.ofNat (nat_lit 3982)),(.ofNat (nat_lit 7183)),true⟩,
      ⟨(.ofNat (nat_lit 6535)),(.ofNat (nat_lit 9736)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 393092)),(.ofNat (nat_lit 396293)),true⟩,
      ⟨(.ofNat (nat_lit 138979)),(.ofNat (nat_lit 142180)),true⟩,
      ⟨(.ofNat (nat_lit 35047)),(.ofNat (nat_lit 38248)),true⟩,
      ⟨(.ofNat (nat_lit 51140)),(.ofNat (nat_lit 54341)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25742707947876381116)),(.ofNat (nat_lit 25742707947876381388)),true⟩⟩

theorem first4644 : firstAt [(nat_lit 46440),(nat_lit 46441),(nat_lit 46442),(nat_lit 46443),(nat_lit 46444)]
    [(nat_lit 10656680339224909966639819088866822507445),(nat_lit 10656680339251129504570139106029509540205),(nat_lit 10656680662044158255396071583641435335845),(nat_lit 10656680452863385680540308792842870243783),(nat_lit 10656680364833487019532217210951395702271),(nat_lit 10656680381184593402192509723973160962407),(nat_lit 10656680339210410801633694536704086029974),(nat_lit 10656680339210410801633694536704086029974),(nat_lit 10656683323297949471166074632636033530224),(nat_lit 10656681408641446435087825833390351987846),(nat_lit 10656680580851608049811016088544495192848),(nat_lit 10656680735122033540042471527534332529906)]
    [(nat_lit 9026559355668351338),(nat_lit 9026559355668351338),(nat_lit 9026559355668351338),(nat_lit 9026559355668351338),(nat_lit 9026559355668351338),(nat_lit 9026559355668351338),(nat_lit 18053118711336702676),(nat_lit 18053118711336702676),(nat_lit 1686578432622406222565029),(nat_lit 729008667193809295236150),(nat_lit 187225528871170185438951),(nat_lit 292012996145672355247006)]
    (nat_lit 9026559355668351338)
    [(nat_lit 203740559828914963966195548298435),(nat_lit 203740559829151940222520412750068),(nat_lit 203740560319446607876467420288901),(nat_lit 203740560017868848100408143633849),(nat_lit 203740559880667893626451109346531),(nat_lit 203740559907212867926256975905371),(nat_lit 203740559828765086458235508685741),(nat_lit 203740559828765086458235508685741),(nat_lit 203740563769597950128023930678376),(nat_lit 203740561292133653627812613001610),(nat_lit 203740560218605745159260259017367),(nat_lit 203740560405914735849067121055680)]
    [(nat_lit 172574966867),(nat_lit 172574966867),(nat_lit 172574966867),(nat_lit 172574966867),(nat_lit 172574966867),(nat_lit 172574966867),(nat_lit 345149933734),(nat_lit 345149933734),(nat_lit 1496561003298030),(nat_lit 575698566915179),(nat_lit 157983793101901),(nat_lit 236638326492679)]
    (nat_lit 172574966867) = true := by decide +kernel

theorem sums4644 : chunkAt [(nat_lit 46440),(nat_lit 46441),(nat_lit 46442),(nat_lit 46443),(nat_lit 46444),(nat_lit 46445),(nat_lit 46446),(nat_lit 46447),(nat_lit 46448),(nat_lit 46449)] cells4644 = true :=
  chunk_split (I := [(nat_lit 46440),(nat_lit 46441),(nat_lit 46442),(nat_lit 46443),(nat_lit 46444)]) (J := [(nat_lit 46445),(nat_lit 46446),(nat_lit 46447),(nat_lit 46448),(nat_lit 46449)]) first4644 (by decide +kernel)

noncomputable def cells4645 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 493154244)),(.ofNat (nat_lit 493157446)),true⟩,
      ⟨(.ofNat (nat_lit 1376793438)),(.ofNat (nat_lit 1376796639)),true⟩,
      ⟨(.ofNat (nat_lit 10719406231443)),(.ofNat (nat_lit 10719406234645)),true⟩,
      ⟨(.ofNat (nat_lit 3768230681341)),(.ofNat (nat_lit 3768230684542)),true⟩,
      ⟨(.ofNat (nat_lit 850480068714)),(.ofNat (nat_lit 850480071915)),true⟩,
      ⟨(.ofNat (nat_lit 1387388185668)),(.ofNat (nat_lit 1387388188869)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 94171260693094)),(.ofNat (nat_lit 94171260747922)),true⟩,
      ⟨(.ofNat (nat_lit 33776487490178)),(.ofNat (nat_lit 33776487516003)),true⟩,
      ⟨(.ofNat (nat_lit 7652865148028)),(.ofNat (nat_lit 7652865157088)),true⟩,
      ⟨(.ofNat (nat_lit 12498622057787)),(.ofNat (nat_lit 12498622070092)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1441)),(.ofNat (nat_lit 1759)),true⟩,
      ⟨(.negSucc (nat_lit 1190)),(.ofNat (nat_lit 2010)),true⟩,
      ⟨(.ofNat (nat_lit 530606)),(.ofNat (nat_lit 533807)),true⟩,
      ⟨(.ofNat (nat_lit 198391)),(.ofNat (nat_lit 201592)),true⟩,
      ⟨(.ofNat (nat_lit 52810)),(.ofNat (nat_lit 56011)),true⟩,
      ⟨(.ofNat (nat_lit 78806)),(.ofNat (nat_lit 82007)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 3949291)),(.ofNat (nat_lit 3952492)),true⟩,
      ⟨(.ofNat (nat_lit 1432989)),(.ofNat (nat_lit 1436190)),true⟩,
      ⟨(.ofNat (nat_lit 376925)),(.ofNat (nat_lit 380126)),true⟩,
      ⟨(.ofNat (nat_lit 548353)),(.ofNat (nat_lit 551554)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27611544464611420445)),(.ofNat (nat_lit 27611544464611420717)),true⟩⟩

theorem first4645 : firstAt [(nat_lit 46450),(nat_lit 46451),(nat_lit 46452),(nat_lit 46453),(nat_lit 46454)]
    [(nat_lit 12378998881784299823045711837333655790428),(nat_lit 12378998881817202323503204147527908477658),(nat_lit 12378999270195256761429867765756438979185),(nat_lit 12378999017901297160355475739307991778140),(nat_lit 12378998912512973251059603043867960758635),(nat_lit 12378998931645361264418882694355620011569),(nat_lit 12378998881765763858807371369548020161374),(nat_lit 12378998881765763858807371369548020161374),(nat_lit 12379002064049597384992010104477583612220),(nat_lit 12379000023564039127358706488484527428098),(nat_lit 12378999141358079233416400094164624904592),(nat_lit 12378999303781075699908726310762283247419)]
    [(nat_lit 10485419906879743138),(nat_lit 10485419906879743138),(nat_lit 10485419906879743138),(nat_lit 10485419906879743138),(nat_lit 10485419906879743138),(nat_lit 10485419906879743138),(nat_lit 20970839813759486276),(nat_lit 20970839813759486276),(nat_lit 1679787092603041440969074),(nat_lit 750271191416309821814925),(nat_lit 196617012985111826714035),(nat_lit 303799084745443537734755)]
    (nat_lit 10485419906879743138)
    [(nat_lit 10210751356033789697106771176469156),(nat_lit 10210751356048993090427758320991086),(nat_lit 10210751388969464502626798524833026),(nat_lit 10210751368330925200951567101599720),(nat_lit 10210751359364907459377581741394036),(nat_lit 10210751360939193402930082884006445),(nat_lit 10210751356024174190727663501171402),(nat_lit 10210751356024174190727663501171402),(nat_lit 10210751599389755459893140741809253),(nat_lit 10210751443959606108739631353881215),(nat_lit 10210751379179371959023287860325581),(nat_lit 10210751389549435080386567275272064)]
    [(nat_lit 8648842814774),(nat_lit 8648842814774),(nat_lit 8648842814774),(nat_lit 8648842814774),(nat_lit 8648842814774),(nat_lit 8648842814774),(nat_lit 17297685629548),(nat_lit 17297685629548),(nat_lit 79809352651734320),(nat_lit 29818180275743540),(nat_lit 8101929311390586),(nat_lit 11862916159563304)]
    (nat_lit 8648842814774) = true := by decide +kernel

theorem sums4645 : chunkAt [(nat_lit 46450),(nat_lit 46451),(nat_lit 46452),(nat_lit 46453),(nat_lit 46454),(nat_lit 46455),(nat_lit 46456),(nat_lit 46457),(nat_lit 46458),(nat_lit 46459)] cells4645 = true :=
  chunk_split (I := [(nat_lit 46450),(nat_lit 46451),(nat_lit 46452),(nat_lit 46453),(nat_lit 46454)]) (J := [(nat_lit 46455),(nat_lit 46456),(nat_lit 46457),(nat_lit 46458),(nat_lit 46459)]) first4645 (by decide +kernel)

noncomputable def cells4646 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 396945618)),(.ofNat (nat_lit 396948819)),true⟩,
      ⟨(.ofNat (nat_lit 1116802734)),(.ofNat (nat_lit 1116805935)),true⟩,
      ⟨(.ofNat (nat_lit 7693741920998)),(.ofNat (nat_lit 7693741924199)),true⟩,
      ⟨(.ofNat (nat_lit 2728920831089)),(.ofNat (nat_lit 2728920834291)),true⟩,
      ⟨(.ofNat (nat_lit 617145626830)),(.ofNat (nat_lit 617145630031)),true⟩,
      ⟨(.ofNat (nat_lit 1019094308440)),(.ofNat (nat_lit 1019094311641)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 72273210543021)),(.ofNat (nat_lit 72273210587109)),true⟩,
      ⟨(.ofNat (nat_lit 26008270874433)),(.ofNat (nat_lit 26008270895305)),true⟩,
      ⟨(.ofNat (nat_lit 5882078195348)),(.ofNat (nat_lit 5882078203081)),true⟩,
      ⟨(.ofNat (nat_lit 9685487916335)),(.ofNat (nat_lit 9685487926627)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 902)),(.ofNat (nat_lit 2298)),true⟩,
      ⟨(.ofNat (nat_lit 201)),(.ofNat (nat_lit 3402)),true⟩,
      ⟨(.ofNat (nat_lit 2332683)),(.ofNat (nat_lit 2335884)),true⟩,
      ⟨(.ofNat (nat_lit 936507)),(.ofNat (nat_lit 939708)),true⟩,
      ⟨(.ofNat (nat_lit 256996)),(.ofNat (nat_lit 260197)),true⟩,
      ⟨(.ofNat (nat_lit 400702)),(.ofNat (nat_lit 403903)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 19729062)),(.ofNat (nat_lit 19732263)),true⟩,
      ⟨(.ofNat (nat_lit 7597792)),(.ofNat (nat_lit 7600993)),true⟩,
      ⟨(.ofNat (nat_lit 2034154)),(.ofNat (nat_lit 2037355)),true⟩,
      ⟨(.ofNat (nat_lit 3086854)),(.ofNat (nat_lit 3090055)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 26011740653337896566)),(.ofNat (nat_lit 26011740653337896838)),true⟩⟩

theorem first4646 : firstAt [(nat_lit 46460),(nat_lit 46461),(nat_lit 46462),(nat_lit 46463),(nat_lit 46464)]
    [(nat_lit 11343911799782449985430508324910784258746),(nat_lit 11343911799807827199086443446789778799070),(nat_lit 11343912051996648367092158548496331633086),(nat_lit 11343911889270815576673120407754559310125),(nat_lit 11343911820023588483019481131617780373402),(nat_lit 11343911833229805396229742276222298166790),(nat_lit 11343911799768413834733171201095143961415),(nat_lit 11343911799768413834733171201095143961415),(nat_lit 11343914134062956650271695084895516709277),(nat_lit 11343912640500557378917523918004253733656),(nat_lit 11343911990130417407441202860428502257573),(nat_lit 11343912113222929085907726746723544760910)]
    [(nat_lit 9608667045150674105),(nat_lit 9608667045150674105),(nat_lit 9608667045150674105),(nat_lit 9608667045150674105),(nat_lit 9608667045150674105),(nat_lit 9608667045150674105),(nat_lit 19217334090301348210),(nat_lit 19217334090301348210),(nat_lit 1307973489115781897863606),(nat_lit 567895935590834412031468),(nat_lit 146069243324493967400062),(nat_lit 228398605264605852637203)]
    (nat_lit 9608667045150674105)
    [(nat_lit 1698567187847681572674094066473308),(nat_lit 1698567187849679885285560979462943),(nat_lit 1698567191470081627712254111287159),(nat_lit 1698567189305768315246901388013554),(nat_lit 1698567188248147031984886647275444),(nat_lit 1698567188476725149447109376926826),(nat_lit 1698567187846417724054729447023713),(nat_lit 1698567187846417724054729447023713),(nat_lit 1698567217814787755430665094259750),(nat_lit 1698567199397323465910671944506191),(nat_lit 1698567190936463805298514518268533),(nat_lit 1698567192562896227207189872380669)]
    [(nat_lit 1438742371231),(nat_lit 1438742371231),(nat_lit 1438742371231),(nat_lit 1438742371231),(nat_lit 1438742371231),(nat_lit 1438742371231),(nat_lit 2877484742462),(nat_lit 2877484742462),(nat_lit 11900684952519085),(nat_lit 4770582548018023),(nat_lit 1311916841651212),(nat_lit 2027984890872480)]
    (nat_lit 1438742371231) = true := by decide +kernel

theorem sums4646 : chunkAt [(nat_lit 46460),(nat_lit 46461),(nat_lit 46462),(nat_lit 46463),(nat_lit 46464),(nat_lit 46465),(nat_lit 46466),(nat_lit 46467),(nat_lit 46468),(nat_lit 46469)] cells4646 = true :=
  chunk_split (I := [(nat_lit 46460),(nat_lit 46461),(nat_lit 46462),(nat_lit 46463),(nat_lit 46464)]) (J := [(nat_lit 46465),(nat_lit 46466),(nat_lit 46467),(nat_lit 46468),(nat_lit 46469)]) first4646 (by decide +kernel)

noncomputable def cells4647 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 481155600)),(.ofNat (nat_lit 481158801)),true⟩,
      ⟨(.ofNat (nat_lit 1371426074)),(.ofNat (nat_lit 1371429275)),true⟩,
      ⟨(.ofNat (nat_lit 12503771173537)),(.ofNat (nat_lit 12503771176738)),true⟩,
      ⟨(.ofNat (nat_lit 4439649484336)),(.ofNat (nat_lit 4439649487537)),true⟩,
      ⟨(.ofNat (nat_lit 996884852438)),(.ofNat (nat_lit 996884855639)),true⟩,
      ⟨(.ofNat (nat_lit 1659701776977)),(.ofNat (nat_lit 1659701780179)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 132442878005964)),(.ofNat (nat_lit 132442878089694)),true⟩,
      ⟨(.ofNat (nat_lit 47516243076878)),(.ofNat (nat_lit 47516243113818)),true⟩,
      ⟨(.ofNat (nat_lit 10655021937912)),(.ofNat (nat_lit 10655021949582)),true⟩,
      ⟨(.ofNat (nat_lit 17656030995128)),(.ofNat (nat_lit 17656031011700)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 229)),(.ofNat (nat_lit 2971)),true⟩,
      ⟨(.ofNat (nat_lit 1938)),(.ofNat (nat_lit 5139)),true⟩,
      ⟨(.ofNat (nat_lit 4867358)),(.ofNat (nat_lit 4870559)),true⟩,
      ⟨(.ofNat (nat_lit 2052512)),(.ofNat (nat_lit 2055713)),true⟩,
      ⟨(.ofNat (nat_lit 555245)),(.ofNat (nat_lit 558446)),true⟩,
      ⟨(.ofNat (nat_lit 912865)),(.ofNat (nat_lit 916066)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 44764279)),(.ofNat (nat_lit 44767480)),true⟩,
      ⟨(.ofNat (nat_lit 18044393)),(.ofNat (nat_lit 18047594)),true⟩,
      ⟨(.ofNat (nat_lit 4774568)),(.ofNat (nat_lit 4777769)),true⟩,
      ⟨(.ofNat (nat_lit 7609918)),(.ofNat (nat_lit 7613119)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24527496250391066318)),(.ofNat (nat_lit 24527496250391066590)),true⟩⟩

theorem first4647 : firstAt [(nat_lit 46470),(nat_lit 46471),(nat_lit 46472),(nat_lit 46473),(nat_lit 46474)]
    [(nat_lit 10718086472809206870143658285836107800614),(nat_lit 10718086472844892058973581896272349350775),(nat_lit 10718087015082046697477158424233675726592),(nat_lit 10718086664858192070791351067225154003603),(nat_lit 10718086515892947845836422458525188974610),(nat_lit 10718086544320278000499796564735272754626),(nat_lit 10718086472789929297517904440638866156027),(nat_lit 10718086472789929297517904440638866156027),(nat_lit 10718092255874929129941804918971460230855),(nat_lit 10718088543947221987435302106786242792268),(nat_lit 10718086937029061946990807429740533001452),(nat_lit 10718087240579133655605780331550544101671)]
    [(nat_lit 9078572373973702149),(nat_lit 9078572373973702149),(nat_lit 9078572373973702149),(nat_lit 9078572373973702149),(nat_lit 9078572373973702149),(nat_lit 9078572373973702149),(nat_lit 18157144747947404298),(nat_lit 18157144747947404298),(nat_lit 3530286592705611453069853),(nat_lit 1475211952087149764568632),(nat_lit 369933046941248572656088),(nat_lit 583565172340605879310124)]
    (nat_lit 9078572373973702149)
    [(nat_lit 2263383590494156188313895655162338),(nat_lit 2263383590496555827149874948393315),(nat_lit 2263383594804968616853202936469785),(nat_lit 2263383592299359652841097378286818),(nat_lit 2263383590983606321228543981604829),(nat_lit 2263383591297862458095146912832387),(nat_lit 2263383590492638517748732769123506),(nat_lit 2263383590492638517748732769123506),(nat_lit 2263383628079556617806203435425483),(nat_lit 2263383605501960159609654577017471),(nat_lit 2263383594471347074132551700856191),(nat_lit 2263383596804680469628727951338303)]
    [(nat_lit 1917160473422),(nat_lit 1917160473422),(nat_lit 1917160473422),(nat_lit 1917160473422),(nat_lit 1917160473422),(nat_lit 1917160473422),(nat_lit 3834320946844),(nat_lit 3834320946844),(nat_lit 16256374470692872),(nat_lit 6747783548854770),(nat_lit 1831858995973048),(nat_lit 2938177023633584)]
    (nat_lit 1917160473422) = true := by decide +kernel

theorem sums4647 : chunkAt [(nat_lit 46470),(nat_lit 46471),(nat_lit 46472),(nat_lit 46473),(nat_lit 46474),(nat_lit 46475),(nat_lit 46476),(nat_lit 46477),(nat_lit 46478),(nat_lit 46479)] cells4647 = true :=
  chunk_split (I := [(nat_lit 46470),(nat_lit 46471),(nat_lit 46472),(nat_lit 46473),(nat_lit 46474)]) (J := [(nat_lit 46475),(nat_lit 46476),(nat_lit 46477),(nat_lit 46478),(nat_lit 46479)]) first4647 (by decide +kernel)

noncomputable def cells4648 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 469074689)),(.ofNat (nat_lit 469077890)),true⟩,
      ⟨(.ofNat (nat_lit 1338833641)),(.ofNat (nat_lit 1338836843)),true⟩,
      ⟨(.ofNat (nat_lit 11869276255773)),(.ofNat (nat_lit 11869276258974)),true⟩,
      ⟨(.ofNat (nat_lit 4228454504363)),(.ofNat (nat_lit 4228454507564)),true⟩,
      ⟨(.ofNat (nat_lit 950404977495)),(.ofNat (nat_lit 950404980696)),true⟩,
      ⟨(.ofNat (nat_lit 1587095707297)),(.ofNat (nat_lit 1587095710498)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 125329754169781)),(.ofNat (nat_lit 125329754249203)),true⟩,
      ⟨(.ofNat (nat_lit 45050867123040)),(.ofNat (nat_lit 45050867158217)),true⟩,
      ⟨(.ofNat (nat_lit 10103260602039)),(.ofNat (nat_lit 10103260613266)),true⟩,
      ⟨(.ofNat (nat_lit 16774117142921)),(.ofNat (nat_lit 16774117158805)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5727)),(.ofNat (nat_lit 8928)),true⟩,
      ⟨(.ofNat (nat_lit 20503)),(.ofNat (nat_lit 23704)),true⟩,
      ⟨(.ofNat (nat_lit 412812755)),(.ofNat (nat_lit 412815956)),true⟩,
      ⟨(.ofNat (nat_lit 172787411)),(.ofNat (nat_lit 172790612)),true⟩,
      ⟨(.ofNat (nat_lit 46839812)),(.ofNat (nat_lit 46843013)),true⟩,
      ⟨(.ofNat (nat_lit 75176843)),(.ofNat (nat_lit 75180044)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 5069785329)),(.ofNat (nat_lit 5069788532)),true⟩,
      ⟨(.ofNat (nat_lit 2056294964)),(.ofNat (nat_lit 2056298166)),true⟩,
      ⟨(.ofNat (nat_lit 548064324)),(.ofNat (nat_lit 548067525)),true⟩,
      ⟨(.ofNat (nat_lit 865473515)),(.ofNat (nat_lit 865476717)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25473021810373963990)),(.ofNat (nat_lit 25473021810373964262)),true⟩⟩

theorem first4648 : firstAt [(nat_lit 46480),(nat_lit 46481),(nat_lit 46482),(nat_lit 46483),(nat_lit 46484)]
    [(nat_lit 11148070816691879800875754567477350787028),(nat_lit 11148070816722544248607410208960470537020),(nat_lit 11148071208260327114201547972640741083636),(nat_lit 11148070956251657153770131641192625794134),(nat_lit 11148070848069721683661607950650572573610),(nat_lit 11148070869117992828147711213789682543106),(nat_lit 11148070816675292850626037986525387144982),(nat_lit 11148070816675292850626037986525387144982),(nat_lit 11148074890936461623273764475108046256652),(nat_lit 11148072282488429890430554672441741718569),(nat_lit 11148071145747786168969448308979246780375),(nat_lit 11148071363051307415740369570787597942924)]
    [(nat_lit 9442783280048128234),(nat_lit 9442783280048128234),(nat_lit 9442783280048128234),(nat_lit 9442783280048128234),(nat_lit 9442783280048128234),(nat_lit 9442783280048128234),(nat_lit 18885566560096256468),(nat_lit 18885566560096256468),(nat_lit 2453600742753411301563172),(nat_lit 1033703668777775930260126),(nat_lit 260168989648703673212895),(nat_lit 410859278265043385412445)]
    (nat_lit 9442783280048128234)
    [(nat_lit 195842681660308972005938678305505915122),(nat_lit 195842681660309274369385056086527496512),(nat_lit 195842681669121977739459827012130415212),(nat_lit 195842681664000420241443103631122222978),(nat_lit 195842681661309754570031317963812684169),(nat_lit 195842681661919585799282114513317490209),(nat_lit 195842681660308828163674027864381233300),(nat_lit 195842681660308828163674027864381233300),(nat_lit 195842681767831767793436559555261907559),(nat_lit 195842681703944518291576975421728694067),(nat_lit 195842681671941404231157497794834912031),(nat_lit 195842681678723384683466712943912849370)]
    [(nat_lit 165885203844917100),(nat_lit 165885203844917100),(nat_lit 165885203844917100),(nat_lit 165885203844917100),(nat_lit 165885203844917100),(nat_lit 165885203844917100),(nat_lit 331770407689834200),(nat_lit 331770407689834200),(nat_lit 44695543985995719994),(nat_lit 18722956379297920803),(nat_lit 5212853344159506537),(nat_lit 8105533790567824025)]
    (nat_lit 165885203844917100) = true := by decide +kernel

theorem sums4648 : chunkAt [(nat_lit 46480),(nat_lit 46481),(nat_lit 46482),(nat_lit 46483),(nat_lit 46484),(nat_lit 46485),(nat_lit 46486),(nat_lit 46487),(nat_lit 46488),(nat_lit 46489)] cells4648 = true :=
  chunk_split (I := [(nat_lit 46480),(nat_lit 46481),(nat_lit 46482),(nat_lit 46483),(nat_lit 46484)]) (J := [(nat_lit 46485),(nat_lit 46486),(nat_lit 46487),(nat_lit 46488),(nat_lit 46489)]) first4648 (by decide +kernel)

noncomputable def cells4649 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 423244738)),(.ofNat (nat_lit 423247939)),true⟩,
      ⟨(.ofNat (nat_lit 1219869544)),(.ofNat (nat_lit 1219872746)),true⟩,
      ⟨(.ofNat (nat_lit 13622044035312)),(.ofNat (nat_lit 13622044038513)),true⟩,
      ⟨(.ofNat (nat_lit 4853385037127)),(.ofNat (nat_lit 4853385040328)),true⟩,
      ⟨(.ofNat (nat_lit 1082723396289)),(.ofNat (nat_lit 1082723399490)),true⟩,
      ⟨(.ofNat (nat_lit 1821319608260)),(.ofNat (nat_lit 1821319611461)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 158501668327988)),(.ofNat (nat_lit 158501668433389)),true⟩,
      ⟨(.ofNat (nat_lit 56823572310487)),(.ofNat (nat_lit 56823572355594)),true⟩,
      ⟨(.ofNat (nat_lit 12650254030103)),(.ofNat (nat_lit 12650254043642)),true⟩,
      ⟨(.ofNat (nat_lit 21111281109830)),(.ofNat (nat_lit 21111281129490)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2282)),(.ofNat (nat_lit 5483)),true⟩,
      ⟨(.ofNat (nat_lit 9181)),(.ofNat (nat_lit 12382)),true⟩,
      ⟨(.ofNat (nat_lit 145050393)),(.ofNat (nat_lit 145053594)),true⟩,
      ⟨(.ofNat (nat_lit 61953026)),(.ofNat (nat_lit 61956227)),true⟩,
      ⟨(.ofNat (nat_lit 16510131)),(.ofNat (nat_lit 16513332)),true⟩,
      ⟨(.ofNat (nat_lit 27246053)),(.ofNat (nat_lit 27249254)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1834397146)),(.ofNat (nat_lit 1834400348)),true⟩,
      ⟨(.ofNat (nat_lit 758543382)),(.ofNat (nat_lit 758546584)),true⟩,
      ⟨(.ofNat (nat_lit 199151298)),(.ofNat (nat_lit 199154499)),true⟩,
      ⟨(.ofNat (nat_lit 322679670)),(.ofNat (nat_lit 322682871)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 20095217592504964576)),(.ofNat (nat_lit 20095217592504964849)),true⟩⟩

theorem first4649 : firstAt [(nat_lit 46490),(nat_lit 46491),(nat_lit 46492),(nat_lit 46493),(nat_lit 46494)]
    [(nat_lit 8862540516771384440068615584055435032890),(nat_lit 8862540516805074297376241876143266665582),(nat_lit 8862541176133250146669761769233486397502),(nat_lit 8862540750941746675144316894427474024793),(nat_lit 8862540568981112807019173902818416413220),(nat_lit 8862540604232138801759832305827027983365),(nat_lit 8862540516753535858123439867056600031007),(nat_lit 8862540516753535858123439867056600031007),(nat_lit 8862548364940347607146216777990926887029),(nat_lit 8862543323057773875007295779294583589136),(nat_lit 8862541141039876860018670544606004258804),(nat_lit 8862541556034444021769772413957190898096)]
    [(nat_lit 7506863814066397409),(nat_lit 7506863814066397409),(nat_lit 7506863814066397409),(nat_lit 7506863814066397409),(nat_lit 7506863814066397409),(nat_lit 7506863814066397409),(nat_lit 15013727628132794818),(nat_lit 15013727628132794818),(nat_lit 5131096959159798780599703),(nat_lit 2090621739486200437936188),(nat_lit 513997047116888919951330),(nat_lit 818067371392391296348749)]
    (nat_lit 7506863814066397409)
    [(nat_lit 63855289210705263440583558858079305105),(nat_lit 63855289210705685025583510455620293750),(nat_lit 63855289217576764197326440670302164634),(nat_lit 63855289213591552024874514924223192954),(nat_lit 63855289211484977359312693179915271000),(nat_lit 63855289211962839351728931765693822865),(nat_lit 63855289210705016769986521956052207908),(nat_lit 63855289210705016769986521956052207908),(nat_lit 63855289296941959853589309502900999017),(nat_lit 63855289245777238347877959416104288499),(nat_lit 63855289220034107440002631358685785362),(nat_lit 63855289225475934782955534602324915907)]
    [(nat_lit 54087533817919196),(nat_lit 54087533817919196),(nat_lit 54087533817919196),(nat_lit 54087533817919196),(nat_lit 54087533817919196),(nat_lit 54087533817919196),(nat_lit 108175067635838392),(nat_lit 108175067635838392),(nat_lit 39889515168122397333),(nat_lit 16704287410751459278),(nat_lit 4571497800577073706),(nat_lit 7191448985080054799)]
    (nat_lit 54087533817919196) = true := by decide +kernel

theorem sums4649 : chunkAt [(nat_lit 46490),(nat_lit 46491),(nat_lit 46492),(nat_lit 46493),(nat_lit 46494),(nat_lit 46495),(nat_lit 46496),(nat_lit 46497),(nat_lit 46498),(nat_lit 46499)] cells4649 = true :=
  chunk_split (I := [(nat_lit 46490),(nat_lit 46491),(nat_lit 46492),(nat_lit 46493),(nat_lit 46494)]) (J := [(nat_lit 46495),(nat_lit 46496),(nat_lit 46497),(nat_lit 46498),(nat_lit 46499)]) first4649 (by decide +kernel)

end Domino.Motif.Bind.Page464

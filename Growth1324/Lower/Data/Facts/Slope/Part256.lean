module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Places 25600 to 25699

Chunks 2560 to 2569 of `mixedCut`. -/
@[expose] public section
namespace Domino.Motif.Bind.Page256
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells2560 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 14397883987)),(.ofNat (nat_lit 14397887188)),true⟩,
      ⟨(.ofNat (nat_lit 35913572492)),(.ofNat (nat_lit 35913575694)),true⟩,
      ⟨(.ofNat (nat_lit 97206178725519)),(.ofNat (nat_lit 97206178728720)),true⟩,
      ⟨(.ofNat (nat_lit 35729493402369)),(.ofNat (nat_lit 35729493405570)),true⟩,
      ⟨(.ofNat (nat_lit 7899272764959)),(.ofNat (nat_lit 7899272768160)),true⟩,
      ⟨(.ofNat (nat_lit 13822522145876)),(.ofNat (nat_lit 13822522149077)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 952555410176811)),(.ofNat (nat_lit 952555410776208)),true⟩,
      ⟨(.ofNat (nat_lit 349652832803898)),(.ofNat (nat_lit 349652833061125)),true⟩,
      ⟨(.ofNat (nat_lit 77472685184627)),(.ofNat (nat_lit 77472685251209)),true⟩,
      ⟨(.ofNat (nat_lit 132448507038655)),(.ofNat (nat_lit 132448507143419)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1627949071)),(.ofNat (nat_lit 1627952272)),true⟩,
      ⟨(.ofNat (nat_lit 3640341516)),(.ofNat (nat_lit 3640344717)),true⟩,
      ⟨(.ofNat (nat_lit 2159466253123)),(.ofNat (nat_lit 2159466256324)),true⟩,
      ⟨(.ofNat (nat_lit 1003988112269)),(.ofNat (nat_lit 1003988115470)),true⟩,
      ⟨(.ofNat (nat_lit 234389758116)),(.ofNat (nat_lit 234389761318)),true⟩,
      ⟨(.ofNat (nat_lit 439808161051)),(.ofNat (nat_lit 439808164252)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 18721531173544)),(.ofNat (nat_lit 18721531186179)),true⟩,
      ⟨(.ofNat (nat_lit 8212996849524)),(.ofNat (nat_lit 8212996856976)),true⟩,
      ⟨(.ofNat (nat_lit 1865313643216)),(.ofNat (nat_lit 1865313647386)),true⟩,
      ⟨(.ofNat (nat_lit 3377073600414)),(.ofNat (nat_lit 3377073605373)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23995303895858546230)),(.ofNat (nat_lit 23995303895858546502)),true⟩⟩

theorem sums2560 : chunkAt [(nat_lit 25600),(nat_lit 25601),(nat_lit 25602),(nat_lit 25603),(nat_lit 25604),(nat_lit 25605),(nat_lit 25606),(nat_lit 25607),(nat_lit 25608),(nat_lit 25609)] cells2560 = true := by decide +kernel

noncomputable def cells2561 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6620323175)),(.ofNat (nat_lit 6620326376)),true⟩,
      ⟨(.ofNat (nat_lit 16457977754)),(.ofNat (nat_lit 16457980956)),true⟩,
      ⟨(.ofNat (nat_lit 51883094066703)),(.ofNat (nat_lit 51883094069904)),true⟩,
      ⟨(.ofNat (nat_lit 18928118439254)),(.ofNat (nat_lit 18928118442455)),true⟩,
      ⟨(.ofNat (nat_lit 4171301050835)),(.ofNat (nat_lit 4171301054036)),true⟩,
      ⟨(.ofNat (nat_lit 7255716155458)),(.ofNat (nat_lit 7255716158659)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 577036412081600)),(.ofNat (nat_lit 577036412473818)),true⟩,
      ⟨(.ofNat (nat_lit 209833391430145)),(.ofNat (nat_lit 209833391593628)),true⟩,
      ⟨(.ofNat (nat_lit 46250191715570)),(.ofNat (nat_lit 46250191757930)),true⟩,
      ⟨(.ofNat (nat_lit 78765385748556)),(.ofNat (nat_lit 78765385814839)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 782208302)),(.ofNat (nat_lit 782211503)),true⟩,
      ⟨(.ofNat (nat_lit 1752820338)),(.ofNat (nat_lit 1752823540)),true⟩,
      ⟨(.ofNat (nat_lit 1564114906060)),(.ofNat (nat_lit 1564114909261)),true⟩,
      ⟨(.ofNat (nat_lit 724408279614)),(.ofNat (nat_lit 724408282815)),true⟩,
      ⟨(.ofNat (nat_lit 168628737392)),(.ofNat (nat_lit 168628740593)),true⟩,
      ⟨(.ofNat (nat_lit 314431826030)),(.ofNat (nat_lit 314431829231)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 15503136606500)),(.ofNat (nat_lit 15503136618699)),true⟩,
      ⟨(.ofNat (nat_lit 6818044776042)),(.ofNat (nat_lit 6818044783293)),true⟩,
      ⟨(.ofNat (nat_lit 1547652705878)),(.ofNat (nat_lit 1547652710000)),true⟩,
      ⟨(.ofNat (nat_lit 2796666663299)),(.ofNat (nat_lit 2796666668168)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 20313232089387203851)),(.ofNat (nat_lit 20313232089387204123)),true⟩⟩

theorem sums2561 : chunkAt [(nat_lit 25610),(nat_lit 25611),(nat_lit 25612),(nat_lit 25613),(nat_lit 25614),(nat_lit 25615),(nat_lit 25616),(nat_lit 25617),(nat_lit 25618),(nat_lit 25619)] cells2561 = true := by decide +kernel

noncomputable def cells2562 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6343388028)),(.ofNat (nat_lit 6343391229)),true⟩,
      ⟨(.ofNat (nat_lit 15472527314)),(.ofNat (nat_lit 15472530515)),true⟩,
      ⟨(.ofNat (nat_lit 22175601160607)),(.ofNat (nat_lit 22175601163808)),true⟩,
      ⟨(.ofNat (nat_lit 8257918107595)),(.ofNat (nat_lit 8257918110796)),true⟩,
      ⟨(.ofNat (nat_lit 1838799221870)),(.ofNat (nat_lit 1838799225071)),true⟩,
      ⟨(.ofNat (nat_lit 3239352568991)),(.ofNat (nat_lit 3239352572192)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 174913910383537)),(.ofNat (nat_lit 174913910485320)),true⟩,
      ⟨(.ofNat (nat_lit 65359539315815)),(.ofNat (nat_lit 65359539363588)),true⟩,
      ⟨(.ofNat (nat_lit 14640084383363)),(.ofNat (nat_lit 14640084398075)),true⟩,
      ⟨(.ofNat (nat_lit 25141746229416)),(.ofNat (nat_lit 25141746250886)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 50911777)),(.ofNat (nat_lit 50914978)),true⟩,
      ⟨(.ofNat (nat_lit 123376887)),(.ofNat (nat_lit 123380088)),true⟩,
      ⟨(.ofNat (nat_lit 85799477602)),(.ofNat (nat_lit 85799480803)),true⟩,
      ⟨(.ofNat (nat_lit 39545155373)),(.ofNat (nat_lit 39545158574)),true⟩,
      ⟨(.ofNat (nat_lit 9319290097)),(.ofNat (nat_lit 9319293298)),true⟩,
      ⟨(.ofNat (nat_lit 17363892844)),(.ofNat (nat_lit 17363896045)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 729561496863)),(.ofNat (nat_lit 729561500357)),true⟩,
      ⟨(.ofNat (nat_lit 318736540864)),(.ofNat (nat_lit 318736544196)),true⟩,
      ⟨(.ofNat (nat_lit 73408152924)),(.ofNat (nat_lit 73408156155)),true⟩,
      ⟨(.ofNat (nat_lit 132101037285)),(.ofNat (nat_lit 132101040541)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21215765483789090787)),(.ofNat (nat_lit 21215765483789091059)),true⟩⟩

theorem sums2562 : chunkAt [(nat_lit 25620),(nat_lit 25621),(nat_lit 25622),(nat_lit 25623),(nat_lit 25624),(nat_lit 25625),(nat_lit 25626),(nat_lit 25627),(nat_lit 25628),(nat_lit 25629)] cells2562 = true := by decide +kernel

noncomputable def cells2563 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6679670064)),(.ofNat (nat_lit 6679673265)),true⟩,
      ⟨(.ofNat (nat_lit 16292210504)),(.ofNat (nat_lit 16292213705)),true⟩,
      ⟨(.ofNat (nat_lit 25321499392321)),(.ofNat (nat_lit 25321499395522)),true⟩,
      ⟨(.ofNat (nat_lit 9421232228748)),(.ofNat (nat_lit 9421232231949)),true⟩,
      ⟨(.ofNat (nat_lit 2099477126394)),(.ofNat (nat_lit 2099477129595)),true⟩,
      ⟨(.ofNat (nat_lit 3686054571445)),(.ofNat (nat_lit 3686054574646)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 199914127058017)),(.ofNat (nat_lit 199914127173348)),true⟩,
      ⟨(.ofNat (nat_lit 74671166874907)),(.ofNat (nat_lit 74671166928835)),true⟩,
      ⟨(.ofNat (nat_lit 16734473371219)),(.ofNat (nat_lit 16734473387530)),true⟩,
      ⟨(.ofNat (nat_lit 28688155364189)),(.ofNat (nat_lit 28688155388175)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 53928691)),(.ofNat (nat_lit 53931892)),true⟩,
      ⟨(.ofNat (nat_lit 133986491)),(.ofNat (nat_lit 133989692)),true⟩,
      ⟨(.ofNat (nat_lit 108402505914)),(.ofNat (nat_lit 108402509115)),true⟩,
      ⟨(.ofNat (nat_lit 49804633770)),(.ofNat (nat_lit 49804636971)),true⟩,
      ⟨(.ofNat (nat_lit 11788736152)),(.ofNat (nat_lit 11788739353)),true⟩,
      ⟨(.ofNat (nat_lit 21700451790)),(.ofNat (nat_lit 21700454991)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 911176353514)),(.ofNat (nat_lit 911176357075)),true⟩,
      ⟨(.ofNat (nat_lit 397188140845)),(.ofNat (nat_lit 397188144207)),true⟩,
      ⟨(.ofNat (nat_lit 91800320319)),(.ofNat (nat_lit 91800323557)),true⟩,
      ⟨(.ofNat (nat_lit 163747742848)),(.ofNat (nat_lit 163747746116)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 19434680470390825111)),(.ofNat (nat_lit 19434680470390825383)),true⟩⟩

theorem sums2563 : chunkAt [(nat_lit 25630),(nat_lit 25631),(nat_lit 25632),(nat_lit 25633),(nat_lit 25634),(nat_lit 25635),(nat_lit 25636),(nat_lit 25637),(nat_lit 25638),(nat_lit 25639)] cells2563 = true := by decide +kernel

noncomputable def cells2564 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9883776819)),(.ofNat (nat_lit 9883780020)),true⟩,
      ⟨(.ofNat (nat_lit 24408648254)),(.ofNat (nat_lit 24408651455)),true⟩,
      ⟨(.ofNat (nat_lit 51623421939976)),(.ofNat (nat_lit 51623421943177)),true⟩,
      ⟨(.ofNat (nat_lit 19038406006495)),(.ofNat (nat_lit 19038406009696)),true⟩,
      ⟨(.ofNat (nat_lit 4222682921698)),(.ofNat (nat_lit 4222682924900)),true⟩,
      ⟨(.ofNat (nat_lit 7386541560717)),(.ofNat (nat_lit 7386541563918)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 471489721578516)),(.ofNat (nat_lit 471489721867298)),true⟩,
      ⟨(.ofNat (nat_lit 173905362807599)),(.ofNat (nat_lit 173905362934607)),true⟩,
      ⟨(.ofNat (nat_lit 38683340496147)),(.ofNat (nat_lit 38683340530579)),true⟩,
      ⟨(.ofNat (nat_lit 66114842461705)),(.ofNat (nat_lit 66114842514756)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 703795123)),(.ofNat (nat_lit 703798324)),true⟩,
      ⟨(.ofNat (nat_lit 1580621809)),(.ofNat (nat_lit 1580625011)),true⟩,
      ⟨(.ofNat (nat_lit 868216937993)),(.ofNat (nat_lit 868216941194)),true⟩,
      ⟨(.ofNat (nat_lit 400254132336)),(.ofNat (nat_lit 400254135537)),true⟩,
      ⟨(.ofNat (nat_lit 94323867480)),(.ofNat (nat_lit 94323870681)),true⟩,
      ⟨(.ofNat (nat_lit 174221744319)),(.ofNat (nat_lit 174221747520)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 7452018018442)),(.ofNat (nat_lit 7452018025316)),true⟩,
      ⟨(.ofNat (nat_lit 3241690565962)),(.ofNat (nat_lit 3241690570803)),true⟩,
      ⟨(.ofNat (nat_lit 742497519079)),(.ofNat (nat_lit 742497522657)),true⟩,
      ⟨(.ofNat (nat_lit 1322092794862)),(.ofNat (nat_lit 1322092798734)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21865856015534342401)),(.ofNat (nat_lit 21865856015534342673)),true⟩⟩

theorem sums2564 : chunkAt [(nat_lit 25640),(nat_lit 25641),(nat_lit 25642),(nat_lit 25643),(nat_lit 25644),(nat_lit 25645),(nat_lit 25646),(nat_lit 25647),(nat_lit 25648),(nat_lit 25649)] cells2564 = true := by decide +kernel

noncomputable def cells2565 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6993765779)),(.ofNat (nat_lit 6993768980)),true⟩,
      ⟨(.ofNat (nat_lit 17076913813)),(.ofNat (nat_lit 17076917014)),true⟩,
      ⟨(.ofNat (nat_lit 29718336164932)),(.ofNat (nat_lit 29718336168133)),true⟩,
      ⟨(.ofNat (nat_lit 11040151532464)),(.ofNat (nat_lit 11040151535665)),true⟩,
      ⟨(.ofNat (nat_lit 2461225214042)),(.ofNat (nat_lit 2461225217243)),true⟩,
      ⟨(.ofNat (nat_lit 4303987540874)),(.ofNat (nat_lit 4303987544075)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 236271341812953)),(.ofNat (nat_lit 236271341948633)),true⟩,
      ⟨(.ofNat (nat_lit 88160684679120)),(.ofNat (nat_lit 88160684742174)),true⟩,
      ⟨(.ofNat (nat_lit 19759630843327)),(.ofNat (nat_lit 19759630861992)),true⟩,
      ⟨(.ofNat (nat_lit 33805737000708)),(.ofNat (nat_lit 33805737028406)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 39964859)),(.ofNat (nat_lit 39968060)),true⟩,
      ⟨(.ofNat (nat_lit 98576363)),(.ofNat (nat_lit 98579564)),true⟩,
      ⟨(.ofNat (nat_lit 98829982732)),(.ofNat (nat_lit 98829985933)),true⟩,
      ⟨(.ofNat (nat_lit 45207976426)),(.ofNat (nat_lit 45207979627)),true⟩,
      ⟨(.ofNat (nat_lit 10716646644)),(.ofNat (nat_lit 10716649845)),true⟩,
      ⟨(.ofNat (nat_lit 19479844683)),(.ofNat (nat_lit 19479847884)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 861167768934)),(.ofNat (nat_lit 861167772486)),true⟩,
      ⟨(.ofNat (nat_lit 374781330973)),(.ofNat (nat_lit 374781334330)),true⟩,
      ⟨(.ofNat (nat_lit 86779852386)),(.ofNat (nat_lit 86779855624)),true⟩,
      ⟨(.ofNat (nat_lit 153429571226)),(.ofNat (nat_lit 153429574491)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21368175389644005379)),(.ofNat (nat_lit 21368175389644005651)),true⟩⟩

theorem sums2565 : chunkAt [(nat_lit 25650),(nat_lit 25651),(nat_lit 25652),(nat_lit 25653),(nat_lit 25654),(nat_lit 25655),(nat_lit 25656),(nat_lit 25657),(nat_lit 25658),(nat_lit 25659)] cells2565 = true := by decide +kernel

noncomputable def cells2566 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10320293646)),(.ofNat (nat_lit 10320296848)),true⟩,
      ⟨(.ofNat (nat_lit 25459892962)),(.ofNat (nat_lit 25459896164)),true⟩,
      ⟨(.ofNat (nat_lit 59943768624097)),(.ofNat (nat_lit 59943768627298)),true⟩,
      ⟨(.ofNat (nat_lit 22087954665616)),(.ofNat (nat_lit 22087954668818)),true⟩,
      ⟨(.ofNat (nat_lit 4905163118640)),(.ofNat (nat_lit 4905163121842)),true⟩,
      ⟨(.ofNat (nat_lit 8541125436879)),(.ofNat (nat_lit 8541125440080)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 544610699879427)),(.ofNat (nat_lit 544610700209874)),true⟩,
      ⟨(.ofNat (nat_lit 200852057865542)),(.ofNat (nat_lit 200852058010888)),true⟩,
      ⟨(.ofNat (nat_lit 44719042127051)),(.ofNat (nat_lit 44719042166172)),true⟩,
      ⟨(.ofNat (nat_lit 76259091980604)),(.ofNat (nat_lit 76259092041042)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 844250351)),(.ofNat (nat_lit 844253552)),true⟩,
      ⟨(.ofNat (nat_lit 1894391004)),(.ofNat (nat_lit 1894394205)),true⟩,
      ⟨(.ofNat (nat_lit 1129007139338)),(.ofNat (nat_lit 1129007142539)),true⟩,
      ⟨(.ofNat (nat_lit 518749506756)),(.ofNat (nat_lit 518749509957)),true⟩,
      ⟨(.ofNat (nat_lit 123032944029)),(.ofNat (nat_lit 123032947230)),true⟩,
      ⟨(.ofNat (nat_lit 224117862831)),(.ofNat (nat_lit 224117866033)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 9595303219758)),(.ofNat (nat_lit 9595303227596)),true⟩,
      ⟨(.ofNat (nat_lit 4164687116233)),(.ofNat (nat_lit 4164687121499)),true⟩,
      ⟨(.ofNat (nat_lit 958927291621)),(.ofNat (nat_lit 958927295299)),true⟩,
      ⟨(.ofNat (nat_lit 1690316252486)),(.ofNat (nat_lit 1690316256530)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 20088844112086737602)),(.ofNat (nat_lit 20088844112086737874)),true⟩⟩

theorem sums2566 : chunkAt [(nat_lit 25660),(nat_lit 25661),(nat_lit 25662),(nat_lit 25663),(nat_lit 25664),(nat_lit 25665),(nat_lit 25666),(nat_lit 25667),(nat_lit 25668),(nat_lit 25669)] cells2566 = true := by decide +kernel

noncomputable def cells2567 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11279328415)),(.ofNat (nat_lit 11279331617)),true⟩,
      ⟨(.ofNat (nat_lit 27909604886)),(.ofNat (nat_lit 27909608087)),true⟩,
      ⟨(.ofNat (nat_lit 61524971517519)),(.ofNat (nat_lit 61524971520720)),true⟩,
      ⟨(.ofNat (nat_lit 22686731246838)),(.ofNat (nat_lit 22686731250039)),true⟩,
      ⟨(.ofNat (nat_lit 5032367071174)),(.ofNat (nat_lit 5032367074376)),true⟩,
      ⟨(.ofNat (nat_lit 8791684339304)),(.ofNat (nat_lit 8791684342505)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 562377415808745)),(.ofNat (nat_lit 562377416153306)),true⟩,
      ⟨(.ofNat (nat_lit 207311728310049)),(.ofNat (nat_lit 207311728461105)),true⟩,
      ⟨(.ofNat (nat_lit 46100942344605)),(.ofNat (nat_lit 46100942385087)),true⟩,
      ⟨(.ofNat (nat_lit 78713773073936)),(.ofNat (nat_lit 78713773136601)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 618082449)),(.ofNat (nat_lit 618085650)),true⟩,
      ⟨(.ofNat (nat_lit 1392952296)),(.ofNat (nat_lit 1392955497)),true⟩,
      ⟨(.ofNat (nat_lit 823503527114)),(.ofNat (nat_lit 823503530315)),true⟩,
      ⟨(.ofNat (nat_lit 378102467051)),(.ofNat (nat_lit 378102470252)),true⟩,
      ⟨(.ofNat (nat_lit 89140767921)),(.ofNat (nat_lit 89140771123)),true⟩,
      ⟨(.ofNat (nat_lit 162976472238)),(.ofNat (nat_lit 162976475439)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 7069424537821)),(.ofNat (nat_lit 7069424544494)),true⟩,
      ⟨(.ofNat (nat_lit 3065124336779)),(.ofNat (nat_lit 3065124341524)),true⟩,
      ⟨(.ofNat (nat_lit 701837936947)),(.ofNat (nat_lit 701837940502)),true⟩,
      ⟨(.ofNat (nat_lit 1239522799432)),(.ofNat (nat_lit 1239522803259)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23170679777892373542)),(.ofNat (nat_lit 23170679777892373814)),true⟩⟩

theorem sums2567 : chunkAt [(nat_lit 25670),(nat_lit 25671),(nat_lit 25672),(nat_lit 25673),(nat_lit 25674),(nat_lit 25675),(nat_lit 25676),(nat_lit 25677),(nat_lit 25678),(nat_lit 25679)] cells2567 = true := by decide +kernel

noncomputable def cells2568 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12754735472)),(.ofNat (nat_lit 12754738674)),true⟩,
      ⟨(.ofNat (nat_lit 31894802538)),(.ofNat (nat_lit 31894805739)),true⟩,
      ⟨(.ofNat (nat_lit 101625838199950)),(.ofNat (nat_lit 101625838203152)),true⟩,
      ⟨(.ofNat (nat_lit 37144916058316)),(.ofNat (nat_lit 37144916061517)),true⟩,
      ⟨(.ofNat (nat_lit 8206669141926)),(.ofNat (nat_lit 8206669145127)),true⟩,
      ⟨(.ofNat (nat_lit 14242771113853)),(.ofNat (nat_lit 14242771117054)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1068659645721757)),(.ofNat (nat_lit 1068659646423432)),true⟩,
      ⟨(.ofNat (nat_lit 389714470468476)),(.ofNat (nat_lit 389714470763284)),true⟩,
      ⟨(.ofNat (nat_lit 86128232642933)),(.ofNat (nat_lit 86128232718035)),true⟩,
      ⟨(.ofNat (nat_lit 146469509469919)),(.ofNat (nat_lit 146469509588451)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1867144389)),(.ofNat (nat_lit 1867147590)),true⟩,
      ⟨(.ofNat (nat_lit 4180638563)),(.ofNat (nat_lit 4180641764)),true⟩,
      ⟨(.ofNat (nat_lit 3062965747143)),(.ofNat (nat_lit 3062965750344)),true⟩,
      ⟨(.ofNat (nat_lit 1401866213578)),(.ofNat (nat_lit 1401866216779)),true⟩,
      ⟨(.ofNat (nat_lit 329928914156)),(.ofNat (nat_lit 329928917357)),true⟩,
      ⟨(.ofNat (nat_lit 598396300134)),(.ofNat (nat_lit 598396303335)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 28174578054348)),(.ofNat (nat_lit 28174578072881)),true⟩,
      ⟨(.ofNat (nat_lit 12211536919671)),(.ofNat (nat_lit 12211536929674)),true⟩,
      ⟨(.ofNat (nat_lit 2791322445632)),(.ofNat (nat_lit 2791322450390)),true⟩,
      ⟨(.ofNat (nat_lit 4905773191507)),(.ofNat (nat_lit 4905773197446)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 22949033847185548958)),(.ofNat (nat_lit 22949033847185549230)),true⟩⟩

theorem sums2568 : chunkAt [(nat_lit 25680),(nat_lit 25681),(nat_lit 25682),(nat_lit 25683),(nat_lit 25684),(nat_lit 25685),(nat_lit 25686),(nat_lit 25687),(nat_lit 25688),(nat_lit 25689)] cells2568 = true := by decide +kernel

noncomputable def cells2569 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9151808071)),(.ofNat (nat_lit 9151811272)),true⟩,
      ⟨(.ofNat (nat_lit 22636024149)),(.ofNat (nat_lit 22636027351)),true⟩,
      ⟨(.ofNat (nat_lit 50831339791335)),(.ofNat (nat_lit 50831339794536)),true⟩,
      ⟨(.ofNat (nat_lit 18757532681085)),(.ofNat (nat_lit 18757532684287)),true⟩,
      ⟨(.ofNat (nat_lit 4164017201081)),(.ofNat (nat_lit 4164017204282)),true⟩,
      ⟨(.ofNat (nat_lit 7260451428996)),(.ofNat (nat_lit 7260451432197)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 457099392251012)),(.ofNat (nat_lit 457099392529991)),true⟩,
      ⟨(.ofNat (nat_lit 168682910657952)),(.ofNat (nat_lit 168682910781012)),true⟩,
      ⟨(.ofNat (nat_lit 37539670585680)),(.ofNat (nat_lit 37539670619164)),true⟩,
      ⟨(.ofNat (nat_lit 64034724282141)),(.ofNat (nat_lit 64034724333579)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 721999420)),(.ofNat (nat_lit 722002621)),true⟩,
      ⟨(.ofNat (nat_lit 1629980695)),(.ofNat (nat_lit 1629983896)),true⟩,
      ⟨(.ofNat (nat_lit 996095766233)),(.ofNat (nat_lit 996095769435)),true⟩,
      ⟨(.ofNat (nat_lit 454770935204)),(.ofNat (nat_lit 454770938405)),true⟩,
      ⟨(.ofNat (nat_lit 107400424156)),(.ofNat (nat_lit 107400427357)),true⟩,
      ⟨(.ofNat (nat_lit 193833461694)),(.ofNat (nat_lit 193833464895)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 8426037157590)),(.ofNat (nat_lit 8426037164877)),true⟩,
      ⟨(.ofNat (nat_lit 3634238851182)),(.ofNat (nat_lit 3634238856190)),true⟩,
      ⟨(.ofNat (nat_lit 832427937218)),(.ofNat (nat_lit 832427940834)),true⟩,
      ⟨(.ofNat (nat_lit 1454656462213)),(.ofNat (nat_lit 1454656466140)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 20402910070509572116)),(.ofNat (nat_lit 20402910070509572389)),true⟩⟩

theorem sums2569 : chunkAt [(nat_lit 25690),(nat_lit 25691),(nat_lit 25692),(nat_lit 25693),(nat_lit 25694),(nat_lit 25695),(nat_lit 25696),(nat_lit 25697),(nat_lit 25698),(nat_lit 25699)] cells2569 = true := by decide +kernel

end Domino.Motif.Bind.Page256

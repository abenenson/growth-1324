module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Places 400 to 499

Chunks 40 to 49 of `mixedCut`. -/
@[expose] public section
namespace Domino.Motif.Bind.Page004
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells40 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 32626009384832)),(.ofNat (nat_lit 32626009388034)),true⟩,
      ⟨(.ofNat (nat_lit 54169400621502)),(.ofNat (nat_lit 54169400624704)),true⟩,
      ⟨(.ofNat (nat_lit 10360304234748842)),(.ofNat (nat_lit 10360304234752044)),true⟩,
      ⟨(.ofNat (nat_lit 3939574566783995)),(.ofNat (nat_lit 3939574566787197)),true⟩,
      ⟨(.ofNat (nat_lit 878137572743878)),(.ofNat (nat_lit 878137572747080)),true⟩,
      ⟨(.ofNat (nat_lit 1581037782608458)),(.ofNat (nat_lit 1581037782611659)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 57231826857629946)),(.ofNat (nat_lit 57231826891328004)),true⟩,
      ⟨(.ofNat (nat_lit 22042943143051855)),(.ofNat (nat_lit 22042943159355330)),true⟩,
      ⟨(.ofNat (nat_lit 4973255786502446)),(.ofNat (nat_lit 4973255790840986)),true⟩,
      ⟨(.ofNat (nat_lit 8682905655495044)),(.ofNat (nat_lit 8682905662397216)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8417473225120)),(.ofNat (nat_lit 8417473228321)),true⟩,
      ⟨(.ofNat (nat_lit 12774830397953)),(.ofNat (nat_lit 12774830401154)),true⟩,
      ⟨(.ofNat (nat_lit 661760785840891)),(.ofNat (nat_lit 661760785844092)),true⟩,
      ⟨(.ofNat (nat_lit 318360543288470)),(.ofNat (nat_lit 318360543291671)),true⟩,
      ⟨(.ofNat (nat_lit 70810006608502)),(.ofNat (nat_lit 70810006611704)),true⟩,
      ⟨(.ofNat (nat_lit 144362464153207)),(.ofNat (nat_lit 144362464156408)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 3761211229762346)),(.ofNat (nat_lit 3761211231216291)),true⟩,
      ⟨(.ofNat (nat_lit 1648791089609829)),(.ofNat (nat_lit 1648791090287325)),true⟩,
      ⟨(.ofNat (nat_lit 350094845088693)),(.ofNat (nat_lit 350094845240427)),true⟩,
      ⟨(.ofNat (nat_lit 677546196265915)),(.ofNat (nat_lit 677546196562301)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 62037842692163191106)),(.ofNat (nat_lit 62037842692163191378)),true⟩⟩

theorem sums40 : chunkAt [(nat_lit 400),(nat_lit 401),(nat_lit 402),(nat_lit 403),(nat_lit 404),(nat_lit 405),(nat_lit 406),(nat_lit 407),(nat_lit 408),(nat_lit 409)] cells40 = true := by decide +kernel

noncomputable def cells41 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 27004424745845)),(.ofNat (nat_lit 27004424749047)),true⟩,
      ⟨(.ofNat (nat_lit 43647120047162)),(.ofNat (nat_lit 43647120050364)),true⟩,
      ⟨(.ofNat (nat_lit 6070780535553265)),(.ofNat (nat_lit 6070780535556466)),true⟩,
      ⟨(.ofNat (nat_lit 2255333740301649)),(.ofNat (nat_lit 2255333740304850)),true⟩,
      ⟨(.ofNat (nat_lit 527032702749140)),(.ofNat (nat_lit 527032702752341)),true⟩,
      ⟨(.ofNat (nat_lit 894072366573960)),(.ofNat (nat_lit 894072366577162)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 24211509938300380)),(.ofNat (nat_lit 24211509951624786)),true⟩,
      ⟨(.ofNat (nat_lit 9332687270732997)),(.ofNat (nat_lit 9332687277788389)),true⟩,
      ⟨(.ofNat (nat_lit 2235736354088710)),(.ofNat (nat_lit 2235736356089496)),true⟩,
      ⟨(.ofNat (nat_lit 3701190027703297)),(.ofNat (nat_lit 3701190030792530)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1075412869549)),(.ofNat (nat_lit 1075412872750)),true⟩,
      ⟨(.ofNat (nat_lit 1630102748999)),(.ofNat (nat_lit 1630102752200)),true⟩,
      ⟨(.ofNat (nat_lit 74093304076650)),(.ofNat (nat_lit 74093304079851)),true⟩,
      ⟨(.ofNat (nat_lit 32906966568031)),(.ofNat (nat_lit 32906966571232)),true⟩,
      ⟨(.ofNat (nat_lit 8573946605849)),(.ofNat (nat_lit 8573946609051)),true⟩,
      ⟨(.ofNat (nat_lit 14954965252183)),(.ofNat (nat_lit 14954965255384)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 364816957405280)),(.ofNat (nat_lit 364816957525048)),true⟩,
      ⟨(.ofNat (nat_lit 147470369024333)),(.ofNat (nat_lit 147470369079441)),true⟩,
      ⟨(.ofNat (nat_lit 37031893915284)),(.ofNat (nat_lit 37031893932374)),true⟩,
      ⟨(.ofNat (nat_lit 60762773076279)),(.ofNat (nat_lit 60762773103646)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 70367863694798680294)),(.ofNat (nat_lit 70367863694798680566)),true⟩⟩

theorem sums41 : chunkAt [(nat_lit 410),(nat_lit 411),(nat_lit 412),(nat_lit 413),(nat_lit 414),(nat_lit 415),(nat_lit 416),(nat_lit 417),(nat_lit 418),(nat_lit 419)] cells41 = true := by decide +kernel

noncomputable def cells42 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 45535006409832)),(.ofNat (nat_lit 45535006413034)),true⟩,
      ⟨(.ofNat (nat_lit 74104461312502)),(.ofNat (nat_lit 74104461315704)),true⟩,
      ⟨(.ofNat (nat_lit 12928064611407276)),(.ofNat (nat_lit 12928064611410478)),true⟩,
      ⟨(.ofNat (nat_lit 4764365955489529)),(.ofNat (nat_lit 4764365955492731)),true⟩,
      ⟨(.ofNat (nat_lit 1117376378100900)),(.ofNat (nat_lit 1117376378104102)),true⟩,
      ⟨(.ofNat (nat_lit 1858494163704629)),(.ofNat (nat_lit 1858494163707831)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 56632294965083480)),(.ofNat (nat_lit 56632294996373528)),true⟩,
      ⟨(.ofNat (nat_lit 21580655018246488)),(.ofNat (nat_lit 21580655034322152)),true⟩,
      ⟨(.ofNat (nat_lit 5148289117218495)),(.ofNat (nat_lit 5148289121721811)),true⟩,
      ⟨(.ofNat (nat_lit 8421558463160701)),(.ofNat (nat_lit 8421558470091546)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3426071054936)),(.ofNat (nat_lit 3426071058137)),true⟩,
      ⟨(.ofNat (nat_lit 5195354539202)),(.ofNat (nat_lit 5195354542403)),true⟩,
      ⟨(.ofNat (nat_lit 263236491255030)),(.ofNat (nat_lit 263236491258231)),true⟩,
      ⟨(.ofNat (nat_lit 118734060004028)),(.ofNat (nat_lit 118734060007229)),true⟩,
      ⟨(.ofNat (nat_lit 30363177010403)),(.ofNat (nat_lit 30363177013605)),true⟩,
      ⟨(.ofNat (nat_lit 53399795145865)),(.ofNat (nat_lit 53399795149066)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1387481589313345)),(.ofNat (nat_lit 1387481589797709)),true⟩,
      ⟨(.ofNat (nat_lit 571633223673833)),(.ofNat (nat_lit 571633223892073)),true⟩,
      ⟨(.ofNat (nat_lit 140515653156785)),(.ofNat (nat_lit 140515653215671)),true⟩,
      ⟨(.ofNat (nat_lit 233437290026601)),(.ofNat (nat_lit 233437290126139)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 83489491984393844313)),(.ofNat (nat_lit 83489491984393844585)),true⟩⟩

theorem sums42 : chunkAt [(nat_lit 420),(nat_lit 421),(nat_lit 422),(nat_lit 423),(nat_lit 424),(nat_lit 425),(nat_lit 426),(nat_lit 427),(nat_lit 428),(nat_lit 429)] cells42 = true := by decide +kernel

noncomputable def cells43 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 40199829119006)),(.ofNat (nat_lit 40199829122207)),true⟩,
      ⟨(.ofNat (nat_lit 67425996544003)),(.ofNat (nat_lit 67425996547205)),true⟩,
      ⟨(.ofNat (nat_lit 15585034923026312)),(.ofNat (nat_lit 15585034923029513)),true⟩,
      ⟨(.ofNat (nat_lit 5858125682807666)),(.ofNat (nat_lit 5858125682810868)),true⟩,
      ⟨(.ofNat (nat_lit 1328502880112804)),(.ofNat (nat_lit 1328502880116005)),true⟩,
      ⟨(.ofNat (nat_lit 2316097232140786)),(.ofNat (nat_lit 2316097232143987)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 91979051869726878)),(.ofNat (nat_lit 91979051924037879)),true⟩,
      ⟨(.ofNat (nat_lit 34944985119420907)),(.ofNat (nat_lit 34944985145218272)),true⟩,
      ⟨(.ofNat (nat_lit 7992703520868926)),(.ofNat (nat_lit 7992703527738604)),true⟩,
      ⟨(.ofNat (nat_lit 13565190788539792)),(.ofNat (nat_lit 13565190799344451)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 11244323795325)),(.ofNat (nat_lit 11244323798526)),true⟩,
      ⟨(.ofNat (nat_lit 17067857204360)),(.ofNat (nat_lit 17067857207561)),true⟩,
      ⟨(.ofNat (nat_lit 937394772351005)),(.ofNat (nat_lit 937394772354206)),true⟩,
      ⟨(.ofNat (nat_lit 434111436069439)),(.ofNat (nat_lit 434111436072640)),true⟩,
      ⟨(.ofNat (nat_lit 104799174170988)),(.ofNat (nat_lit 104799174174189)),true⟩,
      ⟨(.ofNat (nat_lit 192234732128896)),(.ofNat (nat_lit 192234732132098)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 5292249596881261)),(.ofNat (nat_lit 5292249598894480)),true⟩,
      ⟨(.ofNat (nat_lit 2233041304493182)),(.ofNat (nat_lit 2233041305397075)),true⟩,
      ⟨(.ofNat (nat_lit 517364223388331)),(.ofNat (nat_lit 517364223608432)),true⟩,
      ⟨(.ofNat (nat_lit 893875743156184)),(.ofNat (nat_lit 893875743543029)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 62242374492177828700)),(.ofNat (nat_lit 62242374492177828972)),true⟩⟩

theorem sums43 : chunkAt [(nat_lit 430),(nat_lit 431),(nat_lit 432),(nat_lit 433),(nat_lit 434),(nat_lit 435),(nat_lit 436),(nat_lit 437),(nat_lit 438),(nat_lit 439)] cells43 = true := by decide +kernel

noncomputable def cells44 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 24128532143451)),(.ofNat (nat_lit 24128532146653)),true⟩,
      ⟨(.ofNat (nat_lit 41022467754905)),(.ofNat (nat_lit 41022467758106)),true⟩,
      ⟨(.ofNat (nat_lit 9962140208436243)),(.ofNat (nat_lit 9962140208439445)),true⟩,
      ⟨(.ofNat (nat_lit 3798573418409719)),(.ofNat (nat_lit 3798573418412920)),true⟩,
      ⟨(.ofNat (nat_lit 823747382507807)),(.ofNat (nat_lit 823747382511008)),true⟩,
      ⟨(.ofNat (nat_lit 1513418595195072)),(.ofNat (nat_lit 1513418595198274)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 62206304695618956)),(.ofNat (nat_lit 62206304734169391)),true⟩,
      ⟨(.ofNat (nat_lit 23810080432535635)),(.ofNat (nat_lit 23810080450568269)),true⟩,
      ⟨(.ofNat (nat_lit 5231523842102018)),(.ofNat (nat_lit 5231523846769937)),true⟩,
      ⟨(.ofNat (nat_lit 9260937839790945)),(.ofNat (nat_lit 9260937847284188)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13242470407164)),(.ofNat (nat_lit 13242470410365)),true⟩,
      ⟨(.ofNat (nat_lit 20103065363992)),(.ofNat (nat_lit 20103065367193)),true⟩,
      ⟨(.ofNat (nat_lit 1108841990478593)),(.ofNat (nat_lit 1108841990481794)),true⟩,
      ⟨(.ofNat (nat_lit 526034790128450)),(.ofNat (nat_lit 526034790131651)),true⟩,
      ⟨(.ofNat (nat_lit 112095526187574)),(.ofNat (nat_lit 112095526190775)),true⟩,
      ⟨(.ofNat (nat_lit 229443325847155)),(.ofNat (nat_lit 229443325850356)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 6316483523727629)),(.ofNat (nat_lit 6316483526775589)),true⟩,
      ⟨(.ofNat (nat_lit 2715303312782848)),(.ofNat (nat_lit 2715303314140010)),true⟩,
      ⟨(.ofNat (nat_lit 543698823630444)),(.ofNat (nat_lit 543698823913205)),true⟩,
      ⟨(.ofNat (nat_lit 1063011556601507)),(.ofNat (nat_lit 1063011557155215)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 40102780091800073144)),(.ofNat (nat_lit 40102780091800073416)),true⟩⟩

theorem sums44 : chunkAt [(nat_lit 440),(nat_lit 441),(nat_lit 442),(nat_lit 443),(nat_lit 444),(nat_lit 445),(nat_lit 446),(nat_lit 447),(nat_lit 448),(nat_lit 449)] cells44 = true := by decide +kernel

noncomputable def cells45 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16551236345681)),(.ofNat (nat_lit 16551236348883)),true⟩,
      ⟨(.ofNat (nat_lit 28437779086432)),(.ofNat (nat_lit 28437779089634)),true⟩,
      ⟨(.ofNat (nat_lit 8925574136702384)),(.ofNat (nat_lit 8925574136705586)),true⟩,
      ⟨(.ofNat (nat_lit 3362386101191312)),(.ofNat (nat_lit 3362386101194513)),true⟩,
      ⟨(.ofNat (nat_lit 726413908646682)),(.ofNat (nat_lit 726413908649883)),true⟩,
      ⟨(.ofNat (nat_lit 1321535430749938)),(.ofNat (nat_lit 1321535430753139)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 64979665608321680)),(.ofNat (nat_lit 64979665651075622)),true⟩,
      ⟨(.ofNat (nat_lit 24446139903372185)),(.ofNat (nat_lit 24446139922463937)),true⟩,
      ⟨(.ofNat (nat_lit 5337202375448254)),(.ofNat (nat_lit 5337202380267454)),true⟩,
      ⟨(.ofNat (nat_lit 9363234625503741)),(.ofNat (nat_lit 9363234633269636)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10449100205213)),(.ofNat (nat_lit 10449100208415)),true⟩,
      ⟨(.ofNat (nat_lit 15867652719090)),(.ofNat (nat_lit 15867652722291)),true⟩,
      ⟨(.ofNat (nat_lit 1051897157927226)),(.ofNat (nat_lit 1051897157930427)),true⟩,
      ⟨(.ofNat (nat_lit 484731300777752)),(.ofNat (nat_lit 484731300780954)),true⟩,
      ⟨(.ofNat (nat_lit 101977477141834)),(.ofNat (nat_lit 101977477145035)),true⟩,
      ⟨(.ofNat (nat_lit 204232252811272)),(.ofNat (nat_lit 204232252814473)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 6664194028693886)),(.ofNat (nat_lit 6664194032536498)),true⟩,
      ⟨(.ofNat (nat_lit 2799713900365480)),(.ofNat (nat_lit 2799713902015905)),true⟩,
      ⟨(.ofNat (nat_lit 550685255546557)),(.ofNat (nat_lit 550685255879444)),true⟩,
      ⟨(.ofNat (nat_lit 1057127940889113)),(.ofNat (nat_lit 1057127941528624)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 30416235478395624426)),(.ofNat (nat_lit 30416235478395624698)),true⟩⟩

theorem sums45 : chunkAt [(nat_lit 450),(nat_lit 451),(nat_lit 452),(nat_lit 453),(nat_lit 454),(nat_lit 455),(nat_lit 456),(nat_lit 457),(nat_lit 458),(nat_lit 459)] cells45 = true := by decide +kernel

noncomputable def cells46 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12645893902784)),(.ofNat (nat_lit 12645893905985)),true⟩,
      ⟨(.ofNat (nat_lit 21475820251783)),(.ofNat (nat_lit 21475820254985)),true⟩,
      ⟨(.ofNat (nat_lit 4828046191708761)),(.ofNat (nat_lit 4828046191711962)),true⟩,
      ⟨(.ofNat (nat_lit 1832885065428575)),(.ofNat (nat_lit 1832885065431776)),true⟩,
      ⟨(.ofNat (nat_lit 391261893288845)),(.ofNat (nat_lit 391261893292047)),true⟩,
      ⟨(.ofNat (nat_lit 729246290286716)),(.ofNat (nat_lit 729246290289918)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 28020215571561640)),(.ofNat (nat_lit 28020215589227274)),true⟩,
      ⟨(.ofNat (nat_lit 10745594336601249)),(.ofNat (nat_lit 10745594344972443)),true⟩,
      ⟨(.ofNat (nat_lit 2331788584869738)),(.ofNat (nat_lit 2331788587039151)),true⟩,
      ⟨(.ofNat (nat_lit 4192352885566036)),(.ofNat (nat_lit 4192352889067322)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8157187708433)),(.ofNat (nat_lit 8157187711634)),true⟩,
      ⟨(.ofNat (nat_lit 12377787208518)),(.ofNat (nat_lit 12377787211719)),true⟩,
      ⟨(.ofNat (nat_lit 617382340676025)),(.ofNat (nat_lit 617382340679226)),true⟩,
      ⟨(.ofNat (nat_lit 286393217743671)),(.ofNat (nat_lit 286393217746872)),true⟩,
      ⟨(.ofNat (nat_lit 57949639953663)),(.ofNat (nat_lit 57949639956865)),true⟩,
      ⟨(.ofNat (nat_lit 125650259240869)),(.ofNat (nat_lit 125650259244070)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 3339129801479726)),(.ofNat (nat_lit 3339129803477545)),true⟩,
      ⟨(.ofNat (nat_lit 1392032457182872)),(.ofNat (nat_lit 1392032458030680)),true⟩,
      ⟨(.ofNat (nat_lit 259693539599804)),(.ofNat (nat_lit 259693539766513)),true⟩,
      ⟨(.ofNat (nat_lit 544966861699258)),(.ofNat (nat_lit 544966862048845)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 28143990523934364717)),(.ofNat (nat_lit 28143990523934364989)),true⟩⟩

theorem sums46 : chunkAt [(nat_lit 460),(nat_lit 461),(nat_lit 462),(nat_lit 463),(nat_lit 464),(nat_lit 465),(nat_lit 466),(nat_lit 467),(nat_lit 468),(nat_lit 469)] cells46 = true := by decide +kernel

noncomputable def cells47 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18302036663024)),(.ofNat (nat_lit 18302036666226)),true⟩,
      ⟨(.ofNat (nat_lit 31701187149297)),(.ofNat (nat_lit 31701187152499)),true⟩,
      ⟨(.ofNat (nat_lit 10395160172781367)),(.ofNat (nat_lit 10395160172784568)),true⟩,
      ⟨(.ofNat (nat_lit 3904300620023420)),(.ofNat (nat_lit 3904300620026622)),true⟩,
      ⟨(.ofNat (nat_lit 836652230006196)),(.ofNat (nat_lit 836652230009398)),true⟩,
      ⟨(.ofNat (nat_lit 1530099254352337)),(.ofNat (nat_lit 1530099254355539)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 72658237734347966)),(.ofNat (nat_lit 72658237782163130)),true⟩,
      ⟨(.ofNat (nat_lit 27344430875338635)),(.ofNat (nat_lit 27344430896854335)),true⟩,
      ⟨(.ofNat (nat_lit 5924360661515114)),(.ofNat (nat_lit 5924360666945163)),true⟩,
      ⟨(.ofNat (nat_lit 10477264703133723)),(.ofNat (nat_lit 10477264711902507)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14317764647236)),(.ofNat (nat_lit 14317764650438)),true⟩,
      ⟨(.ofNat (nat_lit 21743879619976)),(.ofNat (nat_lit 21743879623178)),true⟩,
      ⟨(.ofNat (nat_lit 1480084185786532)),(.ofNat (nat_lit 1480084185789733)),true⟩,
      ⟨(.ofNat (nat_lit 662860096083566)),(.ofNat (nat_lit 662860096086767)),true⟩,
      ⟨(.ofNat (nat_lit 135059283762721)),(.ofNat (nat_lit 135059283765923)),true⟩,
      ⟨(.ofNat (nat_lit 275513158978568)),(.ofNat (nat_lit 275513158981769)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 9080610233584359)),(.ofNat (nat_lit 9080610239815657)),true⟩,
      ⟨(.ofNat (nat_lit 3678765807342546)),(.ofNat (nat_lit 3678765809868023)),true⟩,
      ⟨(.ofNat (nat_lit 682519923078275)),(.ofNat (nat_lit 682519923554239)),true⟩,
      ⟨(.ofNat (nat_lit 1364161827557925)),(.ofNat (nat_lit 1364161828506324)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27724157895998368725)),(.ofNat (nat_lit 27724157895998368997)),true⟩⟩

theorem sums47 : chunkAt [(nat_lit 470),(nat_lit 471),(nat_lit 472),(nat_lit 473),(nat_lit 474),(nat_lit 475),(nat_lit 476),(nat_lit 477),(nat_lit 478),(nat_lit 479)] cells47 = true := by decide +kernel

noncomputable def cells48 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18509927832613)),(.ofNat (nat_lit 18509927835814)),true⟩,
      ⟨(.ofNat (nat_lit 32212936597794)),(.ofNat (nat_lit 32212936600996)),true⟩,
      ⟨(.ofNat (nat_lit 11084740207788475)),(.ofNat (nat_lit 11084740207791676)),true⟩,
      ⟨(.ofNat (nat_lit 4144612259007581)),(.ofNat (nat_lit 4144612259010783)),true⟩,
      ⟨(.ofNat (nat_lit 889347863238171)),(.ofNat (nat_lit 889347863241372)),true⟩,
      ⟨(.ofNat (nat_lit 1612442382964303)),(.ofNat (nat_lit 1612442382967504)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 77232382066438666)),(.ofNat (nat_lit 77232382117404813)),true⟩,
      ⟨(.ofNat (nat_lit 28950751511164855)),(.ofNat (nat_lit 28950751534006665)),true⟩,
      ⟨(.ofNat (nat_lit 6271903283036427)),(.ofNat (nat_lit 6271903288801058)),true⟩,
      ⟨(.ofNat (nat_lit 11025632522511190)),(.ofNat (nat_lit 11025632531774122)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16261806603878)),(.ofNat (nat_lit 16261806607080)),true⟩,
      ⟨(.ofNat (nat_lit 24694043143898)),(.ofNat (nat_lit 24694043147100)),true⟩,
      ⟨(.ofNat (nat_lit 1762234708849418)),(.ofNat (nat_lit 1762234708852619)),true⟩,
      ⟨(.ofNat (nat_lit 759302723895146)),(.ofNat (nat_lit 759302723898348)),true⟩,
      ⟨(.ofNat (nat_lit 158277681004122)),(.ofNat (nat_lit 158277681007323)),true⟩,
      ⟨(.ofNat (nat_lit 304219329985273)),(.ofNat (nat_lit 304219329988474)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 10609583153592697)),(.ofNat (nat_lit 10609583160847281)),true⟩,
      ⟨(.ofNat (nat_lit 4125896948854735)),(.ofNat (nat_lit 4125896951656402)),true⟩,
      ⟨(.ofNat (nat_lit 772501833932370)),(.ofNat (nat_lit 772501834459594)),true⟩,
      ⟨(.ofNat (nat_lit 1462946151867228)),(.ofNat (nat_lit 1462946152865773)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27161451842492511275)),(.ofNat (nat_lit 27161451842492511548)),true⟩⟩

theorem sums48 : chunkAt [(nat_lit 480),(nat_lit 481),(nat_lit 482),(nat_lit 483),(nat_lit 484),(nat_lit 485),(nat_lit 486),(nat_lit 487),(nat_lit 488),(nat_lit 489)] cells48 = true := by decide +kernel

noncomputable def cells49 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17712218154122)),(.ofNat (nat_lit 17712218157324)),true⟩,
      ⟨(.ofNat (nat_lit 31268644650421)),(.ofNat (nat_lit 31268644653623)),true⟩,
      ⟨(.ofNat (nat_lit 15514841215749730)),(.ofNat (nat_lit 15514841215752932)),true⟩,
      ⟨(.ofNat (nat_lit 5733253316999926)),(.ofNat (nat_lit 5733253317003128)),true⟩,
      ⟨(.ofNat (nat_lit 1233273503785653)),(.ofNat (nat_lit 1233273503788855)),true⟩,
      ⟨(.ofNat (nat_lit 2204974150358376)),(.ofNat (nat_lit 2204974150361577)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 131725636229639725)),(.ofNat (nat_lit 131725636322275049)),true⟩,
      ⟨(.ofNat (nat_lit 48544889571064178)),(.ofNat (nat_lit 48544889610550106)),true⟩,
      ⟨(.ofNat (nat_lit 10498044594382351)),(.ofNat (nat_lit 10498044604073140)),true⟩,
      ⟨(.ofNat (nat_lit 18240550568407584)),(.ofNat (nat_lit 18240550584058413)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 14729640310708)),(.ofNat (nat_lit 14729640313910)),true⟩,
      ⟨(.ofNat (nat_lit 22385893852090)),(.ofNat (nat_lit 22385893855292)),true⟩,
      ⟨(.ofNat (nat_lit 2308048993765955)),(.ofNat (nat_lit 2308048993769156)),true⟩,
      ⟨(.ofNat (nat_lit 958001319327855)),(.ofNat (nat_lit 958001319331056)),true⟩,
      ⟨(.ofNat (nat_lit 198178758883510)),(.ofNat (nat_lit 198178758886712)),true⟩,
      ⟨(.ofNat (nat_lit 365132217597730)),(.ofNat (nat_lit 365132217600932)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 16515419316025666)),(.ofNat (nat_lit 16515419329569040)),true⟩,
      ⟨(.ofNat (nat_lit 6254408706704274)),(.ofNat (nat_lit 6254408711773745)),true⟩,
      ⟨(.ofNat (nat_lit 1153032933154840)),(.ofNat (nat_lit 1153032934072860)),true⟩,
      ⟨(.ofNat (nat_lit 2119259408002203)),(.ofNat (nat_lit 2119259409696438)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 26141219519263183579)),(.ofNat (nat_lit 26141219519263183851)),true⟩⟩

theorem sums49 : chunkAt [(nat_lit 490),(nat_lit 491),(nat_lit 492),(nat_lit 493),(nat_lit 494),(nat_lit 495),(nat_lit 496),(nat_lit 497),(nat_lit 498),(nat_lit 499)] cells49 = true := by decide +kernel

end Domino.Motif.Bind.Page004

module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Places 300 to 399

Chunks 30 to 39 of `mixedCut`. -/
@[expose] public section
namespace Domino.Motif.Bind.Page003
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells30 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 22494549472096)),(.ofNat (nat_lit 22494549475298)),true⟩,
      ⟨(.ofNat (nat_lit 36667653998352)),(.ofNat (nat_lit 36667654001553)),true⟩,
      ⟨(.ofNat (nat_lit 4654087561452028)),(.ofNat (nat_lit 4654087561455229)),true⟩,
      ⟨(.ofNat (nat_lit 1816824222889936)),(.ofNat (nat_lit 1816824222893137)),true⟩,
      ⟨(.ofNat (nat_lit 399249464169262)),(.ofNat (nat_lit 399249464172464)),true⟩,
      ⟨(.ofNat (nat_lit 750177339336205)),(.ofNat (nat_lit 750177339339406)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 21224679223151451)),(.ofNat (nat_lit 21224679235098298)),true⟩,
      ⟨(.ofNat (nat_lit 8456300469955394)),(.ofNat (nat_lit 8456300476132892)),true⟩,
      ⟨(.ofNat (nat_lit 1908038187553421)),(.ofNat (nat_lit 1908038189240369)),true⟩,
      ⟨(.ofNat (nat_lit 3435921099682575)),(.ofNat (nat_lit 3435921102384409)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4009254321776)),(.ofNat (nat_lit 4009254324977)),true⟩,
      ⟨(.ofNat (nat_lit 6077844999930)),(.ofNat (nat_lit 6077845003131)),true⟩,
      ⟨(.ofNat (nat_lit 253258620261250)),(.ofNat (nat_lit 253258620264451)),true⟩,
      ⟨(.ofNat (nat_lit 124128194534434)),(.ofNat (nat_lit 124128194537635)),true⟩,
      ⟨(.ofNat (nat_lit 28037018075798)),(.ofNat (nat_lit 28037018078999)),true⟩,
      ⟨(.ofNat (nat_lit 58424974928672)),(.ofNat (nat_lit 58424974931873)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1313153585901053)),(.ofNat (nat_lit 1313153586355792)),true⟩,
      ⟨(.ofNat (nat_lit 583059269242879)),(.ofNat (nat_lit 583059269465004)),true⟩,
      ⟨(.ofNat (nat_lit 127713772147409)),(.ofNat (nat_lit 127713772201095)),true⟩,
      ⟨(.ofNat (nat_lit 249046437765554)),(.ofNat (nat_lit 249046437871847)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 48694809116400221518)),(.ofNat (nat_lit 48694809116400221791)),true⟩⟩

theorem sums30 : chunkAt [(nat_lit 300),(nat_lit 301),(nat_lit 302),(nat_lit 303),(nat_lit 304),(nat_lit 305),(nat_lit 306),(nat_lit 307),(nat_lit 308),(nat_lit 309)] cells30 = true := by decide +kernel

noncomputable def cells31 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 25812459515392)),(.ofNat (nat_lit 25812459518594)),true⟩,
      ⟨(.ofNat (nat_lit 42773030280774)),(.ofNat (nat_lit 42773030283975)),true⟩,
      ⟨(.ofNat (nat_lit 7086625584441500)),(.ofNat (nat_lit 7086625584444702)),true⟩,
      ⟨(.ofNat (nat_lit 2768085067473428)),(.ofNat (nat_lit 2768085067476629)),true⟩,
      ⟨(.ofNat (nat_lit 593489784297973)),(.ofNat (nat_lit 593489784301175)),true⟩,
      ⟨(.ofNat (nat_lit 1134157201155618)),(.ofNat (nat_lit 1134157201158820)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 38740829079019505)),(.ofNat (nat_lit 38740829101846611)),true⟩,
      ⟨(.ofNat (nat_lit 15252368296963372)),(.ofNat (nat_lit 15252368308137017)),true⟩,
      ⟨(.ofNat (nat_lit 3334738030085181)),(.ofNat (nat_lit 3334738033023010)),true⟩,
      ⟨(.ofNat (nat_lit 6101854737014949)),(.ofNat (nat_lit 6101854741781993)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8777874893874)),(.ofNat (nat_lit 8777874897075)),true⟩,
      ⟨(.ofNat (nat_lit 13322158002816)),(.ofNat (nat_lit 13322158006017)),true⟩,
      ⟨(.ofNat (nat_lit 634876031210951)),(.ofNat (nat_lit 634876031214152)),true⟩,
      ⟨(.ofNat (nat_lit 321627771560095)),(.ofNat (nat_lit 321627771563296)),true⟩,
      ⟨(.ofNat (nat_lit 63738744479925)),(.ofNat (nat_lit 63738744483126)),true⟩,
      ⟨(.ofNat (nat_lit 148471635020308)),(.ofNat (nat_lit 148471635023509)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 3593348308583127)),(.ofNat (nat_lit 3593348309976434)),true⟩,
      ⟨(.ofNat (nat_lit 1656427846946148)),(.ofNat (nat_lit 1656427847627735)),true⟩,
      ⟨(.ofNat (nat_lit 312162392089441)),(.ofNat (nat_lit 312162392225363)),true⟩,
      ⟨(.ofNat (nat_lit 693637995281345)),(.ofNat (nat_lit 693637995584799)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 47783912955637582455)),(.ofNat (nat_lit 47783912955637582727)),true⟩⟩

theorem sums31 : chunkAt [(nat_lit 310),(nat_lit 311),(nat_lit 312),(nat_lit 313),(nat_lit 314),(nat_lit 315),(nat_lit 316),(nat_lit 317),(nat_lit 318),(nat_lit 319)] cells31 = true := by decide +kernel

noncomputable def cells32 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19266127116360)),(.ofNat (nat_lit 19266127119561)),true⟩,
      ⟨(.ofNat (nat_lit 31135414240044)),(.ofNat (nat_lit 31135414243246)),true⟩,
      ⟨(.ofNat (nat_lit 3298999509071952)),(.ofNat (nat_lit 3298999509075153)),true⟩,
      ⟨(.ofNat (nat_lit 1307197750807332)),(.ofNat (nat_lit 1307197750810534)),true⟩,
      ⟨(.ofNat (nat_lit 277315484219312)),(.ofNat (nat_lit 277315484222513)),true⟩,
      ⟨(.ofNat (nat_lit 544065258410147)),(.ofNat (nat_lit 544065258413349)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 13020576677570296)),(.ofNat (nat_lit 13020576684838022)),true⟩,
      ⟨(.ofNat (nat_lit 5342288295116833)),(.ofNat (nat_lit 5342288299057186)),true⟩,
      ⟨(.ofNat (nat_lit 1166358759520970)),(.ofNat (nat_lit 1166358760605505)),true⟩,
      ⟨(.ofNat (nat_lit 2207108731722050)),(.ofNat (nat_lit 2207108733477645)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1276461926310)),(.ofNat (nat_lit 1276461929511)),true⟩,
      ⟨(.ofNat (nat_lit 1932232322901)),(.ofNat (nat_lit 1932232326102)),true⟩,
      ⟨(.ofNat (nat_lit 66165956880397)),(.ofNat (nat_lit 66165956883598)),true⟩,
      ⟨(.ofNat (nat_lit 34235995603464)),(.ofNat (nat_lit 34235995606665)),true⟩,
      ⟨(.ofNat (nat_lit 6765834025530)),(.ofNat (nat_lit 6765834028731)),true⟩,
      ⟨(.ofNat (nat_lit 16464470115794)),(.ofNat (nat_lit 16464470118995)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 313667831138774)),(.ofNat (nat_lit 313667831244204)),true⟩,
      ⟨(.ofNat (nat_lit 147157633235938)),(.ofNat (nat_lit 147157633292406)),true⟩,
      ⟨(.ofNat (nat_lit 27868501849803)),(.ofNat (nat_lit 27868501863982)),true⟩,
      ⟨(.ofNat (nat_lit 64393050034117)),(.ofNat (nat_lit 64393050063819)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 59250555518150331884)),(.ofNat (nat_lit 59250555518150332156)),true⟩⟩

theorem sums32 : chunkAt [(nat_lit 320),(nat_lit 321),(nat_lit 322),(nat_lit 323),(nat_lit 324),(nat_lit 325),(nat_lit 326),(nat_lit 327),(nat_lit 328),(nat_lit 329)] cells32 = true := by decide +kernel

noncomputable def cells33 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 34654341447374)),(.ofNat (nat_lit 34654341450576)),true⟩,
      ⟨(.ofNat (nat_lit 56342289001542)),(.ofNat (nat_lit 56342289004744)),true⟩,
      ⟨(.ofNat (nat_lit 7481043073216098)),(.ofNat (nat_lit 7481043073219300)),true⟩,
      ⟨(.ofNat (nat_lit 2923868135297235)),(.ofNat (nat_lit 2923868135300437)),true⟩,
      ⟨(.ofNat (nat_lit 630386557243294)),(.ofNat (nat_lit 630386557246496)),true⟩,
      ⟨(.ofNat (nat_lit 1191711137133457)),(.ofNat (nat_lit 1191711137136659)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 32240104301020840)),(.ofNat (nat_lit 32240104318983698)),true⟩,
      ⟨(.ofNat (nat_lit 12981763224419032)),(.ofNat (nat_lit 12981763233868847)),true⟩,
      ⟨(.ofNat (nat_lit 2860667799859200)),(.ofNat (nat_lit 2860667802437181)),true⟩,
      ⟨(.ofNat (nat_lit 5250818075969602)),(.ofNat (nat_lit 5250818080107361)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3373815370938)),(.ofNat (nat_lit 3373815374139)),true⟩,
      ⟨(.ofNat (nat_lit 5113467994375)),(.ofNat (nat_lit 5113467997576)),true⟩,
      ⟨(.ofNat (nat_lit 205021963148864)),(.ofNat (nat_lit 205021963152065)),true⟩,
      ⟨(.ofNat (nat_lit 105521399872094)),(.ofNat (nat_lit 105521399875296)),true⟩,
      ⟨(.ofNat (nat_lit 20779291280006)),(.ofNat (nat_lit 20779291283207)),true⟩,
      ⟨(.ofNat (nat_lit 49722154357472)),(.ofNat (nat_lit 49722154360673)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1047146716029584)),(.ofNat (nat_lit 1047146716395298)),true⟩,
      ⟨(.ofNat (nat_lit 491620000949372)),(.ofNat (nat_lit 491620001137785)),true⟩,
      ⟨(.ofNat (nat_lit 91866077950629)),(.ofNat (nat_lit 91866077990843)),true⟩,
      ⟨(.ofNat (nat_lit 211150284138802)),(.ofNat (nat_lit 211150284229541)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74615099846587172363)),(.ofNat (nat_lit 74615099846587172635)),true⟩⟩

theorem sums33 : chunkAt [(nat_lit 330),(nat_lit 331),(nat_lit 332),(nat_lit 333),(nat_lit 334),(nat_lit 335),(nat_lit 336),(nat_lit 337),(nat_lit 338),(nat_lit 339)] cells33 = true := by decide +kernel

noncomputable def cells34 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 29996385638333)),(.ofNat (nat_lit 29996385641535)),true⟩,
      ⟨(.ofNat (nat_lit 50310821656266)),(.ofNat (nat_lit 50310821659467)),true⟩,
      ⟨(.ofNat (nat_lit 9787802796399075)),(.ofNat (nat_lit 9787802796402277)),true⟩,
      ⟨(.ofNat (nat_lit 3810181934890806)),(.ofNat (nat_lit 3810181934894007)),true⟩,
      ⟨(.ofNat (nat_lit 807691164312377)),(.ofNat (nat_lit 807691164315579)),true⟩,
      ⟨(.ofNat (nat_lit 1548055182025117)),(.ofNat (nat_lit 1548055182028318)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 57237689315459307)),(.ofNat (nat_lit 57237689349613579)),true⟩,
      ⟨(.ofNat (nat_lit 22402942752098803)),(.ofNat (nat_lit 22402942768536808)),true⟩,
      ⟨(.ofNat (nat_lit 4836017788292803)),(.ofNat (nat_lit 4836017792561292)),true⟩,
      ⟨(.ofNat (nat_lit 8879942367119406)),(.ofNat (nat_lit 8879942374065543)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10155524993400)),(.ofNat (nat_lit 10155524996601)),true⟩,
      ⟨(.ofNat (nat_lit 15414015751442)),(.ofNat (nat_lit 15414015754643)),true⟩,
      ⟨(.ofNat (nat_lit 723608152050579)),(.ofNat (nat_lit 723608152053781)),true⟩,
      ⟨(.ofNat (nat_lit 369757303140856)),(.ofNat (nat_lit 369757303144058)),true⟩,
      ⟨(.ofNat (nat_lit 70345033007070)),(.ofNat (nat_lit 70345033010271)),true⟩,
      ⟨(.ofNat (nat_lit 169451425238745)),(.ofNat (nat_lit 169451425241946)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 4037122409961160)),(.ofNat (nat_lit 4037122411521280)),true⟩,
      ⟨(.ofNat (nat_lit 1881443370374865)),(.ofNat (nat_lit 1881443371145335)),true⟩,
      ⟨(.ofNat (nat_lit 337009688525289)),(.ofNat (nat_lit 337009688672577)),true⟩,
      ⟨(.ofNat (nat_lit 781866460672924)),(.ofNat (nat_lit 781866461014326)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 53390485096132137716)),(.ofNat (nat_lit 53390485096132137988)),true⟩⟩

theorem sums34 : chunkAt [(nat_lit 340),(nat_lit 341),(nat_lit 342),(nat_lit 343),(nat_lit 344),(nat_lit 345),(nat_lit 346),(nat_lit 347),(nat_lit 348),(nat_lit 349)] cells34 = true := by decide +kernel

noncomputable def cells35 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16293182032331)),(.ofNat (nat_lit 16293182035532)),true⟩,
      ⟨(.ofNat (nat_lit 27705117010099)),(.ofNat (nat_lit 27705117013300)),true⟩,
      ⟨(.ofNat (nat_lit 6239355952404053)),(.ofNat (nat_lit 6239355952407254)),true⟩,
      ⟨(.ofNat (nat_lit 2412863477075207)),(.ofNat (nat_lit 2412863477078409)),true⟩,
      ⟨(.ofNat (nat_lit 501872938227356)),(.ofNat (nat_lit 501872938230558)),true⟩,
      ⟨(.ofNat (nat_lit 972165104281744)),(.ofNat (nat_lit 972165104284945)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 38551635913663688)),(.ofNat (nat_lit 38551635937734669)),true⟩,
      ⟨(.ofNat (nat_lit 14940837502105499)),(.ofNat (nat_lit 14940837513441377)),true⟩,
      ⟨(.ofNat (nat_lit 3168685197952729)),(.ofNat (nat_lit 3168685200839496)),true⟩,
      ⟨(.ofNat (nat_lit 5863218452633597)),(.ofNat (nat_lit 5863218457363409)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 13012559064107)),(.ofNat (nat_lit 13012559067309)),true⟩,
      ⟨(.ofNat (nat_lit 19753964045234)),(.ofNat (nat_lit 19753964048436)),true⟩,
      ⟨(.ofNat (nat_lit 1017808890030019)),(.ofNat (nat_lit 1017808890033220)),true⟩,
      ⟨(.ofNat (nat_lit 504911300017884)),(.ofNat (nat_lit 504911300021085)),true⟩,
      ⟨(.ofNat (nat_lit 91195635764093)),(.ofNat (nat_lit 91195635767294)),true⟩,
      ⟨(.ofNat (nat_lit 223582979309225)),(.ofNat (nat_lit 223582979312426)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 5761794236956311)),(.ofNat (nat_lit 5761794239814465)),true⟩,
      ⟨(.ofNat (nat_lit 2594781229223054)),(.ofNat (nat_lit 2594781230551459)),true⟩,
      ⟨(.ofNat (nat_lit 430032972377334)),(.ofNat (nat_lit 430032972607859)),true⟩,
      ⟨(.ofNat (nat_lit 1033340790536608)),(.ofNat (nat_lit 1033340791086846)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 29790044542439638842)),(.ofNat (nat_lit 29790044542439639114)),true⟩⟩

theorem sums35 : chunkAt [(nat_lit 350),(nat_lit 351),(nat_lit 352),(nat_lit 353),(nat_lit 354),(nat_lit 355),(nat_lit 356),(nat_lit 357),(nat_lit 358),(nat_lit 359)] cells35 = true := by decide +kernel

noncomputable def cells36 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16990182466738)),(.ofNat (nat_lit 16990182469939)),true⟩,
      ⟨(.ofNat (nat_lit 28242010639699)),(.ofNat (nat_lit 28242010642901)),true⟩,
      ⟨(.ofNat (nat_lit 6087239454061781)),(.ofNat (nat_lit 6087239454064983)),true⟩,
      ⟨(.ofNat (nat_lit 2317514892530750)),(.ofNat (nat_lit 2317514892533951)),true⟩,
      ⟨(.ofNat (nat_lit 496089757616097)),(.ofNat (nat_lit 496089757619299)),true⟩,
      ⟨(.ofNat (nat_lit 926768057232976)),(.ofNat (nat_lit 926768057236177)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 40823961946956615)),(.ofNat (nat_lit 40823961973596107)),true⟩,
      ⟨(.ofNat (nat_lit 15540844656388182)),(.ofNat (nat_lit 15540844668511091)),true⟩,
      ⟨(.ofNat (nat_lit 3356110545523585)),(.ofNat (nat_lit 3356110548580797)),true⟩,
      ⟨(.ofNat (nat_lit 6032975576698723)),(.ofNat (nat_lit 6032975581686204)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5663847015965)),(.ofNat (nat_lit 5663847019166)),true⟩,
      ⟨(.ofNat (nat_lit 8610738202295)),(.ofNat (nat_lit 8610738205496)),true⟩,
      ⟨(.ofNat (nat_lit 720928668013491)),(.ofNat (nat_lit 720928668016692)),true⟩,
      ⟨(.ofNat (nat_lit 343197788505517)),(.ofNat (nat_lit 343197788508718)),true⟩,
      ⟨(.ofNat (nat_lit 62362066776912)),(.ofNat (nat_lit 62362066780113)),true⟩,
      ⟨(.ofNat (nat_lit 142736168069503)),(.ofNat (nat_lit 142736168072704)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 4938649710697952)),(.ofNat (nat_lit 4938649713674384)),true⟩,
      ⟨(.ofNat (nat_lit 2166874757955013)),(.ofNat (nat_lit 2166874759283066)),true⟩,
      ⟨(.ofNat (nat_lit 356548672909974)),(.ofNat (nat_lit 356548673130932)),true⟩,
      ⟨(.ofNat (nat_lit 818757383060705)),(.ofNat (nat_lit 818757383566628)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 51764359410483775718)),(.ofNat (nat_lit 51764359410483775990)),true⟩⟩

theorem sums36 : chunkAt [(nat_lit 360),(nat_lit 361),(nat_lit 362),(nat_lit 363),(nat_lit 364),(nat_lit 365),(nat_lit 366),(nat_lit 367),(nat_lit 368),(nat_lit 369)] cells36 = true := by decide +kernel

noncomputable def cells37 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 19929544592194)),(.ofNat (nat_lit 19929544595396)),true⟩,
      ⟨(.ofNat (nat_lit 32277479412330)),(.ofNat (nat_lit 32277479415531)),true⟩,
      ⟨(.ofNat (nat_lit 3877748195421928)),(.ofNat (nat_lit 3877748195425129)),true⟩,
      ⟨(.ofNat (nat_lit 1483978375833583)),(.ofNat (nat_lit 1483978375836784)),true⟩,
      ⟨(.ofNat (nat_lit 333448927759227)),(.ofNat (nat_lit 333448927762428)),true⟩,
      ⟨(.ofNat (nat_lit 608103469361630)),(.ofNat (nat_lit 608103469364831)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 15822633581813784)),(.ofNat (nat_lit 15822633590668745)),true⟩,
      ⟨(.ofNat (nat_lit 6253823363333747)),(.ofNat (nat_lit 6253823368030743)),true⟩,
      ⟨(.ofNat (nat_lit 1444307536269916)),(.ofNat (nat_lit 1444307537581001)),true⟩,
      ⟨(.ofNat (nat_lit 2546281597476891)),(.ofNat (nat_lit 2546281599551392)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1233360071495)),(.ofNat (nat_lit 1233360074696)),true⟩,
      ⟨(.ofNat (nat_lit 1869498752413)),(.ofNat (nat_lit 1869498755614)),true⟩,
      ⟨(.ofNat (nat_lit 72369109260842)),(.ofNat (nat_lit 72369109264043)),true⟩,
      ⟨(.ofNat (nat_lit 34549067249051)),(.ofNat (nat_lit 34549067252252)),true⟩,
      ⟨(.ofNat (nat_lit 8021510896367)),(.ofNat (nat_lit 8021510899568)),true⟩,
      ⟨(.ofNat (nat_lit 16485316455690)),(.ofNat (nat_lit 16485316458891)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 354088367868856)),(.ofNat (nat_lit 354088367986474)),true⟩,
      ⟨(.ofNat (nat_lit 153114472941966)),(.ofNat (nat_lit 153114472999918)),true⟩,
      ⟨(.ofNat (nat_lit 34441221381790)),(.ofNat (nat_lit 34441221398126)),true⟩,
      ⟨(.ofNat (nat_lit 66389288116035)),(.ofNat (nat_lit 66389288146007)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 58447944688666330456)),(.ofNat (nat_lit 58447944688666330728)),true⟩⟩

theorem sums37 : chunkAt [(nat_lit 370),(nat_lit 371),(nat_lit 372),(nat_lit 373),(nat_lit 374),(nat_lit 375),(nat_lit 376),(nat_lit 377),(nat_lit 378),(nat_lit 379)] cells37 = true := by decide +kernel

noncomputable def cells38 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 14860888688452)),(.ofNat (nat_lit 14860888691654)),true⟩,
      ⟨(.ofNat (nat_lit 24200508601966)),(.ofNat (nat_lit 24200508605167)),true⟩,
      ⟨(.ofNat (nat_lit 3411995900618988)),(.ofNat (nat_lit 3411995900622189)),true⟩,
      ⟨(.ofNat (nat_lit 1290093852737366)),(.ofNat (nat_lit 1290093852740567)),true⟩,
      ⟨(.ofNat (nat_lit 293601660550823)),(.ofNat (nat_lit 293601660554025)),true⟩,
      ⟨(.ofNat (nat_lit 520464686553031)),(.ofNat (nat_lit 520464686556233)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 15269819303372708)),(.ofNat (nat_lit 15269819312022828)),true⟩,
      ⟨(.ofNat (nat_lit 5934071092581060)),(.ofNat (nat_lit 5934071097019166)),true⟩,
      ⟨(.ofNat (nat_lit 1376023805188278)),(.ofNat (nat_lit 1376023806413223)),true⟩,
      ⟨(.ofNat (nat_lit 2372482512502280)),(.ofNat (nat_lit 2372482514431374)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2038096266404)),(.ofNat (nat_lit 2038096269605)),true⟩,
      ⟨(.ofNat (nat_lit 3091407396452)),(.ofNat (nat_lit 3091407399653)),true⟩,
      ⟨(.ofNat (nat_lit 135809948651838)),(.ofNat (nat_lit 135809948655039)),true⟩,
      ⟨(.ofNat (nat_lit 65743647099256)),(.ofNat (nat_lit 65743647102457)),true⟩,
      ⟨(.ofNat (nat_lit 14748720917439)),(.ofNat (nat_lit 14748720920640)),true⟩,
      ⟨(.ofNat (nat_lit 30901109916586)),(.ofNat (nat_lit 30901109919787)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 722021850103608)),(.ofNat (nat_lit 722021850365465)),true⟩,
      ⟨(.ofNat (nat_lit 317839730111074)),(.ofNat (nat_lit 317839730237622)),true⟩,
      ⟨(.ofNat (nat_lit 68622512117150)),(.ofNat (nat_lit 68622512148295)),true⟩,
      ⟨(.ofNat (nat_lit 135772321540265)),(.ofNat (nat_lit 135772321600766)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 44892061213343124182)),(.ofNat (nat_lit 44892061213343124454)),true⟩⟩

theorem sums38 : chunkAt [(nat_lit 380),(nat_lit 381),(nat_lit 382),(nat_lit 383),(nat_lit 384),(nat_lit 385),(nat_lit 386),(nat_lit 387),(nat_lit 388),(nat_lit 389)] cells38 = true := by decide +kernel

noncomputable def cells39 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 26430205317379)),(.ofNat (nat_lit 26430205320581)),true⟩,
      ⟨(.ofNat (nat_lit 43092580098396)),(.ofNat (nat_lit 43092580101598)),true⟩,
      ⟨(.ofNat (nat_lit 6221072470635418)),(.ofNat (nat_lit 6221072470638620)),true⟩,
      ⟨(.ofNat (nat_lit 2357399678659061)),(.ofNat (nat_lit 2357399678662263)),true⟩,
      ⟨(.ofNat (nat_lit 536311370332197)),(.ofNat (nat_lit 536311370335399)),true⟩,
      ⟨(.ofNat (nat_lit 951460704719502)),(.ofNat (nat_lit 951460704722703)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 28179831738053726)),(.ofNat (nat_lit 28179831753928229)),true⟩,
      ⟨(.ofNat (nat_lit 10957034955459082)),(.ofNat (nat_lit 10957034963595108)),true⟩,
      ⟨(.ofNat (nat_lit 2544213451845422)),(.ofNat (nat_lit 2544213454092708)),true⟩,
      ⟨(.ofNat (nat_lit 4378403243004688)),(.ofNat (nat_lit 4378403246537423)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3217318133995)),(.ofNat (nat_lit 3217318137196)),true⟩,
      ⟨(.ofNat (nat_lit 4878757285713)),(.ofNat (nat_lit 4878757288915)),true⟩,
      ⟨(.ofNat (nat_lit 222475280759977)),(.ofNat (nat_lit 222475280763178)),true⟩,
      ⟨(.ofNat (nat_lit 104091502578344)),(.ofNat (nat_lit 104091502581546)),true⟩,
      ⟨(.ofNat (nat_lit 25174035983685)),(.ofNat (nat_lit 25174035986886)),true⟩,
      ⟨(.ofNat (nat_lit 48132727418515)),(.ofNat (nat_lit 48132727421716)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 1162803260806000)),(.ofNat (nat_lit 1162803261211938)),true⟩,
      ⟨(.ofNat (nat_lit 494852541694711)),(.ofNat (nat_lit 494852541884437)),true⟩,
      ⟨(.ofNat (nat_lit 115512791516452)),(.ofNat (nat_lit 115512791565513)),true⟩,
      ⟨(.ofNat (nat_lit 207676930861821)),(.ofNat (nat_lit 207676930951061)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 63653765998938425150)),(.ofNat (nat_lit 63653765998938425423)),true⟩⟩

theorem sums39 : chunkAt [(nat_lit 390),(nat_lit 391),(nat_lit 392),(nat_lit 393),(nat_lit 394),(nat_lit 395),(nat_lit 396),(nat_lit 397),(nat_lit 398),(nat_lit 399)] cells39 = true := by decide +kernel

end Domino.Motif.Bind.Page003

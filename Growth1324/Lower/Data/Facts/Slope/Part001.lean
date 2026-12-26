module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Places 100 to 199

Chunks 10 to 19 of `mixedCut`. -/
@[expose] public section
namespace Domino.Motif.Bind.Page001
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells10 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 197325904059689)),(.ofNat (nat_lit 197325904062891)),true⟩,
      ⟨(.ofNat (nat_lit 287896936337280)),(.ofNat (nat_lit 287896936340482)),true⟩,
      ⟨(.ofNat (nat_lit 27511935052251502)),(.ofNat (nat_lit 27511935052254704)),true⟩,
      ⟨(.ofNat (nat_lit 10855135682592022)),(.ofNat (nat_lit 10855135682595224)),true⟩,
      ⟨(.ofNat (nat_lit 2288296994594162)),(.ofNat (nat_lit 2288296994597363)),true⟩,
      ⟨(.ofNat (nat_lit 4440459211863579)),(.ofNat (nat_lit 4440459211866781)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 119227933963432371)),(.ofNat (nat_lit 119227934034672160)),true⟩,
      ⟨(.ofNat (nat_lit 48177671006289839)),(.ofNat (nat_lit 48177671043179015)),true⟩,
      ⟨(.ofNat (nat_lit 10410612928215919)),(.ofNat (nat_lit 10410612938124265)),true⟩,
      ⟨(.ofNat (nat_lit 19463906078381981)),(.ofNat (nat_lit 19463906094468386)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 40631832823258)),(.ofNat (nat_lit 40631832826460)),true⟩,
      ⟨(.ofNat (nat_lit 54430645864697)),(.ofNat (nat_lit 54430645867898)),true⟩,
      ⟨(.ofNat (nat_lit 1567793856400963)),(.ofNat (nat_lit 1567793856404165)),true⟩,
      ⟨(.ofNat (nat_lit 801800300735883)),(.ofNat (nat_lit 801800300739085)),true⟩,
      ⟨(.ofNat (nat_lit 150141909730655)),(.ofNat (nat_lit 150141909733856)),true⟩,
      ⟨(.ofNat (nat_lit 365927487512308)),(.ofNat (nat_lit 365927487515509)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 7567214545423263)),(.ofNat (nat_lit 7567214548235434)),true⟩,
      ⟨(.ofNat (nat_lit 3489349700547272)),(.ofNat (nat_lit 3489349701954431)),true⟩,
      ⟨(.ofNat (nat_lit 613945285380865)),(.ofNat (nat_lit 613945285656059)),true⟩,
      ⟨(.ofNat (nat_lit 1438485663742901)),(.ofNat (nat_lit 1438485664391644)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 65255785479375512587)),(.ofNat (nat_lit 65255785479375512859)),true⟩⟩

theorem sums10 : chunkAt [(nat_lit 100),(nat_lit 101),(nat_lit 102),(nat_lit 103),(nat_lit 104),(nat_lit 105),(nat_lit 106),(nat_lit 107),(nat_lit 108),(nat_lit 109)] cells10 = true := by decide +kernel

noncomputable def cells11 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 134073787778491)),(.ofNat (nat_lit 134073787781693)),true⟩,
      ⟨(.ofNat (nat_lit 197485461860953)),(.ofNat (nat_lit 197485461864154)),true⟩,
      ⟨(.ofNat (nat_lit 23452404506859345)),(.ofNat (nat_lit 23452404506862547)),true⟩,
      ⟨(.ofNat (nat_lit 9043321154154246)),(.ofNat (nat_lit 9043321154157448)),true⟩,
      ⟨(.ofNat (nat_lit 1938266912889241)),(.ofNat (nat_lit 1938266912892442)),true⟩,
      ⟨(.ofNat (nat_lit 3646252732194883)),(.ofNat (nat_lit 3646252732198085)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 121493248564802919)),(.ofNat (nat_lit 121493248642052775)),true⟩,
      ⟨(.ofNat (nat_lit 47395165597854117)),(.ofNat (nat_lit 47395165635327399)),true⟩,
      ⟨(.ofNat (nat_lit 10303734429992871)),(.ofNat (nat_lit 10303734439769795)),true⟩,
      ⟨(.ofNat (nat_lit 18710814472484628)),(.ofNat (nat_lit 18710814488352542)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 45392777869248)),(.ofNat (nat_lit 45392777872450)),true⟩,
      ⟨(.ofNat (nat_lit 60905564230302)),(.ofNat (nat_lit 60905564233503)),true⟩,
      ⟨(.ofNat (nat_lit 2493713400227196)),(.ofNat (nat_lit 2493713400230397)),true⟩,
      ⟨(.ofNat (nat_lit 1212254651190274)),(.ofNat (nat_lit 1212254651193475)),true⟩,
      ⟨(.ofNat (nat_lit 222888646645410)),(.ofNat (nat_lit 222888646648611)),true⟩,
      ⟨(.ofNat (nat_lit 519233612598476)),(.ofNat (nat_lit 519233612601677)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 14216100739092378)),(.ofNat (nat_lit 14216100746549497)),true⟩,
      ⟨(.ofNat (nat_lit 6261475441325444)),(.ofNat (nat_lit 6261475444723761)),true⟩,
      ⟨(.ofNat (nat_lit 1042059058049619)),(.ofNat (nat_lit 1042059058642890)),true⟩,
      ⟨(.ofNat (nat_lit 2406868087073850)),(.ofNat (nat_lit 2406868088437069)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 53954009408891074514)),(.ofNat (nat_lit 53954009408891074786)),true⟩⟩

theorem sums11 : chunkAt [(nat_lit 110),(nat_lit 111),(nat_lit 112),(nat_lit 113),(nat_lit 114),(nat_lit 115),(nat_lit 116),(nat_lit 117),(nat_lit 118),(nat_lit 119)] cells11 = true := by decide +kernel

noncomputable def cells12 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 210636008190653)),(.ofNat (nat_lit 210636008193854)),true⟩,
      ⟨(.ofNat (nat_lit 305140229525268)),(.ofNat (nat_lit 305140229528470)),true⟩,
      ⟨(.ofNat (nat_lit 29952478214052765)),(.ofNat (nat_lit 29952478214055967)),true⟩,
      ⟨(.ofNat (nat_lit 11429779219294907)),(.ofNat (nat_lit 11429779219298109)),true⟩,
      ⟨(.ofNat (nat_lit 2582452854759046)),(.ofNat (nat_lit 2582452854762248)),true⟩,
      ⟨(.ofNat (nat_lit 4596508492007222)),(.ofNat (nat_lit 4596508492010424)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 122483077530458168)),(.ofNat (nat_lit 122483077602776605)),true⟩,
      ⟨(.ofNat (nat_lit 48193622835807955)),(.ofNat (nat_lit 48193622873470717)),true⟩,
      ⟨(.ofNat (nat_lit 11144623654202654)),(.ofNat (nat_lit 11144623664634863)),true⟩,
      ⟨(.ofNat (nat_lit 19277669931931382)),(.ofNat (nat_lit 19277669948381989)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 25594229122838)),(.ofNat (nat_lit 25594229126039)),true⟩,
      ⟨(.ofNat (nat_lit 34296311051321)),(.ofNat (nat_lit 34296311054522)),true⟩,
      ⟨(.ofNat (nat_lit 1118988184808397)),(.ofNat (nat_lit 1118988184811598)),true⟩,
      ⟨(.ofNat (nat_lit 536988605514708)),(.ofNat (nat_lit 536988605517910)),true⟩,
      ⟨(.ofNat (nat_lit 119977322609123)),(.ofNat (nat_lit 119977322612324)),true⟩,
      ⟨(.ofNat (nat_lit 241971512899647)),(.ofNat (nat_lit 241971512902848)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 5613094224151088)),(.ofNat (nat_lit 5613094226174605)),true⟩,
      ⟨(.ofNat (nat_lit 2431729425371508)),(.ofNat (nat_lit 2431729426325906)),true⟩,
      ⟨(.ofNat (nat_lit 518807000098395)),(.ofNat (nat_lit 518807000319261)),true⟩,
      ⟨(.ofNat (nat_lit 990060973605650)),(.ofNat (nat_lit 990060974037102)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 73631960067629039565)),(.ofNat (nat_lit 73631960067629039837)),true⟩⟩

theorem sums12 : chunkAt [(nat_lit 120),(nat_lit 121),(nat_lit 122),(nat_lit 123),(nat_lit 124),(nat_lit 125),(nat_lit 126),(nat_lit 127),(nat_lit 128),(nat_lit 129)] cells12 = true := by decide +kernel

noncomputable def cells13 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 263402294865808)),(.ofNat (nat_lit 263402294869010)),true⟩,
      ⟨(.ofNat (nat_lit 388593539009692)),(.ofNat (nat_lit 388593539012893)),true⟩,
      ⟨(.ofNat (nat_lit 49837529810938429)),(.ofNat (nat_lit 49837529810941631)),true⟩,
      ⟨(.ofNat (nat_lit 18887773015748282)),(.ofNat (nat_lit 18887773015751484)),true⟩,
      ⟨(.ofNat (nat_lit 4260833568598371)),(.ofNat (nat_lit 4260833568601573)),true⟩,
      ⟨(.ofNat (nat_lit 7490166895496061)),(.ofNat (nat_lit 7490166895499263)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 238648386612073831)),(.ofNat (nat_lit 238648386755606159)),true⟩,
      ⟨(.ofNat (nat_lit 92313319714469786)),(.ofNat (nat_lit 92313319785843523)),true⟩,
      ⟨(.ofNat (nat_lit 21131001751787151)),(.ofNat (nat_lit 21131001771137457)),true⟩,
      ⟨(.ofNat (nat_lit 36185024164418124)),(.ofNat (nat_lit 36185024194875144)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 66305338903924)),(.ofNat (nat_lit 66305338907125)),true⟩,
      ⟨(.ofNat (nat_lit 88873685049625)),(.ofNat (nat_lit 88873685052826)),true⟩,
      ⟨(.ofNat (nat_lit 3115931947263954)),(.ofNat (nat_lit 3115931947267156)),true⟩,
      ⟨(.ofNat (nat_lit 1464159176567116)),(.ofNat (nat_lit 1464159176570318)),true⟩,
      ⟨(.ofNat (nat_lit 331666086275707)),(.ofNat (nat_lit 331666086278909)),true⟩,
      ⟨(.ofNat (nat_lit 640561138855482)),(.ofNat (nat_lit 640561138858684)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 15811565207556660)),(.ofNat (nat_lit 15811565214028425)),true⟩,
      ⟨(.ofNat (nat_lit 6684617368064953)),(.ofNat (nat_lit 6684617370990869)),true⟩,
      ⟨(.ofNat (nat_lit 1435631999827495)),(.ofNat (nat_lit 1435632000496249)),true⟩,
      ⟨(.ofNat (nat_lit 2623544049930801)),(.ofNat (nat_lit 2623544051185620)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 69712672341405857599)),(.ofNat (nat_lit 69712672341405857871)),true⟩⟩

theorem sums13 : chunkAt [(nat_lit 130),(nat_lit 131),(nat_lit 132),(nat_lit 133),(nat_lit 134),(nat_lit 135),(nat_lit 136),(nat_lit 137),(nat_lit 138),(nat_lit 139)] cells13 = true := by decide +kernel

noncomputable def cells14 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 128487826958814)),(.ofNat (nat_lit 128487826962015)),true⟩,
      ⟨(.ofNat (nat_lit 196575039095636)),(.ofNat (nat_lit 196575039098837)),true⟩,
      ⟨(.ofNat (nat_lit 35704446290296150)),(.ofNat (nat_lit 35704446290299351)),true⟩,
      ⟨(.ofNat (nat_lit 13546421438319499)),(.ofNat (nat_lit 13546421438322701)),true⟩,
      ⟨(.ofNat (nat_lit 2904151613831103)),(.ofNat (nat_lit 2904151613834304)),true⟩,
      ⟨(.ofNat (nat_lit 5345613279078947)),(.ofNat (nat_lit 5345613279082149)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 216459181447146901)),(.ofNat (nat_lit 216459181589697555)),true⟩,
      ⟨(.ofNat (nat_lit 82551938292528299)),(.ofNat (nat_lit 82551938358667386)),true⟩,
      ⟨(.ofNat (nat_lit 17946572172000197)),(.ofNat (nat_lit 17946572188976135)),true⟩,
      ⟨(.ofNat (nat_lit 31874720316798374)),(.ofNat (nat_lit 31874720344143914)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 85209003992341)),(.ofNat (nat_lit 85209003995543)),true⟩,
      ⟨(.ofNat (nat_lit 114280947972328)),(.ofNat (nat_lit 114280947975529)),true⟩,
      ⟨(.ofNat (nat_lit 4743312148791618)),(.ofNat (nat_lit 4743312148794819)),true⟩,
      ⟨(.ofNat (nat_lit 2170390178399856)),(.ofNat (nat_lit 2170390178403057)),true⟩,
      ⟨(.ofNat (nat_lit 447562074854872)),(.ofNat (nat_lit 447562074858073)),true⟩,
      ⟨(.ofNat (nat_lit 910539225028359)),(.ofNat (nat_lit 910539225031560)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 26470286639804002)),(.ofNat (nat_lit 26470286655857479)),true⟩,
      ⟨(.ofNat (nat_lit 10859530012419766)),(.ofNat (nat_lit 10859530019140632)),true⟩,
      ⟨(.ofNat (nat_lit 2053706762698768)),(.ofNat (nat_lit 2053706764031051)),true⟩,
      ⟨(.ofNat (nat_lit 4047693913168453)),(.ofNat (nat_lit 4047693915799491)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 35304836122544107282)),(.ofNat (nat_lit 35304836122544107554)),true⟩⟩

theorem sums14 : chunkAt [(nat_lit 140),(nat_lit 141),(nat_lit 142),(nat_lit 143),(nat_lit 144),(nat_lit 145),(nat_lit 146),(nat_lit 147),(nat_lit 148),(nat_lit 149)] cells14 = true := by decide +kernel

noncomputable def cells15 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 125700934453771)),(.ofNat (nat_lit 125700934456972)),true⟩,
      ⟨(.ofNat (nat_lit 195154125276096)),(.ofNat (nat_lit 195154125279297)),true⟩,
      ⟨(.ofNat (nat_lit 44906788204378658)),(.ofNat (nat_lit 44906788204381860)),true⟩,
      ⟨(.ofNat (nat_lit 16775419426349875)),(.ofNat (nat_lit 16775419426353076)),true⟩,
      ⟨(.ofNat (nat_lit 3608614771656079)),(.ofNat (nat_lit 3608614771659281)),true⟩,
      ⟨(.ofNat (nat_lit 6521486796459830)),(.ofNat (nat_lit 6521486796463031)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 303656124786263709)),(.ofNat (nat_lit 303656124994885238)),true⟩,
      ⟨(.ofNat (nat_lit 113690053155237600)),(.ofNat (nat_lit 113690053248369566)),true⟩,
      ⟨(.ofNat (nat_lit 24652672296874278)),(.ofNat (nat_lit 24652672320346969)),true⟩,
      ⟨(.ofNat (nat_lit 43219428402154093)),(.ofNat (nat_lit 43219428439890367)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 99215149002374)),(.ofNat (nat_lit 99215149005576)),true⟩,
      ⟨(.ofNat (nat_lit 133092352075424)),(.ofNat (nat_lit 133092352078625)),true⟩,
      ⟨(.ofNat (nat_lit 6917757573686040)),(.ofNat (nat_lit 6917757573689242)),true⟩,
      ⟨(.ofNat (nat_lit 2936733746431393)),(.ofNat (nat_lit 2936733746434595)),true⟩,
      ⟨(.ofNat (nat_lit 620029103852341)),(.ofNat (nat_lit 620029103855543)),true⟩,
      ⟨(.ofNat (nat_lit 1158661236085851)),(.ofNat (nat_lit 1158661236089053)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 41834729337135227)),(.ofNat (nat_lit 41834729367927300)),true⟩,
      ⟨(.ofNat (nat_lit 15894337067877125)),(.ofNat (nat_lit 15894337079536674)),true⟩,
      ⟨(.ofNat (nat_lit 2972173438060479)),(.ofNat (nat_lit 2972173440276899)),true⟩,
      ⟨(.ofNat (nat_lit 5497205392941290)),(.ofNat (nat_lit 5497205397053967)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 31681472155270278468)),(.ofNat (nat_lit 31681472155270278740)),true⟩⟩

theorem sums15 : chunkAt [(nat_lit 150),(nat_lit 151),(nat_lit 152),(nat_lit 153),(nat_lit 154),(nat_lit 155),(nat_lit 156),(nat_lit 157),(nat_lit 158),(nat_lit 159)] cells15 = true := by decide +kernel

noncomputable def cells16 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 89436613496994)),(.ofNat (nat_lit 89436613500196)),true⟩,
      ⟨(.ofNat (nat_lit 136300438364680)),(.ofNat (nat_lit 136300438367882)),true⟩,
      ⟨(.ofNat (nat_lit 23307210644510230)),(.ofNat (nat_lit 23307210644513431)),true⟩,
      ⟨(.ofNat (nat_lit 8610579651154239)),(.ofNat (nat_lit 8610579651157440)),true⟩,
      ⟨(.ofNat (nat_lit 1902607195463400)),(.ofNat (nat_lit 1902607195466602)),true⟩,
      ⟨(.ofNat (nat_lit 3368539896732184)),(.ofNat (nat_lit 3368539896735385)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 125973399689411630)),(.ofNat (nat_lit 125973399773688670)),true⟩,
      ⟨(.ofNat (nat_lit 47271736094639234)),(.ofNat (nat_lit 47271736134024544)),true⟩,
      ⟨(.ofNat (nat_lit 10564741535231859)),(.ofNat (nat_lit 10564741545624908)),true⟩,
      ⟨(.ofNat (nat_lit 18243245127849475)),(.ofNat (nat_lit 18243245144287162)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 55698634901742)),(.ofNat (nat_lit 55698634904943)),true⟩,
      ⟨(.ofNat (nat_lit 74601697901645)),(.ofNat (nat_lit 74601697904846)),true⟩,
      ⟨(.ofNat (nat_lit 2939238175964624)),(.ofNat (nat_lit 2939238175967825)),true⟩,
      ⟨(.ofNat (nat_lit 1187394377070745)),(.ofNat (nat_lit 1187394377073947)),true⟩,
      ⟨(.ofNat (nat_lit 286777495838275)),(.ofNat (nat_lit 286777495841477)),true⟩,
      ⟨(.ofNat (nat_lit 504251016272735)),(.ofNat (nat_lit 504251016275936)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 15226234154023047)),(.ofNat (nat_lit 15226234165289892)),true⟩,
      ⟨(.ofNat (nat_lit 5346932107348895)),(.ofNat (nat_lit 5346932111252991)),true⟩,
      ⟨(.ofNat (nat_lit 1188799894191091)),(.ofNat (nat_lit 1188799895105822)),true⟩,
      ⟨(.ofNat (nat_lit 1997177291050585)),(.ofNat (nat_lit 1997177292621644)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 29348416498079872870)),(.ofNat (nat_lit 29348416498079873142)),true⟩⟩

theorem sums16 : chunkAt [(nat_lit 160),(nat_lit 161),(nat_lit 162),(nat_lit 163),(nat_lit 164),(nat_lit 165),(nat_lit 166),(nat_lit 167),(nat_lit 168),(nat_lit 169)] cells16 = true := by decide +kernel

noncomputable def cells17 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 102796257906969)),(.ofNat (nat_lit 102796257910170)),true⟩,
      ⟨(.ofNat (nat_lit 157353527237973)),(.ofNat (nat_lit 157353527241174)),true⟩,
      ⟨(.ofNat (nat_lit 30701873695943663)),(.ofNat (nat_lit 30701873695946865)),true⟩,
      ⟨(.ofNat (nat_lit 11254985375592288)),(.ofNat (nat_lit 11254985375595490)),true⟩,
      ⟨(.ofNat (nat_lit 2513710888116833)),(.ofNat (nat_lit 2513710888120034)),true⟩,
      ⟨(.ofNat (nat_lit 4352010583377008)),(.ofNat (nat_lit 4352010583380210)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 169541764902361260)),(.ofNat (nat_lit 169541765015097350)),true⟩,
      ⟨(.ofNat (nat_lit 63201916174496937)),(.ofNat (nat_lit 63201916226825872)),true⟩,
      ⟨(.ofNat (nat_lit 14224139471664543)),(.ofNat (nat_lit 14224139485504574)),true⟩,
      ⟨(.ofNat (nat_lit 24176813474210556)),(.ofNat (nat_lit 24176813495908863)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 64543505776782)),(.ofNat (nat_lit 64543505779984)),true⟩,
      ⟨(.ofNat (nat_lit 86482469320839)),(.ofNat (nat_lit 86482469324040)),true⟩,
      ⟨(.ofNat (nat_lit 3786183929032632)),(.ofNat (nat_lit 3786183929035833)),true⟩,
      ⟨(.ofNat (nat_lit 1478176435783604)),(.ofNat (nat_lit 1478176435786805)),true⟩,
      ⟨(.ofNat (nat_lit 375539806900472)),(.ofNat (nat_lit 375539806903674)),true⟩,
      ⟨(.ofNat (nat_lit 608401247929046)),(.ofNat (nat_lit 608401247932248)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 19774272105936291)),(.ofNat (nat_lit 19774272120474396)),true⟩,
      ⟨(.ofNat (nat_lit 6735673905841666)),(.ofNat (nat_lit 6735673910707624)),true⟩,
      ⟨(.ofNat (nat_lit 1570916820091396)),(.ofNat (nat_lit 1570916821277723)),true⟩,
      ⟨(.ofNat (nat_lit 2433981000125638)),(.ofNat (nat_lit 2433981002006797)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 28908515039907220630)),(.ofNat (nat_lit 28908515039907220902)),true⟩⟩

theorem sums17 : chunkAt [(nat_lit 170),(nat_lit 171),(nat_lit 172),(nat_lit 173),(nat_lit 174),(nat_lit 175),(nat_lit 176),(nat_lit 177),(nat_lit 178),(nat_lit 179)] cells17 = true := by decide +kernel

noncomputable def cells18 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 132213577598555)),(.ofNat (nat_lit 132213577601756)),true⟩,
      ⟨(.ofNat (nat_lit 207718558468355)),(.ofNat (nat_lit 207718558471556)),true⟩,
      ⟨(.ofNat (nat_lit 55939814577590855)),(.ofNat (nat_lit 55939814577594057)),true⟩,
      ⟨(.ofNat (nat_lit 20409554199854379)),(.ofNat (nat_lit 20409554199857581)),true⟩,
      ⟨(.ofNat (nat_lit 4513200035667992)),(.ofNat (nat_lit 4513200035671194)),true⟩,
      ⟨(.ofNat (nat_lit 7822822614197889)),(.ofNat (nat_lit 7822822614201090)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 375511486923680435)),(.ofNat (nat_lit 375511487183693008)),true⟩,
      ⟨(.ofNat (nat_lit 138011274771528927)),(.ofNat (nat_lit 138011274885894868)),true⟩,
      ⟨(.ofNat (nat_lit 30572426574400601)),(.ofNat (nat_lit 30572426603646884)),true⟩,
      ⟨(.ofNat (nat_lit 52029804288807473)),(.ofNat (nat_lit 52029804334948061)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 113072058981625)),(.ofNat (nat_lit 113072058984827)),true⟩,
      ⟨(.ofNat (nat_lit 151663974315259)),(.ofNat (nat_lit 151663974318461)),true⟩,
      ⟨(.ofNat (nat_lit 8703931123557564)),(.ofNat (nat_lit 8703931123560765)),true⟩,
      ⟨(.ofNat (nat_lit 3199191781694229)),(.ofNat (nat_lit 3199191781697431)),true⟩,
      ⟨(.ofNat (nat_lit 806519404179997)),(.ofNat (nat_lit 806519404183199)),true⟩,
      ⟨(.ofNat (nat_lit 1235468181870066)),(.ofNat (nat_lit 1235468181873267)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 51456616989694984)),(.ofNat (nat_lit 51456617032886080)),true⟩,
      ⟨(.ofNat (nat_lit 16491762712791021)),(.ofNat (nat_lit 16491762726070620)),true⟩,
      ⟨(.ofNat (nat_lit 3715400021487870)),(.ofNat (nat_lit 3715400024505404)),true⟩,
      ⟨(.ofNat (nat_lit 5525439114121456)),(.ofNat (nat_lit 5525439118642012)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 28337478813163180034)),(.ofNat (nat_lit 28337478813163180306)),true⟩⟩

theorem sums18 : chunkAt [(nat_lit 180),(nat_lit 181),(nat_lit 182),(nat_lit 183),(nat_lit 184),(nat_lit 185),(nat_lit 186),(nat_lit 187),(nat_lit 188),(nat_lit 189)] cells18 = true := by decide +kernel

noncomputable def cells19 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 146518637617237)),(.ofNat (nat_lit 146518637620439)),true⟩,
      ⟨(.ofNat (nat_lit 237021584078446)),(.ofNat (nat_lit 237021584081647)),true⟩,
      ⟨(.ofNat (nat_lit 99570313946329657)),(.ofNat (nat_lit 99570313946332858)),true⟩,
      ⟨(.ofNat (nat_lit 35988693102601447)),(.ofNat (nat_lit 35988693102604648)),true⟩,
      ⟨(.ofNat (nat_lit 7941459151949814)),(.ofNat (nat_lit 7941459151953015)),true⟩,
      ⟨(.ofNat (nat_lit 13597674173994340)),(.ofNat (nat_lit 13597674173997542)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 818870037081198340)),(.ofNat (nat_lit 818870037677151416)),true⟩,
      ⟨(.ofNat (nat_lit 296450355817031544)),(.ofNat (nat_lit 296450356066367533)),true⟩,
      ⟨(.ofNat (nat_lit 65186001670287375)),(.ofNat (nat_lit 65186001732194978)),true⟩,
      ⟨(.ofNat (nat_lit 110032250996922445)),(.ofNat (nat_lit 110032251094892056)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 136699486838994)),(.ofNat (nat_lit 136699486842195)),true⟩,
      ⟨(.ofNat (nat_lit 183604066046116)),(.ofNat (nat_lit 183604066049318)),true⟩,
      ⟨(.ofNat (nat_lit 15989884744250496)),(.ofNat (nat_lit 15989884744253697)),true⟩,
      ⟨(.ofNat (nat_lit 5388369040211606)),(.ofNat (nat_lit 5388369040214808)),true⟩,
      ⟨(.ofNat (nat_lit 1384842348589982)),(.ofNat (nat_lit 1384842348593183)),true⟩,
      ⟨(.ofNat (nat_lit 1890327657051353)),(.ofNat (nat_lit 1890327657054554)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.negSucc (nat_lit 1600)),(.ofNat (nat_lit 1601)),true⟩,
      ⟨(.ofNat (nat_lit 110337047405499578)),(.ofNat (nat_lit 110337047512762535)),true⟩,
      ⟨(.ofNat (nat_lit 32514847056768559)),(.ofNat (nat_lit 32514847086697988)),true⟩,
      ⟨(.ofNat (nat_lit 7313126750468431)),(.ofNat (nat_lit 7313126757034188)),true⟩,
      ⟨(.ofNat (nat_lit 9808674558752219)),(.ofNat (nat_lit 9808674567558198)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 29733392525133669237)),(.ofNat (nat_lit 29733392525133669509)),true⟩⟩

theorem sums19 : chunkAt [(nat_lit 190),(nat_lit 191),(nat_lit 192),(nat_lit 193),(nat_lit 194),(nat_lit 195),(nat_lit 196),(nat_lit 197),(nat_lit 198),(nat_lit 199)] cells19 = true := by decide +kernel

end Domino.Motif.Bind.Page001

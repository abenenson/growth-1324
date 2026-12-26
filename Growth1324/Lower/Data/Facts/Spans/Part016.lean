module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part569
public import Growth1324.Lower.Data.Facts.Slope.Part573
public import Growth1324.Lower.Data.Facts.Slope.Part577
public import Growth1324.Lower.Data.Facts.Slope.Part581
public import Growth1324.Lower.Data.Facts.Slope.Part585
public import Growth1324.Lower.Data.Facts.Slope.Part589
public import Growth1324.Lower.Data.Facts.Slope.Part593
public import Growth1324.Lower.Data.Facts.Slope.Part597
public import Growth1324.Lower.Data.Facts.Slope.Part601
public import Growth1324.Lower.Data.Facts.Slope.Part605
public import Growth1324.Lower.Data.Facts.Slope.Part609
public import Growth1324.Lower.Data.Facts.Slope.Part613
public import Growth1324.Lower.Data.Facts.Slope.Part617
public import Growth1324.Lower.Data.Facts.Slope.Part621
public import Growth1324.Lower.Data.Facts.Slope.Part625
public import Growth1324.Lower.Data.Facts.Slope.Part629
public import Growth1324.Lower.Data.Facts.Slope.Part633
public import Growth1324.Lower.Data.Facts.Slope.Part637
public import Growth1324.Lower.Data.Facts.Slope.Part641
public import Growth1324.Lower.Data.Facts.Slope.Part645
public import Growth1324.Lower.Data.Facts.Slope.Part649
public import Growth1324.Lower.Data.Facts.Slope.Part653
public import Growth1324.Lower.Data.Facts.Slope.Part657
public import Growth1324.Lower.Data.Facts.Slope.Part661
public import Growth1324.Lower.Data.Facts.Slope.Part665
public import Growth1324.Lower.Data.Facts.Slope.Part669
public import Growth1324.Lower.Data.Facts.Slope.Part673
public import Growth1324.Lower.Data.Facts.Slope.Part677
public import Growth1324.Lower.Data.Facts.Slope.Part681

/-! # Spans of 29 pages, 569 to 681

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list569 : List Wide := [Page569.cells5681,Page569.cells5682,Page569.cells5683,Page569.cells5684,Page569.cells5685,Page569.cells5686,Page569.cells5687,Page569.cells5688,Page569.cells5689,Page569.cells5690]

noncomputable def total569 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 212862283)),(.ofNat (nat_lit 212878294)),true⟩,⟨(.ofNat (nat_lit 682586278)),(.ofNat (nat_lit 682602288)),true⟩,⟨(.ofNat (nat_lit 39176852618535)),(.ofNat (nat_lit 39176852634545)),true⟩,⟨(.ofNat (nat_lit 13885167665157)),(.ofNat (nat_lit 13885167681167)),true⟩,⟨(.ofNat (nat_lit 2973625777594)),(.ofNat (nat_lit 2973625793604)),true⟩,⟨(.ofNat (nat_lit 5126523857617)),(.ofNat (nat_lit 5126523873627)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 629139652322208)),(.ofNat (nat_lit 629139652833573)),true⟩,⟨(.ofNat (nat_lit 222879854514353)),(.ofNat (nat_lit 222879854720804)),true⟩,⟨(.ofNat (nat_lit 47940447680746)),(.ofNat (nat_lit 47940447740884)),true⟩,⟨(.ofNat (nat_lit 81402035556715)),(.ofNat (nat_lit 81402035644765)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1370762)),(.ofNat (nat_lit 1386772)),true⟩,⟨(.ofNat (nat_lit 3846350)),(.ofNat (nat_lit 3862360)),true⟩,⟨(.ofNat (nat_lit 67733046894)),(.ofNat (nat_lit 67733062904)),true⟩,⟨(.ofNat (nat_lit 29023403658)),(.ofNat (nat_lit 29023419668)),true⟩,⟨(.ofNat (nat_lit 5661410256)),(.ofNat (nat_lit 5661426266)),true⟩,⟨(.ofNat (nat_lit 11423822994)),(.ofNat (nat_lit 11423839004)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 988173559702)),(.ofNat (nat_lit 988173576944)),true⟩,⟨(.ofNat (nat_lit 406452010250)),(.ofNat (nat_lit 406452026762)),true⟩,⟨(.ofNat (nat_lit 76466443565)),(.ofNat (nat_lit 76466459667)),true⟩,⟨(.ofNat (nat_lit 152973244148)),(.ofNat (nat_lit 152973260346)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 38019595182138042738)),(.ofNat (nat_lit 38019595182138044101)),true⟩⟩

theorem page569 : Span 5681 5691 list569 total569 :=
  ⟨.link (by decide +kernel) Page569.sums5681 <|
    .link (by decide +kernel) Page569.sums5682 <|
    .link (by decide +kernel) Page569.sums5683 <|
    .link (by decide +kernel) Page569.sums5684 <|
    .link (by decide +kernel) Page569.sums5685 <|
    .link (by decide +kernel) Page569.sums5686 <|
    .link (by decide +kernel) Page569.sums5687 <|
    .link (by decide +kernel) Page569.sums5688 <|
    .link (by decide +kernel) Page569.sums5689 <|
    .link (by decide +kernel) Page569.sums5690 <| .nil 5691,
    by decide +kernel⟩

noncomputable def list573 : List Wide := [Page573.cells5721,Page573.cells5722,Page573.cells5723,Page573.cells5724,Page573.cells5725,Page573.cells5726,Page573.cells5727,Page573.cells5728,Page573.cells5729,Page573.cells5730]

noncomputable def total573 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 214669003)),(.ofNat (nat_lit 214685013)),true⟩,⟨(.ofNat (nat_lit 692734565)),(.ofNat (nat_lit 692750575)),true⟩,⟨(.ofNat (nat_lit 52894422532034)),(.ofNat (nat_lit 52894422548044)),true⟩,⟨(.ofNat (nat_lit 18679066963803)),(.ofNat (nat_lit 18679066979813)),true⟩,⟨(.ofNat (nat_lit 3990696360535)),(.ofNat (nat_lit 3990696376545)),true⟩,⟨(.ofNat (nat_lit 6856819865824)),(.ofNat (nat_lit 6856819881835)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 915667632649565)),(.ofNat (nat_lit 915667633427460)),true⟩,⟨(.ofNat (nat_lit 322977740543312)),(.ofNat (nat_lit 322977740847933)),true⟩,⟨(.ofNat (nat_lit 69275827662083)),(.ofNat (nat_lit 69275827744233)),true⟩,⟨(.ofNat (nat_lit 117338916435945)),(.ofNat (nat_lit 117338916560083)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6854141)),(.ofNat (nat_lit 6870151)),true⟩,⟨(.ofNat (nat_lit 19049891)),(.ofNat (nat_lit 19065901)),true⟩,⟨(.ofNat (nat_lit 357694931396)),(.ofNat (nat_lit 357694947406)),true⟩,⟨(.ofNat (nat_lit 149209306335)),(.ofNat (nat_lit 149209322345)),true⟩,⟨(.ofNat (nat_lit 27962563791)),(.ofNat (nat_lit 27962579801)),true⟩,⟨(.ofNat (nat_lit 55730736066)),(.ofNat (nat_lit 55730752076)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 5322014318919)),(.ofNat (nat_lit 5322014341819)),true⟩,⟨(.ofNat (nat_lit 2125943242336)),(.ofNat (nat_lit 2125943261074)),true⟩,⟨(.ofNat (nat_lit 381328194365)),(.ofNat (nat_lit 381328210856)),true⟩,⟨(.ofNat (nat_lit 756842221977)),(.ofNat (nat_lit 756842238942)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 33430835784979308817)),(.ofNat (nat_lit 33430835784979310181)),true⟩⟩

theorem page573 : Span 5721 5731 list573 total573 :=
  ⟨.link (by decide +kernel) Page573.sums5721 <|
    .link (by decide +kernel) Page573.sums5722 <|
    .link (by decide +kernel) Page573.sums5723 <|
    .link (by decide +kernel) Page573.sums5724 <|
    .link (by decide +kernel) Page573.sums5725 <|
    .link (by decide +kernel) Page573.sums5726 <|
    .link (by decide +kernel) Page573.sums5727 <|
    .link (by decide +kernel) Page573.sums5728 <|
    .link (by decide +kernel) Page573.sums5729 <|
    .link (by decide +kernel) Page573.sums5730 <| .nil 5731,
    by decide +kernel⟩

noncomputable def list577 : List Wide := [Page577.cells5761,Page577.cells5762,Page577.cells5763,Page577.cells5764,Page577.cells5765,Page577.cells5766,Page577.cells5767,Page577.cells5768,Page577.cells5769,Page577.cells5770]

noncomputable def total577 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 203831701)),(.ofNat (nat_lit 203847713)),true⟩,⟨(.ofNat (nat_lit 655679889)),(.ofNat (nat_lit 655695899)),true⟩,⟨(.ofNat (nat_lit 41870102711202)),(.ofNat (nat_lit 41870102727212)),true⟩,⟨(.ofNat (nat_lit 14813164889270)),(.ofNat (nat_lit 14813164905280)),true⟩,⟨(.ofNat (nat_lit 3168559590827)),(.ofNat (nat_lit 3168559606837)),true⟩,⟨(.ofNat (nat_lit 5443469667131)),(.ofNat (nat_lit 5443469683141)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 680468711065793)),(.ofNat (nat_lit 680468711624886)),true⟩,⟨(.ofNat (nat_lit 240589422460634)),(.ofNat (nat_lit 240589422684442)),true⟩,⟨(.ofNat (nat_lit 51683664746132)),(.ofNat (nat_lit 51683664810143)),true⟩,⟨(.ofNat (nat_lit 87551310605424)),(.ofNat (nat_lit 87551310699658)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2954155)),(.ofNat (nat_lit 2970165)),true⟩,⟨(.ofNat (nat_lit 8192208)),(.ofNat (nat_lit 8208218)),true⟩,⟨(.ofNat (nat_lit 121115043015)),(.ofNat (nat_lit 121115059025)),true⟩,⟨(.ofNat (nat_lit 48759947098)),(.ofNat (nat_lit 48759963108)),true⟩,⟨(.ofNat (nat_lit 9357865193)),(.ofNat (nat_lit 9357881203)),true⟩,⟨(.ofNat (nat_lit 17695619087)),(.ofNat (nat_lit 17695635097)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1720588371328)),(.ofNat (nat_lit 1720588389486)),true⟩,⟨(.ofNat (nat_lit 662704418793)),(.ofNat (nat_lit 662704435620)),true⟩,⟨(.ofNat (nat_lit 120997701548)),(.ofNat (nat_lit 120997717703)),true⟩,⟨(.ofNat (nat_lit 228078315128)),(.ofNat (nat_lit 228078331413)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 35983696597856596469)),(.ofNat (nat_lit 35983696597856597831)),true⟩⟩

theorem page577 : Span 5761 5771 list577 total577 :=
  ⟨.link (by decide +kernel) Page577.sums5761 <|
    .link (by decide +kernel) Page577.sums5762 <|
    .link (by decide +kernel) Page577.sums5763 <|
    .link (by decide +kernel) Page577.sums5764 <|
    .link (by decide +kernel) Page577.sums5765 <|
    .link (by decide +kernel) Page577.sums5766 <|
    .link (by decide +kernel) Page577.sums5767 <|
    .link (by decide +kernel) Page577.sums5768 <|
    .link (by decide +kernel) Page577.sums5769 <|
    .link (by decide +kernel) Page577.sums5770 <| .nil 5771,
    by decide +kernel⟩

noncomputable def list581 : List Wide := [Page581.cells5801,Page581.cells5802,Page581.cells5803,Page581.cells5804,Page581.cells5805,Page581.cells5806,Page581.cells5807,Page581.cells5808,Page581.cells5809,Page581.cells5810]

noncomputable def total581 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 223934905)),(.ofNat (nat_lit 223950916)),true⟩,⟨(.ofNat (nat_lit 722466410)),(.ofNat (nat_lit 722482421)),true⟩,⟨(.ofNat (nat_lit 51768892759150)),(.ofNat (nat_lit 51768892775160)),true⟩,⟨(.ofNat (nat_lit 18292151419208)),(.ofNat (nat_lit 18292151435218)),true⟩,⟨(.ofNat (nat_lit 3911749346931)),(.ofNat (nat_lit 3911749362941)),true⟩,⟨(.ofNat (nat_lit 6706064411671)),(.ofNat (nat_lit 6706064427681)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 858283966757861)),(.ofNat (nat_lit 858283967469278)),true⟩,⟨(.ofNat (nat_lit 303025703669295)),(.ofNat (nat_lit 303025703950255)),true⟩,⟨(.ofNat (nat_lit 65057728619402)),(.ofNat (nat_lit 65057728696435)),true⟩,⟨(.ofNat (nat_lit 110055897640803)),(.ofNat (nat_lit 110055897756249)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4397463)),(.ofNat (nat_lit 4413473)),true⟩,⟨(.ofNat (nat_lit 12233049)),(.ofNat (nat_lit 12249059)),true⟩,⟨(.ofNat (nat_lit 197896383351)),(.ofNat (nat_lit 197896399361)),true⟩,⟨(.ofNat (nat_lit 78392910417)),(.ofNat (nat_lit 78392926427)),true⟩,⟨(.ofNat (nat_lit 14976492258)),(.ofNat (nat_lit 14976508268)),true⟩,⟨(.ofNat (nat_lit 27664109025)),(.ofNat (nat_lit 27664125036)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 2762248629805)),(.ofNat (nat_lit 2762248649238)),true⟩,⟨(.ofNat (nat_lit 1047841881938)),(.ofNat (nat_lit 1047841899231)),true⟩,⟨(.ofNat (nat_lit 189932204216)),(.ofNat (nat_lit 189932220453)),true⟩,⟨(.ofNat (nat_lit 351000049056)),(.ofNat (nat_lit 351000065487)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 34159989736128725997)),(.ofNat (nat_lit 34159989736128727362)),true⟩⟩

theorem page581 : Span 5801 5811 list581 total581 :=
  ⟨.link (by decide +kernel) Page581.sums5801 <|
    .link (by decide +kernel) Page581.sums5802 <|
    .link (by decide +kernel) Page581.sums5803 <|
    .link (by decide +kernel) Page581.sums5804 <|
    .link (by decide +kernel) Page581.sums5805 <|
    .link (by decide +kernel) Page581.sums5806 <|
    .link (by decide +kernel) Page581.sums5807 <|
    .link (by decide +kernel) Page581.sums5808 <|
    .link (by decide +kernel) Page581.sums5809 <|
    .link (by decide +kernel) Page581.sums5810 <| .nil 5811,
    by decide +kernel⟩

noncomputable def list585 : List Wide := [Page585.cells5841,Page585.cells5842,Page585.cells5843,Page585.cells5844,Page585.cells5845,Page585.cells5846,Page585.cells5847,Page585.cells5848,Page585.cells5849,Page585.cells5850]

noncomputable def total585 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 204916520)),(.ofNat (nat_lit 204932530)),true⟩,⟨(.ofNat (nat_lit 660040693)),(.ofNat (nat_lit 660056703)),true⟩,⟨(.ofNat (nat_lit 46262717143436)),(.ofNat (nat_lit 46262717159446)),true⟩,⟨(.ofNat (nat_lit 16354763694427)),(.ofNat (nat_lit 16354763710437)),true⟩,⟨(.ofNat (nat_lit 3496452583289)),(.ofNat (nat_lit 3496452599299)),true⟩,⟨(.ofNat (nat_lit 5993057395010)),(.ofNat (nat_lit 5993057411021)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 756487424092040)),(.ofNat (nat_lit 756487424717580)),true⟩,⟨(.ofNat (nat_lit 267194523658898)),(.ofNat (nat_lit 267194523907521)),true⟩,⟨(.ofNat (nat_lit 57363334446541)),(.ofNat (nat_lit 57363334516188)),true⟩,⟨(.ofNat (nat_lit 97028750839615)),(.ofNat (nat_lit 97028750942962)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4843273)),(.ofNat (nat_lit 4859283)),true⟩,⟨(.ofNat (nat_lit 13432993)),(.ofNat (nat_lit 13449003)),true⟩,⟨(.ofNat (nat_lit 199116876938)),(.ofNat (nat_lit 199116892948)),true⟩,⟨(.ofNat (nat_lit 78310967011)),(.ofNat (nat_lit 78310983021)),true⟩,⟨(.ofNat (nat_lit 14868910970)),(.ofNat (nat_lit 14868926980)),true⟩,⟨(.ofNat (nat_lit 27151803382)),(.ofNat (nat_lit 27151819392)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 2705152985847)),(.ofNat (nat_lit 2705153005158)),true⟩,⟨(.ofNat (nat_lit 1019136728630)),(.ofNat (nat_lit 1019136745870)),true⟩,⟨(.ofNat (nat_lit 183252208107)),(.ofNat (nat_lit 183252224333)),true⟩,⟨(.ofNat (nat_lit 335806472806)),(.ofNat (nat_lit 335806489214)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 30916258862638263691)),(.ofNat (nat_lit 30916258862638265052)),true⟩⟩

theorem page585 : Span 5841 5851 list585 total585 :=
  ⟨.link (by decide +kernel) Page585.sums5841 <|
    .link (by decide +kernel) Page585.sums5842 <|
    .link (by decide +kernel) Page585.sums5843 <|
    .link (by decide +kernel) Page585.sums5844 <|
    .link (by decide +kernel) Page585.sums5845 <|
    .link (by decide +kernel) Page585.sums5846 <|
    .link (by decide +kernel) Page585.sums5847 <|
    .link (by decide +kernel) Page585.sums5848 <|
    .link (by decide +kernel) Page585.sums5849 <|
    .link (by decide +kernel) Page585.sums5850 <| .nil 5851,
    by decide +kernel⟩

noncomputable def list589 : List Wide := [Page589.cells5881,Page589.cells5882,Page589.cells5883,Page589.cells5884,Page589.cells5885,Page589.cells5886,Page589.cells5887,Page589.cells5888,Page589.cells5889,Page589.cells5890]

noncomputable def total589 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 217040982)),(.ofNat (nat_lit 217056992)),true⟩,⟨(.ofNat (nat_lit 705483549)),(.ofNat (nat_lit 705499559)),true⟩,⟨(.ofNat (nat_lit 63781656488926)),(.ofNat (nat_lit 63781656504936)),true⟩,⟨(.ofNat (nat_lit 22347513218231)),(.ofNat (nat_lit 22347513234242)),true⟩,⟨(.ofNat (nat_lit 4813298250694)),(.ofNat (nat_lit 4813298266705)),true⟩,⟨(.ofNat (nat_lit 8172488486263)),(.ofNat (nat_lit 8172488502273)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1108873735192359)),(.ofNat (nat_lit 1108873736128034)),true⟩,⟨(.ofNat (nat_lit 389375119060983)),(.ofNat (nat_lit 389375119424158)),true⟩,⟨(.ofNat (nat_lit 83969319523926)),(.ofNat (nat_lit 83969319619904)),true⟩,⟨(.ofNat (nat_lit 141256589931768)),(.ofNat (nat_lit 141256590077869)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 30003494)),(.ofNat (nat_lit 30019504)),true⟩,⟨(.ofNat (nat_lit 83034226)),(.ofNat (nat_lit 83050236)),true⟩,⟨(.ofNat (nat_lit 890508574979)),(.ofNat (nat_lit 890508590989)),true⟩,⟨(.ofNat (nat_lit 325715215664)),(.ofNat (nat_lit 325715231675)),true⟩,⟨(.ofNat (nat_lit 73625512712)),(.ofNat (nat_lit 73625528722)),true⟩,⟨(.ofNat (nat_lit 126798718679)),(.ofNat (nat_lit 126798734689)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 11951580241526)),(.ofNat (nat_lit 11951580274325)),true⟩,⟨(.ofNat (nat_lit 4127400924908)),(.ofNat (nat_lit 4127400946550)),true⟩,⟨(.ofNat (nat_lit 898447204938)),(.ofNat (nat_lit 898447222153)),true⟩,⟨(.ofNat (nat_lit 1521286768547)),(.ofNat (nat_lit 1521286786593)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27653469228496335884)),(.ofNat (nat_lit 27653469228496337251)),true⟩⟩

theorem page589 : Span 5881 5891 list589 total589 :=
  ⟨.link (by decide +kernel) Page589.sums5881 <|
    .link (by decide +kernel) Page589.sums5882 <|
    .link (by decide +kernel) Page589.sums5883 <|
    .link (by decide +kernel) Page589.sums5884 <|
    .link (by decide +kernel) Page589.sums5885 <|
    .link (by decide +kernel) Page589.sums5886 <|
    .link (by decide +kernel) Page589.sums5887 <|
    .link (by decide +kernel) Page589.sums5888 <|
    .link (by decide +kernel) Page589.sums5889 <|
    .link (by decide +kernel) Page589.sums5890 <| .nil 5891,
    by decide +kernel⟩

noncomputable def list593 : List Wide := [Page593.cells5921,Page593.cells5922,Page593.cells5923,Page593.cells5924,Page593.cells5925,Page593.cells5926,Page593.cells5927,Page593.cells5928,Page593.cells5929,Page593.cells5930]

noncomputable def total593 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 188911762)),(.ofNat (nat_lit 188927772)),true⟩,⟨(.ofNat (nat_lit 614916579)),(.ofNat (nat_lit 614932589)),true⟩,⟨(.ofNat (nat_lit 60191791217978)),(.ofNat (nat_lit 60191791233988)),true⟩,⟨(.ofNat (nat_lit 21054583742610)),(.ofNat (nat_lit 21054583758621)),true⟩,⟨(.ofNat (nat_lit 4533682437295)),(.ofNat (nat_lit 4533682453305)),true⟩,⟨(.ofNat (nat_lit 7666137424622)),(.ofNat (nat_lit 7666137440632)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1057350068214404)),(.ofNat (nat_lit 1057350069116401)),true⟩,⟨(.ofNat (nat_lit 370719676078082)),(.ofNat (nat_lit 370719676427306)),true⟩,⟨(.ofNat (nat_lit 79891810878725)),(.ofNat (nat_lit 79891810971325)),true⟩,⟨(.ofNat (nat_lit 134079074210263)),(.ofNat (nat_lit 134079074350635)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 24057096)),(.ofNat (nat_lit 24073106)),true⟩,⟨(.ofNat (nat_lit 66586294)),(.ofNat (nat_lit 66602304)),true⟩,⟨(.ofNat (nat_lit 859288611524)),(.ofNat (nat_lit 859288627535)),true⟩,⟨(.ofNat (nat_lit 294127383373)),(.ofNat (nat_lit 294127399383)),true⟩,⟨(.ofNat (nat_lit 67299709963)),(.ofNat (nat_lit 67299725973)),true⟩,⟨(.ofNat (nat_lit 105085244829)),(.ofNat (nat_lit 105085260839)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 11758907493597)),(.ofNat (nat_lit 11758907526604)),true⟩,⟨(.ofNat (nat_lit 3791895320070)),(.ofNat (nat_lit 3791895341379)),true⟩,⟨(.ofNat (nat_lit 827342547611)),(.ofNat (nat_lit 827342564748)),true⟩,⟨(.ofNat (nat_lit 1274446352108)),(.ofNat (nat_lit 1274446369845)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23231904260885569198)),(.ofNat (nat_lit 23231904260885570563)),true⟩⟩

theorem page593 : Span 5921 5931 list593 total593 :=
  ⟨.link (by decide +kernel) Page593.sums5921 <|
    .link (by decide +kernel) Page593.sums5922 <|
    .link (by decide +kernel) Page593.sums5923 <|
    .link (by decide +kernel) Page593.sums5924 <|
    .link (by decide +kernel) Page593.sums5925 <|
    .link (by decide +kernel) Page593.sums5926 <|
    .link (by decide +kernel) Page593.sums5927 <|
    .link (by decide +kernel) Page593.sums5928 <|
    .link (by decide +kernel) Page593.sums5929 <|
    .link (by decide +kernel) Page593.sums5930 <| .nil 5931,
    by decide +kernel⟩

noncomputable def list597 : List Wide := [Page597.cells5961,Page597.cells5962,Page597.cells5963,Page597.cells5964,Page597.cells5965,Page597.cells5966,Page597.cells5967,Page597.cells5968,Page597.cells5969,Page597.cells5970]

noncomputable def total597 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 234950672)),(.ofNat (nat_lit 234966683)),true⟩,⟨(.ofNat (nat_lit 765368613)),(.ofNat (nat_lit 765384624)),true⟩,⟨(.ofNat (nat_lit 75121310206419)),(.ofNat (nat_lit 75121310222429)),true⟩,⟨(.ofNat (nat_lit 26229785871056)),(.ofNat (nat_lit 26229785887067)),true⟩,⟨(.ofNat (nat_lit 5655524268105)),(.ofNat (nat_lit 5655524284115)),true⟩,⟨(.ofNat (nat_lit 9539971874099)),(.ofNat (nat_lit 9539971890109)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1315749733515232)),(.ofNat (nat_lit 1315749734632893)),true⟩,⟨(.ofNat (nat_lit 460828518905984)),(.ofNat (nat_lit 460828519335982)),true⟩,⟨(.ofNat (nat_lit 99385849022514)),(.ofNat (nat_lit 99385849133770)),true⟩,⟨(.ofNat (nat_lit 166560345431516)),(.ofNat (nat_lit 166560345601991)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 27091076)),(.ofNat (nat_lit 27107086)),true⟩,⟨(.ofNat (nat_lit 74994063)),(.ofNat (nat_lit 75010073)),true⟩,⟨(.ofNat (nat_lit 979695176078)),(.ofNat (nat_lit 979695192088)),true⟩,⟨(.ofNat (nat_lit 318296118850)),(.ofNat (nat_lit 318296134860)),true⟩,⟨(.ofNat (nat_lit 75977791876)),(.ofNat (nat_lit 75977807886)),true⟩,⟨(.ofNat (nat_lit 112597262734)),(.ofNat (nat_lit 112597278744)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 13381864932735)),(.ofNat (nat_lit 13381864968047)),true⟩,⟨(.ofNat (nat_lit 4086462836989)),(.ofNat (nat_lit 4086462858671)),true⟩,⟨(.ofNat (nat_lit 927291102660)),(.ofNat (nat_lit 927291119922)),true⟩,⟨(.ofNat (nat_lit 1352239638048)),(.ofNat (nat_lit 1352239655869)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27299210537791425363)),(.ofNat (nat_lit 27299210537791426727)),true⟩⟩

theorem page597 : Span 5961 5971 list597 total597 :=
  ⟨.link (by decide +kernel) Page597.sums5961 <|
    .link (by decide +kernel) Page597.sums5962 <|
    .link (by decide +kernel) Page597.sums5963 <|
    .link (by decide +kernel) Page597.sums5964 <|
    .link (by decide +kernel) Page597.sums5965 <|
    .link (by decide +kernel) Page597.sums5966 <|
    .link (by decide +kernel) Page597.sums5967 <|
    .link (by decide +kernel) Page597.sums5968 <|
    .link (by decide +kernel) Page597.sums5969 <|
    .link (by decide +kernel) Page597.sums5970 <| .nil 5971,
    by decide +kernel⟩

noncomputable def list601 : List Wide := [Page601.cells6001,Page601.cells6002,Page601.cells6003,Page601.cells6004,Page601.cells6005,Page601.cells6006,Page601.cells6007,Page601.cells6008,Page601.cells6009,Page601.cells6010]

noncomputable def total601 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 257287132)),(.ofNat (nat_lit 257303142)),true⟩,⟨(.ofNat (nat_lit 839554866)),(.ofNat (nat_lit 839570876)),true⟩,⟨(.ofNat (nat_lit 89447734616548)),(.ofNat (nat_lit 89447734632558)),true⟩,⟨(.ofNat (nat_lit 31220657468409)),(.ofNat (nat_lit 31220657484420)),true⟩,⟨(.ofNat (nat_lit 6728443721994)),(.ofNat (nat_lit 6728443738005)),true⟩,⟨(.ofNat (nat_lit 11330237639008)),(.ofNat (nat_lit 11330237655018)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1585954592948492)),(.ofNat (nat_lit 1585954594306451)),true⟩,⟨(.ofNat (nat_lit 555063292139879)),(.ofNat (nat_lit 555063292658775)),true⟩,⟨(.ofNat (nat_lit 119619622934326)),(.ofNat (nat_lit 119619623065765)),true⟩,⟨(.ofNat (nat_lit 200277235802759)),(.ofNat (nat_lit 200277236005896)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 17187758)),(.ofNat (nat_lit 17203768)),true⟩,⟨(.ofNat (nat_lit 47560799)),(.ofNat (nat_lit 47576810)),true⟩,⟨(.ofNat (nat_lit 794994655927)),(.ofNat (nat_lit 794994671938)),true⟩,⟨(.ofNat (nat_lit 250733983395)),(.ofNat (nat_lit 250733999405)),true⟩,⟨(.ofNat (nat_lit 59125799445)),(.ofNat (nat_lit 59125815455)),true⟩,⟨(.ofNat (nat_lit 83002978674)),(.ofNat (nat_lit 83002994684)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 11193245842586)),(.ofNat (nat_lit 11193245875276)),true⟩,⟨(.ofNat (nat_lit 3314513988049)),(.ofNat (nat_lit 3314514008812)),true⟩,⟨(.ofNat (nat_lit 738205087095)),(.ofNat (nat_lit 738205104130)),true⟩,⟨(.ofNat (nat_lit 1025213004488)),(.ofNat (nat_lit 1025213021914)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 29828133514956357697)),(.ofNat (nat_lit 29828133514956359062)),true⟩⟩

theorem page601 : Span 6001 6011 list601 total601 :=
  ⟨.link (by decide +kernel) Page601.sums6001 <|
    .link (by decide +kernel) Page601.sums6002 <|
    .link (by decide +kernel) Page601.sums6003 <|
    .link (by decide +kernel) Page601.sums6004 <|
    .link (by decide +kernel) Page601.sums6005 <|
    .link (by decide +kernel) Page601.sums6006 <|
    .link (by decide +kernel) Page601.sums6007 <|
    .link (by decide +kernel) Page601.sums6008 <|
    .link (by decide +kernel) Page601.sums6009 <|
    .link (by decide +kernel) Page601.sums6010 <| .nil 6011,
    by decide +kernel⟩

noncomputable def list605 : List Wide := [Page605.cells6041,Page605.cells6042,Page605.cells6043,Page605.cells6044,Page605.cells6045,Page605.cells6046,Page605.cells6047,Page605.cells6048,Page605.cells6049,Page605.cells6050]

noncomputable def total605 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 241180142)),(.ofNat (nat_lit 241196152)),true⟩,⟨(.ofNat (nat_lit 785030687)),(.ofNat (nat_lit 785046698)),true⟩,⟨(.ofNat (nat_lit 78654085676131)),(.ofNat (nat_lit 78654085692141)),true⟩,⟨(.ofNat (nat_lit 27438278308528)),(.ofNat (nat_lit 27438278324538)),true⟩,⟨(.ofNat (nat_lit 5917262537279)),(.ofNat (nat_lit 5917262553289)),true⟩,⟨(.ofNat (nat_lit 9947962705609)),(.ofNat (nat_lit 9947962721621)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1360598003984054)),(.ofNat (nat_lit 1360598005133200)),true⟩,⟨(.ofNat (nat_lit 476321730043934)),(.ofNat (nat_lit 476321730485966)),true⟩,⟨(.ofNat (nat_lit 102729716585807)),(.ofNat (nat_lit 102729716699911)),true⟩,⟨(.ofNat (nat_lit 171865080123334)),(.ofNat (nat_lit 171865080298116)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16602622)),(.ofNat (nat_lit 16618632)),true⟩,⟨(.ofNat (nat_lit 45963212)),(.ofNat (nat_lit 45979222)),true⟩,⟨(.ofNat (nat_lit 702951581362)),(.ofNat (nat_lit 702951597373)),true⟩,⟨(.ofNat (nat_lit 216678153754)),(.ofNat (nat_lit 216678169764)),true⟩,⟨(.ofNat (nat_lit 51756120694)),(.ofNat (nat_lit 51756136704)),true⟩,⟨(.ofNat (nat_lit 70406339219)),(.ofNat (nat_lit 70406355229)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 9608176541802)),(.ofNat (nat_lit 9608176571785)),true⟩,⟨(.ofNat (nat_lit 2786929216423)),(.ofNat (nat_lit 2786929236330)),true⟩,⟨(.ofNat (nat_lit 627027320190)),(.ofNat (nat_lit 627027337041)),true⟩,⟨(.ofNat (nat_lit 844960125922)),(.ofNat (nat_lit 844960143064)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 26441698706580919625)),(.ofNat (nat_lit 26441698706580920991)),true⟩⟩

theorem page605 : Span 6041 6051 list605 total605 :=
  ⟨.link (by decide +kernel) Page605.sums6041 <|
    .link (by decide +kernel) Page605.sums6042 <|
    .link (by decide +kernel) Page605.sums6043 <|
    .link (by decide +kernel) Page605.sums6044 <|
    .link (by decide +kernel) Page605.sums6045 <|
    .link (by decide +kernel) Page605.sums6046 <|
    .link (by decide +kernel) Page605.sums6047 <|
    .link (by decide +kernel) Page605.sums6048 <|
    .link (by decide +kernel) Page605.sums6049 <|
    .link (by decide +kernel) Page605.sums6050 <| .nil 6051,
    by decide +kernel⟩

noncomputable def list609 : List Wide := [Page609.cells6081,Page609.cells6082,Page609.cells6083,Page609.cells6084,Page609.cells6085,Page609.cells6086,Page609.cells6087,Page609.cells6088,Page609.cells6089,Page609.cells6090]

noncomputable def total609 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 192574500)),(.ofNat (nat_lit 192590510)),true⟩,⟨(.ofNat (nat_lit 626868289)),(.ofNat (nat_lit 626884299)),true⟩,⟨(.ofNat (nat_lit 66860786660302)),(.ofNat (nat_lit 66860786676312)),true⟩,⟨(.ofNat (nat_lit 23317348872399)),(.ofNat (nat_lit 23317348888409)),true⟩,⟨(.ofNat (nat_lit 5025195938389)),(.ofNat (nat_lit 5025195954399)),true⟩,⟨(.ofNat (nat_lit 8442488081700)),(.ofNat (nat_lit 8442488097710)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1158036971723654)),(.ofNat (nat_lit 1158036972707178)),true⟩,⟨(.ofNat (nat_lit 405310080336535)),(.ofNat (nat_lit 405310080716030)),true⟩,⟨(.ofNat (nat_lit 87373977451050)),(.ofNat (nat_lit 87373977550688)),true⟩,⟨(.ofNat (nat_lit 146133476051286)),(.ofNat (nat_lit 146133476202638)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 16077672)),(.ofNat (nat_lit 16093682)),true⟩,⟨(.ofNat (nat_lit 44450578)),(.ofNat (nat_lit 44466588)),true⟩,⟨(.ofNat (nat_lit 678919487288)),(.ofNat (nat_lit 678919503298)),true⟩,⟨(.ofNat (nat_lit 206437740138)),(.ofNat (nat_lit 206437756148)),true⟩,⟨(.ofNat (nat_lit 48779606390)),(.ofNat (nat_lit 48779622400)),true⟩,⟨(.ofNat (nat_lit 65019770689)),(.ofNat (nat_lit 65019786700)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 9133607499292)),(.ofNat (nat_lit 9133607528487)),true⟩,⟨(.ofNat (nat_lit 2614644073452)),(.ofNat (nat_lit 2614644093089)),true⟩,⟨(.ofNat (nat_lit 580250423167)),(.ofNat (nat_lit 580250439949)),true⟩,⟨(.ofNat (nat_lit 768855813299)),(.ofNat (nat_lit 768855830331)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 20694566223063423939)),(.ofNat (nat_lit 20694566223063425307)),true⟩⟩

theorem page609 : Span 6081 6091 list609 total609 :=
  ⟨.link (by decide +kernel) Page609.sums6081 <|
    .link (by decide +kernel) Page609.sums6082 <|
    .link (by decide +kernel) Page609.sums6083 <|
    .link (by decide +kernel) Page609.sums6084 <|
    .link (by decide +kernel) Page609.sums6085 <|
    .link (by decide +kernel) Page609.sums6086 <|
    .link (by decide +kernel) Page609.sums6087 <|
    .link (by decide +kernel) Page609.sums6088 <|
    .link (by decide +kernel) Page609.sums6089 <|
    .link (by decide +kernel) Page609.sums6090 <| .nil 6091,
    by decide +kernel⟩

noncomputable def list613 : List Wide := [Page613.cells6121,Page613.cells6122,Page613.cells6123,Page613.cells6124,Page613.cells6125,Page613.cells6126,Page613.cells6127,Page613.cells6128,Page613.cells6129,Page613.cells6130]

noncomputable def total613 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 257451939)),(.ofNat (nat_lit 257467949)),true⟩,⟨(.ofNat (nat_lit 841631867)),(.ofNat (nat_lit 841647879)),true⟩,⟨(.ofNat (nat_lit 99306817829942)),(.ofNat (nat_lit 99306817845952)),true⟩,⟨(.ofNat (nat_lit 34625268226569)),(.ofNat (nat_lit 34625268242579)),true⟩,⟨(.ofNat (nat_lit 7457003736951)),(.ofNat (nat_lit 7457003752961)),true⟩,⟨(.ofNat (nat_lit 12528659299984)),(.ofNat (nat_lit 12528659315994)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1779624276108683)),(.ofNat (nat_lit 1779624277647734)),true⟩,⟨(.ofNat (nat_lit 622163535892136)),(.ofNat (nat_lit 622163536477180)),true⟩,⟨(.ofNat (nat_lit 133961694310999)),(.ofNat (nat_lit 133961694457315)),true⟩,⟨(.ofNat (nat_lit 224025100770789)),(.ofNat (nat_lit 224025100997948)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 19798646)),(.ofNat (nat_lit 19814657)),true⟩,⟨(.ofNat (nat_lit 54753443)),(.ofNat (nat_lit 54769453)),true⟩,⟨(.ofNat (nat_lit 1049203691448)),(.ofNat (nat_lit 1049203707458)),true⟩,⟨(.ofNat (nat_lit 317038857143)),(.ofNat (nat_lit 317038873153)),true⟩,⟨(.ofNat (nat_lit 74025808683)),(.ofNat (nat_lit 74025824693)),true⟩,⟨(.ofNat (nat_lit 97457220361)),(.ofNat (nat_lit 97457236371)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 14670102695022)),(.ofNat (nat_lit 14670102732973)),true⟩,⟨(.ofNat (nat_lit 4165566161980)),(.ofNat (nat_lit 4165566183991)),true⟩,⟨(.ofNat (nat_lit 911029040325)),(.ofNat (nat_lit 911029057595)),true⟩,⟨(.ofNat (nat_lit 1195919575539)),(.ofNat (nat_lit 1195919593202)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25250842486781515611)),(.ofNat (nat_lit 25250842486781516978)),true⟩⟩

theorem page613 : Span 6121 6131 list613 total613 :=
  ⟨.link (by decide +kernel) Page613.sums6121 <|
    .link (by decide +kernel) Page613.sums6122 <|
    .link (by decide +kernel) Page613.sums6123 <|
    .link (by decide +kernel) Page613.sums6124 <|
    .link (by decide +kernel) Page613.sums6125 <|
    .link (by decide +kernel) Page613.sums6126 <|
    .link (by decide +kernel) Page613.sums6127 <|
    .link (by decide +kernel) Page613.sums6128 <|
    .link (by decide +kernel) Page613.sums6129 <|
    .link (by decide +kernel) Page613.sums6130 <| .nil 6131,
    by decide +kernel⟩

noncomputable def list617 : List Wide := [Page617.cells6161,Page617.cells6162,Page617.cells6163,Page617.cells6164,Page617.cells6165,Page617.cells6166,Page617.cells6167,Page617.cells6168,Page617.cells6169,Page617.cells6170]

noncomputable def total617 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 307225634)),(.ofNat (nat_lit 307241644)),true⟩,⟨(.ofNat (nat_lit 1009540683)),(.ofNat (nat_lit 1009556693)),true⟩,⟨(.ofNat (nat_lit 145994600022006)),(.ofNat (nat_lit 145994600038016)),true⟩,⟨(.ofNat (nat_lit 50853069441238)),(.ofNat (nat_lit 50853069457248)),true⟩,⟨(.ofNat (nat_lit 10940598167750)),(.ofNat (nat_lit 10940598183760)),true⟩,⟨(.ofNat (nat_lit 18372879330367)),(.ofNat (nat_lit 18372879346378)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 2762938771532218)),(.ofNat (nat_lit 2762938774002078)),true⟩,⟨(.ofNat (nat_lit 964172408903672)),(.ofNat (nat_lit 964172409829129)),true⟩,⟨(.ofNat (nat_lit 207272442555486)),(.ofNat (nat_lit 207272442778356)),true⟩,⟨(.ofNat (nat_lit 346502445221566)),(.ofNat (nat_lit 346502445573431)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 27830913)),(.ofNat (nat_lit 27846924)),true⟩,⟨(.ofNat (nat_lit 77094104)),(.ofNat (nat_lit 77110115)),true⟩,⟨(.ofNat (nat_lit 1874343828933)),(.ofNat (nat_lit 1874343844943)),true⟩,⟨(.ofNat (nat_lit 564923357499)),(.ofNat (nat_lit 564923373509)),true⟩,⟨(.ofNat (nat_lit 131070009134)),(.ofNat (nat_lit 131070025145)),true⟩,⟨(.ofNat (nat_lit 171527793903)),(.ofNat (nat_lit 171527809913)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 27124428417659)),(.ofNat (nat_lit 27124428475473)),true⟩,⟨(.ofNat (nat_lit 7673737073091)),(.ofNat (nat_lit 7673737100511)),true⟩,⟨(.ofNat (nat_lit 1665920124781)),(.ofNat (nat_lit 1665920143176)),true⟩,⟨(.ofNat (nat_lit 2178599961428)),(.ofNat (nat_lit 2178599980554)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27439751941655064524)),(.ofNat (nat_lit 27439751941655065888)),true⟩⟩

theorem page617 : Span 6161 6171 list617 total617 :=
  ⟨.link (by decide +kernel) Page617.sums6161 <|
    .link (by decide +kernel) Page617.sums6162 <|
    .link (by decide +kernel) Page617.sums6163 <|
    .link (by decide +kernel) Page617.sums6164 <|
    .link (by decide +kernel) Page617.sums6165 <|
    .link (by decide +kernel) Page617.sums6166 <|
    .link (by decide +kernel) Page617.sums6167 <|
    .link (by decide +kernel) Page617.sums6168 <|
    .link (by decide +kernel) Page617.sums6169 <|
    .link (by decide +kernel) Page617.sums6170 <| .nil 6171,
    by decide +kernel⟩

noncomputable def list621 : List Wide := [Page621.cells6201,Page621.cells6202,Page621.cells6203,Page621.cells6204,Page621.cells6205,Page621.cells6206,Page621.cells6207,Page621.cells6208,Page621.cells6209,Page621.cells6210]

noncomputable def total621 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 64512290)),(.ofNat (nat_lit 64528300)),true⟩,⟨(.ofNat (nat_lit 217749986)),(.ofNat (nat_lit 217765996)),true⟩,⟨(.ofNat (nat_lit 21341294351185)),(.ofNat (nat_lit 21341294367195)),true⟩,⟨(.ofNat (nat_lit 7570619093305)),(.ofNat (nat_lit 7570619109315)),true⟩,⟨(.ofNat (nat_lit 1624001252688)),(.ofNat (nat_lit 1624001268698)),true⟩,⟨(.ofNat (nat_lit 2801243769301)),(.ofNat (nat_lit 2801243785311)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 356151604306953)),(.ofNat (nat_lit 356151604601650)),true⟩,⟨(.ofNat (nat_lit 126348982953481)),(.ofNat (nat_lit 126348983076469)),true⟩,⟨(.ofNat (nat_lit 27211590349604)),(.ofNat (nat_lit 27211590390405)),true⟩,⟨(.ofNat (nat_lit 46272498085720)),(.ofNat (nat_lit 46272498142279)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 9327)),(.ofNat (nat_lit 25337)),true⟩,⟨(.ofNat (nat_lit 44696)),(.ofNat (nat_lit 60706)),true⟩,⟨(.ofNat (nat_lit 2778026205)),(.ofNat (nat_lit 2778042215)),true⟩,⟨(.ofNat (nat_lit 1347024853)),(.ofNat (nat_lit 1347040863)),true⟩,⟨(.ofNat (nat_lit 255456265)),(.ofNat (nat_lit 255472275)),true⟩,⟨(.ofNat (nat_lit 574882190)),(.ofNat (nat_lit 574898200)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 45848529346)),(.ofNat (nat_lit 45848545395)),true⟩,⟨(.ofNat (nat_lit 21560498819)),(.ofNat (nat_lit 21560514848)),true⟩,⟨(.ofNat (nat_lit 4009743154)),(.ofNat (nat_lit 4009759168)),true⟩,⟨(.ofNat (nat_lit 8914108651)),(.ofNat (nat_lit 8914124669)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 49462575688651157851)),(.ofNat (nat_lit 49462575688651159218)),true⟩⟩

theorem page621 : Span 6201 6211 list621 total621 :=
  ⟨.link (by decide +kernel) Page621.sums6201 <|
    .link (by decide +kernel) Page621.sums6202 <|
    .link (by decide +kernel) Page621.sums6203 <|
    .link (by decide +kernel) Page621.sums6204 <|
    .link (by decide +kernel) Page621.sums6205 <|
    .link (by decide +kernel) Page621.sums6206 <|
    .link (by decide +kernel) Page621.sums6207 <|
    .link (by decide +kernel) Page621.sums6208 <|
    .link (by decide +kernel) Page621.sums6209 <|
    .link (by decide +kernel) Page621.sums6210 <| .nil 6211,
    by decide +kernel⟩

noncomputable def list625 : List Wide := [Page625.cells6241,Page625.cells6242,Page625.cells6243,Page625.cells6244,Page625.cells6245,Page625.cells6246,Page625.cells6247,Page625.cells6248,Page625.cells6249,Page625.cells6250]

noncomputable def total625 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 58614446)),(.ofNat (nat_lit 58630457)),true⟩,⟨(.ofNat (nat_lit 197883010)),(.ofNat (nat_lit 197899020)),true⟩,⟨(.ofNat (nat_lit 20707904456766)),(.ofNat (nat_lit 20707904472778)),true⟩,⟨(.ofNat (nat_lit 7294855942966)),(.ofNat (nat_lit 7294855958976)),true⟩,⟨(.ofNat (nat_lit 1583899706021)),(.ofNat (nat_lit 1583899722032)),true⟩,⟨(.ofNat (nat_lit 2686308557477)),(.ofNat (nat_lit 2686308573487)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 344351288336025)),(.ofNat (nat_lit 344351288620392)),true⟩,⟨(.ofNat (nat_lit 121616390271923)),(.ofNat (nat_lit 121616390390713)),true⟩,⟨(.ofNat (nat_lit 26412028026026)),(.ofNat (nat_lit 26412028066006)),true⟩,⟨(.ofNat (nat_lit 44415000546914)),(.ofNat (nat_lit 44415000601836)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2500)),(.ofNat (nat_lit 18510)),true⟩,⟨(.ofNat (nat_lit 23036)),(.ofNat (nat_lit 39046)),true⟩,⟨(.ofNat (nat_lit 691242953)),(.ofNat (nat_lit 691258963)),true⟩,⟨(.ofNat (nat_lit 320208172)),(.ofNat (nat_lit 320224182)),true⟩,⟨(.ofNat (nat_lit 74516938)),(.ofNat (nat_lit 74532948)),true⟩,⟨(.ofNat (nat_lit 142112280)),(.ofNat (nat_lit 142128290)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 10045742408)),(.ofNat (nat_lit 10045758425)),true⟩,⟨(.ofNat (nat_lit 4507286039)),(.ofNat (nat_lit 4507302054)),true⟩,⟨(.ofNat (nat_lit 1034143300)),(.ofNat (nat_lit 1034159310)),true⟩,⟨(.ofNat (nat_lit 1937031121)),(.ofNat (nat_lit 1937047133)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 48343056627302632258)),(.ofNat (nat_lit 48343056627302633624)),true⟩⟩

theorem page625 : Span 6241 6251 list625 total625 :=
  ⟨.link (by decide +kernel) Page625.sums6241 <|
    .link (by decide +kernel) Page625.sums6242 <|
    .link (by decide +kernel) Page625.sums6243 <|
    .link (by decide +kernel) Page625.sums6244 <|
    .link (by decide +kernel) Page625.sums6245 <|
    .link (by decide +kernel) Page625.sums6246 <|
    .link (by decide +kernel) Page625.sums6247 <|
    .link (by decide +kernel) Page625.sums6248 <|
    .link (by decide +kernel) Page625.sums6249 <|
    .link (by decide +kernel) Page625.sums6250 <| .nil 6251,
    by decide +kernel⟩

noncomputable def list629 : List Wide := [Page629.cells6281,Page629.cells6282,Page629.cells6283,Page629.cells6284,Page629.cells6285,Page629.cells6286,Page629.cells6287,Page629.cells6288,Page629.cells6289,Page629.cells6290]

noncomputable def total629 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 71810210)),(.ofNat (nat_lit 71826220)),true⟩,⟨(.ofNat (nat_lit 241553711)),(.ofNat (nat_lit 241569722)),true⟩,⟨(.ofNat (nat_lit 23488140153657)),(.ofNat (nat_lit 23488140169667)),true⟩,⟨(.ofNat (nat_lit 8262014721876)),(.ofNat (nat_lit 8262014737886)),true⟩,⟨(.ofNat (nat_lit 1806848148562)),(.ofNat (nat_lit 1806848164573)),true⟩,⟨(.ofNat (nat_lit 3031328462206)),(.ofNat (nat_lit 3031328478217)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 376669277974565)),(.ofNat (nat_lit 376669278276642)),true⟩,⟨(.ofNat (nat_lit 132954469412378)),(.ofNat (nat_lit 132954469538507)),true⟩,⟨(.ofNat (nat_lit 29022602939392)),(.ofNat (nat_lit 29022602981281)),true⟩,⟨(.ofNat (nat_lit 48452431745335)),(.ofNat (nat_lit 48452431803078)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 3157)),(.ofNat (nat_lit 12853)),true⟩,⟨(.ofNat (nat_lit 6831)),(.ofNat (nat_lit 22841)),true⟩,⟨(.ofNat (nat_lit 836212561)),(.ofNat (nat_lit 836228571)),true⟩,⟨(.ofNat (nat_lit 364506146)),(.ofNat (nat_lit 364522156)),true⟩,⟨(.ofNat (nat_lit 94658648)),(.ofNat (nat_lit 94674658)),true⟩,⟨(.ofNat (nat_lit 153808175)),(.ofNat (nat_lit 153824185)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 12058489407)),(.ofNat (nat_lit 12058505424)),true⟩,⟨(.ofNat (nat_lit 5100634669)),(.ofNat (nat_lit 5100650680)),true⟩,⟨(.ofNat (nat_lit 1307614093)),(.ofNat (nat_lit 1307630103)),true⟩,⟨(.ofNat (nat_lit 2089608833)),(.ofNat (nat_lit 2089624844)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 52587095510395989570)),(.ofNat (nat_lit 52587095510395990934)),true⟩⟩

theorem page629 : Span 6281 6291 list629 total629 :=
  ⟨.link (by decide +kernel) Page629.sums6281 <|
    .link (by decide +kernel) Page629.sums6282 <|
    .link (by decide +kernel) Page629.sums6283 <|
    .link (by decide +kernel) Page629.sums6284 <|
    .link (by decide +kernel) Page629.sums6285 <|
    .link (by decide +kernel) Page629.sums6286 <|
    .link (by decide +kernel) Page629.sums6287 <|
    .link (by decide +kernel) Page629.sums6288 <|
    .link (by decide +kernel) Page629.sums6289 <|
    .link (by decide +kernel) Page629.sums6290 <| .nil 6291,
    by decide +kernel⟩

noncomputable def list633 : List Wide := [Page633.cells6321,Page633.cells6322,Page633.cells6323,Page633.cells6324,Page633.cells6325,Page633.cells6326,Page633.cells6327,Page633.cells6328,Page633.cells6329,Page633.cells6330]

noncomputable def total633 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 43342375)),(.ofNat (nat_lit 43358385)),true⟩,⟨(.ofNat (nat_lit 147973160)),(.ofNat (nat_lit 147989171)),true⟩,⟨(.ofNat (nat_lit 19274228724452)),(.ofNat (nat_lit 19274228740462)),true⟩,⟨(.ofNat (nat_lit 6799334433490)),(.ofNat (nat_lit 6799334449500)),true⟩,⟨(.ofNat (nat_lit 1459221763558)),(.ofNat (nat_lit 1459221779569)),true⟩,⟨(.ofNat (nat_lit 2493893750690)),(.ofNat (nat_lit 2493893766701)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 337499503614684)),(.ofNat (nat_lit 337499503904827)),true⟩,⟨(.ofNat (nat_lit 119075046944581)),(.ofNat (nat_lit 119075047064653)),true⟩,⟨(.ofNat (nat_lit 25630566466986)),(.ofNat (nat_lit 25630566506954)),true⟩,⟨(.ofNat (nat_lit 43292650323959)),(.ofNat (nat_lit 43292650379041)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 1661)),(.ofNat (nat_lit 14348)),true⟩,⟨(.ofNat (nat_lit 11182)),(.ofNat (nat_lit 27192)),true⟩,⟨(.ofNat (nat_lit 828289276)),(.ofNat (nat_lit 828305286)),true⟩,⟨(.ofNat (nat_lit 367376218)),(.ofNat (nat_lit 367392228)),true⟩,⟨(.ofNat (nat_lit 75196007)),(.ofNat (nat_lit 75212017)),true⟩,⟨(.ofNat (nat_lit 144882626)),(.ofNat (nat_lit 144898636)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 12142874484)),(.ofNat (nat_lit 12142890502)),true⟩,⟨(.ofNat (nat_lit 5214236270)),(.ofNat (nat_lit 5214252286)),true⟩,⟨(.ofNat (nat_lit 1043933400)),(.ofNat (nat_lit 1043949411)),true⟩,⟨(.ofNat (nat_lit 1985294526)),(.ofNat (nat_lit 1985310538)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 34849010525328157284)),(.ofNat (nat_lit 34849010525328158649)),true⟩⟩

theorem page633 : Span 6321 6331 list633 total633 :=
  ⟨.link (by decide +kernel) Page633.sums6321 <|
    .link (by decide +kernel) Page633.sums6322 <|
    .link (by decide +kernel) Page633.sums6323 <|
    .link (by decide +kernel) Page633.sums6324 <|
    .link (by decide +kernel) Page633.sums6325 <|
    .link (by decide +kernel) Page633.sums6326 <|
    .link (by decide +kernel) Page633.sums6327 <|
    .link (by decide +kernel) Page633.sums6328 <|
    .link (by decide +kernel) Page633.sums6329 <|
    .link (by decide +kernel) Page633.sums6330 <| .nil 6331,
    by decide +kernel⟩

noncomputable def list637 : List Wide := [Page637.cells6361,Page637.cells6362,Page637.cells6363,Page637.cells6364,Page637.cells6365,Page637.cells6366,Page637.cells6367,Page637.cells6368,Page637.cells6369,Page637.cells6370]

noncomputable def total637 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 61082727)),(.ofNat (nat_lit 61098738)),true⟩,⟨(.ofNat (nat_lit 210313650)),(.ofNat (nat_lit 210329661)),true⟩,⟨(.ofNat (nat_lit 40415469219937)),(.ofNat (nat_lit 40415469235948)),true⟩,⟨(.ofNat (nat_lit 14206161627902)),(.ofNat (nat_lit 14206161643912)),true⟩,⟨(.ofNat (nat_lit 3041626583243)),(.ofNat (nat_lit 3041626599253)),true⟩,⟨(.ofNat (nat_lit 5183719502939)),(.ofNat (nat_lit 5183719518949)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 770033635187471)),(.ofNat (nat_lit 770033635869328)),true⟩,⟨(.ofNat (nat_lit 270496118511695)),(.ofNat (nat_lit 270496118776767)),true⟩,⟨(.ofNat (nat_lit 58052245804178)),(.ofNat (nat_lit 58052245876876)),true⟩,⟨(.ofNat (nat_lit 97859402334683)),(.ofNat (nat_lit 97859402443354)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 489278)),(.ofNat (nat_lit 505288)),true⟩,⟨(.ofNat (nat_lit 1465890)),(.ofNat (nat_lit 1481901)),true⟩,⟨(.ofNat (nat_lit 69477476871)),(.ofNat (nat_lit 69477492881)),true⟩,⟨(.ofNat (nat_lit 30366151291)),(.ofNat (nat_lit 30366167301)),true⟩,⟨(.ofNat (nat_lit 6162414761)),(.ofNat (nat_lit 6162430771)),true⟩,⟨(.ofNat (nat_lit 11558992943)),(.ofNat (nat_lit 11559008953)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1129978029256)),(.ofNat (nat_lit 1129978046465)),true⟩,⟨(.ofNat (nat_lit 477768036674)),(.ofNat (nat_lit 477768053190)),true⟩,⟨(.ofNat (nat_lit 94306131479)),(.ofNat (nat_lit 94306147587)),true⟩,⟨(.ofNat (nat_lit 175282612217)),(.ofNat (nat_lit 175282628411)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 35586934201893831105)),(.ofNat (nat_lit 35586934201893832474)),true⟩⟩

theorem page637 : Span 6361 6371 list637 total637 :=
  ⟨.link (by decide +kernel) Page637.sums6361 <|
    .link (by decide +kernel) Page637.sums6362 <|
    .link (by decide +kernel) Page637.sums6363 <|
    .link (by decide +kernel) Page637.sums6364 <|
    .link (by decide +kernel) Page637.sums6365 <|
    .link (by decide +kernel) Page637.sums6366 <|
    .link (by decide +kernel) Page637.sums6367 <|
    .link (by decide +kernel) Page637.sums6368 <|
    .link (by decide +kernel) Page637.sums6369 <|
    .link (by decide +kernel) Page637.sums6370 <| .nil 6371,
    by decide +kernel⟩

noncomputable def list641 : List Wide := [Page641.cells6401,Page641.cells6402,Page641.cells6403,Page641.cells6404,Page641.cells6405,Page641.cells6406,Page641.cells6407,Page641.cells6408,Page641.cells6409,Page641.cells6410]

noncomputable def total641 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 43199960)),(.ofNat (nat_lit 43215970)),true⟩,⟨(.ofNat (nat_lit 149693168)),(.ofNat (nat_lit 149709179)),true⟩,⟨(.ofNat (nat_lit 32859299294598)),(.ofNat (nat_lit 32859299310608)),true⟩,⟨(.ofNat (nat_lit 11512652207764)),(.ofNat (nat_lit 11512652223774)),true⟩,⟨(.ofNat (nat_lit 2456603040815)),(.ofNat (nat_lit 2456603056825)),true⟩,⟨(.ofNat (nat_lit 4183127706231)),(.ofNat (nat_lit 4183127722242)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 634386123353235)),(.ofNat (nat_lit 634386123922421)),true⟩,⟨(.ofNat (nat_lit 222384679685989)),(.ofNat (nat_lit 222384679908279)),true⟩,⟨(.ofNat (nat_lit 47617414449949)),(.ofNat (nat_lit 47617414512758)),true⟩,⟨(.ofNat (nat_lit 80258109171161)),(.ofNat (nat_lit 80258109263696)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 666086)),(.ofNat (nat_lit 682096)),true⟩,⟨(.ofNat (nat_lit 1981343)),(.ofNat (nat_lit 1997353)),true⟩,⟨(.ofNat (nat_lit 84365998354)),(.ofNat (nat_lit 84366014364)),true⟩,⟨(.ofNat (nat_lit 33700369581)),(.ofNat (nat_lit 33700385591)),true⟩,⟨(.ofNat (nat_lit 6412415808)),(.ofNat (nat_lit 6412431819)),true⟩,⟨(.ofNat (nat_lit 12071701965)),(.ofNat (nat_lit 12071717975)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1382724888498)),(.ofNat (nat_lit 1382724906414)),true⟩,⟨(.ofNat (nat_lit 530318863514)),(.ofNat (nat_lit 530318880247)),true⟩,⟨(.ofNat (nat_lit 96314672865)),(.ofNat (nat_lit 96314689002)),true⟩,⟨(.ofNat (nat_lit 180959908024)),(.ofNat (nat_lit 180959924276)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 27770799663882101912)),(.ofNat (nat_lit 27770799663882103279)),true⟩⟩

theorem page641 : Span 6401 6411 list641 total641 :=
  ⟨.link (by decide +kernel) Page641.sums6401 <|
    .link (by decide +kernel) Page641.sums6402 <|
    .link (by decide +kernel) Page641.sums6403 <|
    .link (by decide +kernel) Page641.sums6404 <|
    .link (by decide +kernel) Page641.sums6405 <|
    .link (by decide +kernel) Page641.sums6406 <|
    .link (by decide +kernel) Page641.sums6407 <|
    .link (by decide +kernel) Page641.sums6408 <|
    .link (by decide +kernel) Page641.sums6409 <|
    .link (by decide +kernel) Page641.sums6410 <| .nil 6411,
    by decide +kernel⟩

noncomputable def list645 : List Wide := [Page645.cells6441,Page645.cells6442,Page645.cells6443,Page645.cells6444,Page645.cells6445,Page645.cells6446,Page645.cells6447,Page645.cells6448,Page645.cells6449,Page645.cells6450]

noncomputable def total645 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 45600987)),(.ofNat (nat_lit 45616998)),true⟩,⟨(.ofNat (nat_lit 157939929)),(.ofNat (nat_lit 157955940)),true⟩,⟨(.ofNat (nat_lit 35317768672821)),(.ofNat (nat_lit 35317768688832)),true⟩,⟨(.ofNat (nat_lit 12371812725755)),(.ofNat (nat_lit 12371812741765)),true⟩,⟨(.ofNat (nat_lit 2639076828502)),(.ofNat (nat_lit 2639076844512)),true⟩,⟨(.ofNat (nat_lit 4488636298199)),(.ofNat (nat_lit 4488636314211)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 680674652406171)),(.ofNat (nat_lit 680674653018027)),true⟩,⟨(.ofNat (nat_lit 238514310529977)),(.ofNat (nat_lit 238514310767998)),true⟩,⟨(.ofNat (nat_lit 51053943839521)),(.ofNat (nat_lit 51053943905873)),true⟩,⟨(.ofNat (nat_lit 85981762254129)),(.ofNat (nat_lit 85981762352393)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 361958)),(.ofNat (nat_lit 377968)),true⟩,⟨(.ofNat (nat_lit 1081086)),(.ofNat (nat_lit 1097096)),true⟩,⟨(.ofNat (nat_lit 50028007271)),(.ofNat (nat_lit 50028023281)),true⟩,⟨(.ofNat (nat_lit 19571241901)),(.ofNat (nat_lit 19571257911)),true⟩,⟨(.ofNat (nat_lit 3681583045)),(.ofNat (nat_lit 3681599055)),true⟩,⟨(.ofNat (nat_lit 6727084079)),(.ofNat (nat_lit 6727100090)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 817520291446)),(.ofNat (nat_lit 817520308582)),true⟩,⟨(.ofNat (nat_lit 307388769659)),(.ofNat (nat_lit 307388786088)),true⟩,⟨(.ofNat (nat_lit 54966661114)),(.ofNat (nat_lit 54966677197)),true⟩,⟨(.ofNat (nat_lit 100800324261)),(.ofNat (nat_lit 100800340406)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 25613881635988500031)),(.ofNat (nat_lit 25613881635988501394)),true⟩⟩

theorem page645 : Span 6441 6451 list645 total645 :=
  ⟨.link (by decide +kernel) Page645.sums6441 <|
    .link (by decide +kernel) Page645.sums6442 <|
    .link (by decide +kernel) Page645.sums6443 <|
    .link (by decide +kernel) Page645.sums6444 <|
    .link (by decide +kernel) Page645.sums6445 <|
    .link (by decide +kernel) Page645.sums6446 <|
    .link (by decide +kernel) Page645.sums6447 <|
    .link (by decide +kernel) Page645.sums6448 <|
    .link (by decide +kernel) Page645.sums6449 <|
    .link (by decide +kernel) Page645.sums6450 <| .nil 6451,
    by decide +kernel⟩

noncomputable def list649 : List Wide := [Page649.cells6481,Page649.cells6482,Page649.cells6483,Page649.cells6484,Page649.cells6485,Page649.cells6486,Page649.cells6487,Page649.cells6488,Page649.cells6489,Page649.cells6490]

noncomputable def total649 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 53677201)),(.ofNat (nat_lit 53693211)),true⟩,⟨(.ofNat (nat_lit 188153398)),(.ofNat (nat_lit 188169409)),true⟩,⟨(.ofNat (nat_lit 64818813851957)),(.ofNat (nat_lit 64818813867967)),true⟩,⟨(.ofNat (nat_lit 22524453328939)),(.ofNat (nat_lit 22524453344949)),true⟩,⟨(.ofNat (nat_lit 4826906759036)),(.ofNat (nat_lit 4826906775046)),true⟩,⟨(.ofNat (nat_lit 8125835368720)),(.ofNat (nat_lit 8125835384730)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1336064395156129)),(.ofNat (nat_lit 1336064396387988)),true⟩,⟨(.ofNat (nat_lit 465540829141063)),(.ofNat (nat_lit 465540829604840)),true⟩,⟨(.ofNat (nat_lit 99871702334624)),(.ofNat (nat_lit 99871702451835)),true⟩,⟨(.ofNat (nat_lit 167225656488639)),(.ofNat (nat_lit 167225656669645)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3558982)),(.ofNat (nat_lit 3574993)),true⟩,⟨(.ofNat (nat_lit 10505641)),(.ofNat (nat_lit 10521651)),true⟩,⟨(.ofNat (nat_lit 427792430532)),(.ofNat (nat_lit 427792446542)),true⟩,⟨(.ofNat (nat_lit 144351627778)),(.ofNat (nat_lit 144351643788)),true⟩,⟨(.ofNat (nat_lit 32597236513)),(.ofNat (nat_lit 32597252523)),true⟩,⟨(.ofNat (nat_lit 50164237212)),(.ofNat (nat_lit 50164253222)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 6804398464119)),(.ofNat (nat_lit 6804398491019)),true⟩,⟨(.ofNat (nat_lit 2169649471626)),(.ofNat (nat_lit 2169649491008)),true⟩,⟨(.ofNat (nat_lit 468274134741)),(.ofNat (nat_lit 468274151463)),true⟩,⟨(.ofNat (nat_lit 712984213855)),(.ofNat (nat_lit 712984230943)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 21299054208271585705)),(.ofNat (nat_lit 21299054208271587069)),true⟩⟩

theorem page649 : Span 6481 6491 list649 total649 :=
  ⟨.link (by decide +kernel) Page649.sums6481 <|
    .link (by decide +kernel) Page649.sums6482 <|
    .link (by decide +kernel) Page649.sums6483 <|
    .link (by decide +kernel) Page649.sums6484 <|
    .link (by decide +kernel) Page649.sums6485 <|
    .link (by decide +kernel) Page649.sums6486 <|
    .link (by decide +kernel) Page649.sums6487 <|
    .link (by decide +kernel) Page649.sums6488 <|
    .link (by decide +kernel) Page649.sums6489 <|
    .link (by decide +kernel) Page649.sums6490 <| .nil 6491,
    by decide +kernel⟩

noncomputable def list653 : List Wide := [Page653.cells6521,Page653.cells6522,Page653.cells6523,Page653.cells6524,Page653.cells6525,Page653.cells6526,Page653.cells6527,Page653.cells6528,Page653.cells6529,Page653.cells6530]

noncomputable def total653 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 43110115)),(.ofNat (nat_lit 43126125)),true⟩,⟨(.ofNat (nat_lit 151192817)),(.ofNat (nat_lit 151208827)),true⟩,⟨(.ofNat (nat_lit 53943103460201)),(.ofNat (nat_lit 53943103476211)),true⟩,⟨(.ofNat (nat_lit 18708377062711)),(.ofNat (nat_lit 18708377078721)),true⟩,⟨(.ofNat (nat_lit 4013165834188)),(.ofNat (nat_lit 4013165850199)),true⟩,⟨(.ofNat (nat_lit 6729396886229)),(.ofNat (nat_lit 6729396902239)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1102308288968949)),(.ofNat (nat_lit 1102308289982768)),true⟩,⟨(.ofNat (nat_lit 383684233783571)),(.ofNat (nat_lit 383684234166857)),true⟩,⟨(.ofNat (nat_lit 82356075374545)),(.ofNat (nat_lit 82356075473656)),true⟩,⟨(.ofNat (nat_lit 137611269998241)),(.ofNat (nat_lit 137611270149447)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2462819)),(.ofNat (nat_lit 2478829)),true⟩,⟨(.ofNat (nat_lit 7272523)),(.ofNat (nat_lit 7288533)),true⟩,⟨(.ofNat (nat_lit 314743289149)),(.ofNat (nat_lit 314743305159)),true⟩,⟨(.ofNat (nat_lit 96040635443)),(.ofNat (nat_lit 96040651453)),true⟩,⟨(.ofNat (nat_lit 22628555248)),(.ofNat (nat_lit 22628571258)),true⟩,⟨(.ofNat (nat_lit 30644040908)),(.ofNat (nat_lit 30644056918)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 4969920089283)),(.ofNat (nat_lit 4969920113254)),true⟩,⟨(.ofNat (nat_lit 1430636793754)),(.ofNat (nat_lit 1430636811978)),true⟩,⟨(.ofNat (nat_lit 318283597554)),(.ofNat (nat_lit 318283614039)),true⟩,⟨(.ofNat (nat_lit 427642813510)),(.ofNat (nat_lit 427642830158)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 18873428415627975861)),(.ofNat (nat_lit 18873428415627977229)),true⟩⟩

theorem page653 : Span 6521 6531 list653 total653 :=
  ⟨.link (by decide +kernel) Page653.sums6521 <|
    .link (by decide +kernel) Page653.sums6522 <|
    .link (by decide +kernel) Page653.sums6523 <|
    .link (by decide +kernel) Page653.sums6524 <|
    .link (by decide +kernel) Page653.sums6525 <|
    .link (by decide +kernel) Page653.sums6526 <|
    .link (by decide +kernel) Page653.sums6527 <|
    .link (by decide +kernel) Page653.sums6528 <|
    .link (by decide +kernel) Page653.sums6529 <|
    .link (by decide +kernel) Page653.sums6530 <| .nil 6531,
    by decide +kernel⟩

noncomputable def list657 : List Wide := [Page657.cells6561,Page657.cells6562,Page657.cells6563,Page657.cells6564,Page657.cells6565,Page657.cells6566,Page657.cells6567,Page657.cells6568,Page657.cells6569,Page657.cells6570]

noncomputable def total657 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 51003049)),(.ofNat (nat_lit 51019059)),true⟩,⟨(.ofNat (nat_lit 179102157)),(.ofNat (nat_lit 179118167)),true⟩,⟨(.ofNat (nat_lit 68384968402368)),(.ofNat (nat_lit 68384968418378)),true⟩,⟨(.ofNat (nat_lit 23712875750570)),(.ofNat (nat_lit 23712875766581)),true⟩,⟨(.ofNat (nat_lit 5083175269613)),(.ofNat (nat_lit 5083175285624)),true⟩,⟨(.ofNat (nat_lit 8520517461468)),(.ofNat (nat_lit 8520517477478)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1427341692742100)),(.ofNat (nat_lit 1427341694076506)),true⟩,⟨(.ofNat (nat_lit 496412572847347)),(.ofNat (nat_lit 496412573346905)),true⟩,⟨(.ofNat (nat_lit 106445331050775)),(.ofNat (nat_lit 106445331175834)),true⟩,⟨(.ofNat (nat_lit 177812774231796)),(.ofNat (nat_lit 177812774425323)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2732837)),(.ofNat (nat_lit 2748847)),true⟩,⟨(.ofNat (nat_lit 8053685)),(.ofNat (nat_lit 8069695)),true⟩,⟨(.ofNat (nat_lit 430595722185)),(.ofNat (nat_lit 430595738195)),true⟩,⟨(.ofNat (nat_lit 129022862063)),(.ofNat (nat_lit 129022878073)),true⟩,⟨(.ofNat (nat_lit 29804403330)),(.ofNat (nat_lit 29804419340)),true⟩,⟨(.ofNat (nat_lit 39148265017)),(.ofNat (nat_lit 39148281027)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 6982235729273)),(.ofNat (nat_lit 6982235756733)),true⟩,⟨(.ofNat (nat_lit 1971809872794)),(.ofNat (nat_lit 1971809891934)),true⟩,⟨(.ofNat (nat_lit 428147280365)),(.ofNat (nat_lit 428147297029)),true⟩,⟨(.ofNat (nat_lit 561306522580)),(.ofNat (nat_lit 561306539448)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 18872051776377305110)),(.ofNat (nat_lit 18872051776377306475)),true⟩⟩

theorem page657 : Span 6561 6571 list657 total657 :=
  ⟨.link (by decide +kernel) Page657.sums6561 <|
    .link (by decide +kernel) Page657.sums6562 <|
    .link (by decide +kernel) Page657.sums6563 <|
    .link (by decide +kernel) Page657.sums6564 <|
    .link (by decide +kernel) Page657.sums6565 <|
    .link (by decide +kernel) Page657.sums6566 <|
    .link (by decide +kernel) Page657.sums6567 <|
    .link (by decide +kernel) Page657.sums6568 <|
    .link (by decide +kernel) Page657.sums6569 <|
    .link (by decide +kernel) Page657.sums6570 <| .nil 6571,
    by decide +kernel⟩

noncomputable def list661 : List Wide := [Page661.cells6601,Page661.cells6602,Page661.cells6603,Page661.cells6604,Page661.cells6605,Page661.cells6606,Page661.cells6607,Page661.cells6608,Page661.cells6609,Page661.cells6610]

noncomputable def total661 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 27583837)),(.ofNat (nat_lit 27599847)),true⟩,⟨(.ofNat (nat_lit 99038314)),(.ofNat (nat_lit 99054324)),true⟩,⟨(.ofNat (nat_lit 68409104175091)),(.ofNat (nat_lit 68409104191102)),true⟩,⟨(.ofNat (nat_lit 23693407736355)),(.ofNat (nat_lit 23693407752365)),true⟩,⟨(.ofNat (nat_lit 5059192144405)),(.ofNat (nat_lit 5059192160415)),true⟩,⟨(.ofNat (nat_lit 8500479326081)),(.ofNat (nat_lit 8500479342091)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1600399736942650)),(.ofNat (nat_lit 1600399738539231)),true⟩,⟨(.ofNat (nat_lit 555405567262477)),(.ofNat (nat_lit 555405567851565)),true⟩,⟨(.ofNat (nat_lit 118699418517564)),(.ofNat (nat_lit 118699418661384)),true⟩,⟨(.ofNat (nat_lit 198540283929622)),(.ofNat (nat_lit 198540284154655)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1569934)),(.ofNat (nat_lit 1585944)),true⟩,⟨(.ofNat (nat_lit 4637882)),(.ofNat (nat_lit 4653892)),true⟩,⟨(.ofNat (nat_lit 488476644576)),(.ofNat (nat_lit 488476660586)),true⟩,⟨(.ofNat (nat_lit 145581003742)),(.ofNat (nat_lit 145581019752)),true⟩,⟨(.ofNat (nat_lit 33323560825)),(.ofNat (nat_lit 33323576836)),true⟩,⟨(.ofNat (nat_lit 43568287981)),(.ofNat (nat_lit 43568303991)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 9027519022521)),(.ofNat (nat_lit 9027519054590)),true⟩,⟨(.ofNat (nat_lit 2535481307888)),(.ofNat (nat_lit 2535481328281)),true⟩,⟨(.ofNat (nat_lit 545532609793)),(.ofNat (nat_lit 545532626719)),true⟩,⟨(.ofNat (nat_lit 713227589637)),(.ofNat (nat_lit 713227606843)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 23305504134091092628)),(.ofNat (nat_lit 23305504134091093992)),true⟩⟩

theorem page661 : Span 6601 6611 list661 total661 :=
  ⟨.link (by decide +kernel) Page661.sums6601 <|
    .link (by decide +kernel) Page661.sums6602 <|
    .link (by decide +kernel) Page661.sums6603 <|
    .link (by decide +kernel) Page661.sums6604 <|
    .link (by decide +kernel) Page661.sums6605 <|
    .link (by decide +kernel) Page661.sums6606 <|
    .link (by decide +kernel) Page661.sums6607 <|
    .link (by decide +kernel) Page661.sums6608 <|
    .link (by decide +kernel) Page661.sums6609 <|
    .link (by decide +kernel) Page661.sums6610 <| .nil 6611,
    by decide +kernel⟩

noncomputable def list665 : List Wide := [Page665.cells6641,Page665.cells6642,Page665.cells6643,Page665.cells6644,Page665.cells6645,Page665.cells6646,Page665.cells6647,Page665.cells6648,Page665.cells6649,Page665.cells6650]

noncomputable def total665 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9647136)),(.ofNat (nat_lit 9663146)),true⟩,⟨(.ofNat (nat_lit 35358039)),(.ofNat (nat_lit 35374049)),true⟩,⟨(.ofNat (nat_lit 16466125835573)),(.ofNat (nat_lit 16466125851583)),true⟩,⟨(.ofNat (nat_lit 5757517355732)),(.ofNat (nat_lit 5757517371742)),true⟩,⟨(.ofNat (nat_lit 1230941953900)),(.ofNat (nat_lit 1230941969910)),true⟩,⟨(.ofNat (nat_lit 2087173644654)),(.ofNat (nat_lit 2087173660664)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 337263638335825)),(.ofNat (nat_lit 337263638651556)),true⟩,⟨(.ofNat (nat_lit 118031973568402)),(.ofNat (nat_lit 118031973695514)),true⟩,⟨(.ofNat (nat_lit 25298875730733)),(.ofNat (nat_lit 25298875771881)),true⟩,⟨(.ofNat (nat_lit 42536126051292)),(.ofNat (nat_lit 42536126108405)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 7277)),(.ofNat (nat_lit 8732)),true⟩,⟨(.negSucc (nat_lit 5664)),(.ofNat (nat_lit 10345)),true⟩,⟨(.ofNat (nat_lit 662906381)),(.ofNat (nat_lit 662922391)),true⟩,⟨(.ofNat (nat_lit 288319971)),(.ofNat (nat_lit 288335981)),true⟩,⟨(.ofNat (nat_lit 58125779)),(.ofNat (nat_lit 58141789)),true⟩,⟨(.ofNat (nat_lit 109006525)),(.ofNat (nat_lit 109022535)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 11195747838)),(.ofNat (nat_lit 11195763856)),true⟩,⟨(.ofNat (nat_lit 4739292563)),(.ofNat (nat_lit 4739308578)),true⟩,⟨(.ofNat (nat_lit 936785637)),(.ofNat (nat_lit 936801648)),true⟩,⟨(.ofNat (nat_lit 1742660860)),(.ofNat (nat_lit 1742676872)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 24937401500631001718)),(.ofNat (nat_lit 24937401500631003081)),true⟩⟩

theorem page665 : Span 6641 6651 list665 total665 :=
  ⟨.link (by decide +kernel) Page665.sums6641 <|
    .link (by decide +kernel) Page665.sums6642 <|
    .link (by decide +kernel) Page665.sums6643 <|
    .link (by decide +kernel) Page665.sums6644 <|
    .link (by decide +kernel) Page665.sums6645 <|
    .link (by decide +kernel) Page665.sums6646 <|
    .link (by decide +kernel) Page665.sums6647 <|
    .link (by decide +kernel) Page665.sums6648 <|
    .link (by decide +kernel) Page665.sums6649 <|
    .link (by decide +kernel) Page665.sums6650 <| .nil 6651,
    by decide +kernel⟩

noncomputable def list669 : List Wide := [Page669.cells6681,Page669.cells6682,Page669.cells6683,Page669.cells6684,Page669.cells6685,Page669.cells6686,Page669.cells6687,Page669.cells6688,Page669.cells6689,Page669.cells6690]

noncomputable def total669 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 6522587)),(.ofNat (nat_lit 6538598)),true⟩,⟨(.ofNat (nat_lit 24117071)),(.ofNat (nat_lit 24133081)),true⟩,⟨(.ofNat (nat_lit 14982096569194)),(.ofNat (nat_lit 14982096585204)),true⟩,⟨(.ofNat (nat_lit 5216999588929)),(.ofNat (nat_lit 5216999604939)),true⟩,⟨(.ofNat (nat_lit 1111023082707)),(.ofNat (nat_lit 1111023098718)),true⟩,⟨(.ofNat (nat_lit 1880974568438)),(.ofNat (nat_lit 1880974584448)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 320997146225650)),(.ofNat (nat_lit 320997146536178)),true⟩,⟨(.ofNat (nat_lit 111978911438795)),(.ofNat (nat_lit 111978911563170)),true⟩,⟨(.ofNat (nat_lit 23929114153176)),(.ofNat (nat_lit 23929114193540)),true⟩,⟨(.ofNat (nat_lit 40208525033610)),(.ofNat (nat_lit 40208525089490)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5253)),(.ofNat (nat_lit 21263)),true⟩,⟨(.ofNat (nat_lit 33648)),(.ofNat (nat_lit 49658)),true⟩,⟨(.ofNat (nat_lit 6051539820)),(.ofNat (nat_lit 6051555830)),true⟩,⟨(.ofNat (nat_lit 2373159398)),(.ofNat (nat_lit 2373175408)),true⟩,⟨(.ofNat (nat_lit 446548573)),(.ofNat (nat_lit 446564583)),true⟩,⟨(.ofNat (nat_lit 824361543)),(.ofNat (nat_lit 824377553)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 113603947060)),(.ofNat (nat_lit 113603963238)),true⟩,⟨(.ofNat (nat_lit 42948572999)),(.ofNat (nat_lit 42948589074)),true⟩,⟨(.ofNat (nat_lit 7725591362)),(.ofNat (nat_lit 7725607384)),true⟩,⟨(.ofNat (nat_lit 14275669397)),(.ofNat (nat_lit 14275685428)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 17394077795422465200)),(.ofNat (nat_lit 17394077795422466566)),true⟩⟩

theorem page669 : Span 6681 6691 list669 total669 :=
  ⟨.link (by decide +kernel) Page669.sums6681 <|
    .link (by decide +kernel) Page669.sums6682 <|
    .link (by decide +kernel) Page669.sums6683 <|
    .link (by decide +kernel) Page669.sums6684 <|
    .link (by decide +kernel) Page669.sums6685 <|
    .link (by decide +kernel) Page669.sums6686 <|
    .link (by decide +kernel) Page669.sums6687 <|
    .link (by decide +kernel) Page669.sums6688 <|
    .link (by decide +kernel) Page669.sums6689 <|
    .link (by decide +kernel) Page669.sums6690 <| .nil 6691,
    by decide +kernel⟩

noncomputable def list673 : List Wide := [Page673.cells6721,Page673.cells6722,Page673.cells6723,Page673.cells6724,Page673.cells6725,Page673.cells6726,Page673.cells6727,Page673.cells6728,Page673.cells6729,Page673.cells6730]

noncomputable def total673 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8943554)),(.ofNat (nat_lit 8959565)),true⟩,⟨(.ofNat (nat_lit 33402723)),(.ofNat (nat_lit 33418734)),true⟩,⟨(.ofNat (nat_lit 32352016828458)),(.ofNat (nat_lit 32352016844468)),true⟩,⟨(.ofNat (nat_lit 11190780030130)),(.ofNat (nat_lit 11190780046140)),true⟩,⟨(.ofNat (nat_lit 2391151048235)),(.ofNat (nat_lit 2391151064245)),true⟩,⟨(.ofNat (nat_lit 4012993528933)),(.ofNat (nat_lit 4012993544943)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 742213952906583)),(.ofNat (nat_lit 742213953636343)),true⟩,⟨(.ofNat (nat_lit 257605581302085)),(.ofNat (nat_lit 257605581577756)),true⟩,⟨(.ofNat (nat_lit 55119661038977)),(.ofNat (nat_lit 55119661113103)),true⟩,⟨(.ofNat (nat_lit 92149107615315)),(.ofNat (nat_lit 92149107726279)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 230019)),(.ofNat (nat_lit 246029)),true⟩,⟨(.ofNat (nat_lit 737432)),(.ofNat (nat_lit 753442)),true⟩,⟨(.ofNat (nat_lit 91183565413)),(.ofNat (nat_lit 91183581423)),true⟩,⟨(.ofNat (nat_lit 30012167237)),(.ofNat (nat_lit 30012183247)),true⟩,⟨(.ofNat (nat_lit 6782627273)),(.ofNat (nat_lit 6782643283)),true⟩,⟨(.ofNat (nat_lit 10206018868)),(.ofNat (nat_lit 10206034878)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1666172971379)),(.ofNat (nat_lit 1666172990307)),true⟩,⟨(.ofNat (nat_lit 519839404319)),(.ofNat (nat_lit 519839421217)),true⟩,⟨(.ofNat (nat_lit 112399704984)),(.ofNat (nat_lit 112399721182)),true⟩,⟨(.ofNat (nat_lit 167597144826)),(.ofNat (nat_lit 167597161114)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 16042911846972307727)),(.ofNat (nat_lit 16042911846972309090)),true⟩⟩

theorem page673 : Span 6721 6731 list673 total673 :=
  ⟨.link (by decide +kernel) Page673.sums6721 <|
    .link (by decide +kernel) Page673.sums6722 <|
    .link (by decide +kernel) Page673.sums6723 <|
    .link (by decide +kernel) Page673.sums6724 <|
    .link (by decide +kernel) Page673.sums6725 <|
    .link (by decide +kernel) Page673.sums6726 <|
    .link (by decide +kernel) Page673.sums6727 <|
    .link (by decide +kernel) Page673.sums6728 <|
    .link (by decide +kernel) Page673.sums6729 <|
    .link (by decide +kernel) Page673.sums6730 <| .nil 6731,
    by decide +kernel⟩

noncomputable def list677 : List Wide := [Page677.cells6761,Page677.cells6762,Page677.cells6763,Page677.cells6764,Page677.cells6765,Page677.cells6766,Page677.cells6767,Page677.cells6768,Page677.cells6769,Page677.cells6770]

noncomputable def total677 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8269792)),(.ofNat (nat_lit 8285802)),true⟩,⟨(.ofNat (nat_lit 31017658)),(.ofNat (nat_lit 31033668)),true⟩,⟨(.ofNat (nat_lit 36782209893123)),(.ofNat (nat_lit 36782209909133)),true⟩,⟨(.ofNat (nat_lit 12700034376680)),(.ofNat (nat_lit 12700034392690)),true⟩,⟨(.ofNat (nat_lit 2712387207970)),(.ofNat (nat_lit 2712387223980)),true⟩,⟨(.ofNat (nat_lit 4539152405645)),(.ofNat (nat_lit 4539152421655)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 865944025730320)),(.ofNat (nat_lit 865944026594829)),true⟩,⟨(.ofNat (nat_lit 300069203941279)),(.ofNat (nat_lit 300069204264693)),true⟩,⟨(.ofNat (nat_lit 64155551747474)),(.ofNat (nat_lit 64155551832087)),true⟩,⟨(.ofNat (nat_lit 107093123014231)),(.ofNat (nat_lit 107093123142269)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 196473)),(.ofNat (nat_lit 212483)),true⟩,⟨(.ofNat (nat_lit 631694)),(.ofNat (nat_lit 647704)),true⟩,⟨(.ofNat (nat_lit 101356283553)),(.ofNat (nat_lit 101356299563)),true⟩,⟨(.ofNat (nat_lit 30167631367)),(.ofNat (nat_lit 30167647377)),true⟩,⟨(.ofNat (nat_lit 6921586651)),(.ofNat (nat_lit 6921602661)),true⟩,⟨(.ofNat (nat_lit 9114885429)),(.ofNat (nat_lit 9114901439)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 1892581218403)),(.ofNat (nat_lit 1892581237790)),true⟩,⟨(.ofNat (nat_lit 533242411318)),(.ofNat (nat_lit 533242428252)),true⟩,⟨(.ofNat (nat_lit 115585155613)),(.ofNat (nat_lit 115585171818)),true⟩,⟨(.ofNat (nat_lit 151861418123)),(.ofNat (nat_lit 151861434391)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 13198896560043247278)),(.ofNat (nat_lit 13198896560043248648)),true⟩⟩

theorem page677 : Span 6761 6771 list677 total677 :=
  ⟨.link (by decide +kernel) Page677.sums6761 <|
    .link (by decide +kernel) Page677.sums6762 <|
    .link (by decide +kernel) Page677.sums6763 <|
    .link (by decide +kernel) Page677.sums6764 <|
    .link (by decide +kernel) Page677.sums6765 <|
    .link (by decide +kernel) Page677.sums6766 <|
    .link (by decide +kernel) Page677.sums6767 <|
    .link (by decide +kernel) Page677.sums6768 <|
    .link (by decide +kernel) Page677.sums6769 <|
    .link (by decide +kernel) Page677.sums6770 <| .nil 6771,
    by decide +kernel⟩

noncomputable def list681 : List Wide := [Page681.cells6801,Page681.cells6802,Page681.cells6803,Page681.cells6804,Page681.cells6805,Page681.cells6806,Page681.cells6807,Page681.cells6808,Page681.cells6809,Page681.cells6810]

noncomputable def total681 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 627714)),(.ofNat (nat_lit 643724)),true⟩,⟨(.ofNat (nat_lit 2507889)),(.ofNat (nat_lit 2523899)),true⟩,⟨(.ofNat (nat_lit 5857217079831)),(.ofNat (nat_lit 5857217095841)),true⟩,⟨(.ofNat (nat_lit 2028660802046)),(.ofNat (nat_lit 2028660818057)),true⟩,⟨(.ofNat (nat_lit 431001961601)),(.ofNat (nat_lit 431001977611)),true⟩,⟨(.ofNat (nat_lit 727050729883)),(.ofNat (nat_lit 727050745893)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 144370913942741)),(.ofNat (nat_lit 144370914101235)),true⟩,⟨(.ofNat (nat_lit 50128408752785)),(.ofNat (nat_lit 50128408820444)),true⟩,⟨(.ofNat (nat_lit 10685390577540)),(.ofNat (nat_lit 10685390605022)),true⟩,⟨(.ofNat (nat_lit 17921606351993)),(.ofNat (nat_lit 17921606386840)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 7134)),(.ofNat (nat_lit 8875)),true⟩,⟨(.negSucc (nat_lit 5056)),(.ofNat (nat_lit 10953)),true⟩,⟨(.ofNat (nat_lit 1639472501)),(.ofNat (nat_lit 1639488511)),true⟩,⟨(.ofNat (nat_lit 648589427)),(.ofNat (nat_lit 648605438)),true⟩,⟨(.ofNat (nat_lit 120828404)),(.ofNat (nat_lit 120844414)),true⟩,⟨(.ofNat (nat_lit 227373761)),(.ofNat (nat_lit 227389771)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 33911605359)),(.ofNat (nat_lit 33911621422)),true⟩,⟨(.ofNat (nat_lit 12978408523)),(.ofNat (nat_lit 12978424554)),true⟩,⟨(.ofNat (nat_lit 2326278873)),(.ofNat (nat_lit 2326294886)),true⟩,⟨(.ofNat (nat_lit 4377705981)),(.ofNat (nat_lit 4377721999)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 8425371441737655896)),(.ofNat (nat_lit 8425371441737657263)),true⟩⟩

theorem page681 : Span 6801 6811 list681 total681 :=
  ⟨.link (by decide +kernel) Page681.sums6801 <|
    .link (by decide +kernel) Page681.sums6802 <|
    .link (by decide +kernel) Page681.sums6803 <|
    .link (by decide +kernel) Page681.sums6804 <|
    .link (by decide +kernel) Page681.sums6805 <|
    .link (by decide +kernel) Page681.sums6806 <|
    .link (by decide +kernel) Page681.sums6807 <|
    .link (by decide +kernel) Page681.sums6808 <|
    .link (by decide +kernel) Page681.sums6809 <|
    .link (by decide +kernel) Page681.sums6810 <| .nil 6811,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

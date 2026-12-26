module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part347
public import Growth1324.Lower.Data.Facts.Slope.Part351
public import Growth1324.Lower.Data.Facts.Slope.Part355
public import Growth1324.Lower.Data.Facts.Slope.Part359
public import Growth1324.Lower.Data.Facts.Slope.Part363
public import Growth1324.Lower.Data.Facts.Slope.Part367
public import Growth1324.Lower.Data.Facts.Slope.Part371
public import Growth1324.Lower.Data.Facts.Slope.Part375
public import Growth1324.Lower.Data.Facts.Slope.Part379
public import Growth1324.Lower.Data.Facts.Slope.Part383
public import Growth1324.Lower.Data.Facts.Slope.Part387
public import Growth1324.Lower.Data.Facts.Slope.Part391
public import Growth1324.Lower.Data.Facts.Slope.Part395
public import Growth1324.Lower.Data.Facts.Slope.Part399
public import Growth1324.Lower.Data.Facts.Slope.Part403
public import Growth1324.Lower.Data.Facts.Slope.Part407
public import Growth1324.Lower.Data.Facts.Slope.Part411
public import Growth1324.Lower.Data.Facts.Slope.Part415
public import Growth1324.Lower.Data.Facts.Slope.Part419
public import Growth1324.Lower.Data.Facts.Slope.Part423
public import Growth1324.Lower.Data.Facts.Slope.Part427
public import Growth1324.Lower.Data.Facts.Slope.Part431
public import Growth1324.Lower.Data.Facts.Slope.Part435
public import Growth1324.Lower.Data.Facts.Slope.Part439
public import Growth1324.Lower.Data.Facts.Slope.Part443
public import Growth1324.Lower.Data.Facts.Slope.Part447
public import Growth1324.Lower.Data.Facts.Slope.Part451
public import Growth1324.Lower.Data.Facts.Slope.Part455
public import Growth1324.Lower.Data.Facts.Slope.Part459
public import Growth1324.Lower.Data.Facts.Slope.Part463
public import Growth1324.Lower.Data.Facts.Slope.Part467
public import Growth1324.Lower.Data.Facts.Slope.Part471
public import Growth1324.Lower.Data.Facts.Slope.Part475
public import Growth1324.Lower.Data.Facts.Slope.Part479
public import Growth1324.Lower.Data.Facts.Slope.Part483
public import Growth1324.Lower.Data.Facts.Slope.Part487
public import Growth1324.Lower.Data.Facts.Slope.Part491
public import Growth1324.Lower.Data.Facts.Slope.Part495
public import Growth1324.Lower.Data.Facts.Slope.Part499
public import Growth1324.Lower.Data.Facts.Slope.Part503
public import Growth1324.Lower.Data.Facts.Slope.Part507
public import Growth1324.Lower.Data.Facts.Slope.Part511
public import Growth1324.Lower.Data.Facts.Slope.Part515

/-! # Spans of 43 pages, 347 to 515

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list347 : List Wide := [Page347.cells3470,Page347.cells3471,Page347.cells3472,Page347.cells3473,Page347.cells3474,Page347.cells3475,Page347.cells3476,Page347.cells3477,Page347.cells3478,Page347.cells3479]

noncomputable def total347 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12985298444)),(.ofNat (nat_lit 12985330455)),true⟩,⟨(.ofNat (nat_lit 34885437681)),(.ofNat (nat_lit 34885469693)),true⟩,⟨(.ofNat (nat_lit 161632496606869)),(.ofNat (nat_lit 161632496638881)),true⟩,⟨(.ofNat (nat_lit 59101325789209)),(.ofNat (nat_lit 59101325821222)),true⟩,⟨(.ofNat (nat_lit 12921807969963)),(.ofNat (nat_lit 12921808001975)),true⟩,⟨(.ofNat (nat_lit 22891023299576)),(.ofNat (nat_lit 22891023331589)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1755698796211426)),(.ofNat (nat_lit 1755698797378825)),true⟩,⟨(.ofNat (nat_lit 640788436705474)),(.ofNat (nat_lit 640788437211209)),true⟩,⟨(.ofNat (nat_lit 140664324858384)),(.ofNat (nat_lit 140664325006675)),true⟩,⟨(.ofNat (nat_lit 242789351640996)),(.ofNat (nat_lit 242789351861313)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 136664174)),(.ofNat (nat_lit 136696184)),true⟩,⟨(.ofNat (nat_lit 331422561)),(.ofNat (nat_lit 331454571)),true⟩,⟨(.ofNat (nat_lit 541788559784)),(.ofNat (nat_lit 541788591795)),true⟩,⟨(.ofNat (nat_lit 258900038761)),(.ofNat (nat_lit 258900070771)),true⟩,⟨(.ofNat (nat_lit 56880347672)),(.ofNat (nat_lit 56880379682)),true⟩,⟨(.ofNat (nat_lit 118029073431)),(.ofNat (nat_lit 118029105442)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5866407951065)),(.ofNat (nat_lit 5866407986632)),true⟩,⟨(.ofNat (nat_lit 2681154102135)),(.ofNat (nat_lit 2681154135816)),true⟩,⟨(.ofNat (nat_lit 575967157513)),(.ofNat (nat_lit 575967189883)),true⟩,⟨(.ofNat (nat_lit 1167119455855)),(.ofNat (nat_lit 1167119488598)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 185370930767069948883)),(.ofNat (nat_lit 185370930767069951605)),true⟩⟩

theorem page347 : Span 3470 3480 list347 total347 :=
  ⟨.link (by decide +kernel) Page347.sums3470 <|
    .link (by decide +kernel) Page347.sums3471 <|
    .link (by decide +kernel) Page347.sums3472 <|
    .link (by decide +kernel) Page347.sums3473 <|
    .link (by decide +kernel) Page347.sums3474 <|
    .link (by decide +kernel) Page347.sums3475 <|
    .link (by decide +kernel) Page347.sums3476 <|
    .link (by decide +kernel) Page347.sums3477 <|
    .link (by decide +kernel) Page347.sums3478 <|
    .link (by decide +kernel) Page347.sums3479 <| .nil 3480,
    by decide +kernel⟩

noncomputable def list351 : List Wide := [Page351.cells3510,Page351.cells3511,Page351.cells3512,Page351.cells3513,Page351.cells3514,Page351.cells3515,Page351.cells3516,Page351.cells3517,Page351.cells3518,Page351.cells3519]

noncomputable def total351 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 12745479043)),(.ofNat (nat_lit 12745511056)),true⟩,⟨(.ofNat (nat_lit 34082503926)),(.ofNat (nat_lit 34082535938)),true⟩,⟨(.ofNat (nat_lit 147034294946685)),(.ofNat (nat_lit 147034294978695)),true⟩,⟨(.ofNat (nat_lit 53571492695088)),(.ofNat (nat_lit 53571492727100)),true⟩,⟨(.ofNat (nat_lit 11870924230069)),(.ofNat (nat_lit 11870924262080)),true⟩,⟨(.ofNat (nat_lit 20668147456918)),(.ofNat (nat_lit 20668147488931)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1533277446157058)),(.ofNat (nat_lit 1533277447150343)),true⟩,⟨(.ofNat (nat_lit 559074939238750)),(.ofNat (nat_lit 559074939675760)),true⟩,⟨(.ofNat (nat_lit 124054137274272)),(.ofNat (nat_lit 124054137406957)),true⟩,⟨(.ofNat (nat_lit 211539777964971)),(.ofNat (nat_lit 211539778158559)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 85487893)),(.ofNat (nat_lit 85519903)),true⟩,⟨(.ofNat (nat_lit 207613721)),(.ofNat (nat_lit 207645731)),true⟩,⟨(.ofNat (nat_lit 242370648843)),(.ofNat (nat_lit 242370680853)),true⟩,⟨(.ofNat (nat_lit 111976500056)),(.ofNat (nat_lit 111976532066)),true⟩,⟨(.ofNat (nat_lit 27225270999)),(.ofNat (nat_lit 27225303009)),true⟩,⟨(.ofNat (nat_lit 51244254352)),(.ofNat (nat_lit 51244286362)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2385656777734)),(.ofNat (nat_lit 2385656810995)),true⟩,⟨(.ofNat (nat_lit 1050596313258)),(.ofNat (nat_lit 1050596345837)),true⟩,⟨(.ofNat (nat_lit 250194591157)),(.ofNat (nat_lit 250194623304)),true⟩,⟨(.ofNat (nat_lit 457017726798)),(.ofNat (nat_lit 457017759060)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 180603068470937027319)),(.ofNat (nat_lit 180603068470937030039)),true⟩⟩

theorem page351 : Span 3510 3520 list351 total351 :=
  ⟨.link (by decide +kernel) Page351.sums3510 <|
    .link (by decide +kernel) Page351.sums3511 <|
    .link (by decide +kernel) Page351.sums3512 <|
    .link (by decide +kernel) Page351.sums3513 <|
    .link (by decide +kernel) Page351.sums3514 <|
    .link (by decide +kernel) Page351.sums3515 <|
    .link (by decide +kernel) Page351.sums3516 <|
    .link (by decide +kernel) Page351.sums3517 <|
    .link (by decide +kernel) Page351.sums3518 <|
    .link (by decide +kernel) Page351.sums3519 <| .nil 3520,
    by decide +kernel⟩

noncomputable def list355 : List Wide := [Page355.cells3550,Page355.cells3551,Page355.cells3552,Page355.cells3553,Page355.cells3554,Page355.cells3555,Page355.cells3556,Page355.cells3557,Page355.cells3558,Page355.cells3559]

noncomputable def total355 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 23393537984)),(.ofNat (nat_lit 23393569999)),true⟩,⟨(.ofNat (nat_lit 60081025857)),(.ofNat (nat_lit 60081057873)),true⟩,⟨(.ofNat (nat_lit 173882841082013)),(.ofNat (nat_lit 173882841114028)),true⟩,⟨(.ofNat (nat_lit 62189311220230)),(.ofNat (nat_lit 62189311252241)),true⟩,⟨(.ofNat (nat_lit 14044408295994)),(.ofNat (nat_lit 14044408328005)),true⟩,⟨(.ofNat (nat_lit 23360390997522)),(.ofNat (nat_lit 23360391029536)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1281852062285039)),(.ofNat (nat_lit 1281852062990764)),true⟩,⟨(.ofNat (nat_lit 468551919908739)),(.ofNat (nat_lit 468551920249624)),true⟩,⟨(.ofNat (nat_lit 106611626289258)),(.ofNat (nat_lit 106611626402822)),true⟩,⟨(.ofNat (nat_lit 176509731062176)),(.ofNat (nat_lit 176509731220988)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3697535)),(.ofNat (nat_lit 3729545)),true⟩,⟨(.ofNat (nat_lit 9007922)),(.ofNat (nat_lit 9039932)),true⟩,⟨(.ofNat (nat_lit 10622930831)),(.ofNat (nat_lit 10622962841)),true⟩,⟨(.ofNat (nat_lit 4476486532)),(.ofNat (nat_lit 4476518542)),true⟩,⟨(.ofNat (nat_lit 1169679100)),(.ofNat (nat_lit 1169711110)),true⟩,⟨(.ofNat (nat_lit 1952705710)),(.ofNat (nat_lit 1952737720)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 96893999951)),(.ofNat (nat_lit 96894032002)),true⟩,⟨(.ofNat (nat_lit 39238730503)),(.ofNat (nat_lit 39238762531)),true⟩,⟨(.ofNat (nat_lit 9979632090)),(.ofNat (nat_lit 9979664105)),true⟩,⟨(.ofNat (nat_lit 16332146152)),(.ofNat (nat_lit 16332178169)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 358221321790487583107)),(.ofNat (nat_lit 358221321790487585827)),true⟩⟩

theorem page355 : Span 3550 3560 list355 total355 :=
  ⟨.link (by decide +kernel) Page355.sums3550 <|
    .link (by decide +kernel) Page355.sums3551 <|
    .link (by decide +kernel) Page355.sums3552 <|
    .link (by decide +kernel) Page355.sums3553 <|
    .link (by decide +kernel) Page355.sums3554 <|
    .link (by decide +kernel) Page355.sums3555 <|
    .link (by decide +kernel) Page355.sums3556 <|
    .link (by decide +kernel) Page355.sums3557 <|
    .link (by decide +kernel) Page355.sums3558 <|
    .link (by decide +kernel) Page355.sums3559 <| .nil 3560,
    by decide +kernel⟩

noncomputable def list359 : List Wide := [Page359.cells3590,Page359.cells3591,Page359.cells3592,Page359.cells3593,Page359.cells3594,Page359.cells3595,Page359.cells3596,Page359.cells3597,Page359.cells3598,Page359.cells3599]

noncomputable def total359 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10783115695)),(.ofNat (nat_lit 10783147706)),true⟩,⟨(.ofNat (nat_lit 29034128727)),(.ofNat (nat_lit 29034160738)),true⟩,⟨(.ofNat (nat_lit 143342108728191)),(.ofNat (nat_lit 143342108760203)),true⟩,⟨(.ofNat (nat_lit 52544758521945)),(.ofNat (nat_lit 52544758553957)),true⟩,⟨(.ofNat (nat_lit 11435337281685)),(.ofNat (nat_lit 11435337313696)),true⟩,⟨(.ofNat (nat_lit 20229386512069)),(.ofNat (nat_lit 20229386544081)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1543319485351695)),(.ofNat (nat_lit 1543319486380034)),true⟩,⟨(.ofNat (nat_lit 564046609053356)),(.ofNat (nat_lit 564046609501496)),true⟩,⟨(.ofNat (nat_lit 123372241368158)),(.ofNat (nat_lit 123372241502164)),true⟩,⟨(.ofNat (nat_lit 212767809859563)),(.ofNat (nat_lit 212767810056387)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 121783839)),(.ofNat (nat_lit 121815849)),true⟩,⟨(.ofNat (nat_lit 298964904)),(.ofNat (nat_lit 298996914)),true⟩,⟨(.ofNat (nat_lit 528419833463)),(.ofNat (nat_lit 528419865474)),true⟩,⟨(.ofNat (nat_lit 248520811142)),(.ofNat (nat_lit 248520843152)),true⟩,⟨(.ofNat (nat_lit 53217651535)),(.ofNat (nat_lit 53217683545)),true⟩,⟨(.ofNat (nat_lit 107255742078)),(.ofNat (nat_lit 107255774089)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5562357633786)),(.ofNat (nat_lit 5562357669099)),true⟩,⟨(.ofNat (nat_lit 2498390748399)),(.ofNat (nat_lit 2498390781920)),true⟩,⟨(.ofNat (nat_lit 521270283970)),(.ofNat (nat_lit 521270316294)),true⟩,⟨(.ofNat (nat_lit 1026722017641)),(.ofNat (nat_lit 1026722050271)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 154136059754484051276)),(.ofNat (nat_lit 154136059754484053996)),true⟩⟩

theorem page359 : Span 3590 3600 list359 total359 :=
  ⟨.link (by decide +kernel) Page359.sums3590 <|
    .link (by decide +kernel) Page359.sums3591 <|
    .link (by decide +kernel) Page359.sums3592 <|
    .link (by decide +kernel) Page359.sums3593 <|
    .link (by decide +kernel) Page359.sums3594 <|
    .link (by decide +kernel) Page359.sums3595 <|
    .link (by decide +kernel) Page359.sums3596 <|
    .link (by decide +kernel) Page359.sums3597 <|
    .link (by decide +kernel) Page359.sums3598 <|
    .link (by decide +kernel) Page359.sums3599 <| .nil 3600,
    by decide +kernel⟩

noncomputable def list363 : List Wide := [Page363.cells3630,Page363.cells3631,Page363.cells3632,Page363.cells3633,Page363.cells3634,Page363.cells3635,Page363.cells3636,Page363.cells3637,Page363.cells3638,Page363.cells3639]

noncomputable def total363 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15966308776)),(.ofNat (nat_lit 15966340787)),true⟩,⟨(.ofNat (nat_lit 41433453793)),(.ofNat (nat_lit 41433485805)),true⟩,⟨(.ofNat (nat_lit 131881911490303)),(.ofNat (nat_lit 131881911522315)),true⟩,⟨(.ofNat (nat_lit 46793271402667)),(.ofNat (nat_lit 46793271434678)),true⟩,⟨(.ofNat (nat_lit 10666535316080)),(.ofNat (nat_lit 10666535348092)),true⟩,⟨(.ofNat (nat_lit 17559575903212)),(.ofNat (nat_lit 17559575935226)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1089146402226114)),(.ofNat (nat_lit 1089146402860525)),true⟩,⟨(.ofNat (nat_lit 393551378769103)),(.ofNat (nat_lit 393551379068121)),true⟩,⟨(.ofNat (nat_lit 89864325118674)),(.ofNat (nat_lit 89864325220285)),true⟩,⟨(.ofNat (nat_lit 147392640842529)),(.ofNat (nat_lit 147392640982892)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 15973901)),(.ofNat (nat_lit 16005911)),true⟩,⟨(.ofNat (nat_lit 38493068)),(.ofNat (nat_lit 38525078)),true⟩,⟨(.ofNat (nat_lit 33386472883)),(.ofNat (nat_lit 33386504893)),true⟩,⟨(.ofNat (nat_lit 13666713668)),(.ofNat (nat_lit 13666745678)),true⟩,⟨(.ofNat (nat_lit 3789560253)),(.ofNat (nat_lit 3789592263)),true⟩,⟨(.ofNat (nat_lit 5950085913)),(.ofNat (nat_lit 5950117923)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 287501449725)),(.ofNat (nat_lit 287501481858)),true⟩,⟨(.ofNat (nat_lit 112380923454)),(.ofNat (nat_lit 112380955514)),true⟩,⟨(.ofNat (nat_lit 30327324662)),(.ofNat (nat_lit 30327356685)),true⟩,⟨(.ofNat (nat_lit 46217566344)),(.ofNat (nat_lit 46217598375)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 233408860476551495620)),(.ofNat (nat_lit 233408860476551498341)),true⟩⟩

theorem page363 : Span 3630 3640 list363 total363 :=
  ⟨.link (by decide +kernel) Page363.sums3630 <|
    .link (by decide +kernel) Page363.sums3631 <|
    .link (by decide +kernel) Page363.sums3632 <|
    .link (by decide +kernel) Page363.sums3633 <|
    .link (by decide +kernel) Page363.sums3634 <|
    .link (by decide +kernel) Page363.sums3635 <|
    .link (by decide +kernel) Page363.sums3636 <|
    .link (by decide +kernel) Page363.sums3637 <|
    .link (by decide +kernel) Page363.sums3638 <|
    .link (by decide +kernel) Page363.sums3639 <| .nil 3640,
    by decide +kernel⟩

noncomputable def list367 : List Wide := [Page367.cells3670,Page367.cells3671,Page367.cells3672,Page367.cells3673,Page367.cells3674,Page367.cells3675,Page367.cells3676,Page367.cells3677,Page367.cells3678,Page367.cells3679]

noncomputable def total367 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15663704006)),(.ofNat (nat_lit 15663736016)),true⟩,⟨(.ofNat (nat_lit 41817003913)),(.ofNat (nat_lit 41817035925)),true⟩,⟨(.ofNat (nat_lit 185979042647175)),(.ofNat (nat_lit 185979042679187)),true⟩,⟨(.ofNat (nat_lit 67512500054072)),(.ofNat (nat_lit 67512500086084)),true⟩,⟨(.ofNat (nat_lit 15059451801954)),(.ofNat (nat_lit 15059451833966)),true⟩,⟨(.ofNat (nat_lit 25882059782207)),(.ofNat (nat_lit 25882059814218)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1923797155843625)),(.ofNat (nat_lit 1923797157076433)),true⟩,⟨(.ofNat (nat_lit 699721923224285)),(.ofNat (nat_lit 699721923762215)),true⟩,⟨(.ofNat (nat_lit 155996563488592)),(.ofNat (nat_lit 155996563646844)),true⟩,⟨(.ofNat (nat_lit 263637361721289)),(.ofNat (nat_lit 263637361954767)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 412524580)),(.ofNat (nat_lit 412556590)),true⟩,⟨(.ofNat (nat_lit 995290007)),(.ofNat (nat_lit 995322017)),true⟩,⟨(.ofNat (nat_lit 960686564669)),(.ofNat (nat_lit 960686596679)),true⟩,⟨(.ofNat (nat_lit 433282976422)),(.ofNat (nat_lit 433283008432)),true⟩,⟨(.ofNat (nat_lit 109224130950)),(.ofNat (nat_lit 109224162961)),true⟩,⟨(.ofNat (nat_lit 193158409789)),(.ofNat (nat_lit 193158441799)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8964207154030)),(.ofNat (nat_lit 8964207190668)),true⟩,⟨(.ofNat (nat_lit 3837514815962)),(.ofNat (nat_lit 3837514850020)),true⟩,⟨(.ofNat (nat_lit 947254277671)),(.ofNat (nat_lit 947254310194)),true⟩,⟨(.ofNat (nat_lit 1618213462145)),(.ofNat (nat_lit 1618213495032)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 204004654639228327787)),(.ofNat (nat_lit 204004654639228330507)),true⟩⟩

theorem page367 : Span 3670 3680 list367 total367 :=
  ⟨.link (by decide +kernel) Page367.sums3670 <|
    .link (by decide +kernel) Page367.sums3671 <|
    .link (by decide +kernel) Page367.sums3672 <|
    .link (by decide +kernel) Page367.sums3673 <|
    .link (by decide +kernel) Page367.sums3674 <|
    .link (by decide +kernel) Page367.sums3675 <|
    .link (by decide +kernel) Page367.sums3676 <|
    .link (by decide +kernel) Page367.sums3677 <|
    .link (by decide +kernel) Page367.sums3678 <|
    .link (by decide +kernel) Page367.sums3679 <| .nil 3680,
    by decide +kernel⟩

noncomputable def list371 : List Wide := [Page371.cells3710,Page371.cells3711,Page371.cells3712,Page371.cells3713,Page371.cells3714,Page371.cells3715,Page371.cells3716,Page371.cells3717,Page371.cells3718,Page371.cells3719]

noncomputable def total371 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 20272959434)),(.ofNat (nat_lit 20272991447)),true⟩,⟨(.ofNat (nat_lit 53292895226)),(.ofNat (nat_lit 53292927240)),true⟩,⟨(.ofNat (nat_lit 215264849063732)),(.ofNat (nat_lit 215264849095745)),true⟩,⟨(.ofNat (nat_lit 76898066677064)),(.ofNat (nat_lit 76898066709077)),true⟩,⟨(.ofNat (nat_lit 17438396849514)),(.ofNat (nat_lit 17438396881526)),true⟩,⟨(.ofNat (nat_lit 28954695725558)),(.ofNat (nat_lit 28954695757571)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2026515068295611)),(.ofNat (nat_lit 2026515069532126)),true⟩,⟨(.ofNat (nat_lit 732035805934919)),(.ofNat (nat_lit 732035806483143)),true⟩,⟨(.ofNat (nat_lit 165592042294643)),(.ofNat (nat_lit 165592042458105)),true⟩,⟨(.ofNat (nat_lit 273566558141563)),(.ofNat (nat_lit 273566558380129)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 134176181)),(.ofNat (nat_lit 134208191)),true⟩,⟨(.ofNat (nat_lit 324308193)),(.ofNat (nat_lit 324340203)),true⟩,⟨(.ofNat (nat_lit 465527485769)),(.ofNat (nat_lit 465527517780)),true⟩,⟨(.ofNat (nat_lit 197001549358)),(.ofNat (nat_lit 197001581368)),true⟩,⟨(.ofNat (nat_lit 53721151583)),(.ofNat (nat_lit 53721183593)),true⟩,⟨(.ofNat (nat_lit 85206988487)),(.ofNat (nat_lit 85207020497)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4639628229516)),(.ofNat (nat_lit 4639628264005)),true⟩,⟨(.ofNat (nat_lit 1881720087926)),(.ofNat (nat_lit 1881720120976)),true⟩,⟨(.ofNat (nat_lit 500926357269)),(.ofNat (nat_lit 500926389560)),true⟩,⟨(.ofNat (nat_lit 774445588253)),(.ofNat (nat_lit 774445620703)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 270974332546009721313)),(.ofNat (nat_lit 270974332546009724033)),true⟩⟩

theorem page371 : Span 3710 3720 list371 total371 :=
  ⟨.link (by decide +kernel) Page371.sums3710 <|
    .link (by decide +kernel) Page371.sums3711 <|
    .link (by decide +kernel) Page371.sums3712 <|
    .link (by decide +kernel) Page371.sums3713 <|
    .link (by decide +kernel) Page371.sums3714 <|
    .link (by decide +kernel) Page371.sums3715 <|
    .link (by decide +kernel) Page371.sums3716 <|
    .link (by decide +kernel) Page371.sums3717 <|
    .link (by decide +kernel) Page371.sums3718 <|
    .link (by decide +kernel) Page371.sums3719 <| .nil 3720,
    by decide +kernel⟩

noncomputable def list375 : List Wide := [Page375.cells3750,Page375.cells3751,Page375.cells3752,Page375.cells3753,Page375.cells3754,Page375.cells3755,Page375.cells3756,Page375.cells3757,Page375.cells3758,Page375.cells3759]

noncomputable def total375 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 28741432296)),(.ofNat (nat_lit 28741464309)),true⟩,⟨(.ofNat (nat_lit 75794035460)),(.ofNat (nat_lit 75794067472)),true⟩,⟨(.ofNat (nat_lit 339702651079820)),(.ofNat (nat_lit 339702651111834)),true⟩,⟨(.ofNat (nat_lit 121404208053093)),(.ofNat (nat_lit 121404208085105)),true⟩,⟨(.ofNat (nat_lit 27573831983239)),(.ofNat (nat_lit 27573832015253)),true⟩,⟨(.ofNat (nat_lit 45618811149228)),(.ofNat (nat_lit 45618811181239)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3289757802111860)),(.ofNat (nat_lit 3289757804108311)),true⟩,⟨(.ofNat (nat_lit 1187080397352715)),(.ofNat (nat_lit 1187080398222205)),true⟩,⟨(.ofNat (nat_lit 268573698055417)),(.ofNat (nat_lit 268573698300203)),true⟩,⟨(.ofNat (nat_lit 442451819112672)),(.ofNat (nat_lit 442451819478697)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 411825807)),(.ofNat (nat_lit 411857817)),true⟩,⟨(.ofNat (nat_lit 993869734)),(.ofNat (nat_lit 993901745)),true⟩,⟨(.ofNat (nat_lit 1208782604497)),(.ofNat (nat_lit 1208782636507)),true⟩,⟨(.ofNat (nat_lit 504684134288)),(.ofNat (nat_lit 504684166298)),true⟩,⟨(.ofNat (nat_lit 139863167780)),(.ofNat (nat_lit 139863199790)),true⟩,⟨(.ofNat (nat_lit 214858882333)),(.ofNat (nat_lit 214858914343)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11352806590456)),(.ofNat (nat_lit 11352806628123)),true⟩,⟨(.ofNat (nat_lit 4530885258651)),(.ofNat (nat_lit 4530885292999)),true⟩,⟨(.ofNat (nat_lit 1224008316217)),(.ofNat (nat_lit 1224008348870)),true⟩,⟨(.ofNat (nat_lit 1829166727114)),(.ofNat (nat_lit 1829166760090)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 304161796485353808466)),(.ofNat (nat_lit 304161796485353811186)),true⟩⟩

theorem page375 : Span 3750 3760 list375 total375 :=
  ⟨.link (by decide +kernel) Page375.sums3750 <|
    .link (by decide +kernel) Page375.sums3751 <|
    .link (by decide +kernel) Page375.sums3752 <|
    .link (by decide +kernel) Page375.sums3753 <|
    .link (by decide +kernel) Page375.sums3754 <|
    .link (by decide +kernel) Page375.sums3755 <|
    .link (by decide +kernel) Page375.sums3756 <|
    .link (by decide +kernel) Page375.sums3757 <|
    .link (by decide +kernel) Page375.sums3758 <|
    .link (by decide +kernel) Page375.sums3759 <| .nil 3760,
    by decide +kernel⟩

noncomputable def list379 : List Wide := [Page379.cells3790,Page379.cells3791,Page379.cells3792,Page379.cells3793,Page379.cells3794,Page379.cells3795,Page379.cells3796,Page379.cells3797,Page379.cells3798,Page379.cells3799]

noncomputable def total379 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16021142476)),(.ofNat (nat_lit 16021174491)),true⟩,⟨(.ofNat (nat_lit 43002702702)),(.ofNat (nat_lit 43002734716)),true⟩,⟨(.ofNat (nat_lit 212593370388262)),(.ofNat (nat_lit 212593370420274)),true⟩,⟨(.ofNat (nat_lit 77491803461636)),(.ofNat (nat_lit 77491803493648)),true⟩,⟨(.ofNat (nat_lit 17103361263486)),(.ofNat (nat_lit 17103361295497)),true⟩,⟨(.ofNat (nat_lit 29629970365063)),(.ofNat (nat_lit 29629970397074)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2261234344228222)),(.ofNat (nat_lit 2261234345705082)),true⟩,⟨(.ofNat (nat_lit 823553079804944)),(.ofNat (nat_lit 823553080441117)),true⟩,⟨(.ofNat (nat_lit 181966340964143)),(.ofNat (nat_lit 181966341145379)),true⟩,⟨(.ofNat (nat_lit 309326562407799)),(.ofNat (nat_lit 309326562678902)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 686653721)),(.ofNat (nat_lit 686685731)),true⟩,⟨(.ofNat (nat_lit 1660978834)),(.ofNat (nat_lit 1661010845)),true⟩,⟨(.ofNat (nat_lit 1945346925659)),(.ofNat (nat_lit 1945346957669)),true⟩,⟨(.ofNat (nat_lit 889610260364)),(.ofNat (nat_lit 889610292375)),true⟩,⟨(.ofNat (nat_lit 209217904735)),(.ofNat (nat_lit 209217936745)),true⟩,⟨(.ofNat (nat_lit 380076730903)),(.ofNat (nat_lit 380076762914)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18753418021680)),(.ofNat (nat_lit 18753418064085)),true⟩,⟨(.ofNat (nat_lit 8151355739136)),(.ofNat (nat_lit 8151355775765)),true⟩,⟨(.ofNat (nat_lit 1867359297872)),(.ofNat (nat_lit 1867359330940)),true⟩,⟨(.ofNat (nat_lit 3292257930831)),(.ofNat (nat_lit 3292257964708)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 177226758632962970234)),(.ofNat (nat_lit 177226758632962972954)),true⟩⟩

theorem page379 : Span 3790 3800 list379 total379 :=
  ⟨.link (by decide +kernel) Page379.sums3790 <|
    .link (by decide +kernel) Page379.sums3791 <|
    .link (by decide +kernel) Page379.sums3792 <|
    .link (by decide +kernel) Page379.sums3793 <|
    .link (by decide +kernel) Page379.sums3794 <|
    .link (by decide +kernel) Page379.sums3795 <|
    .link (by decide +kernel) Page379.sums3796 <|
    .link (by decide +kernel) Page379.sums3797 <|
    .link (by decide +kernel) Page379.sums3798 <|
    .link (by decide +kernel) Page379.sums3799 <| .nil 3800,
    by decide +kernel⟩

noncomputable def list383 : List Wide := [Page383.cells3830,Page383.cells3831,Page383.cells3832,Page383.cells3833,Page383.cells3834,Page383.cells3835,Page383.cells3836,Page383.cells3837,Page383.cells3838,Page383.cells3839]

noncomputable def total383 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11499666646)),(.ofNat (nat_lit 11499698658)),true⟩,⟨(.ofNat (nat_lit 30999317629)),(.ofNat (nat_lit 30999349639)),true⟩,⟨(.ofNat (nat_lit 153109424928061)),(.ofNat (nat_lit 153109424960071)),true⟩,⟨(.ofNat (nat_lit 56036036938751)),(.ofNat (nat_lit 56036036970764)),true⟩,⟨(.ofNat (nat_lit 12131845493431)),(.ofNat (nat_lit 12131845525445)),true⟩,⟨(.ofNat (nat_lit 21511887389339)),(.ofNat (nat_lit 21511887421352)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1658651265418338)),(.ofNat (nat_lit 1658651266530896)),true⟩,⟨(.ofNat (nat_lit 605584822982194)),(.ofNat (nat_lit 605584823464914)),true⟩,⟨(.ofNat (nat_lit 131966356251332)),(.ofNat (nat_lit 131966356393469)),true⟩,⟨(.ofNat (nat_lit 227980894101818)),(.ofNat (nat_lit 227980894312067)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 109396278)),(.ofNat (nat_lit 109428289)),true⟩,⟨(.ofNat (nat_lit 266098010)),(.ofNat (nat_lit 266130020)),true⟩,⟨(.ofNat (nat_lit 400127658801)),(.ofNat (nat_lit 400127690811)),true⟩,⟨(.ofNat (nat_lit 186384111300)),(.ofNat (nat_lit 186384143311)),true⟩,⟨(.ofNat (nat_lit 38920482588)),(.ofNat (nat_lit 38920514598)),true⟩,⟨(.ofNat (nat_lit 79526846865)),(.ofNat (nat_lit 79526878875)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4141604286195)),(.ofNat (nat_lit 4141604321167)),true⟩,⟨(.ofNat (nat_lit 1838752353157)),(.ofNat (nat_lit 1838752386495)),true⟩,⟨(.ofNat (nat_lit 372699217154)),(.ofNat (nat_lit 372699249430)),true⟩,⟨(.ofNat (nat_lit 744200578109)),(.ofNat (nat_lit 744200610654)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 144534699092452739283)),(.ofNat (nat_lit 144534699092452742003)),true⟩⟩

theorem page383 : Span 3830 3840 list383 total383 :=
  ⟨.link (by decide +kernel) Page383.sums3830 <|
    .link (by decide +kernel) Page383.sums3831 <|
    .link (by decide +kernel) Page383.sums3832 <|
    .link (by decide +kernel) Page383.sums3833 <|
    .link (by decide +kernel) Page383.sums3834 <|
    .link (by decide +kernel) Page383.sums3835 <|
    .link (by decide +kernel) Page383.sums3836 <|
    .link (by decide +kernel) Page383.sums3837 <|
    .link (by decide +kernel) Page383.sums3838 <|
    .link (by decide +kernel) Page383.sums3839 <| .nil 3840,
    by decide +kernel⟩

noncomputable def list387 : List Wide := [Page387.cells3870,Page387.cells3871,Page387.cells3872,Page387.cells3873,Page387.cells3874,Page387.cells3875,Page387.cells3876,Page387.cells3877,Page387.cells3878,Page387.cells3879]

noncomputable def total387 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 13609287771)),(.ofNat (nat_lit 13609319781)),true⟩,⟨(.ofNat (nat_lit 37062528192)),(.ofNat (nat_lit 37062560202)),true⟩,⟨(.ofNat (nat_lit 257034500902583)),(.ofNat (nat_lit 257034500934594)),true⟩,⟨(.ofNat (nat_lit 93389064663593)),(.ofNat (nat_lit 93389064695604)),true⟩,⟨(.ofNat (nat_lit 20203586265076)),(.ofNat (nat_lit 20203586297088)),true⟩,⟨(.ofNat (nat_lit 35401398252050)),(.ofNat (nat_lit 35401398284061)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3028222930801738)),(.ofNat (nat_lit 3028222932922211)),true⟩,⟨(.ofNat (nat_lit 1096335637138685)),(.ofNat (nat_lit 1096335638020960)),true⟩,⟨(.ofNat (nat_lit 238264975557535)),(.ofNat (nat_lit 238264975794318)),true⟩,⟨(.ofNat (nat_lit 408241778445648)),(.ofNat (nat_lit 408241778808965)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 663079501)),(.ofNat (nat_lit 663111512)),true⟩,⟨(.ofNat (nat_lit 1609981384)),(.ofNat (nat_lit 1610013394)),true⟩,⟨(.ofNat (nat_lit 3173151739524)),(.ofNat (nat_lit 3173151771534)),true⟩,⟨(.ofNat (nat_lit 1423045376041)),(.ofNat (nat_lit 1423045408052)),true⟩,⟨(.ofNat (nat_lit 295605360784)),(.ofNat (nat_lit 295605392794)),true⟩,⟨(.ofNat (nat_lit 571161899381)),(.ofNat (nat_lit 571161931391)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 34099979044310)),(.ofNat (nat_lit 34099979103002)),true⟩,⟨(.ofNat (nat_lit 14579103550164)),(.ofNat (nat_lit 14579103593643)),true⟩,⟨(.ofNat (nat_lit 2918549135611)),(.ofNat (nat_lit 2918549169892)),true⟩,⟨(.ofNat (nat_lit 5537176406594)),(.ofNat (nat_lit 5537176442905)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 130949317150930337949)),(.ofNat (nat_lit 130949317150930340671)),true⟩⟩

theorem page387 : Span 3870 3880 list387 total387 :=
  ⟨.link (by decide +kernel) Page387.sums3870 <|
    .link (by decide +kernel) Page387.sums3871 <|
    .link (by decide +kernel) Page387.sums3872 <|
    .link (by decide +kernel) Page387.sums3873 <|
    .link (by decide +kernel) Page387.sums3874 <|
    .link (by decide +kernel) Page387.sums3875 <|
    .link (by decide +kernel) Page387.sums3876 <|
    .link (by decide +kernel) Page387.sums3877 <|
    .link (by decide +kernel) Page387.sums3878 <|
    .link (by decide +kernel) Page387.sums3879 <| .nil 3880,
    by decide +kernel⟩

noncomputable def list391 : List Wide := [Page391.cells3910,Page391.cells3911,Page391.cells3912,Page391.cells3913,Page391.cells3914,Page391.cells3915,Page391.cells3916,Page391.cells3917,Page391.cells3918,Page391.cells3919]

noncomputable def total391 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11425804211)),(.ofNat (nat_lit 11425836222)),true⟩,⟨(.ofNat (nat_lit 31278795580)),(.ofNat (nat_lit 31278827590)),true⟩,⟨(.ofNat (nat_lit 217900308179892)),(.ofNat (nat_lit 217900308211903)),true⟩,⟨(.ofNat (nat_lit 79032199900009)),(.ofNat (nat_lit 79032199932020)),true⟩,⟨(.ofNat (nat_lit 16909156471687)),(.ofNat (nat_lit 16909156503697)),true⟩,⟨(.ofNat (nat_lit 30051706070254)),(.ofNat (nat_lit 30051706102266)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2594821786300253)),(.ofNat (nat_lit 2594821788144066)),true⟩,⟨(.ofNat (nat_lit 938499507923508)),(.ofNat (nat_lit 938499508691763)),true⟩,⟨(.ofNat (nat_lit 202438811285602)),(.ofNat (nat_lit 202438811493766)),true⟩,⟨(.ofNat (nat_lit 350198204746750)),(.ofNat (nat_lit 350198205065938)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 832406210)),(.ofNat (nat_lit 832438220)),true⟩,⟨(.ofNat (nat_lit 2010966905)),(.ofNat (nat_lit 2010998916)),true⟩,⟨(.ofNat (nat_lit 3154005765241)),(.ofNat (nat_lit 3154005797252)),true⟩,⟨(.ofNat (nat_lit 1393240125248)),(.ofNat (nat_lit 1393240157258)),true⟩,⟨(.ofNat (nat_lit 265343149988)),(.ofNat (nat_lit 265343182000)),true⟩,⟨(.ofNat (nat_lit 573681541844)),(.ofNat (nat_lit 573681573855)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 33067440946788)),(.ofNat (nat_lit 33067441011385)),true⟩,⟨(.ofNat (nat_lit 13832237014096)),(.ofNat (nat_lit 13832237059619)),true⟩,⟨(.ofNat (nat_lit 2514469656144)),(.ofNat (nat_lit 2514469690569)),true⟩,⟨(.ofNat (nat_lit 5356004804117)),(.ofNat (nat_lit 5356004841265)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 119712504253631966907)),(.ofNat (nat_lit 119712504253631969627)),true⟩⟩

theorem page391 : Span 3910 3920 list391 total391 :=
  ⟨.link (by decide +kernel) Page391.sums3910 <|
    .link (by decide +kernel) Page391.sums3911 <|
    .link (by decide +kernel) Page391.sums3912 <|
    .link (by decide +kernel) Page391.sums3913 <|
    .link (by decide +kernel) Page391.sums3914 <|
    .link (by decide +kernel) Page391.sums3915 <|
    .link (by decide +kernel) Page391.sums3916 <|
    .link (by decide +kernel) Page391.sums3917 <|
    .link (by decide +kernel) Page391.sums3918 <|
    .link (by decide +kernel) Page391.sums3919 <| .nil 3920,
    by decide +kernel⟩

noncomputable def list395 : List Wide := [Page395.cells3950,Page395.cells3951,Page395.cells3952,Page395.cells3953,Page395.cells3954,Page395.cells3955,Page395.cells3956,Page395.cells3957,Page395.cells3958,Page395.cells3959]

noncomputable def total395 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10523442119)),(.ofNat (nat_lit 10523474129)),true⟩,⟨(.ofNat (nat_lit 28897485583)),(.ofNat (nat_lit 28897517596)),true⟩,⟨(.ofNat (nat_lit 228675228053992)),(.ofNat (nat_lit 228675228086003)),true⟩,⟨(.ofNat (nat_lit 82721398525642)),(.ofNat (nat_lit 82721398557654)),true⟩,⟨(.ofNat (nat_lit 17713150258557)),(.ofNat (nat_lit 17713150290568)),true⟩,⟨(.ofNat (nat_lit 31229483230541)),(.ofNat (nat_lit 31229483262554)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2753485422996092)),(.ofNat (nat_lit 2753485424968381)),true⟩,⟨(.ofNat (nat_lit 993482423292110)),(.ofNat (nat_lit 993482424108680)),true⟩,⟨(.ofNat (nat_lit 214312880804316)),(.ofNat (nat_lit 214312881023670)),true⟩,⟨(.ofNat (nat_lit 368873569558897)),(.ofNat (nat_lit 368873569895337)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1050061536)),(.ofNat (nat_lit 1050093548)),true⟩,⟨(.ofNat (nat_lit 2537596980)),(.ofNat (nat_lit 2537628990)),true⟩,⟨(.ofNat (nat_lit 4792113793309)),(.ofNat (nat_lit 4792113825320)),true⟩,⟨(.ofNat (nat_lit 2044408299867)),(.ofNat (nat_lit 2044408331878)),true⟩,⟨(.ofNat (nat_lit 393413462122)),(.ofNat (nat_lit 393413494132)),true⟩,⟨(.ofNat (nat_lit 798997729104)),(.ofNat (nat_lit 798997761114)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 50896365201340)),(.ofNat (nat_lit 50896365284722)),true⟩,⟨(.ofNat (nat_lit 20577866925130)),(.ofNat (nat_lit 20577866977667)),true⟩,⟨(.ofNat (nat_lit 3755699138097)),(.ofNat (nat_lit 3755699173772)),true⟩,⟨(.ofNat (nat_lit 7553778579762)),(.ofNat (nat_lit 7553778619132)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 103623766762037711692)),(.ofNat (nat_lit 103623766762037714413)),true⟩⟩

theorem page395 : Span 3950 3960 list395 total395 :=
  ⟨.link (by decide +kernel) Page395.sums3950 <|
    .link (by decide +kernel) Page395.sums3951 <|
    .link (by decide +kernel) Page395.sums3952 <|
    .link (by decide +kernel) Page395.sums3953 <|
    .link (by decide +kernel) Page395.sums3954 <|
    .link (by decide +kernel) Page395.sums3955 <|
    .link (by decide +kernel) Page395.sums3956 <|
    .link (by decide +kernel) Page395.sums3957 <|
    .link (by decide +kernel) Page395.sums3958 <|
    .link (by decide +kernel) Page395.sums3959 <| .nil 3960,
    by decide +kernel⟩

noncomputable def list399 : List Wide := [Page399.cells3990,Page399.cells3991,Page399.cells3992,Page399.cells3993,Page399.cells3994,Page399.cells3995,Page399.cells3996,Page399.cells3997,Page399.cells3998,Page399.cells3999]

noncomputable def total399 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9502982762)),(.ofNat (nat_lit 9503014772)),true⟩,⟨(.ofNat (nat_lit 26016214752)),(.ofNat (nat_lit 26016246762)),true⟩,⟨(.ofNat (nat_lit 209782250463147)),(.ofNat (nat_lit 209782250495158)),true⟩,⟨(.ofNat (nat_lit 75604121233994)),(.ofNat (nat_lit 75604121266004)),true⟩,⟨(.ofNat (nat_lit 16243739897601)),(.ofNat (nat_lit 16243739929611)),true⟩,⟨(.ofNat (nat_lit 28371217793066)),(.ofNat (nat_lit 28371217825077)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2483282097866382)),(.ofNat (nat_lit 2483282099627540)),true⟩,⟨(.ofNat (nat_lit 894629843836305)),(.ofNat (nat_lit 894629844569009)),true⟩,⟨(.ofNat (nat_lit 193444592338739)),(.ofNat (nat_lit 193444592538784)),true⟩,⟨(.ofNat (nat_lit 331220619430114)),(.ofNat (nat_lit 331220619733942)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 825416685)),(.ofNat (nat_lit 825448696)),true⟩,⟨(.ofNat (nat_lit 1992424029)),(.ofNat (nat_lit 1992456039)),true⟩,⟨(.ofNat (nat_lit 3644607282906)),(.ofNat (nat_lit 3644607314916)),true⟩,⟨(.ofNat (nat_lit 1498545986940)),(.ofNat (nat_lit 1498546018951)),true⟩,⟨(.ofNat (nat_lit 300704412277)),(.ofNat (nat_lit 300704444288)),true⟩,⟨(.ofNat (nat_lit 569106009584)),(.ofNat (nat_lit 569106041595)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 37362937656880)),(.ofNat (nat_lit 37362937725158)),true⟩,⟨(.ofNat (nat_lit 14585591121115)),(.ofNat (nat_lit 14585591167080)),true⟩,⟨(.ofNat (nat_lit 2763645648577)),(.ofNat (nat_lit 2763645683157)),true⟩,⟨(.ofNat (nat_lit 5196681974749)),(.ofNat (nat_lit 5196682011600)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 90335650504897921939)),(.ofNat (nat_lit 90335650504897924660)),true⟩⟩

theorem page399 : Span 3990 4000 list399 total399 :=
  ⟨.link (by decide +kernel) Page399.sums3990 <|
    .link (by decide +kernel) Page399.sums3991 <|
    .link (by decide +kernel) Page399.sums3992 <|
    .link (by decide +kernel) Page399.sums3993 <|
    .link (by decide +kernel) Page399.sums3994 <|
    .link (by decide +kernel) Page399.sums3995 <|
    .link (by decide +kernel) Page399.sums3996 <|
    .link (by decide +kernel) Page399.sums3997 <|
    .link (by decide +kernel) Page399.sums3998 <|
    .link (by decide +kernel) Page399.sums3999 <| .nil 4000,
    by decide +kernel⟩

noncomputable def list403 : List Wide := [Page403.cells4030,Page403.cells4031,Page403.cells4032,Page403.cells4033,Page403.cells4034,Page403.cells4035,Page403.cells4036,Page403.cells4037,Page403.cells4038,Page403.cells4039]

noncomputable def total403 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9989460506)),(.ofNat (nat_lit 9989492518)),true⟩,⟨(.ofNat (nat_lit 27495517741)),(.ofNat (nat_lit 27495549752)),true⟩,⟨(.ofNat (nat_lit 246936560421755)),(.ofNat (nat_lit 246936560453765)),true⟩,⟨(.ofNat (nat_lit 88929941411804)),(.ofNat (nat_lit 88929941443815)),true⟩,⟨(.ofNat (nat_lit 19072733520275)),(.ofNat (nat_lit 19072733552285)),true⟩,⟨(.ofNat (nat_lit 33275037642860)),(.ofNat (nat_lit 33275037674871)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2980883596775806)),(.ofNat (nat_lit 2980883598919752)),true⟩,⟨(.ofNat (nat_lit 1072060238349969)),(.ofNat (nat_lit 1072060239232386)),true⟩,⟨(.ofNat (nat_lit 231405132744669)),(.ofNat (nat_lit 231405132979641)),true⟩,⟨(.ofNat (nat_lit 395781934906763)),(.ofNat (nat_lit 395781935267145)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1144273558)),(.ofNat (nat_lit 1144305569)),true⟩,⟨(.ofNat (nat_lit 2770693414)),(.ofNat (nat_lit 2770725424)),true⟩,⟨(.ofNat (nat_lit 5674707508267)),(.ofNat (nat_lit 5674707540277)),true⟩,⟨(.ofNat (nat_lit 2282277382128)),(.ofNat (nat_lit 2282277414138)),true⟩,⟨(.ofNat (nat_lit 449025849958)),(.ofNat (nat_lit 449025881971)),true⟩,⟨(.ofNat (nat_lit 831296562890)),(.ofNat (nat_lit 831296594900)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 57904228633404)),(.ofNat (nat_lit 57904228722289)),true⟩,⟨(.ofNat (nat_lit 22113404004422)),(.ofNat (nat_lit 22113404057809)),true⟩,⟨(.ofNat (nat_lit 4086333501873)),(.ofNat (nat_lit 4086333537699)),true⟩,⟨(.ofNat (nat_lit 7551566341950)),(.ofNat (nat_lit 7551566381034)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 85744545370596429008)),(.ofNat (nat_lit 85744545370596431728)),true⟩⟩

theorem page403 : Span 4030 4040 list403 total403 :=
  ⟨.link (by decide +kernel) Page403.sums4030 <|
    .link (by decide +kernel) Page403.sums4031 <|
    .link (by decide +kernel) Page403.sums4032 <|
    .link (by decide +kernel) Page403.sums4033 <|
    .link (by decide +kernel) Page403.sums4034 <|
    .link (by decide +kernel) Page403.sums4035 <|
    .link (by decide +kernel) Page403.sums4036 <|
    .link (by decide +kernel) Page403.sums4037 <|
    .link (by decide +kernel) Page403.sums4038 <|
    .link (by decide +kernel) Page403.sums4039 <| .nil 4040,
    by decide +kernel⟩

noncomputable def list407 : List Wide := [Page407.cells4070,Page407.cells4071,Page407.cells4072,Page407.cells4073,Page407.cells4074,Page407.cells4075,Page407.cells4076,Page407.cells4077,Page407.cells4078,Page407.cells4079]

noncomputable def total407 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10222172142)),(.ofNat (nat_lit 10222204155)),true⟩,⟨(.ofNat (nat_lit 28315513078)),(.ofNat (nat_lit 28315545088)),true⟩,⟨(.ofNat (nat_lit 280668507429145)),(.ofNat (nat_lit 280668507461155)),true⟩,⟨(.ofNat (nat_lit 99824566651508)),(.ofNat (nat_lit 99824566683518)),true⟩,⟨(.ofNat (nat_lit 21752072747067)),(.ofNat (nat_lit 21752072779077)),true⟩,⟨(.ofNat (nat_lit 37426521316146)),(.ofNat (nat_lit 37426521348158)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3507351273230017)),(.ofNat (nat_lit 3507351275763678)),true⟩,⟨(.ofNat (nat_lit 1251609679333508)),(.ofNat (nat_lit 1251609680365012)),true⟩,⟨(.ofNat (nat_lit 273207980226802)),(.ofNat (nat_lit 273207980498949)),true⟩,⟨(.ofNat (nat_lit 463101518353301)),(.ofNat (nat_lit 463101518772866)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2644897304)),(.ofNat (nat_lit 2644929315)),true⟩,⟨(.ofNat (nat_lit 6368604020)),(.ofNat (nat_lit 6368636032)),true⟩,⟨(.ofNat (nat_lit 8748153086833)),(.ofNat (nat_lit 8748153118843)),true⟩,⟨(.ofNat (nat_lit 3348906598784)),(.ofNat (nat_lit 3348906630794)),true⟩,⟨(.ofNat (nat_lit 781742669526)),(.ofNat (nat_lit 781742701537)),true⟩,⟨(.ofNat (nat_lit 1414794819674)),(.ofNat (nat_lit 1414794851685)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 86887693961898)),(.ofNat (nat_lit 86887694088801)),true⟩,⟨(.ofNat (nat_lit 31184740006735)),(.ofNat (nat_lit 31184740071784)),true⟩,⟨(.ofNat (nat_lit 6996323544792)),(.ofNat (nat_lit 6996323584100)),true⟩,⟨(.ofNat (nat_lit 12339912132767)),(.ofNat (nat_lit 12339912177673)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 86992078357998890769)),(.ofNat (nat_lit 86992078357998893489)),true⟩⟩

theorem page407 : Span 4070 4080 list407 total407 :=
  ⟨.link (by decide +kernel) Page407.sums4070 <|
    .link (by decide +kernel) Page407.sums4071 <|
    .link (by decide +kernel) Page407.sums4072 <|
    .link (by decide +kernel) Page407.sums4073 <|
    .link (by decide +kernel) Page407.sums4074 <|
    .link (by decide +kernel) Page407.sums4075 <|
    .link (by decide +kernel) Page407.sums4076 <|
    .link (by decide +kernel) Page407.sums4077 <|
    .link (by decide +kernel) Page407.sums4078 <|
    .link (by decide +kernel) Page407.sums4079 <| .nil 4080,
    by decide +kernel⟩

noncomputable def list411 : List Wide := [Page411.cells4110,Page411.cells4111,Page411.cells4112,Page411.cells4113,Page411.cells4114,Page411.cells4115,Page411.cells4116,Page411.cells4117,Page411.cells4118,Page411.cells4119]

noncomputable def total411 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10666097839)),(.ofNat (nat_lit 10666129850)),true⟩,⟨(.ofNat (nat_lit 29581867071)),(.ofNat (nat_lit 29581899081)),true⟩,⟨(.ofNat (nat_lit 341533323295549)),(.ofNat (nat_lit 341533323327561)),true⟩,⟨(.ofNat (nat_lit 121055315680695)),(.ofNat (nat_lit 121055315712706)),true⟩,⟨(.ofNat (nat_lit 26496446958783)),(.ofNat (nat_lit 26496446990793)),true⟩,⟨(.ofNat (nat_lit 45002039730982)),(.ofNat (nat_lit 45002039762993)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4322016671446065)),(.ofNat (nat_lit 4322016674581360)),true⟩,⟨(.ofNat (nat_lit 1537953827433481)),(.ofNat (nat_lit 1537953828699202)),true⟩,⟨(.ofNat (nat_lit 336448058531123)),(.ofNat (nat_lit 336448058859536)),true⟩,⟨(.ofNat (nat_lit 565736761910713)),(.ofNat (nat_lit 565736762418309)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3191258113)),(.ofNat (nat_lit 3191290123)),true⟩,⟨(.ofNat (nat_lit 7687991990)),(.ofNat (nat_lit 7688024000)),true⟩,⟨(.ofNat (nat_lit 12867448130458)),(.ofNat (nat_lit 12867448162468)),true⟩,⟨(.ofNat (nat_lit 4674081712425)),(.ofNat (nat_lit 4674081744436)),true⟩,⟨(.ofNat (nat_lit 1163578163358)),(.ofNat (nat_lit 1163578195370)),true⟩,⟨(.ofNat (nat_lit 1841139015370)),(.ofNat (nat_lit 1841139047381)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 128924827917820)),(.ofNat (nat_lit 128924828092824)),true⟩,⟨(.ofNat (nat_lit 43952567950265)),(.ofNat (nat_lit 43952568029434)),true⟩,⟨(.ofNat (nat_lit 10480178351809)),(.ofNat (nat_lit 10480178394875)),true⟩,⟨(.ofNat (nat_lit 16180792805340)),(.ofNat (nat_lit 16180792854352)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74901105230041978592)),(.ofNat (nat_lit 74901105230041981312)),true⟩⟩

theorem page411 : Span 4110 4120 list411 total411 :=
  ⟨.link (by decide +kernel) Page411.sums4110 <|
    .link (by decide +kernel) Page411.sums4111 <|
    .link (by decide +kernel) Page411.sums4112 <|
    .link (by decide +kernel) Page411.sums4113 <|
    .link (by decide +kernel) Page411.sums4114 <|
    .link (by decide +kernel) Page411.sums4115 <|
    .link (by decide +kernel) Page411.sums4116 <|
    .link (by decide +kernel) Page411.sums4117 <|
    .link (by decide +kernel) Page411.sums4118 <|
    .link (by decide +kernel) Page411.sums4119 <| .nil 4120,
    by decide +kernel⟩

noncomputable def list415 : List Wide := [Page415.cells4150,Page415.cells4151,Page415.cells4152,Page415.cells4153,Page415.cells4154,Page415.cells4155,Page415.cells4156,Page415.cells4157,Page415.cells4158,Page415.cells4159]

noncomputable def total415 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11130540174)),(.ofNat (nat_lit 11130572187)),true⟩,⟨(.ofNat (nat_lit 31014584341)),(.ofNat (nat_lit 31014616351)),true⟩,⟨(.ofNat (nat_lit 396656427781737)),(.ofNat (nat_lit 396656427813748)),true⟩,⟨(.ofNat (nat_lit 140697380268207)),(.ofNat (nat_lit 140697380300217)),true⟩,⟨(.ofNat (nat_lit 30551958407451)),(.ofNat (nat_lit 30551958439462)),true⟩,⟨(.ofNat (nat_lit 52143528545916)),(.ofNat (nat_lit 52143528577927)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5211174288070352)),(.ofNat (nat_lit 5211174291991249)),true⟩,⟨(.ofNat (nat_lit 1851267322902070)),(.ofNat (nat_lit 1851267324461841)),true⟩,⟨(.ofNat (nat_lit 402264175474023)),(.ofNat (nat_lit 402264175868662)),true⟩,⟨(.ofNat (nat_lit 678359123772116)),(.ofNat (nat_lit 678359124387847)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3068651707)),(.ofNat (nat_lit 3068683717)),true⟩,⟨(.ofNat (nat_lit 7401132765)),(.ofNat (nat_lit 7401164775)),true⟩,⟨(.ofNat (nat_lit 16479898320254)),(.ofNat (nat_lit 16479898352265)),true⟩,⟨(.ofNat (nat_lit 5696592715689)),(.ofNat (nat_lit 5696592747700)),true⟩,⟨(.ofNat (nat_lit 1322274784222)),(.ofNat (nat_lit 1322274816234)),true⟩,⟨(.ofNat (nat_lit 2044693507469)),(.ofNat (nat_lit 2044693539482)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 171226319244724)),(.ofNat (nat_lit 171226319481534)),true⟩,⟨(.ofNat (nat_lit 55238322516381)),(.ofNat (nat_lit 55238322611718)),true⟩,⟨(.ofNat (nat_lit 12091825151528)),(.ofNat (nat_lit 12091825196958)),true⟩,⟨(.ofNat (nat_lit 18416089150623)),(.ofNat (nat_lit 18416089202934)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 73985015841615838149)),(.ofNat (nat_lit 73985015841615840869)),true⟩⟩

theorem page415 : Span 4150 4160 list415 total415 :=
  ⟨.link (by decide +kernel) Page415.sums4150 <|
    .link (by decide +kernel) Page415.sums4151 <|
    .link (by decide +kernel) Page415.sums4152 <|
    .link (by decide +kernel) Page415.sums4153 <|
    .link (by decide +kernel) Page415.sums4154 <|
    .link (by decide +kernel) Page415.sums4155 <|
    .link (by decide +kernel) Page415.sums4156 <|
    .link (by decide +kernel) Page415.sums4157 <|
    .link (by decide +kernel) Page415.sums4158 <|
    .link (by decide +kernel) Page415.sums4159 <| .nil 4160,
    by decide +kernel⟩

noncomputable def list419 : List Wide := [Page419.cells4190,Page419.cells4191,Page419.cells4192,Page419.cells4193,Page419.cells4194,Page419.cells4195,Page419.cells4196,Page419.cells4197,Page419.cells4198,Page419.cells4199]

noncomputable def total419 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10254092325)),(.ofNat (nat_lit 10254124335)),true⟩,⟨(.ofNat (nat_lit 28568975713)),(.ofNat (nat_lit 28569007723)),true⟩,⟨(.ofNat (nat_lit 371238441501054)),(.ofNat (nat_lit 371238441533064)),true⟩,⟨(.ofNat (nat_lit 131102711216715)),(.ofNat (nat_lit 131102711248725)),true⟩,⟨(.ofNat (nat_lit 28551286644584)),(.ofNat (nat_lit 28551286676595)),true⟩,⟨(.ofNat (nat_lit 48443471625662)),(.ofNat (nat_lit 48443471657674)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4876344051818155)),(.ofNat (nat_lit 4876344055478841)),true⟩,⟨(.ofNat (nat_lit 1728340448711503)),(.ofNat (nat_lit 1728340450167279)),true⟩,⟨(.ofNat (nat_lit 376275588586294)),(.ofNat (nat_lit 376275588956937)),true⟩,⟨(.ofNat (nat_lit 632469860817832)),(.ofNat (nat_lit 632469861393820)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2827417438)),(.ofNat (nat_lit 2827449449)),true⟩,⟨(.ofNat (nat_lit 6811328406)),(.ofNat (nat_lit 6811360418)),true⟩,⟨(.ofNat (nat_lit 14127922902072)),(.ofNat (nat_lit 14127922934083)),true⟩,⟨(.ofNat (nat_lit 4666785647086)),(.ofNat (nat_lit 4666785679097)),true⟩,⟨(.ofNat (nat_lit 1137313072688)),(.ofNat (nat_lit 1137313104698)),true⟩,⟨(.ofNat (nat_lit 1682604943078)),(.ofNat (nat_lit 1682604975090)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 146095051055099)),(.ofNat (nat_lit 146095051260502)),true⟩,⟨(.ofNat (nat_lit 44947941188812)),(.ofNat (nat_lit 44947941271653)),true⟩,⟨(.ofNat (nat_lit 10305919521987)),(.ofNat (nat_lit 10305919565228)),true⟩,⟨(.ofNat (nat_lit 14953226090006)),(.ofNat (nat_lit 14953226138205)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 72288228120435732288)),(.ofNat (nat_lit 72288228120435735009)),true⟩⟩

theorem page419 : Span 4190 4200 list419 total419 :=
  ⟨.link (by decide +kernel) Page419.sums4190 <|
    .link (by decide +kernel) Page419.sums4191 <|
    .link (by decide +kernel) Page419.sums4192 <|
    .link (by decide +kernel) Page419.sums4193 <|
    .link (by decide +kernel) Page419.sums4194 <|
    .link (by decide +kernel) Page419.sums4195 <|
    .link (by decide +kernel) Page419.sums4196 <|
    .link (by decide +kernel) Page419.sums4197 <|
    .link (by decide +kernel) Page419.sums4198 <|
    .link (by decide +kernel) Page419.sums4199 <| .nil 4200,
    by decide +kernel⟩

noncomputable def list423 : List Wide := [Page423.cells4230,Page423.cells4231,Page423.cells4232,Page423.cells4233,Page423.cells4234,Page423.cells4235,Page423.cells4236,Page423.cells4237,Page423.cells4238,Page423.cells4239]

noncomputable def total423 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11204467727)),(.ofNat (nat_lit 11204499739)),true⟩,⟨(.ofNat (nat_lit 31265928446)),(.ofNat (nat_lit 31265960456)),true⟩,⟨(.ofNat (nat_lit 417031490821227)),(.ofNat (nat_lit 417031490853239)),true⟩,⟨(.ofNat (nat_lit 147428597665184)),(.ofNat (nat_lit 147428597697194)),true⟩,⟨(.ofNat (nat_lit 32078358808519)),(.ofNat (nat_lit 32078358840530)),true⟩,⟨(.ofNat (nat_lit 54418184995049)),(.ofNat (nat_lit 54418185027060)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5457019606041761)),(.ofNat (nat_lit 5457019610152113)),true⟩,⟨(.ofNat (nat_lit 1934392839169744)),(.ofNat (nat_lit 1934392840800344)),true⟩,⟨(.ofNat (nat_lit 420733240655035)),(.ofNat (nat_lit 420733241066738)),true⟩,⟨(.ofNat (nat_lit 707049968448555)),(.ofNat (nat_lit 707049969090100)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2914398264)),(.ofNat (nat_lit 2914430277)),true⟩,⟨(.ofNat (nat_lit 7036254444)),(.ofNat (nat_lit 7036286457)),true⟩,⟨(.ofNat (nat_lit 16529803177166)),(.ofNat (nat_lit 16529803209178)),true⟩,⟨(.ofNat (nat_lit 5330718283253)),(.ofNat (nat_lit 5330718315265)),true⟩,⟨(.ofNat (nat_lit 1286427059383)),(.ofNat (nat_lit 1286427091393)),true⟩,⟨(.ofNat (nat_lit 1822197122634)),(.ofNat (nat_lit 1822197154645)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 168688301423268)),(.ofNat (nat_lit 168688301655802)),true⟩,⟨(.ofNat (nat_lit 50647752145337)),(.ofNat (nat_lit 50647752234606)),true⟩,⟨(.ofNat (nat_lit 11438151073202)),(.ofNat (nat_lit 11438151117604)),true⟩,⟨(.ofNat (nat_lit 15965673201300)),(.ofNat (nat_lit 15965673250483)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 71882602270165983034)),(.ofNat (nat_lit 71882602270165985755)),true⟩⟩

theorem page423 : Span 4230 4240 list423 total423 :=
  ⟨.link (by decide +kernel) Page423.sums4230 <|
    .link (by decide +kernel) Page423.sums4231 <|
    .link (by decide +kernel) Page423.sums4232 <|
    .link (by decide +kernel) Page423.sums4233 <|
    .link (by decide +kernel) Page423.sums4234 <|
    .link (by decide +kernel) Page423.sums4235 <|
    .link (by decide +kernel) Page423.sums4236 <|
    .link (by decide +kernel) Page423.sums4237 <|
    .link (by decide +kernel) Page423.sums4238 <|
    .link (by decide +kernel) Page423.sums4239 <| .nil 4240,
    by decide +kernel⟩

noncomputable def list427 : List Wide := [Page427.cells4270,Page427.cells4271,Page427.cells4272,Page427.cells4273,Page427.cells4274,Page427.cells4275,Page427.cells4276,Page427.cells4277,Page427.cells4278,Page427.cells4279]

noncomputable def total427 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10238132706)),(.ofNat (nat_lit 10238164717)),true⟩,⟨(.ofNat (nat_lit 28551881555)),(.ofNat (nat_lit 28551913566)),true⟩,⟨(.ofNat (nat_lit 406937072214229)),(.ofNat (nat_lit 406937072246239)),true⟩,⟨(.ofNat (nat_lit 143461590827483)),(.ofNat (nat_lit 143461590859493)),true⟩,⟨(.ofNat (nat_lit 31220858502698)),(.ofNat (nat_lit 31220858534708)),true⟩,⟨(.ofNat (nat_lit 52727812825455)),(.ofNat (nat_lit 52727812857466)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5348215840200229)),(.ofNat (nat_lit 5348215844222264)),true⟩,⟨(.ofNat (nat_lit 1893243124754704)),(.ofNat (nat_lit 1893243126349013)),true⟩,⟨(.ofNat (nat_lit 411856017359195)),(.ofNat (nat_lit 411856017762334)),true⟩,⟨(.ofNat (nat_lit 690610173095673)),(.ofNat (nat_lit 690610173722737)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2696843549)),(.ofNat (nat_lit 2696875559)),true⟩,⟨(.ofNat (nat_lit 6497022655)),(.ofNat (nat_lit 6497054666)),true⟩,⟨(.ofNat (nat_lit 15590977060417)),(.ofNat (nat_lit 15590977092429)),true⟩,⟨(.ofNat (nat_lit 4902207775843)),(.ofNat (nat_lit 4902207807855)),true⟩,⟨(.ofNat (nat_lit 1200800980374)),(.ofNat (nat_lit 1200801012385)),true⟩,⟨(.ofNat (nat_lit 1638591849524)),(.ofNat (nat_lit 1638591881536)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 159686756529243)),(.ofNat (nat_lit 159686756750666)),true⟩,⟨(.ofNat (nat_lit 46878606780261)),(.ofNat (nat_lit 46878606865153)),true⟩,⟨(.ofNat (nat_lit 10714712897128)),(.ofNat (nat_lit 10714712940668)),true⟩,⟨(.ofNat (nat_lit 14440362245908)),(.ofNat (nat_lit 14440362293389)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 63909166334196730504)),(.ofNat (nat_lit 63909166334196733224)),true⟩⟩

theorem page427 : Span 4270 4280 list427 total427 :=
  ⟨.link (by decide +kernel) Page427.sums4270 <|
    .link (by decide +kernel) Page427.sums4271 <|
    .link (by decide +kernel) Page427.sums4272 <|
    .link (by decide +kernel) Page427.sums4273 <|
    .link (by decide +kernel) Page427.sums4274 <|
    .link (by decide +kernel) Page427.sums4275 <|
    .link (by decide +kernel) Page427.sums4276 <|
    .link (by decide +kernel) Page427.sums4277 <|
    .link (by decide +kernel) Page427.sums4278 <|
    .link (by decide +kernel) Page427.sums4279 <| .nil 4280,
    by decide +kernel⟩

noncomputable def list431 : List Wide := [Page431.cells4310,Page431.cells4311,Page431.cells4312,Page431.cells4313,Page431.cells4314,Page431.cells4315,Page431.cells4316,Page431.cells4317,Page431.cells4318,Page431.cells4319]

noncomputable def total431 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9325742061)),(.ofNat (nat_lit 9325774073)),true⟩,⟨(.ofNat (nat_lit 26047122529)),(.ofNat (nat_lit 26047154540)),true⟩,⟨(.ofNat (nat_lit 382898397334594)),(.ofNat (nat_lit 382898397366604)),true⟩,⟨(.ofNat (nat_lit 135071501109352)),(.ofNat (nat_lit 135071501141363)),true⟩,⟨(.ofNat (nat_lit 29368593174049)),(.ofNat (nat_lit 29368593206059)),true⟩,⟨(.ofNat (nat_lit 49602405588802)),(.ofNat (nat_lit 49602405620812)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4986101028199877)),(.ofNat (nat_lit 4986101031953468)),true⟩,⟨(.ofNat (nat_lit 1765580422683253)),(.ofNat (nat_lit 1765580424173059)),true⟩,⟨(.ofNat (nat_lit 383845485197829)),(.ofNat (nat_lit 383845485576058)),true⟩,⟨(.ofNat (nat_lit 643696162619070)),(.ofNat (nat_lit 643696163205956)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2331412515)),(.ofNat (nat_lit 2331444526)),true⟩,⟨(.ofNat (nat_lit 5623487550)),(.ofNat (nat_lit 5623519562)),true⟩,⟨(.ofNat (nat_lit 15383589014598)),(.ofNat (nat_lit 15383589046609)),true⟩,⟨(.ofNat (nat_lit 4762302455152)),(.ofNat (nat_lit 4762302487162)),true⟩,⟨(.ofNat (nat_lit 1149194616749)),(.ofNat (nat_lit 1149194648759)),true⟩,⟨(.ofNat (nat_lit 1532955803644)),(.ofNat (nat_lit 1532955835654)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 157796740785973)),(.ofNat (nat_lit 157796741007032)),true⟩,⟨(.ofNat (nat_lit 45622231532406)),(.ofNat (nat_lit 45622231616416)),true⟩,⟨(.ofNat (nat_lit 10237808225894)),(.ofNat (nat_lit 10237808268995)),true⟩,⟨(.ofNat (nat_lit 13551964711377)),(.ofNat (nat_lit 13551964758030)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 59507713275601457765)),(.ofNat (nat_lit 59507713275601460487)),true⟩⟩

theorem page431 : Span 4310 4320 list431 total431 :=
  ⟨.link (by decide +kernel) Page431.sums4310 <|
    .link (by decide +kernel) Page431.sums4311 <|
    .link (by decide +kernel) Page431.sums4312 <|
    .link (by decide +kernel) Page431.sums4313 <|
    .link (by decide +kernel) Page431.sums4314 <|
    .link (by decide +kernel) Page431.sums4315 <|
    .link (by decide +kernel) Page431.sums4316 <|
    .link (by decide +kernel) Page431.sums4317 <|
    .link (by decide +kernel) Page431.sums4318 <|
    .link (by decide +kernel) Page431.sums4319 <| .nil 4320,
    by decide +kernel⟩

noncomputable def list435 : List Wide := [Page435.cells4350,Page435.cells4351,Page435.cells4352,Page435.cells4353,Page435.cells4354,Page435.cells4355,Page435.cells4356,Page435.cells4357,Page435.cells4358,Page435.cells4359]

noncomputable def total435 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17731512533)),(.ofNat (nat_lit 17731544545)),true⟩,⟨(.ofNat (nat_lit 51009220907)),(.ofNat (nat_lit 51009252918)),true⟩,⟨(.ofNat (nat_lit 1713815079596320)),(.ofNat (nat_lit 1713815079628331)),true⟩,⟨(.ofNat (nat_lit 601117903046656)),(.ofNat (nat_lit 601117903078667)),true⟩,⟨(.ofNat (nat_lit 129835750161696)),(.ofNat (nat_lit 129835750193708)),true⟩,⟨(.ofNat (nat_lit 219113118440560)),(.ofNat (nat_lit 219113118472570)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 28702805665644110)),(.ofNat (nat_lit 28702805690236138)),true⟩,⟨(.ofNat (nat_lit 10069023798437296)),(.ofNat (nat_lit 10069023807700452)),true⟩,⟨(.ofNat (nat_lit 2171117061134214)),(.ofNat (nat_lit 2171117063288535)),true⟩,⟨(.ofNat (nat_lit 3637860856130092)),(.ofNat (nat_lit 3637860859599175)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 5570626576)),(.ofNat (nat_lit 5570658589)),true⟩,⟨(.ofNat (nat_lit 13437683717)),(.ofNat (nat_lit 13437715729)),true⟩,⟨(.ofNat (nat_lit 74748181751867)),(.ofNat (nat_lit 74748181783878)),true⟩,⟨(.ofNat (nat_lit 22850519787216)),(.ofNat (nat_lit 22850519819227)),true⟩,⟨(.ofNat (nat_lit 5378813015640)),(.ofNat (nat_lit 5378813047653)),true⟩,⟨(.ofNat (nat_lit 7059881391857)),(.ofNat (nat_lit 7059881423868)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 933853440879841)),(.ofNat (nat_lit 933853442239331)),true⟩,⟨(.ofNat (nat_lit 265733824923388)),(.ofNat (nat_lit 265733825317940)),true⟩,⟨(.ofNat (nat_lit 57938292350609)),(.ofNat (nat_lit 57938292458377)),true⟩,⟨(.ofNat (nat_lit 75950071953294)),(.ofNat (nat_lit 75950072084475)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 118109822165839764373)),(.ofNat (nat_lit 118109822165839767094)),true⟩⟩

theorem page435 : Span 4350 4360 list435 total435 :=
  ⟨.link (by decide +kernel) Page435.sums4350 <|
    .link (by decide +kernel) Page435.sums4351 <|
    .link (by decide +kernel) Page435.sums4352 <|
    .link (by decide +kernel) Page435.sums4353 <|
    .link (by decide +kernel) Page435.sums4354 <|
    .link (by decide +kernel) Page435.sums4355 <|
    .link (by decide +kernel) Page435.sums4356 <|
    .link (by decide +kernel) Page435.sums4357 <|
    .link (by decide +kernel) Page435.sums4358 <|
    .link (by decide +kernel) Page435.sums4359 <| .nil 4360,
    by decide +kernel⟩

noncomputable def list439 : List Wide := [Page439.cells4390,Page439.cells4391,Page439.cells4392,Page439.cells4393,Page439.cells4394,Page439.cells4395,Page439.cells4396,Page439.cells4397,Page439.cells4398,Page439.cells4399]

noncomputable def total439 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2772141396)),(.ofNat (nat_lit 2772173406)),true⟩,⟨(.ofNat (nat_lit 8102919500)),(.ofNat (nat_lit 8102951511)),true⟩,⟨(.ofNat (nat_lit 110324724914141)),(.ofNat (nat_lit 110324724946153)),true⟩,⟨(.ofNat (nat_lit 40002828530880)),(.ofNat (nat_lit 40002828562890)),true⟩,⟨(.ofNat (nat_lit 8572349090625)),(.ofNat (nat_lit 8572349122636)),true⟩,⟨(.ofNat (nat_lit 15256021175666)),(.ofNat (nat_lit 15256021207677)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1474797466822302)),(.ofNat (nat_lit 1474797467906993)),true⟩,⟨(.ofNat (nat_lit 532530719554459)),(.ofNat (nat_lit 532530720007279)),true⟩,⟨(.ofNat (nat_lit 114846032070315)),(.ofNat (nat_lit 114846032201982)),true⟩,⟨(.ofNat (nat_lit 199059883776932)),(.ofNat (nat_lit 199059883972454)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 39438183)),(.ofNat (nat_lit 39470193)),true⟩,⟨(.ofNat (nat_lit 102737575)),(.ofNat (nat_lit 102769585)),true⟩,⟨(.ofNat (nat_lit 440121834778)),(.ofNat (nat_lit 440121866789)),true⟩,⟨(.ofNat (nat_lit 221461151028)),(.ofNat (nat_lit 221461183039)),true⟩,⟨(.ofNat (nat_lit 37335679514)),(.ofNat (nat_lit 37335711525)),true⟩,⟨(.ofNat (nat_lit 97249959180)),(.ofNat (nat_lit 97249991191)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5546308330716)),(.ofNat (nat_lit 5546308366681)),true⟩,⟨(.ofNat (nat_lit 2686553580382)),(.ofNat (nat_lit 2686553614338)),true⟩,⟨(.ofNat (nat_lit 436558993609)),(.ofNat (nat_lit 436559025929)),true⟩,⟨(.ofNat (nat_lit 1131987877222)),(.ofNat (nat_lit 1131987910052)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 126600037430516955950)),(.ofNat (nat_lit 126600037430516958672)),true⟩⟩

theorem page439 : Span 4390 4400 list439 total439 :=
  ⟨.link (by decide +kernel) Page439.sums4390 <|
    .link (by decide +kernel) Page439.sums4391 <|
    .link (by decide +kernel) Page439.sums4392 <|
    .link (by decide +kernel) Page439.sums4393 <|
    .link (by decide +kernel) Page439.sums4394 <|
    .link (by decide +kernel) Page439.sums4395 <|
    .link (by decide +kernel) Page439.sums4396 <|
    .link (by decide +kernel) Page439.sums4397 <|
    .link (by decide +kernel) Page439.sums4398 <|
    .link (by decide +kernel) Page439.sums4399 <| .nil 4400,
    by decide +kernel⟩

noncomputable def list443 : List Wide := [Page443.cells4430,Page443.cells4431,Page443.cells4432,Page443.cells4433,Page443.cells4434,Page443.cells4435,Page443.cells4436,Page443.cells4437,Page443.cells4438,Page443.cells4439]

noncomputable def total443 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2762473182)),(.ofNat (nat_lit 2762505193)),true⟩,⟨(.ofNat (nat_lit 8088718731)),(.ofNat (nat_lit 8088750742)),true⟩,⟨(.ofNat (nat_lit 118796251990984)),(.ofNat (nat_lit 118796252022994)),true⟩,⟨(.ofNat (nat_lit 43000290026065)),(.ofNat (nat_lit 43000290058075)),true⟩,⟨(.ofNat (nat_lit 9222679009420)),(.ofNat (nat_lit 9222679041431)),true⟩,⟨(.ofNat (nat_lit 16322360818675)),(.ofNat (nat_lit 16322360850687)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1602226219791172)),(.ofNat (nat_lit 1602226220972428)),true⟩,⟨(.ofNat (nat_lit 577699934403769)),(.ofNat (nat_lit 577699934893984)),true⟩,⟨(.ofNat (nat_lit 124669201601179)),(.ofNat (nat_lit 124669201741683)),true⟩,⟨(.ofNat (nat_lit 215237982806635)),(.ofNat (nat_lit 215237983016188)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 76962538)),(.ofNat (nat_lit 76994548)),true⟩,⟨(.ofNat (nat_lit 199565279)),(.ofNat (nat_lit 199597289)),true⟩,⟨(.ofNat (nat_lit 896521570399)),(.ofNat (nat_lit 896521602409)),true⟩,⟨(.ofNat (nat_lit 434690787831)),(.ofNat (nat_lit 434690819841)),true⟩,⟨(.ofNat (nat_lit 82911818133)),(.ofNat (nat_lit 82911850143)),true⟩,⟨(.ofNat (nat_lit 186462878866)),(.ofNat (nat_lit 186462910876)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11183243674271)),(.ofNat (nat_lit 11183243714220)),true⟩,⟨(.ofNat (nat_lit 5210072333624)),(.ofNat (nat_lit 5210072369388)),true⟩,⟨(.ofNat (nat_lit 967266803335)),(.ofNat (nat_lit 967266836035)),true⟩,⟨(.ofNat (nat_lit 2142883332097)),(.ofNat (nat_lit 2142883365648)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 128675524946262743700)),(.ofNat (nat_lit 128675524946262746420)),true⟩⟩

theorem page443 : Span 4430 4440 list443 total443 :=
  ⟨.link (by decide +kernel) Page443.sums4430 <|
    .link (by decide +kernel) Page443.sums4431 <|
    .link (by decide +kernel) Page443.sums4432 <|
    .link (by decide +kernel) Page443.sums4433 <|
    .link (by decide +kernel) Page443.sums4434 <|
    .link (by decide +kernel) Page443.sums4435 <|
    .link (by decide +kernel) Page443.sums4436 <|
    .link (by decide +kernel) Page443.sums4437 <|
    .link (by decide +kernel) Page443.sums4438 <|
    .link (by decide +kernel) Page443.sums4439 <| .nil 4440,
    by decide +kernel⟩

noncomputable def list447 : List Wide := [Page447.cells4470,Page447.cells4471,Page447.cells4472,Page447.cells4473,Page447.cells4474,Page447.cells4475,Page447.cells4476,Page447.cells4477,Page447.cells4478,Page447.cells4479]

noncomputable def total447 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3913013746)),(.ofNat (nat_lit 3913045757)),true⟩,⟨(.ofNat (nat_lit 11290863494)),(.ofNat (nat_lit 11290895505)),true⟩,⟨(.ofNat (nat_lit 110115958154317)),(.ofNat (nat_lit 110115958186327)),true⟩,⟨(.ofNat (nat_lit 40085455872348)),(.ofNat (nat_lit 40085455904360)),true⟩,⟨(.ofNat (nat_lit 8682859082654)),(.ofNat (nat_lit 8682859114664)),true⟩,⟨(.ofNat (nat_lit 15293269537039)),(.ofNat (nat_lit 15293269569050)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1287854818176926)),(.ofNat (nat_lit 1287854819045118)),true⟩,⟨(.ofNat (nat_lit 468493761684344)),(.ofNat (nat_lit 468493762061491)),true⟩,⟨(.ofNat (nat_lit 102039891544816)),(.ofNat (nat_lit 102039891660771)),true⟩,⟨(.ofNat (nat_lit 175851132929170)),(.ofNat (nat_lit 175851133097267)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 671721)),(.ofNat (nat_lit 703731)),true⟩,⟨(.ofNat (nat_lit 1844754)),(.ofNat (nat_lit 1876764)),true⟩,⟨(.ofNat (nat_lit 11354880598)),(.ofNat (nat_lit 11354912608)),true⟩,⟨(.ofNat (nat_lit 5585908408)),(.ofNat (nat_lit 5585940418)),true⟩,⟨(.ofNat (nat_lit 1183250108)),(.ofNat (nat_lit 1183282118)),true⟩,⟨(.ofNat (nat_lit 2502935808)),(.ofNat (nat_lit 2502967818)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 138020165344)),(.ofNat (nat_lit 138020197438)),true⟩,⟨(.ofNat (nat_lit 65532761139)),(.ofNat (nat_lit 65532793190)),true⟩,⟨(.ofNat (nat_lit 13599895077)),(.ofNat (nat_lit 13599927098)),true⟩,⟨(.ofNat (nat_lit 28337793527)),(.ofNat (nat_lit 28337825554)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 194128107990295404847)),(.ofNat (nat_lit 194128107990295407567)),true⟩⟩

theorem page447 : Span 4470 4480 list447 total447 :=
  ⟨.link (by decide +kernel) Page447.sums4470 <|
    .link (by decide +kernel) Page447.sums4471 <|
    .link (by decide +kernel) Page447.sums4472 <|
    .link (by decide +kernel) Page447.sums4473 <|
    .link (by decide +kernel) Page447.sums4474 <|
    .link (by decide +kernel) Page447.sums4475 <|
    .link (by decide +kernel) Page447.sums4476 <|
    .link (by decide +kernel) Page447.sums4477 <|
    .link (by decide +kernel) Page447.sums4478 <|
    .link (by decide +kernel) Page447.sums4479 <| .nil 4480,
    by decide +kernel⟩

noncomputable def list451 : List Wide := [Page451.cells4510,Page451.cells4511,Page451.cells4512,Page451.cells4513,Page451.cells4514,Page451.cells4515,Page451.cells4516,Page451.cells4517,Page451.cells4518,Page451.cells4519]

noncomputable def total451 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2463665455)),(.ofNat (nat_lit 2463697466)),true⟩,⟨(.ofNat (nat_lit 7308636359)),(.ofNat (nat_lit 7308668370)),true⟩,⟨(.ofNat (nat_lit 140216728093389)),(.ofNat (nat_lit 140216728125400)),true⟩,⟨(.ofNat (nat_lit 50580750454124)),(.ofNat (nat_lit 50580750486135)),true⟩,⟨(.ofNat (nat_lit 10729522606848)),(.ofNat (nat_lit 10729522638861)),true⟩,⟨(.ofNat (nat_lit 19007748264540)),(.ofNat (nat_lit 19007748296550)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1943124771194175)),(.ofNat (nat_lit 1943124772655456)),true⟩,⟨(.ofNat (nat_lit 698093152615454)),(.ofNat (nat_lit 698093153213021)),true⟩,⟨(.ofNat (nat_lit 149439576752153)),(.ofNat (nat_lit 149439576916764)),true⟩,⟨(.ofNat (nat_lit 258144322704367)),(.ofNat (nat_lit 258144322953736)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 123462638)),(.ofNat (nat_lit 123494648)),true⟩,⟨(.ofNat (nat_lit 319803458)),(.ofNat (nat_lit 319835468)),true⟩,⟨(.ofNat (nat_lit 1312529931180)),(.ofNat (nat_lit 1312529963190)),true⟩,⟨(.ofNat (nat_lit 611649023160)),(.ofNat (nat_lit 611649055170)),true⟩,⟨(.ofNat (nat_lit 105325852117)),(.ofNat (nat_lit 105325884127)),true⟩,⟨(.ofNat (nat_lit 247324326880)),(.ofNat (nat_lit 247324358890)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 15801094846998)),(.ofNat (nat_lit 15801094892842)),true⟩,⟨(.ofNat (nat_lit 7057878614147)),(.ofNat (nat_lit 7057878652352)),true⟩,⟨(.ofNat (nat_lit 1160630474573)),(.ofNat (nat_lit 1160630507583)),true⟩,⟨(.ofNat (nat_lit 2716940409167)),(.ofNat (nat_lit 2716940443530)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 90707650742654150757)),(.ofNat (nat_lit 90707650742654153478)),true⟩⟩

theorem page451 : Span 4510 4520 list451 total451 :=
  ⟨.link (by decide +kernel) Page451.sums4510 <|
    .link (by decide +kernel) Page451.sums4511 <|
    .link (by decide +kernel) Page451.sums4512 <|
    .link (by decide +kernel) Page451.sums4513 <|
    .link (by decide +kernel) Page451.sums4514 <|
    .link (by decide +kernel) Page451.sums4515 <|
    .link (by decide +kernel) Page451.sums4516 <|
    .link (by decide +kernel) Page451.sums4517 <|
    .link (by decide +kernel) Page451.sums4518 <|
    .link (by decide +kernel) Page451.sums4519 <| .nil 4520,
    by decide +kernel⟩

noncomputable def list455 : List Wide := [Page455.cells4550,Page455.cells4551,Page455.cells4552,Page455.cells4553,Page455.cells4554,Page455.cells4555,Page455.cells4556,Page455.cells4557,Page455.cells4558,Page455.cells4559]

noncomputable def total455 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2699326422)),(.ofNat (nat_lit 2699358433)),true⟩,⟨(.ofNat (nat_lit 7721027684)),(.ofNat (nat_lit 7721059697)),true⟩,⟨(.ofNat (nat_lit 71503886166162)),(.ofNat (nat_lit 71503886198172)),true⟩,⟨(.ofNat (nat_lit 25544675119303)),(.ofNat (nat_lit 25544675151315)),true⟩,⟨(.ofNat (nat_lit 5695613204672)),(.ofNat (nat_lit 5695613236683)),true⟩,⟨(.ofNat (nat_lit 9639154176335)),(.ofNat (nat_lit 9639154208347)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 794921850448261)),(.ofNat (nat_lit 794921850980721)),true⟩,⟨(.ofNat (nat_lit 285991140813918)),(.ofNat (nat_lit 285991141053425)),true⟩,⟨(.ofNat (nat_lit 63723227446925)),(.ofNat (nat_lit 63723227530418)),true⟩,⟨(.ofNat (nat_lit 106804173474982)),(.ofNat (nat_lit 106804173589035)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1481639)),(.ofNat (nat_lit 1513649)),true⟩,⟨(.ofNat (nat_lit 3887959)),(.ofNat (nat_lit 3919969)),true⟩,⟨(.ofNat (nat_lit 10379324329)),(.ofNat (nat_lit 10379356339)),true⟩,⟨(.ofNat (nat_lit 4494040774)),(.ofNat (nat_lit 4494072784)),true⟩,⟨(.ofNat (nat_lit 1188112754)),(.ofNat (nat_lit 1188144764)),true⟩,⟨(.ofNat (nat_lit 1994677293)),(.ofNat (nat_lit 1994709303)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 114010368757)),(.ofNat (nat_lit 114010400835)),true⟩,⟨(.ofNat (nat_lit 47565906982)),(.ofNat (nat_lit 47565939020)),true⟩,⟨(.ofNat (nat_lit 12304410750)),(.ofNat (nat_lit 12304442768)),true⟩,⟨(.ofNat (nat_lit 20215952072)),(.ofNat (nat_lit 20215984093)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 162954908166265572215)),(.ofNat (nat_lit 162954908166265574935)),true⟩⟩

theorem page455 : Span 4550 4560 list455 total455 :=
  ⟨.link (by decide +kernel) Page455.sums4550 <|
    .link (by decide +kernel) Page455.sums4551 <|
    .link (by decide +kernel) Page455.sums4552 <|
    .link (by decide +kernel) Page455.sums4553 <|
    .link (by decide +kernel) Page455.sums4554 <|
    .link (by decide +kernel) Page455.sums4555 <|
    .link (by decide +kernel) Page455.sums4556 <|
    .link (by decide +kernel) Page455.sums4557 <|
    .link (by decide +kernel) Page455.sums4558 <|
    .link (by decide +kernel) Page455.sums4559 <| .nil 4560,
    by decide +kernel⟩

noncomputable def list459 : List Wide := [Page459.cells4590,Page459.cells4591,Page459.cells4592,Page459.cells4593,Page459.cells4594,Page459.cells4595,Page459.cells4596,Page459.cells4597,Page459.cells4598,Page459.cells4599]

noncomputable def total459 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3074258483)),(.ofNat (nat_lit 3074290494)),true⟩,⟨(.ofNat (nat_lit 8919336032)),(.ofNat (nat_lit 8919368043)),true⟩,⟨(.ofNat (nat_lit 98028553274715)),(.ofNat (nat_lit 98028553306726)),true⟩,⟨(.ofNat (nat_lit 35397285496608)),(.ofNat (nat_lit 35397285528619)),true⟩,⟨(.ofNat (nat_lit 7765030488621)),(.ofNat (nat_lit 7765030520632)),true⟩,⟨(.ofNat (nat_lit 13460270367540)),(.ofNat (nat_lit 13460270399553)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1186553949067893)),(.ofNat (nat_lit 1186553949890367)),true⟩,⟨(.ofNat (nat_lit 428392009028365)),(.ofNat (nat_lit 428392009382661)),true⟩,⟨(.ofNat (nat_lit 94108201664565)),(.ofNat (nat_lit 94108201774901)),true⟩,⟨(.ofNat (nat_lit 160196342393362)),(.ofNat (nat_lit 160196342551736)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2279268)),(.ofNat (nat_lit 2311278)),true⟩,⟨(.ofNat (nat_lit 6138510)),(.ofNat (nat_lit 6170520)),true⟩,⟨(.ofNat (nat_lit 30452566350)),(.ofNat (nat_lit 30452598360)),true⟩,⟨(.ofNat (nat_lit 14128462857)),(.ofNat (nat_lit 14128494867)),true⟩,⟨(.ofNat (nat_lit 3309043319)),(.ofNat (nat_lit 3309075329)),true⟩,⟨(.ofNat (nat_lit 6282853290)),(.ofNat (nat_lit 6282885300)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 354699899608)),(.ofNat (nat_lit 354699931824)),true⟩,⟨(.ofNat (nat_lit 158270499407)),(.ofNat (nat_lit 158270531511)),true⟩,⟨(.ofNat (nat_lit 36486433031)),(.ofNat (nat_lit 36486465063)),true⟩,⟨(.ofNat (nat_lit 67779873135)),(.ofNat (nat_lit 67779905185)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 172205126147511661069)),(.ofNat (nat_lit 172205126147511663790)),true⟩⟩

theorem page459 : Span 4590 4600 list459 total459 :=
  ⟨.link (by decide +kernel) Page459.sums4590 <|
    .link (by decide +kernel) Page459.sums4591 <|
    .link (by decide +kernel) Page459.sums4592 <|
    .link (by decide +kernel) Page459.sums4593 <|
    .link (by decide +kernel) Page459.sums4594 <|
    .link (by decide +kernel) Page459.sums4595 <|
    .link (by decide +kernel) Page459.sums4596 <|
    .link (by decide +kernel) Page459.sums4597 <|
    .link (by decide +kernel) Page459.sums4598 <|
    .link (by decide +kernel) Page459.sums4599 <| .nil 4600,
    by decide +kernel⟩

noncomputable def list463 : List Wide := [Page463.cells4630,Page463.cells4631,Page463.cells4632,Page463.cells4633,Page463.cells4634,Page463.cells4635,Page463.cells4636,Page463.cells4637,Page463.cells4638,Page463.cells4639]

noncomputable def total463 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3106476370)),(.ofNat (nat_lit 3106508382)),true⟩,⟨(.ofNat (nat_lit 8861376712)),(.ofNat (nat_lit 8861408722)),true⟩,⟨(.ofNat (nat_lit 83410888138908)),(.ofNat (nat_lit 83410888170919)),true⟩,⟨(.ofNat (nat_lit 29617027119055)),(.ofNat (nat_lit 29617027151066)),true⟩,⟨(.ofNat (nat_lit 6634376987900)),(.ofNat (nat_lit 6634377019912)),true⟩,⟨(.ofNat (nat_lit 11080915779628)),(.ofNat (nat_lit 11080915811639)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 911844750795026)),(.ofNat (nat_lit 911844751398810)),true⟩,⟨(.ofNat (nat_lit 326820313739244)),(.ofNat (nat_lit 326820314008392)),true⟩,⟨(.ofNat (nat_lit 73066090190533)),(.ofNat (nat_lit 73066090281587)),true⟩,⟨(.ofNat (nat_lit 121393780048787)),(.ofNat (nat_lit 121393780174368)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3703898)),(.ofNat (nat_lit 3735908)),true⟩,⟨(.ofNat (nat_lit 9641845)),(.ofNat (nat_lit 9673855)),true⟩,⟨(.ofNat (nat_lit 20566363050)),(.ofNat (nat_lit 20566395060)),true⟩,⟨(.ofNat (nat_lit 8923144067)),(.ofNat (nat_lit 8923176077)),true⟩,⟨(.ofNat (nat_lit 2372256760)),(.ofNat (nat_lit 2372288770)),true⟩,⟨(.ofNat (nat_lit 3991017557)),(.ofNat (nat_lit 3991049567)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 218822675718)),(.ofNat (nat_lit 218822707846)),true⟩,⟨(.ofNat (nat_lit 90962972477)),(.ofNat (nat_lit 90963004537)),true⟩,⟨(.ofNat (nat_lit 23733456813)),(.ofNat (nat_lit 23733488836)),true⟩,⟨(.ofNat (nat_lit 38748994674)),(.ofNat (nat_lit 38749026705)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 187309933133207006767)),(.ofNat (nat_lit 187309933133207009487)),true⟩⟩

theorem page463 : Span 4630 4640 list463 total463 :=
  ⟨.link (by decide +kernel) Page463.sums4630 <|
    .link (by decide +kernel) Page463.sums4631 <|
    .link (by decide +kernel) Page463.sums4632 <|
    .link (by decide +kernel) Page463.sums4633 <|
    .link (by decide +kernel) Page463.sums4634 <|
    .link (by decide +kernel) Page463.sums4635 <|
    .link (by decide +kernel) Page463.sums4636 <|
    .link (by decide +kernel) Page463.sums4637 <|
    .link (by decide +kernel) Page463.sums4638 <|
    .link (by decide +kernel) Page463.sums4639 <| .nil 4640,
    by decide +kernel⟩

noncomputable def list467 : List Wide := [Page467.cells4670,Page467.cells4671,Page467.cells4672,Page467.cells4673,Page467.cells4674,Page467.cells4675,Page467.cells4676,Page467.cells4677,Page467.cells4678,Page467.cells4679]

noncomputable def total467 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3730241729)),(.ofNat (nat_lit 3730273744)),true⟩,⟨(.ofNat (nat_lit 10518639054)),(.ofNat (nat_lit 10518671069)),true⟩,⟨(.ofNat (nat_lit 90539292347961)),(.ofNat (nat_lit 90539292379974)),true⟩,⟨(.ofNat (nat_lit 31869105096302)),(.ofNat (nat_lit 31869105128313)),true⟩,⟨(.ofNat (nat_lit 7189120033276)),(.ofNat (nat_lit 7189120065290)),true⟩,⟨(.ofNat (nat_lit 11765813000133)),(.ofNat (nat_lit 11765813032143)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 884674398365427)),(.ofNat (nat_lit 884674398916601)),true⟩,⟨(.ofNat (nat_lit 316384648589264)),(.ofNat (nat_lit 316384648842002)),true⟩,⟨(.ofNat (nat_lit 71359115478862)),(.ofNat (nat_lit 71359115566988)),true⟩,⟨(.ofNat (nat_lit 116887979888365)),(.ofNat (nat_lit 116887980008168)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1003489)),(.ofNat (nat_lit 1035499)),true⟩,⟨(.ofNat (nat_lit 2616697)),(.ofNat (nat_lit 2648707)),true⟩,⟨(.ofNat (nat_lit 3214727644)),(.ofNat (nat_lit 3214759654)),true⟩,⟨(.ofNat (nat_lit 1317825228)),(.ofNat (nat_lit 1317857238)),true⟩,⟨(.ofNat (nat_lit 368433193)),(.ofNat (nat_lit 368465203)),true⟩,⟨(.ofNat (nat_lit 569739078)),(.ofNat (nat_lit 569771088)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 27785076957)),(.ofNat (nat_lit 27785108978)),true⟩,⟨(.ofNat (nat_lit 10870030417)),(.ofNat (nat_lit 10870062431)),true⟩,⟨(.ofNat (nat_lit 2957503582)),(.ofNat (nat_lit 2957535593)),true⟩,⟨(.ofNat (nat_lit 4437872441)),(.ofNat (nat_lit 4437904454)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 221045259404047127104)),(.ofNat (nat_lit 221045259404047129825)),true⟩⟩

theorem page467 : Span 4670 4680 list467 total467 :=
  ⟨.link (by decide +kernel) Page467.sums4670 <|
    .link (by decide +kernel) Page467.sums4671 <|
    .link (by decide +kernel) Page467.sums4672 <|
    .link (by decide +kernel) Page467.sums4673 <|
    .link (by decide +kernel) Page467.sums4674 <|
    .link (by decide +kernel) Page467.sums4675 <|
    .link (by decide +kernel) Page467.sums4676 <|
    .link (by decide +kernel) Page467.sums4677 <|
    .link (by decide +kernel) Page467.sums4678 <|
    .link (by decide +kernel) Page467.sums4679 <| .nil 4680,
    by decide +kernel⟩

noncomputable def list471 : List Wide := [Page471.cells4710,Page471.cells4711,Page471.cells4712,Page471.cells4713,Page471.cells4714,Page471.cells4715,Page471.cells4716,Page471.cells4717,Page471.cells4718,Page471.cells4719]

noncomputable def total471 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4780371577)),(.ofNat (nat_lit 4780403589)),true⟩,⟨(.ofNat (nat_lit 13728471275)),(.ofNat (nat_lit 13728503288)),true⟩,⟨(.ofNat (nat_lit 152591564070802)),(.ofNat (nat_lit 152591564102814)),true⟩,⟨(.ofNat (nat_lit 54310163646649)),(.ofNat (nat_lit 54310163678660)),true⟩,⟨(.ofNat (nat_lit 12175747738462)),(.ofNat (nat_lit 12175747770472)),true⟩,⟨(.ofNat (nat_lit 20281625195788)),(.ofNat (nat_lit 20281625227801)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1741615421188633)),(.ofNat (nat_lit 1741615422331399)),true⟩,⟨(.ofNat (nat_lit 624051196076238)),(.ofNat (nat_lit 624051196565177)),true⟩,⟨(.ofNat (nat_lit 139379262299148)),(.ofNat (nat_lit 139379262444318)),true⟩,⟨(.ofNat (nat_lit 231085972898623)),(.ofNat (nat_lit 231085973109957)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10581776)),(.ofNat (nat_lit 10613786)),true⟩,⟨(.ofNat (nat_lit 27546195)),(.ofNat (nat_lit 27578205)),true⟩,⟨(.ofNat (nat_lit 99413564890)),(.ofNat (nat_lit 99413596900)),true⟩,⟨(.ofNat (nat_lit 41665185659)),(.ofNat (nat_lit 41665217669)),true⟩,⟨(.ofNat (nat_lit 11491502521)),(.ofNat (nat_lit 11491534532)),true⟩,⟨(.ofNat (nat_lit 17623542090)),(.ofNat (nat_lit 17623574100)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1118039966430)),(.ofNat (nat_lit 1118039999093)),true⟩,⟨(.ofNat (nat_lit 451266021316)),(.ofNat (nat_lit 451266053597)),true⟩,⟨(.ofNat (nat_lit 121887170309)),(.ofNat (nat_lit 121887202393)),true⟩,⟨(.ofNat (nat_lit 182918185150)),(.ofNat (nat_lit 182918217274)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 220033230100836633841)),(.ofNat (nat_lit 220033230100836636563)),true⟩⟩

theorem page471 : Span 4710 4720 list471 total471 :=
  ⟨.link (by decide +kernel) Page471.sums4710 <|
    .link (by decide +kernel) Page471.sums4711 <|
    .link (by decide +kernel) Page471.sums4712 <|
    .link (by decide +kernel) Page471.sums4713 <|
    .link (by decide +kernel) Page471.sums4714 <|
    .link (by decide +kernel) Page471.sums4715 <|
    .link (by decide +kernel) Page471.sums4716 <|
    .link (by decide +kernel) Page471.sums4717 <|
    .link (by decide +kernel) Page471.sums4718 <|
    .link (by decide +kernel) Page471.sums4719 <| .nil 4720,
    by decide +kernel⟩

noncomputable def list475 : List Wide := [Page475.cells4750,Page475.cells4751,Page475.cells4752,Page475.cells4753,Page475.cells4754,Page475.cells4755,Page475.cells4756,Page475.cells4757,Page475.cells4758,Page475.cells4759]

noncomputable def total475 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3193563406)),(.ofNat (nat_lit 3193595416)),true⟩,⟨(.ofNat (nat_lit 9323213651)),(.ofNat (nat_lit 9323245662)),true⟩,⟨(.ofNat (nat_lit 130669319774300)),(.ofNat (nat_lit 130669319806311)),true⟩,⟨(.ofNat (nat_lit 47038511122984)),(.ofNat (nat_lit 47038511154995)),true⟩,⟨(.ofNat (nat_lit 10313946923006)),(.ofNat (nat_lit 10313946955018)),true⟩,⟨(.ofNat (nat_lit 17705695464550)),(.ofNat (nat_lit 17705695496561)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1649505325883395)),(.ofNat (nat_lit 1649505327050708)),true⟩,⟨(.ofNat (nat_lit 593111554109107)),(.ofNat (nat_lit 593111554598232)),true⟩,⟨(.ofNat (nat_lit 130043125499187)),(.ofNat (nat_lit 130043125641415)),true⟩,⟨(.ofNat (nat_lit 219941990334114)),(.ofNat (nat_lit 219941990543563)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 45452904)),(.ofNat (nat_lit 45484914)),true⟩,⟨(.ofNat (nat_lit 118560733)),(.ofNat (nat_lit 118592743)),true⟩,⟨(.ofNat (nat_lit 427004709240)),(.ofNat (nat_lit 427004741250)),true⟩,⟨(.ofNat (nat_lit 193522254659)),(.ofNat (nat_lit 193522286670)),true⟩,⟨(.ofNat (nat_lit 45243955732)),(.ofNat (nat_lit 45243987742)),true⟩,⟨(.ofNat (nat_lit 80957491040)),(.ofNat (nat_lit 80957523050)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4877568646900)),(.ofNat (nat_lit 4877568682033)),true⟩,⟨(.ofNat (nat_lit 2118840022926)),(.ofNat (nat_lit 2118840056316)),true⟩,⟨(.ofNat (nat_lit 484413966143)),(.ofNat (nat_lit 484413998469)),true⟩,⟨(.ofNat (nat_lit 846824101414)),(.ofNat (nat_lit 846824133978)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 143730699941964932068)),(.ofNat (nat_lit 143730699941964934788)),true⟩⟩

theorem page475 : Span 4750 4760 list475 total475 :=
  ⟨.link (by decide +kernel) Page475.sums4750 <|
    .link (by decide +kernel) Page475.sums4751 <|
    .link (by decide +kernel) Page475.sums4752 <|
    .link (by decide +kernel) Page475.sums4753 <|
    .link (by decide +kernel) Page475.sums4754 <|
    .link (by decide +kernel) Page475.sums4755 <|
    .link (by decide +kernel) Page475.sums4756 <|
    .link (by decide +kernel) Page475.sums4757 <|
    .link (by decide +kernel) Page475.sums4758 <|
    .link (by decide +kernel) Page475.sums4759 <| .nil 4760,
    by decide +kernel⟩

noncomputable def list479 : List Wide := [Page479.cells4790,Page479.cells4791,Page479.cells4792,Page479.cells4793,Page479.cells4794,Page479.cells4795,Page479.cells4796,Page479.cells4797,Page479.cells4798,Page479.cells4799]

noncomputable def total479 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2567766865)),(.ofNat (nat_lit 2567798876)),true⟩,⟨(.ofNat (nat_lit 7535690751)),(.ofNat (nat_lit 7535722761)),true⟩,⟨(.ofNat (nat_lit 110152559075134)),(.ofNat (nat_lit 110152559107145)),true⟩,⟨(.ofNat (nat_lit 39683040986028)),(.ofNat (nat_lit 39683041018040)),true⟩,⟨(.ofNat (nat_lit 8575313039287)),(.ofNat (nat_lit 8575313071298)),true⟩,⟨(.ofNat (nat_lit 14919054780172)),(.ofNat (nat_lit 14919054812183)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1411644863980295)),(.ofNat (nat_lit 1411644864998295)),true⟩,⟨(.ofNat (nat_lit 507831530026853)),(.ofNat (nat_lit 507831530454939)),true⟩,⟨(.ofNat (nat_lit 110225003212484)),(.ofNat (nat_lit 110225003339205)),true⟩,⟨(.ofNat (nat_lit 188174801101230)),(.ofNat (nat_lit 188174801286659)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 39430317)),(.ofNat (nat_lit 39462328)),true⟩,⟨(.ofNat (nat_lit 102013549)),(.ofNat (nat_lit 102045561)),true⟩,⟨(.ofNat (nat_lit 294354445945)),(.ofNat (nat_lit 294354477955)),true⟩,⟨(.ofNat (nat_lit 132757344914)),(.ofNat (nat_lit 132757376924)),true⟩,⟨(.ofNat (nat_lit 27734178666)),(.ofNat (nat_lit 27734210676)),true⟩,⟨(.ofNat (nat_lit 54218174121)),(.ofNat (nat_lit 54218206131)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3295471725886)),(.ofNat (nat_lit 3295471760492)),true⟩,⟨(.ofNat (nat_lit 1420456692852)),(.ofNat (nat_lit 1420456725987)),true⟩,⟨(.ofNat (nat_lit 287105098109)),(.ofNat (nat_lit 287105130345)),true⟩,⟨(.ofNat (nat_lit 550292501913)),(.ofNat (nat_lit 550292534356)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 114824510747234300205)),(.ofNat (nat_lit 114824510747234302925)),true⟩⟩

theorem page479 : Span 4790 4800 list479 total479 :=
  ⟨.link (by decide +kernel) Page479.sums4790 <|
    .link (by decide +kernel) Page479.sums4791 <|
    .link (by decide +kernel) Page479.sums4792 <|
    .link (by decide +kernel) Page479.sums4793 <|
    .link (by decide +kernel) Page479.sums4794 <|
    .link (by decide +kernel) Page479.sums4795 <|
    .link (by decide +kernel) Page479.sums4796 <|
    .link (by decide +kernel) Page479.sums4797 <|
    .link (by decide +kernel) Page479.sums4798 <|
    .link (by decide +kernel) Page479.sums4799 <| .nil 4800,
    by decide +kernel⟩

noncomputable def list483 : List Wide := [Page483.cells4830,Page483.cells4831,Page483.cells4832,Page483.cells4833,Page483.cells4834,Page483.cells4835,Page483.cells4836,Page483.cells4837,Page483.cells4838,Page483.cells4839]

noncomputable def total483 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2704064290)),(.ofNat (nat_lit 2704096303)),true⟩,⟨(.ofNat (nat_lit 8081621841)),(.ofNat (nat_lit 8081653852)),true⟩,⟨(.ofNat (nat_lit 217532774786745)),(.ofNat (nat_lit 217532774818756)),true⟩,⟨(.ofNat (nat_lit 77643720804210)),(.ofNat (nat_lit 77643720836220)),true⟩,⟨(.ofNat (nat_lit 16685355382366)),(.ofNat (nat_lit 16685355414377)),true⟩,⟨(.ofNat (nat_lit 28875993155301)),(.ofNat (nat_lit 28875993187312)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3289755465596145)),(.ofNat (nat_lit 3289755468188553)),true⟩,⟨(.ofNat (nat_lit 1170942045271682)),(.ofNat (nat_lit 1170942046296434)),true⟩,⟨(.ofNat (nat_lit 252491311856982)),(.ofNat (nat_lit 252491312120395)),true⟩,⟨(.ofNat (nat_lit 429355481271032)),(.ofNat (nat_lit 429355481680280)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 140811189)),(.ofNat (nat_lit 140843200)),true⟩,⟨(.ofNat (nat_lit 365821812)),(.ofNat (nat_lit 365853822)),true⟩,⟨(.ofNat (nat_lit 2376963916122)),(.ofNat (nat_lit 2376963948132)),true⟩,⟨(.ofNat (nat_lit 1046371235705)),(.ofNat (nat_lit 1046371267715)),true⟩,⟨(.ofNat (nat_lit 213039165655)),(.ofNat (nat_lit 213039197666)),true⟩,⟨(.ofNat (nat_lit 406082468372)),(.ofNat (nat_lit 406082500383)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 30686562274424)),(.ofNat (nat_lit 30686562335178)),true⟩,⟨(.ofNat (nat_lit 12963694492632)),(.ofNat (nat_lit 12963694536825)),true⟩,⟨(.ofNat (nat_lit 2550109132407)),(.ofNat (nat_lit 2550109166782)),true⟩,⟨(.ofNat (nat_lit 4801527767229)),(.ofNat (nat_lit 4801527803709)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 91119446273740003918)),(.ofNat (nat_lit 91119446273740006639)),true⟩⟩

theorem page483 : Span 4830 4840 list483 total483 :=
  ⟨.link (by decide +kernel) Page483.sums4830 <|
    .link (by decide +kernel) Page483.sums4831 <|
    .link (by decide +kernel) Page483.sums4832 <|
    .link (by decide +kernel) Page483.sums4833 <|
    .link (by decide +kernel) Page483.sums4834 <|
    .link (by decide +kernel) Page483.sums4835 <|
    .link (by decide +kernel) Page483.sums4836 <|
    .link (by decide +kernel) Page483.sums4837 <|
    .link (by decide +kernel) Page483.sums4838 <|
    .link (by decide +kernel) Page483.sums4839 <| .nil 4840,
    by decide +kernel⟩

noncomputable def list487 : List Wide := [Page487.cells4870,Page487.cells4871,Page487.cells4872,Page487.cells4873,Page487.cells4874,Page487.cells4875,Page487.cells4876,Page487.cells4877,Page487.cells4878,Page487.cells4879]

noncomputable def total487 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2277408760)),(.ofNat (nat_lit 2277440771)),true⟩,⟨(.ofNat (nat_lit 6810821467)),(.ofNat (nat_lit 6810853478)),true⟩,⟨(.ofNat (nat_lit 175174129273793)),(.ofNat (nat_lit 175174129305803)),true⟩,⟨(.ofNat (nat_lit 62436371314879)),(.ofNat (nat_lit 62436371346889)),true⟩,⟨(.ofNat (nat_lit 13366623585206)),(.ofNat (nat_lit 13366623617216)),true⟩,⟨(.ofNat (nat_lit 23170711807412)),(.ofNat (nat_lit 23170711839423)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2592150904714262)),(.ofNat (nat_lit 2592150906749290)),true⟩,⟨(.ofNat (nat_lit 922154267226043)),(.ofNat (nat_lit 922154268036262)),true⟩,⟨(.ofNat (nat_lit 198373053851195)),(.ofNat (nat_lit 198373054064600)),true⟩,⟨(.ofNat (nat_lit 337795130130770)),(.ofNat (nat_lit 337795130458452)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 143366348)),(.ofNat (nat_lit 143398359)),true⟩,⟨(.ofNat (nat_lit 371867100)),(.ofNat (nat_lit 371899111)),true⟩,⟨(.ofNat (nat_lit 2161222500607)),(.ofNat (nat_lit 2161222532618)),true⟩,⟨(.ofNat (nat_lit 903222117187)),(.ofNat (nat_lit 903222149197)),true⟩,⟨(.ofNat (nat_lit 171912899266)),(.ofNat (nat_lit 171912931276)),true⟩,⟨(.ofNat (nat_lit 341305850582)),(.ofNat (nat_lit 341305882592)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 27386409855979)),(.ofNat (nat_lit 27386409919862)),true⟩,⟨(.ofNat (nat_lit 10913093085340)),(.ofNat (nat_lit 10913093129921)),true⟩,⟨(.ofNat (nat_lit 1976283029143)),(.ofNat (nat_lit 1976283063379)),true⟩,⟨(.ofNat (nat_lit 3903510953431)),(.ofNat (nat_lit 3903510989842)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 82262380079647148207)),(.ofNat (nat_lit 82262380079647150927)),true⟩⟩

theorem page487 : Span 4870 4880 list487 total487 :=
  ⟨.link (by decide +kernel) Page487.sums4870 <|
    .link (by decide +kernel) Page487.sums4871 <|
    .link (by decide +kernel) Page487.sums4872 <|
    .link (by decide +kernel) Page487.sums4873 <|
    .link (by decide +kernel) Page487.sums4874 <|
    .link (by decide +kernel) Page487.sums4875 <|
    .link (by decide +kernel) Page487.sums4876 <|
    .link (by decide +kernel) Page487.sums4877 <|
    .link (by decide +kernel) Page487.sums4878 <|
    .link (by decide +kernel) Page487.sums4879 <| .nil 4880,
    by decide +kernel⟩

noncomputable def list491 : List Wide := [Page491.cells4910,Page491.cells4911,Page491.cells4912,Page491.cells4913,Page491.cells4914,Page491.cells4915,Page491.cells4916,Page491.cells4917,Page491.cells4918,Page491.cells4919]

noncomputable def total491 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 1993946984)),(.ofNat (nat_lit 1993978994)),true⟩,⟨(.ofNat (nat_lit 5938548842)),(.ofNat (nat_lit 5938580853)),true⟩,⟨(.ofNat (nat_lit 136236400457513)),(.ofNat (nat_lit 136236400489523)),true⟩,⟨(.ofNat (nat_lit 48601304037069)),(.ofNat (nat_lit 48601304069079)),true⟩,⟨(.ofNat (nat_lit 10413386078092)),(.ofNat (nat_lit 10413386110104)),true⟩,⟨(.ofNat (nat_lit 18003392705006)),(.ofNat (nat_lit 18003392737017)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1888263166429618)),(.ofNat (nat_lit 1888263167865588)),true⟩,⟨(.ofNat (nat_lit 673176546896491)),(.ofNat (nat_lit 673176547480031)),true⟩,⟨(.ofNat (nat_lit 145016259268847)),(.ofNat (nat_lit 145016259430530)),true⟩,⟨(.ofNat (nat_lit 246661192761252)),(.ofNat (nat_lit 246661193003664)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 112709523)),(.ofNat (nat_lit 112741533)),true⟩,⟨(.ofNat (nat_lit 292040932)),(.ofNat (nat_lit 292072942)),true⟩,⟨(.ofNat (nat_lit 1392382821548)),(.ofNat (nat_lit 1392382853559)),true⟩,⟨(.ofNat (nat_lit 556674893782)),(.ofNat (nat_lit 556674925792)),true⟩,⟨(.ofNat (nat_lit 108415200258)),(.ofNat (nat_lit 108415232268)),true⟩,⟨(.ofNat (nat_lit 200777004445)),(.ofNat (nat_lit 200777036455)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 16356731825584)),(.ofNat (nat_lit 16356731875518)),true⟩,⟨(.ofNat (nat_lit 6235800330980)),(.ofNat (nat_lit 6235800369726)),true⟩,⟨(.ofNat (nat_lit 1146574159445)),(.ofNat (nat_lit 1146574192654)),true⟩,⟨(.ofNat (nat_lit 2120484005028)),(.ofNat (nat_lit 2120484039265)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 73762554073178839766)),(.ofNat (nat_lit 73762554073178842486)),true⟩⟩

theorem page491 : Span 4910 4920 list491 total491 :=
  ⟨.link (by decide +kernel) Page491.sums4910 <|
    .link (by decide +kernel) Page491.sums4911 <|
    .link (by decide +kernel) Page491.sums4912 <|
    .link (by decide +kernel) Page491.sums4913 <|
    .link (by decide +kernel) Page491.sums4914 <|
    .link (by decide +kernel) Page491.sums4915 <|
    .link (by decide +kernel) Page491.sums4916 <|
    .link (by decide +kernel) Page491.sums4917 <|
    .link (by decide +kernel) Page491.sums4918 <|
    .link (by decide +kernel) Page491.sums4919 <| .nil 4920,
    by decide +kernel⟩

noncomputable def list495 : List Wide := [Page495.cells4950,Page495.cells4951,Page495.cells4952,Page495.cells4953,Page495.cells4954,Page495.cells4955,Page495.cells4956,Page495.cells4957,Page495.cells4958,Page495.cells4959]

noncomputable def total495 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3084975392)),(.ofNat (nat_lit 3085007402)),true⟩,⟨(.ofNat (nat_lit 9363442074)),(.ofNat (nat_lit 9363474085)),true⟩,⟨(.ofNat (nat_lit 417712260306515)),(.ofNat (nat_lit 417712260338526)),true⟩,⟨(.ofNat (nat_lit 147702561863190)),(.ofNat (nat_lit 147702561895200)),true⟩,⟨(.ofNat (nat_lit 31639787244177)),(.ofNat (nat_lit 31639787276187)),true⟩,⟨(.ofNat (nat_lit 54226524843301)),(.ofNat (nat_lit 54226524875314)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6939535889058881)),(.ofNat (nat_lit 6939535894860127)),true⟩,⟨(.ofNat (nat_lit 2449286903743494)),(.ofNat (nat_lit 2449286905966576)),true⟩,⟨(.ofNat (nat_lit 526061505628475)),(.ofNat (nat_lit 526061506164019)),true⟩,⟨(.ofNat (nat_lit 889442845140517)),(.ofNat (nat_lit 889442845993549)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 454019926)),(.ofNat (nat_lit 454051938)),true⟩,⟨(.ofNat (nat_lit 1177696821)),(.ofNat (nat_lit 1177728831)),true⟩,⟨(.ofNat (nat_lit 8621867514274)),(.ofNat (nat_lit 8621867546284)),true⟩,⟨(.ofNat (nat_lit 3375133361050)),(.ofNat (nat_lit 3375133393062)),true⟩,⟨(.ofNat (nat_lit 663971718441)),(.ofNat (nat_lit 663971750452)),true⟩,⟨(.ofNat (nat_lit 1205328674697)),(.ofNat (nat_lit 1205328706707)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 112471203920752)),(.ofNat (nat_lit 112471204091653)),true⟩,⟨(.ofNat (nat_lit 41988147049625)),(.ofNat (nat_lit 41988147132761)),true⟩,⟨(.ofNat (nat_lit 7782456560797)),(.ofNat (nat_lit 7782456602037)),true⟩,⟨(.ofNat (nat_lit 14147179381016)),(.ofNat (nat_lit 14147179429879)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 72331382977990476163)),(.ofNat (nat_lit 72331382977990478883)),true⟩⟩

theorem page495 : Span 4950 4960 list495 total495 :=
  ⟨.link (by decide +kernel) Page495.sums4950 <|
    .link (by decide +kernel) Page495.sums4951 <|
    .link (by decide +kernel) Page495.sums4952 <|
    .link (by decide +kernel) Page495.sums4953 <|
    .link (by decide +kernel) Page495.sums4954 <|
    .link (by decide +kernel) Page495.sums4955 <|
    .link (by decide +kernel) Page495.sums4956 <|
    .link (by decide +kernel) Page495.sums4957 <|
    .link (by decide +kernel) Page495.sums4958 <|
    .link (by decide +kernel) Page495.sums4959 <| .nil 4960,
    by decide +kernel⟩

noncomputable def list499 : List Wide := [Page499.cells4990,Page499.cells4991,Page499.cells4992,Page499.cells4993,Page499.cells4994,Page499.cells4995,Page499.cells4996,Page499.cells4997,Page499.cells4998,Page499.cells4999]

noncomputable def total499 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2277482396)),(.ofNat (nat_lit 2277514406)),true⟩,⟨(.ofNat (nat_lit 6892389559)),(.ofNat (nat_lit 6892421569)),true⟩,⟨(.ofNat (nat_lit 256059866898417)),(.ofNat (nat_lit 256059866930428)),true⟩,⟨(.ofNat (nat_lit 90129492037703)),(.ofNat (nat_lit 90129492069713)),true⟩,⟨(.ofNat (nat_lit 19484115654687)),(.ofNat (nat_lit 19484115686698)),true⟩,⟨(.ofNat (nat_lit 33067579141928)),(.ofNat (nat_lit 33067579173939)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3945753930978118)),(.ofNat (nat_lit 3945753934140064)),true⟩,⟨(.ofNat (nat_lit 1391172092018077)),(.ofNat (nat_lit 1391172093249083)),true⟩,⟨(.ofNat (nat_lit 300887546843281)),(.ofNat (nat_lit 300887547154747)),true⟩,⟨(.ofNat (nat_lit 505893608942097)),(.ofNat (nat_lit 505893609426094)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 462441568)),(.ofNat (nat_lit 462473578)),true⟩,⟨(.ofNat (nat_lit 1196767769)),(.ofNat (nat_lit 1196799779)),true⟩,⟨(.ofNat (nat_lit 6770970391481)),(.ofNat (nat_lit 6770970423492)),true⟩,⟨(.ofNat (nat_lit 2313654250891)),(.ofNat (nat_lit 2313654282903)),true⟩,⟨(.ofNat (nat_lit 531409879914)),(.ofNat (nat_lit 531409911924)),true⟩,⟨(.ofNat (nat_lit 816969946170)),(.ofNat (nat_lit 816969978181)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 81861898264417)),(.ofNat (nat_lit 81861898405767)),true⟩,⟨(.ofNat (nat_lit 26236558243065)),(.ofNat (nat_lit 26236558308826)),true⟩,⟨(.ofNat (nat_lit 5711790397936)),(.ofNat (nat_lit 5711790437083)),true⟩,⟨(.ofNat (nat_lit 8668131374248)),(.ofNat (nat_lit 8668131417024)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 57475553453572690079)),(.ofNat (nat_lit 57475553453572692800)),true⟩⟩

theorem page499 : Span 4990 5000 list499 total499 :=
  ⟨.link (by decide +kernel) Page499.sums4990 <|
    .link (by decide +kernel) Page499.sums4991 <|
    .link (by decide +kernel) Page499.sums4992 <|
    .link (by decide +kernel) Page499.sums4993 <|
    .link (by decide +kernel) Page499.sums4994 <|
    .link (by decide +kernel) Page499.sums4995 <|
    .link (by decide +kernel) Page499.sums4996 <|
    .link (by decide +kernel) Page499.sums4997 <|
    .link (by decide +kernel) Page499.sums4998 <|
    .link (by decide +kernel) Page499.sums4999 <| .nil 5000,
    by decide +kernel⟩

noncomputable def list503 : List Wide := [Page503.cells5030,Page503.cells5031,Page503.cells5032,Page503.cells5033,Page503.cells5034,Page503.cells5035,Page503.cells5036,Page503.cells5037,Page503.cells5038,Page503.cells5039]

noncomputable def total503 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2520889117)),(.ofNat (nat_lit 2520921127)),true⟩,⟨(.ofNat (nat_lit 7637409341)),(.ofNat (nat_lit 7637441351)),true⟩,⟨(.ofNat (nat_lit 290309857892793)),(.ofNat (nat_lit 290309857924806)),true⟩,⟨(.ofNat (nat_lit 101887419723977)),(.ofNat (nat_lit 101887419755989)),true⟩,⟨(.ofNat (nat_lit 22057365904699)),(.ofNat (nat_lit 22057365936710)),true⟩,⟨(.ofNat (nat_lit 37268726471999)),(.ofNat (nat_lit 37268726504010)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4480999280832121)),(.ofNat (nat_lit 4480999284425152)),true⟩,⟨(.ofNat (nat_lit 1577040271976973)),(.ofNat (nat_lit 1577040273370176)),true⟩,⟨(.ofNat (nat_lit 341324997554534)),(.ofNat (nat_lit 341324997903905)),true⟩,⟨(.ofNat (nat_lit 572460068765816)),(.ofNat (nat_lit 572460069310171)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 442546124)),(.ofNat (nat_lit 442578134)),true⟩,⟨(.ofNat (nat_lit 1144908206)),(.ofNat (nat_lit 1144940216)),true⟩,⟨(.ofNat (nat_lit 6437036500170)),(.ofNat (nat_lit 6437036532180)),true⟩,⟨(.ofNat (nat_lit 2061300794864)),(.ofNat (nat_lit 2061300826875)),true⟩,⟨(.ofNat (nat_lit 493330625901)),(.ofNat (nat_lit 493330657911)),true⟩,⟨(.ofNat (nat_lit 702745351084)),(.ofNat (nat_lit 702745383094)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 77185198199947)),(.ofNat (nat_lit 77185198334879)),true⟩,⟨(.ofNat (nat_lit 23117815169651)),(.ofNat (nat_lit 23117815231158)),true⟩,⟨(.ofNat (nat_lit 5209341121519)),(.ofNat (nat_lit 5209341159932)),true⟩,⟨(.ofNat (nat_lit 7314700730434)),(.ofNat (nat_lit 7314700771373)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 62296123941784573610)),(.ofNat (nat_lit 62296123941784576330)),true⟩⟩

theorem page503 : Span 5030 5040 list503 total503 :=
  ⟨.link (by decide +kernel) Page503.sums5030 <|
    .link (by decide +kernel) Page503.sums5031 <|
    .link (by decide +kernel) Page503.sums5032 <|
    .link (by decide +kernel) Page503.sums5033 <|
    .link (by decide +kernel) Page503.sums5034 <|
    .link (by decide +kernel) Page503.sums5035 <|
    .link (by decide +kernel) Page503.sums5036 <|
    .link (by decide +kernel) Page503.sums5037 <|
    .link (by decide +kernel) Page503.sums5038 <|
    .link (by decide +kernel) Page503.sums5039 <| .nil 5040,
    by decide +kernel⟩

noncomputable def list507 : List Wide := [Page507.cells5070,Page507.cells5071,Page507.cells5072,Page507.cells5073,Page507.cells5074,Page507.cells5075,Page507.cells5076,Page507.cells5077,Page507.cells5078,Page507.cells5079]

noncomputable def total507 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2817987940)),(.ofNat (nat_lit 2818019950)),true⟩,⟨(.ofNat (nat_lit 8561844009)),(.ofNat (nat_lit 8561876020)),true⟩,⟨(.ofNat (nat_lit 360778138235464)),(.ofNat (nat_lit 360778138267476)),true⟩,⟨(.ofNat (nat_lit 126521506071803)),(.ofNat (nat_lit 126521506103813)),true⟩,⟨(.ofNat (nat_lit 27380879795045)),(.ofNat (nat_lit 27380879827055)),true⟩,⟨(.ofNat (nat_lit 46166994600502)),(.ofNat (nat_lit 46166994632513)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5658261848798042)),(.ofNat (nat_lit 5658261853394693)),true⟩,⟨(.ofNat (nat_lit 1988888805621181)),(.ofNat (nat_lit 1988888807390442)),true⟩,⟨(.ofNat (nat_lit 430062895457006)),(.ofNat (nat_lit 430062895892724)),true⟩,⟨(.ofNat (nat_lit 720416345197849)),(.ofNat (nat_lit 720416345881498)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 399683717)),(.ofNat (nat_lit 399715729)),true⟩,⟨(.ofNat (nat_lit 1035785056)),(.ofNat (nat_lit 1035817069)),true⟩,⟨(.ofNat (nat_lit 7476788888358)),(.ofNat (nat_lit 7476788920369)),true⟩,⟨(.ofNat (nat_lit 2314130869105)),(.ofNat (nat_lit 2314130901117)),true⟩,⟨(.ofNat (nat_lit 550956085481)),(.ofNat (nat_lit 550956117494)),true⟩,⟨(.ofNat (nat_lit 744743267195)),(.ofNat (nat_lit 744743299207)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 91083574902895)),(.ofNat (nat_lit 91083575059173)),true⟩,⟨(.ofNat (nat_lit 26363220696164)),(.ofNat (nat_lit 26363220762616)),true⟩,⟨(.ofNat (nat_lit 5869502476244)),(.ofNat (nat_lit 5869502515606)),true⟩,⟨(.ofNat (nat_lit 7868254864048)),(.ofNat (nat_lit 7868254905869)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 66339805320051063394)),(.ofNat (nat_lit 66339805320051066114)),true⟩⟩

theorem page507 : Span 5070 5080 list507 total507 :=
  ⟨.link (by decide +kernel) Page507.sums5070 <|
    .link (by decide +kernel) Page507.sums5071 <|
    .link (by decide +kernel) Page507.sums5072 <|
    .link (by decide +kernel) Page507.sums5073 <|
    .link (by decide +kernel) Page507.sums5074 <|
    .link (by decide +kernel) Page507.sums5075 <|
    .link (by decide +kernel) Page507.sums5076 <|
    .link (by decide +kernel) Page507.sums5077 <|
    .link (by decide +kernel) Page507.sums5078 <|
    .link (by decide +kernel) Page507.sums5079 <| .nil 5080,
    by decide +kernel⟩

noncomputable def list511 : List Wide := [Page511.cells5110,Page511.cells5111,Page511.cells5112,Page511.cells5113,Page511.cells5114,Page511.cells5115,Page511.cells5116,Page511.cells5117,Page511.cells5118,Page511.cells5119]

noncomputable def total511 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2379953202)),(.ofNat (nat_lit 2379985213)),true⟩,⟨(.ofNat (nat_lit 7226138131)),(.ofNat (nat_lit 7226170143)),true⟩,⟨(.ofNat (nat_lit 309357893644695)),(.ofNat (nat_lit 309357893676706)),true⟩,⟨(.ofNat (nat_lit 108490929656132)),(.ofNat (nat_lit 108490929688142)),true⟩,⟨(.ofNat (nat_lit 23471291738593)),(.ofNat (nat_lit 23471291770603)),true⟩,⟨(.ofNat (nat_lit 39535159895998)),(.ofNat (nat_lit 39535159928008)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4798926778712220)),(.ofNat (nat_lit 4798926782604358)),true⟩,⟨(.ofNat (nat_lit 1687012115966112)),(.ofNat (nat_lit 1687012117468601)),true⟩,⟨(.ofNat (nat_lit 364733283418643)),(.ofNat (nat_lit 364733283792562)),true⟩,⟨(.ofNat (nat_lit 610702332293526)),(.ofNat (nat_lit 610702332877008)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 366522495)),(.ofNat (nat_lit 366554505)),true⟩,⟨(.ofNat (nat_lit 948923496)),(.ofNat (nat_lit 948955508)),true⟩,⟨(.ofNat (nat_lit 6859354050728)),(.ofNat (nat_lit 6859354082738)),true⟩,⟨(.ofNat (nat_lit 2093052135606)),(.ofNat (nat_lit 2093052167616)),true⟩,⟨(.ofNat (nat_lit 494397806478)),(.ofNat (nat_lit 494397838490)),true⟩,⟨(.ofNat (nat_lit 651427621065)),(.ofNat (nat_lit 651427653075)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 81310188472016)),(.ofNat (nat_lit 81310188613265)),true⟩,⟨(.ofNat (nat_lit 23226864022677)),(.ofNat (nat_lit 23226864084566)),true⟩,⟨(.ofNat (nat_lit 5115082642533)),(.ofNat (nat_lit 5115082680827)),true⟩,⟨(.ofNat (nat_lit 6716259028682)),(.ofNat (nat_lit 6716259068933)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 54533611113667563448)),(.ofNat (nat_lit 54533611113667566169)),true⟩⟩

theorem page511 : Span 5110 5120 list511 total511 :=
  ⟨.link (by decide +kernel) Page511.sums5110 <|
    .link (by decide +kernel) Page511.sums5111 <|
    .link (by decide +kernel) Page511.sums5112 <|
    .link (by decide +kernel) Page511.sums5113 <|
    .link (by decide +kernel) Page511.sums5114 <|
    .link (by decide +kernel) Page511.sums5115 <|
    .link (by decide +kernel) Page511.sums5116 <|
    .link (by decide +kernel) Page511.sums5117 <|
    .link (by decide +kernel) Page511.sums5118 <|
    .link (by decide +kernel) Page511.sums5119 <| .nil 5120,
    by decide +kernel⟩

noncomputable def list515 : List Wide := [Page515.cells5141,Page515.cells5142,Page515.cells5143,Page515.cells5144,Page515.cells5145,Page515.cells5146,Page515.cells5147,Page515.cells5148,Page515.cells5149,Page515.cells5150]

noncomputable def total515 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 257388459)),(.ofNat (nat_lit 257404469)),true⟩,⟨(.ofNat (nat_lit 812300681)),(.ofNat (nat_lit 812316691)),true⟩,⟨(.ofNat (nat_lit 26195215915016)),(.ofNat (nat_lit 26195215931027)),true⟩,⟨(.ofNat (nat_lit 9442022627446)),(.ofNat (nat_lit 9442022643456)),true⟩,⟨(.ofNat (nat_lit 2009107812545)),(.ofNat (nat_lit 2009107828555)),true⟩,⟨(.ofNat (nat_lit 3580477641426)),(.ofNat (nat_lit 3580477657436)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 392910317890330)),(.ofNat (nat_lit 392910318199152)),true⟩,⟨(.ofNat (nat_lit 141095110152826)),(.ofNat (nat_lit 141095110283766)),true⟩,⟨(.ofNat (nat_lit 30265571206861)),(.ofNat (nat_lit 30265571249707)),true⟩,⟨(.ofNat (nat_lit 52527774886307)),(.ofNat (nat_lit 52527774946620)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1497876)),(.ofNat (nat_lit 1513886)),true⟩,⟨(.ofNat (nat_lit 4186090)),(.ofNat (nat_lit 4202100)),true⟩,⟨(.ofNat (nat_lit 27160802812)),(.ofNat (nat_lit 27160818822)),true⟩,⟨(.ofNat (nat_lit 14157910944)),(.ofNat (nat_lit 14157926955)),true⟩,⟨(.ofNat (nat_lit 2626363152)),(.ofNat (nat_lit 2626379162)),true⟩,⟨(.ofNat (nat_lit 6749527784)),(.ofNat (nat_lit 6749543794)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 355529965789)),(.ofNat (nat_lit 355529982050)),true⟩,⟨(.ofNat (nat_lit 178617789739)),(.ofNat (nat_lit 178617805879)),true⟩,⟨(.ofNat (nat_lit 32540393217)),(.ofNat (nat_lit 32540409251)),true⟩,⟨(.ofNat (nat_lit 82132673167)),(.ofNat (nat_lit 82132689236)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 50790614271767004116)),(.ofNat (nat_lit 50790614271767005483)),true⟩⟩

theorem page515 : Span 5141 5151 list515 total515 :=
  ⟨.link (by decide +kernel) Page515.sums5141 <|
    .link (by decide +kernel) Page515.sums5142 <|
    .link (by decide +kernel) Page515.sums5143 <|
    .link (by decide +kernel) Page515.sums5144 <|
    .link (by decide +kernel) Page515.sums5145 <|
    .link (by decide +kernel) Page515.sums5146 <|
    .link (by decide +kernel) Page515.sums5147 <|
    .link (by decide +kernel) Page515.sums5148 <|
    .link (by decide +kernel) Page515.sums5149 <|
    .link (by decide +kernel) Page515.sums5150 <| .nil 5151,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans

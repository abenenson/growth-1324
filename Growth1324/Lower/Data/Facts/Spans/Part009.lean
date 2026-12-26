module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.ChunkSpans
public import Growth1324.Lower.Data.Facts.Slope.Part345
public import Growth1324.Lower.Data.Facts.Slope.Part349
public import Growth1324.Lower.Data.Facts.Slope.Part353
public import Growth1324.Lower.Data.Facts.Slope.Part357
public import Growth1324.Lower.Data.Facts.Slope.Part361
public import Growth1324.Lower.Data.Facts.Slope.Part365
public import Growth1324.Lower.Data.Facts.Slope.Part369
public import Growth1324.Lower.Data.Facts.Slope.Part373
public import Growth1324.Lower.Data.Facts.Slope.Part377
public import Growth1324.Lower.Data.Facts.Slope.Part381
public import Growth1324.Lower.Data.Facts.Slope.Part385
public import Growth1324.Lower.Data.Facts.Slope.Part389
public import Growth1324.Lower.Data.Facts.Slope.Part393
public import Growth1324.Lower.Data.Facts.Slope.Part397
public import Growth1324.Lower.Data.Facts.Slope.Part401
public import Growth1324.Lower.Data.Facts.Slope.Part405
public import Growth1324.Lower.Data.Facts.Slope.Part409
public import Growth1324.Lower.Data.Facts.Slope.Part413
public import Growth1324.Lower.Data.Facts.Slope.Part417
public import Growth1324.Lower.Data.Facts.Slope.Part421
public import Growth1324.Lower.Data.Facts.Slope.Part425
public import Growth1324.Lower.Data.Facts.Slope.Part429
public import Growth1324.Lower.Data.Facts.Slope.Part433
public import Growth1324.Lower.Data.Facts.Slope.Part437
public import Growth1324.Lower.Data.Facts.Slope.Part441
public import Growth1324.Lower.Data.Facts.Slope.Part445
public import Growth1324.Lower.Data.Facts.Slope.Part449
public import Growth1324.Lower.Data.Facts.Slope.Part453
public import Growth1324.Lower.Data.Facts.Slope.Part457
public import Growth1324.Lower.Data.Facts.Slope.Part461
public import Growth1324.Lower.Data.Facts.Slope.Part465
public import Growth1324.Lower.Data.Facts.Slope.Part469
public import Growth1324.Lower.Data.Facts.Slope.Part473
public import Growth1324.Lower.Data.Facts.Slope.Part477
public import Growth1324.Lower.Data.Facts.Slope.Part481
public import Growth1324.Lower.Data.Facts.Slope.Part517
public import Growth1324.Lower.Data.Facts.Slope.Part685

/-! # Spans of 37 pages, 345 to 685

The kernel checks the places of every chunk and every total. -/
@[expose] public section
namespace Domino.Motif.Bind.Spans
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def list345 : List Wide := [Page345.cells3450,Page345.cells3451,Page345.cells3452,Page345.cells3453,Page345.cells3454,Page345.cells3455,Page345.cells3456,Page345.cells3457,Page345.cells3458,Page345.cells3459]

noncomputable def total345 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11664419817)),(.ofNat (nat_lit 11664451831)),true⟩,⟨(.ofNat (nat_lit 30777826677)),(.ofNat (nat_lit 30777858688)),true⟩,⟨(.ofNat (nat_lit 102825734715124)),(.ofNat (nat_lit 102825734747134)),true⟩,⟨(.ofNat (nat_lit 37392059609241)),(.ofNat (nat_lit 37392059641252)),true⟩,⟨(.ofNat (nat_lit 8293830051147)),(.ofNat (nat_lit 8293830083160)),true⟩,⟨(.ofNat (nat_lit 14490313812967)),(.ofNat (nat_lit 14490313844979)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 995668548587062)),(.ofNat (nat_lit 995668549221061)),true⟩,⟨(.ofNat (nat_lit 363904386406484)),(.ofNat (nat_lit 363904386696488)),true⟩,⟨(.ofNat (nat_lit 80966913611442)),(.ofNat (nat_lit 80966913708310)),true⟩,⟨(.ofNat (nat_lit 138581406086097)),(.ofNat (nat_lit 138581406222098)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 32671837)),(.ofNat (nat_lit 32703847)),true⟩,⟨(.ofNat (nat_lit 79009063)),(.ofNat (nat_lit 79041073)),true⟩,⟨(.ofNat (nat_lit 64570366831)),(.ofNat (nat_lit 64570398841)),true⟩,⟨(.ofNat (nat_lit 30125446836)),(.ofNat (nat_lit 30125478846)),true⟩,⟨(.ofNat (nat_lit 7156490500)),(.ofNat (nat_lit 7156522510)),true⟩,⟨(.ofNat (nat_lit 14337827318)),(.ofNat (nat_lit 14337859328)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 606190249574)),(.ofNat (nat_lit 606190281885)),true⟩,⟨(.ofNat (nat_lit 269207938692)),(.ofNat (nat_lit 269207970840)),true⟩,⟨(.ofNat (nat_lit 62614171592)),(.ofNat (nat_lit 62614203636)),true⟩,⟨(.ofNat (nat_lit 121363178214)),(.ofNat (nat_lit 121363210289)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 189891816669728642891)),(.ofNat (nat_lit 189891816669728645611)),true⟩⟩

theorem page345 : Span 3450 3460 list345 total345 :=
  ⟨.link (by decide +kernel) Page345.sums3450 <|
    .link (by decide +kernel) Page345.sums3451 <|
    .link (by decide +kernel) Page345.sums3452 <|
    .link (by decide +kernel) Page345.sums3453 <|
    .link (by decide +kernel) Page345.sums3454 <|
    .link (by decide +kernel) Page345.sums3455 <|
    .link (by decide +kernel) Page345.sums3456 <|
    .link (by decide +kernel) Page345.sums3457 <|
    .link (by decide +kernel) Page345.sums3458 <|
    .link (by decide +kernel) Page345.sums3459 <| .nil 3460,
    by decide +kernel⟩

noncomputable def list349 : List Wide := [Page349.cells3490,Page349.cells3491,Page349.cells3492,Page349.cells3493,Page349.cells3494,Page349.cells3495,Page349.cells3496,Page349.cells3497,Page349.cells3498,Page349.cells3499]

noncomputable def total349 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11184226087)),(.ofNat (nat_lit 11184258098)),true⟩,⟨(.ofNat (nat_lit 29433981815)),(.ofNat (nat_lit 29434013826)),true⟩,⟨(.ofNat (nat_lit 108846569193263)),(.ofNat (nat_lit 108846569225274)),true⟩,⟨(.ofNat (nat_lit 39078632582357)),(.ofNat (nat_lit 39078632614371)),true⟩,⟨(.ofNat (nat_lit 8827072301163)),(.ofNat (nat_lit 8827072333175)),true⟩,⟨(.ofNat (nat_lit 14876536809030)),(.ofNat (nat_lit 14876536841041)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1032430974998049)),(.ofNat (nat_lit 1032430975641991)),true⟩,⟨(.ofNat (nat_lit 374203646274888)),(.ofNat (nat_lit 374203646569624)),true⟩,⟨(.ofNat (nat_lit 84445920323623)),(.ofNat (nat_lit 84445920422436)),true⟩,⟨(.ofNat (nat_lit 140861521190403)),(.ofNat (nat_lit 140861521327967)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 74703726)),(.ofNat (nat_lit 74735736)),true⟩,⟨(.ofNat (nat_lit 180257973)),(.ofNat (nat_lit 180289983)),true⟩,⟨(.ofNat (nat_lit 189954220320)),(.ofNat (nat_lit 189954252330)),true⟩,⟨(.ofNat (nat_lit 83069711535)),(.ofNat (nat_lit 83069743545)),true⟩,⟨(.ofNat (nat_lit 21854249263)),(.ofNat (nat_lit 21854281273)),true⟩,⟨(.ofNat (nat_lit 37237331939)),(.ofNat (nat_lit 37237363949)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1812357026587)),(.ofNat (nat_lit 1812357059521)),true⟩,⟨(.ofNat (nat_lit 756832280113)),(.ofNat (nat_lit 756832312525)),true⟩,⟨(.ofNat (nat_lit 194483942923)),(.ofNat (nat_lit 194483975035)),true⟩,⟨(.ofNat (nat_lit 321691996352)),(.ofNat (nat_lit 321692028536)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 164938570655820209417)),(.ofNat (nat_lit 164938570655820212137)),true⟩⟩

theorem page349 : Span 3490 3500 list349 total349 :=
  ⟨.link (by decide +kernel) Page349.sums3490 <|
    .link (by decide +kernel) Page349.sums3491 <|
    .link (by decide +kernel) Page349.sums3492 <|
    .link (by decide +kernel) Page349.sums3493 <|
    .link (by decide +kernel) Page349.sums3494 <|
    .link (by decide +kernel) Page349.sums3495 <|
    .link (by decide +kernel) Page349.sums3496 <|
    .link (by decide +kernel) Page349.sums3497 <|
    .link (by decide +kernel) Page349.sums3498 <|
    .link (by decide +kernel) Page349.sums3499 <| .nil 3500,
    by decide +kernel⟩

noncomputable def list353 : List Wide := [Page353.cells3530,Page353.cells3531,Page353.cells3532,Page353.cells3533,Page353.cells3534,Page353.cells3535,Page353.cells3536,Page353.cells3537,Page353.cells3538,Page353.cells3539]

noncomputable def total353 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 18044292592)),(.ofNat (nat_lit 18044324605)),true⟩,⟨(.ofNat (nat_lit 47245944456)),(.ofNat (nat_lit 47245976468)),true⟩,⟨(.ofNat (nat_lit 145893758205421)),(.ofNat (nat_lit 145893758237432)),true⟩,⟨(.ofNat (nat_lit 52911972465698)),(.ofNat (nat_lit 52911972497713)),true⟩,⟨(.ofNat (nat_lit 11822488042824)),(.ofNat (nat_lit 11822488074836)),true⟩,⟨(.ofNat (nat_lit 20365575424351)),(.ofNat (nat_lit 20365575456366)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1304742258779028)),(.ofNat (nat_lit 1304742259567677)),true⟩,⟨(.ofNat (nat_lit 477500418561046)),(.ofNat (nat_lit 477500418923523)),true⟩,⟨(.ofNat (nat_lit 107009692470780)),(.ofNat (nat_lit 107009692587083)),true⟩,⟨(.ofNat (nat_lit 181504304532151)),(.ofNat (nat_lit 181504304698096)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 107018545)),(.ofNat (nat_lit 107050556)),true⟩,⟨(.ofNat (nat_lit 257828195)),(.ofNat (nat_lit 257860205)),true⟩,⟨(.ofNat (nat_lit 159541793236)),(.ofNat (nat_lit 159541825246)),true⟩,⟨(.ofNat (nat_lit 74185963858)),(.ofNat (nat_lit 74185995868)),true⟩,⟨(.ofNat (nat_lit 17872671024)),(.ofNat (nat_lit 17872703034)),true⟩,⟨(.ofNat (nat_lit 34566638596)),(.ofNat (nat_lit 34566670607)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1300787395414)),(.ofNat (nat_lit 1300787427972)),true⟩,⟨(.ofNat (nat_lit 571055049509)),(.ofNat (nat_lit 571055081770)),true⟩,⟨(.ofNat (nat_lit 134201712666)),(.ofNat (nat_lit 134201744735)),true⟩,⟨(.ofNat (nat_lit 250398165690)),(.ofNat (nat_lit 250398197813)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 276260486175914372556)),(.ofNat (nat_lit 276260486175914375276)),true⟩⟩

theorem page353 : Span 3530 3540 list353 total353 :=
  ⟨.link (by decide +kernel) Page353.sums3530 <|
    .link (by decide +kernel) Page353.sums3531 <|
    .link (by decide +kernel) Page353.sums3532 <|
    .link (by decide +kernel) Page353.sums3533 <|
    .link (by decide +kernel) Page353.sums3534 <|
    .link (by decide +kernel) Page353.sums3535 <|
    .link (by decide +kernel) Page353.sums3536 <|
    .link (by decide +kernel) Page353.sums3537 <|
    .link (by decide +kernel) Page353.sums3538 <|
    .link (by decide +kernel) Page353.sums3539 <| .nil 3540,
    by decide +kernel⟩

noncomputable def list357 : List Wide := [Page357.cells3570,Page357.cells3571,Page357.cells3572,Page357.cells3573,Page357.cells3574,Page357.cells3575,Page357.cells3576,Page357.cells3577,Page357.cells3578,Page357.cells3579]

noncomputable def total357 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 16771884678)),(.ofNat (nat_lit 16771916691)),true⟩,⟨(.ofNat (nat_lit 45006030704)),(.ofNat (nat_lit 45006062715)),true⟩,⟨(.ofNat (nat_lit 215767871966525)),(.ofNat (nat_lit 215767871998536)),true⟩,⟨(.ofNat (nat_lit 78775507055315)),(.ofNat (nat_lit 78775507087328)),true⟩,⟨(.ofNat (nat_lit 17310241337719)),(.ofNat (nat_lit 17310241369733)),true⟩,⟨(.ofNat (nat_lit 30350365805104)),(.ofNat (nat_lit 30350365837114)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2338660280559385)),(.ofNat (nat_lit 2338660282100208)),true⟩,⟨(.ofNat (nat_lit 852468316721347)),(.ofNat (nat_lit 852468317382550)),true⟩,⟨(.ofNat (nat_lit 187774979662644)),(.ofNat (nat_lit 187774979849459)),true⟩,⟨(.ofNat (nat_lit 321765854631242)),(.ofNat (nat_lit 321765854912784)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 760669704)),(.ofNat (nat_lit 760701715)),true⟩,⟨(.ofNat (nat_lit 1835260087)),(.ofNat (nat_lit 1835292097)),true⟩,⟨(.ofNat (nat_lit 1898991813645)),(.ofNat (nat_lit 1898991845657)),true⟩,⟨(.ofNat (nat_lit 893411541056)),(.ofNat (nat_lit 893411573067)),true⟩,⟨(.ofNat (nat_lit 206227014351)),(.ofNat (nat_lit 206227046361)),true⟩,⟨(.ofNat (nat_lit 401316906841)),(.ofNat (nat_lit 401316938852)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 18318735546557)),(.ofNat (nat_lit 18318735588627)),true⟩,⟨(.ofNat (nat_lit 8195299469599)),(.ofNat (nat_lit 8195299506250)),true⟩,⟨(.ofNat (nat_lit 1847011359350)),(.ofNat (nat_lit 1847011392411)),true⟩,⟨(.ofNat (nat_lit 3490183379288)),(.ofNat (nat_lit 3490183413295)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 202865349957652888592)),(.ofNat (nat_lit 202865349957652891312)),true⟩⟩

theorem page357 : Span 3570 3580 list357 total357 :=
  ⟨.link (by decide +kernel) Page357.sums3570 <|
    .link (by decide +kernel) Page357.sums3571 <|
    .link (by decide +kernel) Page357.sums3572 <|
    .link (by decide +kernel) Page357.sums3573 <|
    .link (by decide +kernel) Page357.sums3574 <|
    .link (by decide +kernel) Page357.sums3575 <|
    .link (by decide +kernel) Page357.sums3576 <|
    .link (by decide +kernel) Page357.sums3577 <|
    .link (by decide +kernel) Page357.sums3578 <|
    .link (by decide +kernel) Page357.sums3579 <| .nil 3580,
    by decide +kernel⟩

noncomputable def list361 : List Wide := [Page361.cells3610,Page361.cells3611,Page361.cells3612,Page361.cells3613,Page361.cells3614,Page361.cells3615,Page361.cells3616,Page361.cells3617,Page361.cells3618,Page361.cells3619]

noncomputable def total361 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 15187422219)),(.ofNat (nat_lit 15187454232)),true⟩,⟨(.ofNat (nat_lit 39487030362)),(.ofNat (nat_lit 39487062377)),true⟩,⟨(.ofNat (nat_lit 115830367820704)),(.ofNat (nat_lit 115830367852717)),true⟩,⟨(.ofNat (nat_lit 41362115437151)),(.ofNat (nat_lit 41362115469165)),true⟩,⟨(.ofNat (nat_lit 9376884316384)),(.ofNat (nat_lit 9376884348396)),true⟩,⟨(.ofNat (nat_lit 15696308929496)),(.ofNat (nat_lit 15696308961507)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 972171489047483)),(.ofNat (nat_lit 972171489625583)),true⟩,⟨(.ofNat (nat_lit 352694189882522)),(.ofNat (nat_lit 352694190155717)),true⟩,⟨(.ofNat (nat_lit 80132111536826)),(.ofNat (nat_lit 80132111631346)),true⟩,⟨(.ofNat (nat_lit 133055761952661)),(.ofNat (nat_lit 133055762082679)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 41107141)),(.ofNat (nat_lit 41139151)),true⟩,⟨(.ofNat (nat_lit 98868654)),(.ofNat (nat_lit 98900664)),true⟩,⟨(.ofNat (nat_lit 68282024648)),(.ofNat (nat_lit 68282056658)),true⟩,⟨(.ofNat (nat_lit 29058388158)),(.ofNat (nat_lit 29058420168)),true⟩,⟨(.ofNat (nat_lit 7785704301)),(.ofNat (nat_lit 7785736311)),true⟩,⟨(.ofNat (nat_lit 13198733382)),(.ofNat (nat_lit 13198765392)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 569169280938)),(.ofNat (nat_lit 569169313193)),true⟩,⟨(.ofNat (nat_lit 229967878625)),(.ofNat (nat_lit 229967910739)),true⟩,⟨(.ofNat (nat_lit 60064991977)),(.ofNat (nat_lit 60065024016)),true⟩,⟨(.ofNat (nat_lit 98261658074)),(.ofNat (nat_lit 98261690130)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 249250571034166879282)),(.ofNat (nat_lit 249250571034166882003)),true⟩⟩

theorem page361 : Span 3610 3620 list361 total361 :=
  ⟨.link (by decide +kernel) Page361.sums3610 <|
    .link (by decide +kernel) Page361.sums3611 <|
    .link (by decide +kernel) Page361.sums3612 <|
    .link (by decide +kernel) Page361.sums3613 <|
    .link (by decide +kernel) Page361.sums3614 <|
    .link (by decide +kernel) Page361.sums3615 <|
    .link (by decide +kernel) Page361.sums3616 <|
    .link (by decide +kernel) Page361.sums3617 <|
    .link (by decide +kernel) Page361.sums3618 <|
    .link (by decide +kernel) Page361.sums3619 <| .nil 3620,
    by decide +kernel⟩

noncomputable def list365 : List Wide := [Page365.cells3650,Page365.cells3651,Page365.cells3652,Page365.cells3653,Page365.cells3654,Page365.cells3655,Page365.cells3656,Page365.cells3657,Page365.cells3658,Page365.cells3659]

noncomputable def total365 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 20597795655)),(.ofNat (nat_lit 20597827670)),true⟩,⟨(.ofNat (nat_lit 53128715647)),(.ofNat (nat_lit 53128747661)),true⟩,⟨(.ofNat (nat_lit 158025271925394)),(.ofNat (nat_lit 158025271957407)),true⟩,⟨(.ofNat (nat_lit 56044909977618)),(.ofNat (nat_lit 56044910009631)),true⟩,⟨(.ofNat (nat_lit 12758978540508)),(.ofNat (nat_lit 12758978572526)),true⟩,⟨(.ofNat (nat_lit 20984691887066)),(.ofNat (nat_lit 20984691919079)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1229508628303372)),(.ofNat (nat_lit 1229508629003614)),true⟩,⟨(.ofNat (nat_lit 445336555333642)),(.ofNat (nat_lit 445336555665889)),true⟩,⟨(.ofNat (nat_lit 101780620292334)),(.ofNat (nat_lit 101780620403110)),true⟩,⟨(.ofNat (nat_lit 166966855541558)),(.ofNat (nat_lit 166966855695964)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6988691)),(.ofNat (nat_lit 7020701)),true⟩,⟨(.ofNat (nat_lit 16889796)),(.ofNat (nat_lit 16921806)),true⟩,⟨(.ofNat (nat_lit 10225152756)),(.ofNat (nat_lit 10225184766)),true⟩,⟨(.ofNat (nat_lit 4365466812)),(.ofNat (nat_lit 4365498822)),true⟩,⟨(.ofNat (nat_lit 1172650082)),(.ofNat (nat_lit 1172682092)),true⟩,⟨(.ofNat (nat_lit 1973603596)),(.ofNat (nat_lit 1973635606)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 84426568064)),(.ofNat (nat_lit 84426600104)),true⟩,⟨(.ofNat (nat_lit 34202913296)),(.ofNat (nat_lit 34202945322)),true⟩,⟨(.ofNat (nat_lit 8954912694)),(.ofNat (nat_lit 8954944707)),true⟩,⟨(.ofNat (nat_lit 14535970889)),(.ofNat (nat_lit 14536002904)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 325064023820082529179)),(.ofNat (nat_lit 325064023820082531899)),true⟩⟩

theorem page365 : Span 3650 3660 list365 total365 :=
  ⟨.link (by decide +kernel) Page365.sums3650 <|
    .link (by decide +kernel) Page365.sums3651 <|
    .link (by decide +kernel) Page365.sums3652 <|
    .link (by decide +kernel) Page365.sums3653 <|
    .link (by decide +kernel) Page365.sums3654 <|
    .link (by decide +kernel) Page365.sums3655 <|
    .link (by decide +kernel) Page365.sums3656 <|
    .link (by decide +kernel) Page365.sums3657 <|
    .link (by decide +kernel) Page365.sums3658 <|
    .link (by decide +kernel) Page365.sums3659 <| .nil 3660,
    by decide +kernel⟩

noncomputable def list369 : List Wide := [Page369.cells3690,Page369.cells3691,Page369.cells3692,Page369.cells3693,Page369.cells3694,Page369.cells3695,Page369.cells3696,Page369.cells3697,Page369.cells3698,Page369.cells3699]

noncomputable def total369 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17080675930)),(.ofNat (nat_lit 17080707944)),true⟩,⟨(.ofNat (nat_lit 44407355330)),(.ofNat (nat_lit 44407387343)),true⟩,⟨(.ofNat (nat_lit 159976849317058)),(.ofNat (nat_lit 159976849349069)),true⟩,⟨(.ofNat (nat_lit 56554581270422)),(.ofNat (nat_lit 56554581302433)),true⟩,⟨(.ofNat (nat_lit 12886670933843)),(.ofNat (nat_lit 12886670965855)),true⟩,⟨(.ofNat (nat_lit 21050914680445)),(.ofNat (nat_lit 21050914712457)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1355223269783485)),(.ofNat (nat_lit 1355223270578950)),true⟩,⟨(.ofNat (nat_lit 488027589219645)),(.ofNat (nat_lit 488027589586813)),true⟩,⟨(.ofNat (nat_lit 111265016080209)),(.ofNat (nat_lit 111265016199162)),true⟩,⟨(.ofNat (nat_lit 181655071013129)),(.ofNat (nat_lit 181655071180361)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 66949610)),(.ofNat (nat_lit 66981620)),true⟩,⟨(.ofNat (nat_lit 161092289)),(.ofNat (nat_lit 161124299)),true⟩,⟨(.ofNat (nat_lit 145616613895)),(.ofNat (nat_lit 145616645905)),true⟩,⟨(.ofNat (nat_lit 58257662864)),(.ofNat (nat_lit 58257694874)),true⟩,⟨(.ofNat (nat_lit 16362377897)),(.ofNat (nat_lit 16362409907)),true⟩,⟨(.ofNat (nat_lit 24756677073)),(.ofNat (nat_lit 24756709083)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1236702498993)),(.ofNat (nat_lit 1236702531533)),true⟩,⟨(.ofNat (nat_lit 473286655390)),(.ofNat (nat_lit 473286687612)),true⟩,⟨(.ofNat (nat_lit 129124330157)),(.ofNat (nat_lit 129124362226)),true⟩,⟨(.ofNat (nat_lit 190060028463)),(.ofNat (nat_lit 190060060560)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 243470683649539848093)),(.ofNat (nat_lit 243470683649539850813)),true⟩⟩

theorem page369 : Span 3690 3700 list369 total369 :=
  ⟨.link (by decide +kernel) Page369.sums3690 <|
    .link (by decide +kernel) Page369.sums3691 <|
    .link (by decide +kernel) Page369.sums3692 <|
    .link (by decide +kernel) Page369.sums3693 <|
    .link (by decide +kernel) Page369.sums3694 <|
    .link (by decide +kernel) Page369.sums3695 <|
    .link (by decide +kernel) Page369.sums3696 <|
    .link (by decide +kernel) Page369.sums3697 <|
    .link (by decide +kernel) Page369.sums3698 <|
    .link (by decide +kernel) Page369.sums3699 <| .nil 3700,
    by decide +kernel⟩

noncomputable def list373 : List Wide := [Page373.cells3730,Page373.cells3731,Page373.cells3732,Page373.cells3733,Page373.cells3734,Page373.cells3735,Page373.cells3736,Page373.cells3737,Page373.cells3738,Page373.cells3739]

noncomputable def total373 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 22241698054)),(.ofNat (nat_lit 22241730067)),true⟩,⟨(.ofNat (nat_lit 57341254553)),(.ofNat (nat_lit 57341286564)),true⟩,⟨(.ofNat (nat_lit 206805667591668)),(.ofNat (nat_lit 206805667623681)),true⟩,⟨(.ofNat (nat_lit 72664897869653)),(.ofNat (nat_lit 72664897901667)),true⟩,⟨(.ofNat (nat_lit 16593849274115)),(.ofNat (nat_lit 16593849306128)),true⟩,⟨(.ofNat (nat_lit 26728562448630)),(.ofNat (nat_lit 26728562480643)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1618132199992481)),(.ofNat (nat_lit 1618132200906631)),true⟩,⟨(.ofNat (nat_lit 582033411668294)),(.ofNat (nat_lit 582033412094526)),true⟩,⟨(.ofNat (nat_lit 133337184237855)),(.ofNat (nat_lit 133337184373332)),true⟩,⟨(.ofNat (nat_lit 215524558939753)),(.ofNat (nat_lit 215524559131467)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 33947960)),(.ofNat (nat_lit 33979970)),true⟩,⟨(.ofNat (nat_lit 81856560)),(.ofNat (nat_lit 81888570)),true⟩,⟨(.ofNat (nat_lit 103446954305)),(.ofNat (nat_lit 103446986315)),true⟩,⟨(.ofNat (nat_lit 41849320201)),(.ofNat (nat_lit 41849352211)),true⟩,⟨(.ofNat (nat_lit 11793663186)),(.ofNat (nat_lit 11793695196)),true⟩,⟨(.ofNat (nat_lit 17654729004)),(.ofNat (nat_lit 17654761014)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 967608861142)),(.ofNat (nat_lit 967608893623)),true⟩,⟨(.ofNat (nat_lit 375444661116)),(.ofNat (nat_lit 375444693314)),true⟩,⟨(.ofNat (nat_lit 103003255711)),(.ofNat (nat_lit 103003287774)),true⟩,⟨(.ofNat (nat_lit 150464295326)),(.ofNat (nat_lit 150464327414)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 324005677095513168620)),(.ofNat (nat_lit 324005677095513171341)),true⟩⟩

theorem page373 : Span 3730 3740 list373 total373 :=
  ⟨.link (by decide +kernel) Page373.sums3730 <|
    .link (by decide +kernel) Page373.sums3731 <|
    .link (by decide +kernel) Page373.sums3732 <|
    .link (by decide +kernel) Page373.sums3733 <|
    .link (by decide +kernel) Page373.sums3734 <|
    .link (by decide +kernel) Page373.sums3735 <|
    .link (by decide +kernel) Page373.sums3736 <|
    .link (by decide +kernel) Page373.sums3737 <|
    .link (by decide +kernel) Page373.sums3738 <|
    .link (by decide +kernel) Page373.sums3739 <| .nil 3740,
    by decide +kernel⟩

noncomputable def list377 : List Wide := [Page377.cells3770,Page377.cells3771,Page377.cells3772,Page377.cells3773,Page377.cells3774,Page377.cells3775,Page377.cells3776,Page377.cells3777,Page377.cells3778,Page377.cells3779]

noncomputable def total377 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 20935916466)),(.ofNat (nat_lit 20935948479)),true⟩,⟨(.ofNat (nat_lit 56180797591)),(.ofNat (nat_lit 56180829604)),true⟩,⟨(.ofNat (nat_lit 307807882994546)),(.ofNat (nat_lit 307807883026558)),true⟩,⟨(.ofNat (nat_lit 111305297229147)),(.ofNat (nat_lit 111305297261158)),true⟩,⟨(.ofNat (nat_lit 24810680320469)),(.ofNat (nat_lit 24810680352481)),true⟩,⟨(.ofNat (nat_lit 42315340629103)),(.ofNat (nat_lit 42315340661114)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3361937688979456)),(.ofNat (nat_lit 3361937691179345)),true⟩,⟨(.ofNat (nat_lit 1217181971483867)),(.ofNat (nat_lit 1217181972415504)),true⟩,⟨(.ofNat (nat_lit 270751674052113)),(.ofNat (nat_lit 270751674306611)),true⟩,⟨(.ofNat (nat_lit 455345176564910)),(.ofNat (nat_lit 455345176951918)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 624854034)),(.ofNat (nat_lit 624886044)),true⟩,⟨(.ofNat (nat_lit 1510922822)),(.ofNat (nat_lit 1510954833)),true⟩,⟨(.ofNat (nat_lit 2410053005295)),(.ofNat (nat_lit 2410053037305)),true⟩,⟨(.ofNat (nat_lit 1067330079697)),(.ofNat (nat_lit 1067330111707)),true⟩,⟨(.ofNat (nat_lit 274753315196)),(.ofNat (nat_lit 274753347207)),true⟩,⟨(.ofNat (nat_lit 457959850148)),(.ofNat (nat_lit 457959882158)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 24740546815897)),(.ofNat (nat_lit 24740546862113)),true⟩,⟨(.ofNat (nat_lit 10461865313911)),(.ofNat (nat_lit 10461865352098)),true⟩,⟨(.ofNat (nat_lit 2634525498104)),(.ofNat (nat_lit 2634525531683)),true⟩,⟨(.ofNat (nat_lit 4267948161605)),(.ofNat (nat_lit 4267948196166)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 210885392208199087725)),(.ofNat (nat_lit 210885392208199090446)),true⟩⟩

theorem page377 : Span 3770 3780 list377 total377 :=
  ⟨.link (by decide +kernel) Page377.sums3770 <|
    .link (by decide +kernel) Page377.sums3771 <|
    .link (by decide +kernel) Page377.sums3772 <|
    .link (by decide +kernel) Page377.sums3773 <|
    .link (by decide +kernel) Page377.sums3774 <|
    .link (by decide +kernel) Page377.sums3775 <|
    .link (by decide +kernel) Page377.sums3776 <|
    .link (by decide +kernel) Page377.sums3777 <|
    .link (by decide +kernel) Page377.sums3778 <|
    .link (by decide +kernel) Page377.sums3779 <| .nil 3780,
    by decide +kernel⟩

noncomputable def list381 : List Wide := [Page381.cells3810,Page381.cells3811,Page381.cells3812,Page381.cells3813,Page381.cells3814,Page381.cells3815,Page381.cells3816,Page381.cells3817,Page381.cells3818,Page381.cells3819]

noncomputable def total381 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10282782015)),(.ofNat (nat_lit 10282814028)),true⟩,⟨(.ofNat (nat_lit 27601270495)),(.ofNat (nat_lit 27601302507)),true⟩,⟨(.ofNat (nat_lit 113682174937010)),(.ofNat (nat_lit 113682174969021)),true⟩,⟨(.ofNat (nat_lit 41740973118386)),(.ofNat (nat_lit 41740973150402)),true⟩,⟨(.ofNat (nat_lit 9031047953706)),(.ofNat (nat_lit 9031047985716)),true⟩,⟨(.ofNat (nat_lit 16141675293040)),(.ofNat (nat_lit 16141675325051)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1182939658852794)),(.ofNat (nat_lit 1182939659635924)),true⟩,⟨(.ofNat (nat_lit 433742910992745)),(.ofNat (nat_lit 433742911341973)),true⟩,⟨(.ofNat (nat_lit 94582518127212)),(.ofNat (nat_lit 94582518237253)),true⟩,⟨(.ofNat (nat_lit 164344432927693)),(.ofNat (nat_lit 164344433086183)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 18944523)),(.ofNat (nat_lit 18976533)),true⟩,⟨(.ofNat (nat_lit 46121767)),(.ofNat (nat_lit 46153777)),true⟩,⟨(.ofNat (nat_lit 46843952593)),(.ofNat (nat_lit 46843984603)),true⟩,⟨(.ofNat (nat_lit 22216477048)),(.ofNat (nat_lit 22216509058)),true⟩,⟨(.ofNat (nat_lit 4625949851)),(.ofNat (nat_lit 4625981861)),true⟩,⟨(.ofNat (nat_lit 9887277933)),(.ofNat (nat_lit 9887309943)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 449247375568)),(.ofNat (nat_lit 449247407848)),true⟩,⟨(.ofNat (nat_lit 202797511762)),(.ofNat (nat_lit 202797543897)),true⟩,⟨(.ofNat (nat_lit 41089767907)),(.ofNat (nat_lit 41089799943)),true⟩,⟨(.ofNat (nat_lit 85501458588)),(.ofNat (nat_lit 85501490652)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 140517880734072573671)),(.ofNat (nat_lit 140517880734072576391)),true⟩⟩

theorem page381 : Span 3810 3820 list381 total381 :=
  ⟨.link (by decide +kernel) Page381.sums3810 <|
    .link (by decide +kernel) Page381.sums3811 <|
    .link (by decide +kernel) Page381.sums3812 <|
    .link (by decide +kernel) Page381.sums3813 <|
    .link (by decide +kernel) Page381.sums3814 <|
    .link (by decide +kernel) Page381.sums3815 <|
    .link (by decide +kernel) Page381.sums3816 <|
    .link (by decide +kernel) Page381.sums3817 <|
    .link (by decide +kernel) Page381.sums3818 <|
    .link (by decide +kernel) Page381.sums3819 <| .nil 3820,
    by decide +kernel⟩

noncomputable def list385 : List Wide := [Page385.cells3850,Page385.cells3851,Page385.cells3852,Page385.cells3853,Page385.cells3854,Page385.cells3855,Page385.cells3856,Page385.cells3857,Page385.cells3858,Page385.cells3859]

noncomputable def total385 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 9587516068)),(.ofNat (nat_lit 9587548079)),true⟩,⟨(.ofNat (nat_lit 25832440181)),(.ofNat (nat_lit 25832472194)),true⟩,⟨(.ofNat (nat_lit 120856091615931)),(.ofNat (nat_lit 120856091647942)),true⟩,⟨(.ofNat (nat_lit 44211557559031)),(.ofNat (nat_lit 44211557591041)),true⟩,⟨(.ofNat (nat_lit 9578609786815)),(.ofNat (nat_lit 9578609818825)),true⟩,⟨(.ofNat (nat_lit 16926172768095)),(.ofNat (nat_lit 16926172800106)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1266031077156778)),(.ofNat (nat_lit 1266031078000732)),true⟩,⟨(.ofNat (nat_lit 462647348442244)),(.ofNat (nat_lit 462647348815237)),true⟩,⟨(.ofNat (nat_lit 100908258832350)),(.ofNat (nat_lit 100908258948078)),true⟩,⟨(.ofNat (nat_lit 174010596347502)),(.ofNat (nat_lit 174010596514561)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 20663558)),(.ofNat (nat_lit 20695568)),true⟩,⟨(.ofNat (nat_lit 51769297)),(.ofNat (nat_lit 51801308)),true⟩,⟨(.ofNat (nat_lit 85652550357)),(.ofNat (nat_lit 85652582367)),true⟩,⟨(.ofNat (nat_lit 38764335620)),(.ofNat (nat_lit 38764367630)),true⟩,⟨(.ofNat (nat_lit 8087533729)),(.ofNat (nat_lit 8087565739)),true⟩,⟨(.ofNat (nat_lit 16026788299)),(.ofNat (nat_lit 16026820309)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 839321759571)),(.ofNat (nat_lit 839321792109)),true⟩,⟨(.ofNat (nat_lit 362956479826)),(.ofNat (nat_lit 362956512066)),true⟩,⟨(.ofNat (nat_lit 73522968021)),(.ofNat (nat_lit 73523000078)),true⟩,⟨(.ofNat (nat_lit 142590144413)),(.ofNat (nat_lit 142590176513)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 126824141115101322723)),(.ofNat (nat_lit 126824141115101325444)),true⟩⟩

theorem page385 : Span 3850 3860 list385 total385 :=
  ⟨.link (by decide +kernel) Page385.sums3850 <|
    .link (by decide +kernel) Page385.sums3851 <|
    .link (by decide +kernel) Page385.sums3852 <|
    .link (by decide +kernel) Page385.sums3853 <|
    .link (by decide +kernel) Page385.sums3854 <|
    .link (by decide +kernel) Page385.sums3855 <|
    .link (by decide +kernel) Page385.sums3856 <|
    .link (by decide +kernel) Page385.sums3857 <|
    .link (by decide +kernel) Page385.sums3858 <|
    .link (by decide +kernel) Page385.sums3859 <| .nil 3860,
    by decide +kernel⟩

noncomputable def list389 : List Wide := [Page389.cells3890,Page389.cells3891,Page389.cells3892,Page389.cells3893,Page389.cells3894,Page389.cells3895,Page389.cells3896,Page389.cells3897,Page389.cells3898,Page389.cells3899]

noncomputable def total389 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17315877265)),(.ofNat (nat_lit 17315909276)),true⟩,⟨(.ofNat (nat_lit 47758667839)),(.ofNat (nat_lit 47758699850)),true⟩,⟨(.ofNat (nat_lit 515385997730973)),(.ofNat (nat_lit 515385997762985)),true⟩,⟨(.ofNat (nat_lit 185815684160158)),(.ofNat (nat_lit 185815684192169)),true⟩,⟨(.ofNat (nat_lit 40097913001355)),(.ofNat (nat_lit 40097913033365)),true⟩,⟨(.ofNat (nat_lit 69772778820030)),(.ofNat (nat_lit 69772778852042)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6848413964034374)),(.ofNat (nat_lit 6848413969134603)),true⟩,⟨(.ofNat (nat_lit 2458121392722530)),(.ofNat (nat_lit 2458121394763207)),true⟩,⟨(.ofNat (nat_lit 532155995618977)),(.ofNat (nat_lit 532155996126209)),true⟩,⟨(.ofNat (nat_lit 907456519816098)),(.ofNat (nat_lit 907456520619754)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2082476459)),(.ofNat (nat_lit 2082508469)),true⟩,⟨(.ofNat (nat_lit 5039284144)),(.ofNat (nat_lit 5039316155)),true⟩,⟨(.ofNat (nat_lit 12722286626576)),(.ofNat (nat_lit 12722286658589)),true⟩,⟨(.ofNat (nat_lit 5623971241424)),(.ofNat (nat_lit 5623971273435)),true⟩,⟨(.ofNat (nat_lit 1160716567278)),(.ofNat (nat_lit 1160716599288)),true⟩,⟨(.ofNat (nat_lit 2189028380189)),(.ofNat (nat_lit 2189028412200)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 142278630624021)),(.ofNat (nat_lit 142278630773817)),true⟩,⟨(.ofNat (nat_lit 60075418396668)),(.ofNat (nat_lit 60075418478678)),true⟩,⟨(.ofNat (nat_lit 11921188961552)),(.ofNat (nat_lit 11921189003350)),true⟩,⟨(.ofNat (nat_lit 22188132861107)),(.ofNat (nat_lit 22188132911356)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 120924222875901688589)),(.ofNat (nat_lit 120924222875901691309)),true⟩⟩

theorem page389 : Span 3890 3900 list389 total389 :=
  ⟨.link (by decide +kernel) Page389.sums3890 <|
    .link (by decide +kernel) Page389.sums3891 <|
    .link (by decide +kernel) Page389.sums3892 <|
    .link (by decide +kernel) Page389.sums3893 <|
    .link (by decide +kernel) Page389.sums3894 <|
    .link (by decide +kernel) Page389.sums3895 <|
    .link (by decide +kernel) Page389.sums3896 <|
    .link (by decide +kernel) Page389.sums3897 <|
    .link (by decide +kernel) Page389.sums3898 <|
    .link (by decide +kernel) Page389.sums3899 <| .nil 3900,
    by decide +kernel⟩

noncomputable def list393 : List Wide := [Page393.cells3930,Page393.cells3931,Page393.cells3932,Page393.cells3933,Page393.cells3934,Page393.cells3935,Page393.cells3936,Page393.cells3937,Page393.cells3938,Page393.cells3939]

noncomputable def total393 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11239731382)),(.ofNat (nat_lit 11239763394)),true⟩,⟨(.ofNat (nat_lit 30768655400)),(.ofNat (nat_lit 30768687410)),true⟩,⟨(.ofNat (nat_lit 233446805270860)),(.ofNat (nat_lit 233446805302872)),true⟩,⟨(.ofNat (nat_lit 84416135536932)),(.ofNat (nat_lit 84416135568945)),true⟩,⟨(.ofNat (nat_lit 18152672268108)),(.ofNat (nat_lit 18152672300118)),true⟩,⟨(.ofNat (nat_lit 31918304249411)),(.ofNat (nat_lit 31918304281422)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 2788327713707537)),(.ofNat (nat_lit 2788327715680802)),true⟩,⟨(.ofNat (nat_lit 1006655337334436)),(.ofNat (nat_lit 1006655338154443)),true⟩,⟨(.ofNat (nat_lit 217835371142171)),(.ofNat (nat_lit 217835371363161)),true⟩,⟨(.ofNat (nat_lit 374404343010014)),(.ofNat (nat_lit 374404343348844)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 891970719)),(.ofNat (nat_lit 892002730)),true⟩,⟨(.ofNat (nat_lit 2155449884)),(.ofNat (nat_lit 2155481894)),true⟩,⟨(.ofNat (nat_lit 3754050308853)),(.ofNat (nat_lit 3754050340865)),true⟩,⟨(.ofNat (nat_lit 1632954142697)),(.ofNat (nat_lit 1632954174708)),true⟩,⟨(.ofNat (nat_lit 327015952294)),(.ofNat (nat_lit 327015984305)),true⟩,⟨(.ofNat (nat_lit 660643007715)),(.ofNat (nat_lit 660643039726)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 39509182366450)),(.ofNat (nat_lit 39509182437173)),true⟩,⟨(.ofNat (nat_lit 16314919263811)),(.ofNat (nat_lit 16314919311687)),true⟩,⟨(.ofNat (nat_lit 3117744261866)),(.ofNat (nat_lit 3117744296861)),true⟩,⟨(.ofNat (nat_lit 6219353019060)),(.ofNat (nat_lit 6219353057022)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 109359403166739543698)),(.ofNat (nat_lit 109359403166739546418)),true⟩⟩

theorem page393 : Span 3930 3940 list393 total393 :=
  ⟨.link (by decide +kernel) Page393.sums3930 <|
    .link (by decide +kernel) Page393.sums3931 <|
    .link (by decide +kernel) Page393.sums3932 <|
    .link (by decide +kernel) Page393.sums3933 <|
    .link (by decide +kernel) Page393.sums3934 <|
    .link (by decide +kernel) Page393.sums3935 <|
    .link (by decide +kernel) Page393.sums3936 <|
    .link (by decide +kernel) Page393.sums3937 <|
    .link (by decide +kernel) Page393.sums3938 <|
    .link (by decide +kernel) Page393.sums3939 <| .nil 3940,
    by decide +kernel⟩

noncomputable def list397 : List Wide := [Page397.cells3970,Page397.cells3971,Page397.cells3972,Page397.cells3973,Page397.cells3974,Page397.cells3975,Page397.cells3976,Page397.cells3977,Page397.cells3978,Page397.cells3979]

noncomputable def total397 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8527833406)),(.ofNat (nat_lit 8527865416)),true⟩,⟨(.ofNat (nat_lit 23263689527)),(.ofNat (nat_lit 23263721538)),true⟩,⟨(.ofNat (nat_lit 150618062562707)),(.ofNat (nat_lit 150618062594718)),true⟩,⟨(.ofNat (nat_lit 54435469817582)),(.ofNat (nat_lit 54435469849592)),true⟩,⟨(.ofNat (nat_lit 11688738973079)),(.ofNat (nat_lit 11688739005090)),true⟩,⟨(.ofNat (nat_lit 20544175304671)),(.ofNat (nat_lit 20544175336682)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1691350673970476)),(.ofNat (nat_lit 1691350675144232)),true⟩,⟨(.ofNat (nat_lit 611771340327832)),(.ofNat (nat_lit 611771340828827)),true⟩,⟨(.ofNat (nat_lit 132373586294049)),(.ofNat (nat_lit 132373586439433)),true⟩,⟨(.ofNat (nat_lit 227663314257203)),(.ofNat (nat_lit 227663314472600)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 499959814)),(.ofNat (nat_lit 499991824)),true⟩,⟨(.ofNat (nat_lit 1204041236)),(.ofNat (nat_lit 1204073246)),true⟩,⟨(.ofNat (nat_lit 1442567089365)),(.ofNat (nat_lit 1442567121375)),true⟩,⟨(.ofNat (nat_lit 602446665696)),(.ofNat (nat_lit 602446697706)),true⟩,⟨(.ofNat (nat_lit 120774805761)),(.ofNat (nat_lit 120774837771)),true⟩,⟨(.ofNat (nat_lit 237517389824)),(.ofNat (nat_lit 237517421834)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 13788964770887)),(.ofNat (nat_lit 13788964815347)),true⟩,⟨(.ofNat (nat_lit 5451338479889)),(.ofNat (nat_lit 5451338516745)),true⟩,⟨(.ofNat (nat_lit 1033830107605)),(.ofNat (nat_lit 1033830140512)),true⟩,⟨(.ofNat (nat_lit 2006075275231)),(.ofNat (nat_lit 2006075308977)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 91266955701058381567)),(.ofNat (nat_lit 91266955701058384289)),true⟩⟩

theorem page397 : Span 3970 3980 list397 total397 :=
  ⟨.link (by decide +kernel) Page397.sums3970 <|
    .link (by decide +kernel) Page397.sums3971 <|
    .link (by decide +kernel) Page397.sums3972 <|
    .link (by decide +kernel) Page397.sums3973 <|
    .link (by decide +kernel) Page397.sums3974 <|
    .link (by decide +kernel) Page397.sums3975 <|
    .link (by decide +kernel) Page397.sums3976 <|
    .link (by decide +kernel) Page397.sums3977 <|
    .link (by decide +kernel) Page397.sums3978 <|
    .link (by decide +kernel) Page397.sums3979 <| .nil 3980,
    by decide +kernel⟩

noncomputable def list401 : List Wide := [Page401.cells4010,Page401.cells4011,Page401.cells4012,Page401.cells4013,Page401.cells4014,Page401.cells4015,Page401.cells4016,Page401.cells4017,Page401.cells4018,Page401.cells4019]

noncomputable def total401 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11492674620)),(.ofNat (nat_lit 11492706630)),true⟩,⟨(.ofNat (nat_lit 31810381360)),(.ofNat (nat_lit 31810413371)),true⟩,⟨(.ofNat (nat_lit 348806525775153)),(.ofNat (nat_lit 348806525807166)),true⟩,⟨(.ofNat (nat_lit 125169926545955)),(.ofNat (nat_lit 125169926577968)),true⟩,⟨(.ofNat (nat_lit 26834285899489)),(.ofNat (nat_lit 26834285931501)),true⟩,⟨(.ofNat (nat_lit 46722873437059)),(.ofNat (nat_lit 46722873469069)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4613527688156766)),(.ofNat (nat_lit 4613527691633568)),true⟩,⟨(.ofNat (nat_lit 1650925645158261)),(.ofNat (nat_lit 1650925646551377)),true⟩,⟨(.ofNat (nat_lit 355749958462316)),(.ofNat (nat_lit 355749958815082)),true⟩,⟨(.ofNat (nat_lit 607245261036901)),(.ofNat (nat_lit 607245261589911)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1613526459)),(.ofNat (nat_lit 1613558470)),true⟩,⟨(.ofNat (nat_lit 3901462654)),(.ofNat (nat_lit 3901494664)),true⟩,⟨(.ofNat (nat_lit 9704265173912)),(.ofNat (nat_lit 9704265205922)),true⟩,⟨(.ofNat (nat_lit 3945836172415)),(.ofNat (nat_lit 3945836204426)),true⟩,⟨(.ofNat (nat_lit 769212596306)),(.ofNat (nat_lit 769212628316)),true⟩,⟨(.ofNat (nat_lit 1452204829176)),(.ofNat (nat_lit 1452204861186)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 107512204466584)),(.ofNat (nat_lit 107512204613215)),true⟩,⟨(.ofNat (nat_lit 41460908229980)),(.ofNat (nat_lit 41460908305559)),true⟩,⟨(.ofNat (nat_lit 7604541764681)),(.ofNat (nat_lit 7604541804449)),true⟩,⟨(.ofNat (nat_lit 14309200232696)),(.ofNat (nat_lit 14309200279326)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 89388951472109617205)),(.ofNat (nat_lit 89388951472109619926)),true⟩⟩

theorem page401 : Span 4010 4020 list401 total401 :=
  ⟨.link (by decide +kernel) Page401.sums4010 <|
    .link (by decide +kernel) Page401.sums4011 <|
    .link (by decide +kernel) Page401.sums4012 <|
    .link (by decide +kernel) Page401.sums4013 <|
    .link (by decide +kernel) Page401.sums4014 <|
    .link (by decide +kernel) Page401.sums4015 <|
    .link (by decide +kernel) Page401.sums4016 <|
    .link (by decide +kernel) Page401.sums4017 <|
    .link (by decide +kernel) Page401.sums4018 <|
    .link (by decide +kernel) Page401.sums4019 <| .nil 4020,
    by decide +kernel⟩

noncomputable def list405 : List Wide := [Page405.cells4050,Page405.cells4051,Page405.cells4052,Page405.cells4053,Page405.cells4054,Page405.cells4055,Page405.cells4056,Page405.cells4057,Page405.cells4058,Page405.cells4059]

noncomputable def total405 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11476550722)),(.ofNat (nat_lit 11476582732)),true⟩,⟨(.ofNat (nat_lit 31819687596)),(.ofNat (nat_lit 31819719606)),true⟩,⟨(.ofNat (nat_lit 372479340978480)),(.ofNat (nat_lit 372479341010491)),true⟩,⟨(.ofNat (nat_lit 133679124251049)),(.ofNat (nat_lit 133679124283060)),true⟩,⟨(.ofNat (nat_lit 28644354571442)),(.ofNat (nat_lit 28644354603453)),true⟩,⟨(.ofNat (nat_lit 49777997040469)),(.ofNat (nat_lit 49777997072479)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4851059631972227)),(.ofNat (nat_lit 4851059635607834)),true⟩,⟨(.ofNat (nat_lit 1736262055820832)),(.ofNat (nat_lit 1736262057279099)),true⟩,⟨(.ofNat (nat_lit 374056275854092)),(.ofNat (nat_lit 374056276222591)),true⟩,⟨(.ofNat (nat_lit 637845657829997)),(.ofNat (nat_lit 637845658407681)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 1911699166)),(.ofNat (nat_lit 1911731176)),true⟩,⟨(.ofNat (nat_lit 4631271187)),(.ofNat (nat_lit 4631303198)),true⟩,⟨(.ofNat (nat_lit 11592449619815)),(.ofNat (nat_lit 11592449651826)),true⟩,⟨(.ofNat (nat_lit 4619808838552)),(.ofNat (nat_lit 4619808870562)),true⟩,⟨(.ofNat (nat_lit 897199682935)),(.ofNat (nat_lit 897199714945)),true⟩,⟨(.ofNat (nat_lit 1641947792484)),(.ofNat (nat_lit 1641947824495)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 123395672811719)),(.ofNat (nat_lit 123395672971753)),true⟩,⟨(.ofNat (nat_lit 46710336369098)),(.ofNat (nat_lit 46710336448856)),true⟩,⟨(.ofNat (nat_lit 8498097867324)),(.ofNat (nat_lit 8498097907722)),true⟩,⟨(.ofNat (nat_lit 15588692032424)),(.ofNat (nat_lit 15588692079897)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 80379360131741624251)),(.ofNat (nat_lit 80379360131741626971)),true⟩⟩

theorem page405 : Span 4050 4060 list405 total405 :=
  ⟨.link (by decide +kernel) Page405.sums4050 <|
    .link (by decide +kernel) Page405.sums4051 <|
    .link (by decide +kernel) Page405.sums4052 <|
    .link (by decide +kernel) Page405.sums4053 <|
    .link (by decide +kernel) Page405.sums4054 <|
    .link (by decide +kernel) Page405.sums4055 <|
    .link (by decide +kernel) Page405.sums4056 <|
    .link (by decide +kernel) Page405.sums4057 <|
    .link (by decide +kernel) Page405.sums4058 <|
    .link (by decide +kernel) Page405.sums4059 <| .nil 4060,
    by decide +kernel⟩

noncomputable def list409 : List Wide := [Page409.cells4090,Page409.cells4091,Page409.cells4092,Page409.cells4093,Page409.cells4094,Page409.cells4095,Page409.cells4096,Page409.cells4097,Page409.cells4098,Page409.cells4099]

noncomputable def total409 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11951679475)),(.ofNat (nat_lit 11951711485)),true⟩,⟨(.ofNat (nat_lit 33320968499)),(.ofNat (nat_lit 33321000509)),true⟩,⟨(.ofNat (nat_lit 424781753272351)),(.ofNat (nat_lit 424781753304363)),true⟩,⟨(.ofNat (nat_lit 150858457991177)),(.ofNat (nat_lit 150858458023187)),true⟩,⟨(.ofNat (nat_lit 32738937673806)),(.ofNat (nat_lit 32738937705816)),true⟩,⟨(.ofNat (nat_lit 56187570443838)),(.ofNat (nat_lit 56187570475849)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5697149480552255)),(.ofNat (nat_lit 5697149484857875)),true⟩,⟨(.ofNat (nat_lit 2025325020828559)),(.ofNat (nat_lit 2025325022538374)),true⟩,⟨(.ofNat (nat_lit 439995682071066)),(.ofNat (nat_lit 439995682500686)),true⟩,⟨(.ofNat (nat_lit 744357518852477)),(.ofNat (nat_lit 744357519527053)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3935465020)),(.ofNat (nat_lit 3935497033)),true⟩,⟨(.ofNat (nat_lit 9482369623)),(.ofNat (nat_lit 9482401633)),true⟩,⟨(.ofNat (nat_lit 18262093030211)),(.ofNat (nat_lit 18262093062223)),true⟩,⟨(.ofNat (nat_lit 6726059592575)),(.ofNat (nat_lit 6726059624586)),true⟩,⟨(.ofNat (nat_lit 1530718003749)),(.ofNat (nat_lit 1530718035759)),true⟩,⟨(.ofNat (nat_lit 2620177025708)),(.ofNat (nat_lit 2620177057718)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 191344700211613)),(.ofNat (nat_lit 191344700470728)),true⟩,⟨(.ofNat (nat_lit 65845905781724)),(.ofNat (nat_lit 65845905889122)),true⟩,⟨(.ofNat (nat_lit 14265882139818)),(.ofNat (nat_lit 14265882187797)),true⟩,⟨(.ofNat (nat_lit 23955135701516)),(.ofNat (nat_lit 23955135760221)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 83850420430987064288)),(.ofNat (nat_lit 83850420430987067008)),true⟩⟩

theorem page409 : Span 4090 4100 list409 total409 :=
  ⟨.link (by decide +kernel) Page409.sums4090 <|
    .link (by decide +kernel) Page409.sums4091 <|
    .link (by decide +kernel) Page409.sums4092 <|
    .link (by decide +kernel) Page409.sums4093 <|
    .link (by decide +kernel) Page409.sums4094 <|
    .link (by decide +kernel) Page409.sums4095 <|
    .link (by decide +kernel) Page409.sums4096 <|
    .link (by decide +kernel) Page409.sums4097 <|
    .link (by decide +kernel) Page409.sums4098 <|
    .link (by decide +kernel) Page409.sums4099 <| .nil 4100,
    by decide +kernel⟩

noncomputable def list413 : List Wide := [Page413.cells4130,Page413.cells4131,Page413.cells4132,Page413.cells4133,Page413.cells4134,Page413.cells4135,Page413.cells4136,Page413.cells4137,Page413.cells4138,Page413.cells4139]

noncomputable def total413 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10657412477)),(.ofNat (nat_lit 10657444487)),true⟩,⟨(.ofNat (nat_lit 29576680678)),(.ofNat (nat_lit 29576712688)),true⟩,⟨(.ofNat (nat_lit 325392101048444)),(.ofNat (nat_lit 325392101080455)),true⟩,⟨(.ofNat (nat_lit 115554746969857)),(.ofNat (nat_lit 115554747001868)),true⟩,⟨(.ofNat (nat_lit 25132095451006)),(.ofNat (nat_lit 25132095483017)),true⟩,⟨(.ofNat (nat_lit 43004045205128)),(.ofNat (nat_lit 43004045237139)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4102730722497334)),(.ofNat (nat_lit 4102730725495890)),true⟩,⟨(.ofNat (nat_lit 1461127386743181)),(.ofNat (nat_lit 1461127387953098)),true⟩,⟨(.ofNat (nat_lit 318216438076485)),(.ofNat (nat_lit 318216438390328)),true⟩,⟨(.ofNat (nat_lit 537571749621725)),(.ofNat (nat_lit 537571750107061)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3203853436)),(.ofNat (nat_lit 3203885446)),true⟩,⟨(.ofNat (nat_lit 7716750127)),(.ofNat (nat_lit 7716782139)),true⟩,⟨(.ofNat (nat_lit 12894558025181)),(.ofNat (nat_lit 12894558057191)),true⟩,⟨(.ofNat (nat_lit 4584663108358)),(.ofNat (nat_lit 4584663140368)),true⟩,⟨(.ofNat (nat_lit 1076720708938)),(.ofNat (nat_lit 1076720740948)),true⟩,⟨(.ofNat (nat_lit 1743278196962)),(.ofNat (nat_lit 1743278228973)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 128137226547500)),(.ofNat (nat_lit 128137226724066)),true⟩,⟨(.ofNat (nat_lit 42546402525588)),(.ofNat (nat_lit 42546402603571)),true⟩,⟨(.ofNat (nat_lit 9477573510815)),(.ofNat (nat_lit 9477573552789)),true⟩,⟨(.ofNat (nat_lit 15023466946746)),(.ofNat (nat_lit 15023466994430)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 77148944156939339070)),(.ofNat (nat_lit 77148944156939341791)),true⟩⟩

theorem page413 : Span 4130 4140 list413 total413 :=
  ⟨.link (by decide +kernel) Page413.sums4130 <|
    .link (by decide +kernel) Page413.sums4131 <|
    .link (by decide +kernel) Page413.sums4132 <|
    .link (by decide +kernel) Page413.sums4133 <|
    .link (by decide +kernel) Page413.sums4134 <|
    .link (by decide +kernel) Page413.sums4135 <|
    .link (by decide +kernel) Page413.sums4136 <|
    .link (by decide +kernel) Page413.sums4137 <|
    .link (by decide +kernel) Page413.sums4138 <|
    .link (by decide +kernel) Page413.sums4139 <| .nil 4140,
    by decide +kernel⟩

noncomputable def list417 : List Wide := [Page417.cells4170,Page417.cells4171,Page417.cells4172,Page417.cells4173,Page417.cells4174,Page417.cells4175,Page417.cells4176,Page417.cells4177,Page417.cells4178,Page417.cells4179]

noncomputable def total417 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11797944196)),(.ofNat (nat_lit 11797976206)),true⟩,⟨(.ofNat (nat_lit 33090882163)),(.ofNat (nat_lit 33090914173)),true⟩,⟨(.ofNat (nat_lit 580657354510971)),(.ofNat (nat_lit 580657354542983)),true⟩,⟨(.ofNat (nat_lit 204714179327116)),(.ofNat (nat_lit 204714179359126)),true⟩,⟨(.ofNat (nat_lit 44382650313446)),(.ofNat (nat_lit 44382650345456)),true⟩,⟨(.ofNat (nat_lit 75374555145477)),(.ofNat (nat_lit 75374555177488)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 8603471563389624)),(.ofNat (nat_lit 8603471570288998)),true⟩,⟨(.ofNat (nat_lit 3037007984055151)),(.ofNat (nat_lit 3037007986724944)),true⟩,⟨(.ofNat (nat_lit 657875706791578)),(.ofNat (nat_lit 657875707439899)),true⟩,⟨(.ofNat (nat_lit 1106201253537690)),(.ofNat (nat_lit 1106201254565816)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3507507438)),(.ofNat (nat_lit 3507539449)),true⟩,⟨(.ofNat (nat_lit 8446420717)),(.ofNat (nat_lit 8446452728)),true⟩,⟨(.ofNat (nat_lit 24251759841624)),(.ofNat (nat_lit 24251759873635)),true⟩,⟨(.ofNat (nat_lit 8238430688684)),(.ofNat (nat_lit 8238430720694)),true⟩,⟨(.ofNat (nat_lit 1919168793230)),(.ofNat (nat_lit 1919168825242)),true⟩,⟨(.ofNat (nat_lit 2922042218448)),(.ofNat (nat_lit 2922042250459)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 280155737687487)),(.ofNat (nat_lit 280155738087388)),true⟩,⟨(.ofNat (nat_lit 88865174402303)),(.ofNat (nat_lit 88865174546655)),true⟩,⟨(.ofNat (nat_lit 19463247755899)),(.ofNat (nat_lit 19463247811717)),true⟩,⟨(.ofNat (nat_lit 29227461960912)),(.ofNat (nat_lit 29227462028524)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 75073801924926298236)),(.ofNat (nat_lit 75073801924926300956)),true⟩⟩

theorem page417 : Span 4170 4180 list417 total417 :=
  ⟨.link (by decide +kernel) Page417.sums4170 <|
    .link (by decide +kernel) Page417.sums4171 <|
    .link (by decide +kernel) Page417.sums4172 <|
    .link (by decide +kernel) Page417.sums4173 <|
    .link (by decide +kernel) Page417.sums4174 <|
    .link (by decide +kernel) Page417.sums4175 <|
    .link (by decide +kernel) Page417.sums4176 <|
    .link (by decide +kernel) Page417.sums4177 <|
    .link (by decide +kernel) Page417.sums4178 <|
    .link (by decide +kernel) Page417.sums4179 <| .nil 4180,
    by decide +kernel⟩

noncomputable def list421 : List Wide := [Page421.cells4210,Page421.cells4211,Page421.cells4212,Page421.cells4213,Page421.cells4214,Page421.cells4215,Page421.cells4216,Page421.cells4217,Page421.cells4218,Page421.cells4219]

noncomputable def total421 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 11567306444)),(.ofNat (nat_lit 11567338454)),true⟩,⟨(.ofNat (nat_lit 32275535094)),(.ofNat (nat_lit 32275567106)),true⟩,⟨(.ofNat (nat_lit 433840448866606)),(.ofNat (nat_lit 433840448898617)),true⟩,⟨(.ofNat (nat_lit 153169047721109)),(.ofNat (nat_lit 153169047753120)),true⟩,⟨(.ofNat (nat_lit 33368735421851)),(.ofNat (nat_lit 33368735453861)),true⟩,⟨(.ofNat (nat_lit 56535272442026)),(.ofNat (nat_lit 56535272474036)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 5750533234291390)),(.ofNat (nat_lit 5750533238616706)),true⟩,⟨(.ofNat (nat_lit 2037182168408583)),(.ofNat (nat_lit 2037182170122238)),true⟩,⟨(.ofNat (nat_lit 443502083362929)),(.ofNat (nat_lit 443502083794521)),true⟩,⟨(.ofNat (nat_lit 744789399616396)),(.ofNat (nat_lit 744789400290036)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3468810224)),(.ofNat (nat_lit 3468842235)),true⟩,⟨(.ofNat (nat_lit 8357902097)),(.ofNat (nat_lit 8357934107)),true⟩,⟨(.ofNat (nat_lit 18139163122603)),(.ofNat (nat_lit 18139163154614)),true⟩,⟨(.ofNat (nat_lit 5937372351405)),(.ofNat (nat_lit 5937372383418)),true⟩,⟨(.ofNat (nat_lit 1462288980976)),(.ofNat (nat_lit 1462289012987)),true⟩,⟨(.ofNat (nat_lit 2106789590933)),(.ofNat (nat_lit 2106789622946)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 188170885291059)),(.ofNat (nat_lit 188170885547108)),true⟩,⟨(.ofNat (nat_lit 57402079807519)),(.ofNat (nat_lit 57402079904658)),true⟩,⟨(.ofNat (nat_lit 13291500018082)),(.ofNat (nat_lit 13291500064618)),true⟩,⟨(.ofNat (nat_lit 18794583322991)),(.ofNat (nat_lit 18794583375397)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74635539175201503140)),(.ofNat (nat_lit 74635539175201505860)),true⟩⟩

theorem page421 : Span 4210 4220 list421 total421 :=
  ⟨.link (by decide +kernel) Page421.sums4210 <|
    .link (by decide +kernel) Page421.sums4211 <|
    .link (by decide +kernel) Page421.sums4212 <|
    .link (by decide +kernel) Page421.sums4213 <|
    .link (by decide +kernel) Page421.sums4214 <|
    .link (by decide +kernel) Page421.sums4215 <|
    .link (by decide +kernel) Page421.sums4216 <|
    .link (by decide +kernel) Page421.sums4217 <|
    .link (by decide +kernel) Page421.sums4218 <|
    .link (by decide +kernel) Page421.sums4219 <| .nil 4220,
    by decide +kernel⟩

noncomputable def list425 : List Wide := [Page425.cells4250,Page425.cells4251,Page425.cells4252,Page425.cells4253,Page425.cells4254,Page425.cells4255,Page425.cells4256,Page425.cells4257,Page425.cells4258,Page425.cells4259]

noncomputable def total425 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 8591051983)),(.ofNat (nat_lit 8591083994)),true⟩,⟨(.ofNat (nat_lit 23865876584)),(.ofNat (nat_lit 23865908595)),true⟩,⟨(.ofNat (nat_lit 270255598710910)),(.ofNat (nat_lit 270255598742921)),true⟩,⟨(.ofNat (nat_lit 95438357077392)),(.ofNat (nat_lit 95438357109403)),true⟩,⟨(.ofNat (nat_lit 20788003061822)),(.ofNat (nat_lit 20788003093833)),true⟩,⟨(.ofNat (nat_lit 35204796589638)),(.ofNat (nat_lit 35204796621648)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 3340969592445408)),(.ofNat (nat_lit 3340969594885093)),true⟩,⟨(.ofNat (nat_lit 1186099809549123)),(.ofNat (nat_lit 1186099810535837)),true⟩,⟨(.ofNat (nat_lit 258531159125155)),(.ofNat (nat_lit 258531159386039)),true⟩,⟨(.ofNat (nat_lit 434200151971864)),(.ofNat (nat_lit 434200152370091)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2115080491)),(.ofNat (nat_lit 2115112501)),true⟩,⟨(.ofNat (nat_lit 5090285200)),(.ofNat (nat_lit 5090317210)),true⟩,⟨(.ofNat (nat_lit 9389920194954)),(.ofNat (nat_lit 9389920226966)),true⟩,⟨(.ofNat (nat_lit 2982648127931)),(.ofNat (nat_lit 2982648159942)),true⟩,⟨(.ofNat (nat_lit 732708638899)),(.ofNat (nat_lit 732708670909)),true⟩,⟨(.ofNat (nat_lit 1026250924285)),(.ofNat (nat_lit 1026250956295)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 91562517937651)),(.ofNat (nat_lit 91562518072956)),true⟩,⟨(.ofNat (nat_lit 27142328953750)),(.ofNat (nat_lit 27142329014799)),true⟩,⟨(.ofNat (nat_lit 6234352391853)),(.ofNat (nat_lit 6234352430223)),true⟩,⟨(.ofNat (nat_lit 8582722912299)),(.ofNat (nat_lit 8582722953017)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 62918860696629872849)),(.ofNat (nat_lit 62918860696629875570)),true⟩⟩

theorem page425 : Span 4250 4260 list425 total425 :=
  ⟨.link (by decide +kernel) Page425.sums4250 <|
    .link (by decide +kernel) Page425.sums4251 <|
    .link (by decide +kernel) Page425.sums4252 <|
    .link (by decide +kernel) Page425.sums4253 <|
    .link (by decide +kernel) Page425.sums4254 <|
    .link (by decide +kernel) Page425.sums4255 <|
    .link (by decide +kernel) Page425.sums4256 <|
    .link (by decide +kernel) Page425.sums4257 <|
    .link (by decide +kernel) Page425.sums4258 <|
    .link (by decide +kernel) Page425.sums4259 <| .nil 4260,
    by decide +kernel⟩

noncomputable def list429 : List Wide := [Page429.cells4290,Page429.cells4291,Page429.cells4292,Page429.cells4293,Page429.cells4294,Page429.cells4295,Page429.cells4296,Page429.cells4297,Page429.cells4298,Page429.cells4299]

noncomputable def total429 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 14156703432)),(.ofNat (nat_lit 14156735442)),true⟩,⟨(.ofNat (nat_lit 39912052551)),(.ofNat (nat_lit 39912084562)),true⟩,⟨(.ofNat (nat_lit 765547418911388)),(.ofNat (nat_lit 765547418943400)),true⟩,⟨(.ofNat (nat_lit 269372330015630)),(.ofNat (nat_lit 269372330047640)),true⟩,⟨(.ofNat (nat_lit 58442603613533)),(.ofNat (nat_lit 58442603645544)),true⟩,⟨(.ofNat (nat_lit 98713319874939)),(.ofNat (nat_lit 98713319906949)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11239377009906426)),(.ofNat (nat_lit 11239377018901086)),true⟩,⟨(.ofNat (nat_lit 3961443732166414)),(.ofNat (nat_lit 3961443735635825)),true⟩,⟨(.ofNat (nat_lit 858171131980106)),(.ofNat (nat_lit 858171132815533)),true⟩,⟨(.ofNat (nat_lit 1438642138867456)),(.ofNat (nat_lit 1438642140194080)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 3731961363)),(.ofNat (nat_lit 3731993374)),true⟩,⟨(.ofNat (nat_lit 9003405650)),(.ofNat (nat_lit 9003437660)),true⟩,⟨(.ofNat (nat_lit 31431801293012)),(.ofNat (nat_lit 31431801325023)),true⟩,⟨(.ofNat (nat_lit 9792692783156)),(.ofNat (nat_lit 9792692815167)),true⟩,⟨(.ofNat (nat_lit 2348950054844)),(.ofNat (nat_lit 2348950086854)),true⟩,⟨(.ofNat (nat_lit 3173941008182)),(.ofNat (nat_lit 3173941040194)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 357303257479129)),(.ofNat (nat_lit 357303257980645)),true⟩,⟨(.ofNat (nat_lit 103567812924182)),(.ofNat (nat_lit 103567813086204)),true⟩,⟨(.ofNat (nat_lit 23086979408378)),(.ofNat (nat_lit 23086979468102)),true⟩,⟨(.ofNat (nat_lit 30913074461575)),(.ofNat (nat_lit 30913074530544)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 74987003265217197997)),(.ofNat (nat_lit 74987003265217200718)),true⟩⟩

theorem page429 : Span 4290 4300 list429 total429 :=
  ⟨.link (by decide +kernel) Page429.sums4290 <|
    .link (by decide +kernel) Page429.sums4291 <|
    .link (by decide +kernel) Page429.sums4292 <|
    .link (by decide +kernel) Page429.sums4293 <|
    .link (by decide +kernel) Page429.sums4294 <|
    .link (by decide +kernel) Page429.sums4295 <|
    .link (by decide +kernel) Page429.sums4296 <|
    .link (by decide +kernel) Page429.sums4297 <|
    .link (by decide +kernel) Page429.sums4298 <|
    .link (by decide +kernel) Page429.sums4299 <| .nil 4300,
    by decide +kernel⟩

noncomputable def list433 : List Wide := [Page433.cells4330,Page433.cells4331,Page433.cells4332,Page433.cells4333,Page433.cells4334,Page433.cells4335,Page433.cells4336,Page433.cells4337,Page433.cells4338,Page433.cells4339]

noncomputable def total433 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 10683810975)),(.ofNat (nat_lit 10683842985)),true⟩,⟨(.ofNat (nat_lit 29950281691)),(.ofNat (nat_lit 29950313702)),true⟩,⟨(.ofNat (nat_lit 485107870050007)),(.ofNat (nat_lit 485107870082018)),true⟩,⟨(.ofNat (nat_lit 171132253021664)),(.ofNat (nat_lit 171132253053674)),true⟩,⟨(.ofNat (nat_lit 37182033726424)),(.ofNat (nat_lit 37182033758435)),true⟩,⟨(.ofNat (nat_lit 62804768050234)),(.ofNat (nat_lit 62804768082244)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 6470507772528017)),(.ofNat (nat_lit 6470507777476067)),true⟩,⟨(.ofNat (nat_lit 2289030626029803)),(.ofNat (nat_lit 2289030627977136)),true⟩,⟨(.ofNat (nat_lit 497078342482926)),(.ofNat (nat_lit 497078342967855)),true⟩,⟨(.ofNat (nat_lit 833535812525724)),(.ofNat (nat_lit 833535813284477)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 2719839985)),(.ofNat (nat_lit 2719871995)),true⟩,⟨(.ofNat (nat_lit 6573285105)),(.ofNat (nat_lit 6573317117)),true⟩,⟨(.ofNat (nat_lit 20202209861803)),(.ofNat (nat_lit 20202209893816)),true⟩,⟨(.ofNat (nat_lit 6222270316289)),(.ofNat (nat_lit 6222270348301)),true⟩,⟨(.ofNat (nat_lit 1487665996412)),(.ofNat (nat_lit 1487666028425)),true⟩,⟨(.ofNat (nat_lit 1966123557120)),(.ofNat (nat_lit 1966123589131)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 209274390410455)),(.ofNat (nat_lit 209274390697686)),true⟩,⟨(.ofNat (nat_lit 60147403138660)),(.ofNat (nat_lit 60147403240524)),true⟩,⟨(.ofNat (nat_lit 13349641451217)),(.ofNat (nat_lit 13349641497958)),true⟩,⟨(.ofNat (nat_lit 17555384703809)),(.ofNat (nat_lit 17555384755159)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 62906627183992121681)),(.ofNat (nat_lit 62906627183992124401)),true⟩⟩

theorem page433 : Span 4330 4340 list433 total433 :=
  ⟨.link (by decide +kernel) Page433.sums4330 <|
    .link (by decide +kernel) Page433.sums4331 <|
    .link (by decide +kernel) Page433.sums4332 <|
    .link (by decide +kernel) Page433.sums4333 <|
    .link (by decide +kernel) Page433.sums4334 <|
    .link (by decide +kernel) Page433.sums4335 <|
    .link (by decide +kernel) Page433.sums4336 <|
    .link (by decide +kernel) Page433.sums4337 <|
    .link (by decide +kernel) Page433.sums4338 <|
    .link (by decide +kernel) Page433.sums4339 <| .nil 4340,
    by decide +kernel⟩

noncomputable def list437 : List Wide := [Page437.cells4370,Page437.cells4371,Page437.cells4372,Page437.cells4373,Page437.cells4374,Page437.cells4375,Page437.cells4376,Page437.cells4377,Page437.cells4378,Page437.cells4379]

noncomputable def total437 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3799463205)),(.ofNat (nat_lit 3799495216)),true⟩,⟨(.ofNat (nat_lit 10904354520)),(.ofNat (nat_lit 10904386531)),true⟩,⟨(.ofNat (nat_lit 90075873868411)),(.ofNat (nat_lit 90075873900422)),true⟩,⟨(.ofNat (nat_lit 33143528291316)),(.ofNat (nat_lit 33143528323329)),true⟩,⟨(.ofNat (nat_lit 7042061357910)),(.ofNat (nat_lit 7042061389922)),true⟩,⟨(.ofNat (nat_lit 12825815446841)),(.ofNat (nat_lit 12825815478851)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1048520547659325)),(.ofNat (nat_lit 1048520548376741)),true⟩,⟨(.ofNat (nat_lit 384530410305616)),(.ofNat (nat_lit 384530410621677)),true⟩,⟨(.ofNat (nat_lit 82605280672032)),(.ofNat (nat_lit 82605280772519)),true⟩,⟨(.ofNat (nat_lit 145860154289147)),(.ofNat (nat_lit 145860154433812)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 7696316)),(.ofNat (nat_lit 7728326)),true⟩,⟨(.ofNat (nat_lit 20081775)),(.ofNat (nat_lit 20113785)),true⟩,⟨(.ofNat (nat_lit 78806956629)),(.ofNat (nat_lit 78806988639)),true⟩,⟨(.ofNat (nat_lit 41284528946)),(.ofNat (nat_lit 41284560956)),true⟩,⟨(.ofNat (nat_lit 7108735202)),(.ofNat (nat_lit 7108767212)),true⟩,⟨(.ofNat (nat_lit 19047257482)),(.ofNat (nat_lit 19047289492)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 982256037373)),(.ofNat (nat_lit 982256070062)),true⟩,⟨(.ofNat (nat_lit 495252924962)),(.ofNat (nat_lit 495252957321)),true⟩,⟨(.ofNat (nat_lit 83213022984)),(.ofNat (nat_lit 83213055053)),true⟩,⟨(.ofNat (nat_lit 219894554337)),(.ofNat (nat_lit 219894586503)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 195992894698760126257)),(.ofNat (nat_lit 195992894698760128977)),true⟩⟩

theorem page437 : Span 4370 4380 list437 total437 :=
  ⟨.link (by decide +kernel) Page437.sums4370 <|
    .link (by decide +kernel) Page437.sums4371 <|
    .link (by decide +kernel) Page437.sums4372 <|
    .link (by decide +kernel) Page437.sums4373 <|
    .link (by decide +kernel) Page437.sums4374 <|
    .link (by decide +kernel) Page437.sums4375 <|
    .link (by decide +kernel) Page437.sums4376 <|
    .link (by decide +kernel) Page437.sums4377 <|
    .link (by decide +kernel) Page437.sums4378 <|
    .link (by decide +kernel) Page437.sums4379 <| .nil 4380,
    by decide +kernel⟩

noncomputable def list441 : List Wide := [Page441.cells4410,Page441.cells4411,Page441.cells4412,Page441.cells4413,Page441.cells4414,Page441.cells4415,Page441.cells4416,Page441.cells4417,Page441.cells4418,Page441.cells4419]

noncomputable def total441 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2918664364)),(.ofNat (nat_lit 2918696374)),true⟩,⟨(.ofNat (nat_lit 8433743304)),(.ofNat (nat_lit 8433775315)),true⟩,⟨(.ofNat (nat_lit 85375663115085)),(.ofNat (nat_lit 85375663147096)),true⟩,⟨(.ofNat (nat_lit 31029844696395)),(.ofNat (nat_lit 31029844728407)),true⟩,⟨(.ofNat (nat_lit 6746829294081)),(.ofNat (nat_lit 6746829326094)),true⟩,⟨(.ofNat (nat_lit 11877057618228)),(.ofNat (nat_lit 11877057650239)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1037522404883311)),(.ofNat (nat_lit 1037522405607880)),true⟩,⟨(.ofNat (nat_lit 376472718345035)),(.ofNat (nat_lit 376472718660104)),true⟩,⟨(.ofNat (nat_lit 82210812408660)),(.ofNat (nat_lit 82210812509173)),true⟩,⟨(.ofNat (nat_lit 141491875906014)),(.ofNat (nat_lit 141491876049355)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 12929508)),(.ofNat (nat_lit 12961518)),true⟩,⟨(.ofNat (nat_lit 33766355)),(.ofNat (nat_lit 33798365)),true⟩,⟨(.ofNat (nat_lit 149939851333)),(.ofNat (nat_lit 149939883343)),true⟩,⟨(.ofNat (nat_lit 71943644521)),(.ofNat (nat_lit 71943676532)),true⟩,⟨(.ofNat (nat_lit 15892989879)),(.ofNat (nat_lit 15893021889)),true⟩,⟨(.ofNat (nat_lit 32251055939)),(.ofNat (nat_lit 32251087949)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1865866741880)),(.ofNat (nat_lit 1865866775153)),true⟩,⟨(.ofNat (nat_lit 860145173524)),(.ofNat (nat_lit 860145206131)),true⟩,⟨(.ofNat (nat_lit 187041233707)),(.ofNat (nat_lit 187041265848)),true⟩,⟨(.ofNat (nat_lit 370424548952)),(.ofNat (nat_lit 370424581221)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 140934122180353207347)),(.ofNat (nat_lit 140934122180353210067)),true⟩⟩

theorem page441 : Span 4410 4420 list441 total441 :=
  ⟨.link (by decide +kernel) Page441.sums4410 <|
    .link (by decide +kernel) Page441.sums4411 <|
    .link (by decide +kernel) Page441.sums4412 <|
    .link (by decide +kernel) Page441.sums4413 <|
    .link (by decide +kernel) Page441.sums4414 <|
    .link (by decide +kernel) Page441.sums4415 <|
    .link (by decide +kernel) Page441.sums4416 <|
    .link (by decide +kernel) Page441.sums4417 <|
    .link (by decide +kernel) Page441.sums4418 <|
    .link (by decide +kernel) Page441.sums4419 <| .nil 4420,
    by decide +kernel⟩

noncomputable def list445 : List Wide := [Page445.cells4450,Page445.cells4451,Page445.cells4452,Page445.cells4453,Page445.cells4454,Page445.cells4455,Page445.cells4456,Page445.cells4457,Page445.cells4458,Page445.cells4459]

noncomputable def total445 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3245241069)),(.ofNat (nat_lit 3245273082)),true⟩,⟨(.ofNat (nat_lit 9317182986)),(.ofNat (nat_lit 9317214997)),true⟩,⟨(.ofNat (nat_lit 86520133149114)),(.ofNat (nat_lit 86520133181126)),true⟩,⟨(.ofNat (nat_lit 31442324915938)),(.ofNat (nat_lit 31442324947952)),true⟩,⟨(.ofNat (nat_lit 6807732481421)),(.ofNat (nat_lit 6807732513433)),true⟩,⟨(.ofNat (nat_lit 11978931807481)),(.ofNat (nat_lit 11978931839495)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1002156565271418)),(.ofNat (nat_lit 1002156565956292)),true⟩,⟨(.ofNat (nat_lit 364405854204159)),(.ofNat (nat_lit 364405854505655)),true⟩,⟨(.ofNat (nat_lit 79333356395973)),(.ofNat (nat_lit 79333356493508)),true⟩,⟨(.ofNat (nat_lit 136767839014542)),(.ofNat (nat_lit 136767839152849)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 6289925)),(.ofNat (nat_lit 6321935)),true⟩,⟨(.ofNat (nat_lit 16366588)),(.ofNat (nat_lit 16398598)),true⟩,⟨(.ofNat (nat_lit 63501585631)),(.ofNat (nat_lit 63501617641)),true⟩,⟨(.ofNat (nat_lit 32272594622)),(.ofNat (nat_lit 32272626632)),true⟩,⟨(.ofNat (nat_lit 6073359665)),(.ofNat (nat_lit 6073391675)),true⟩,⟨(.ofNat (nat_lit 14609705151)),(.ofNat (nat_lit 14609737161)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 786760782665)),(.ofNat (nat_lit 786760815209)),true⟩,⟨(.ofNat (nat_lit 385106803302)),(.ofNat (nat_lit 385106835579)),true⟩,⟨(.ofNat (nat_lit 70630053418)),(.ofNat (nat_lit 70630085477)),true⟩,⟨(.ofNat (nat_lit 167655564229)),(.ofNat (nat_lit 167655596356)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 182753601118654924848)),(.ofNat (nat_lit 182753601118654927569)),true⟩⟩

theorem page445 : Span 4450 4460 list445 total445 :=
  ⟨.link (by decide +kernel) Page445.sums4450 <|
    .link (by decide +kernel) Page445.sums4451 <|
    .link (by decide +kernel) Page445.sums4452 <|
    .link (by decide +kernel) Page445.sums4453 <|
    .link (by decide +kernel) Page445.sums4454 <|
    .link (by decide +kernel) Page445.sums4455 <|
    .link (by decide +kernel) Page445.sums4456 <|
    .link (by decide +kernel) Page445.sums4457 <|
    .link (by decide +kernel) Page445.sums4458 <|
    .link (by decide +kernel) Page445.sums4459 <| .nil 4460,
    by decide +kernel⟩

noncomputable def list449 : List Wide := [Page449.cells4490,Page449.cells4491,Page449.cells4492,Page449.cells4493,Page449.cells4494,Page449.cells4495,Page449.cells4496,Page449.cells4497,Page449.cells4498,Page449.cells4499]

noncomputable def total449 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2954506824)),(.ofNat (nat_lit 2954538837)),true⟩,⟨(.ofNat (nat_lit 8672946190)),(.ofNat (nat_lit 8672978201)),true⟩,⟨(.ofNat (nat_lit 120822784813118)),(.ofNat (nat_lit 120822784845132)),true⟩,⟨(.ofNat (nat_lit 43960242437304)),(.ofNat (nat_lit 43960242469315)),true⟩,⟨(.ofNat (nat_lit 9358328525842)),(.ofNat (nat_lit 9358328557852)),true⟩,⟨(.ofNat (nat_lit 16723005499713)),(.ofNat (nat_lit 16723005531724)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1578184283319820)),(.ofNat (nat_lit 1578184284462538)),true⟩,⟨(.ofNat (nat_lit 571233164598013)),(.ofNat (nat_lit 571233165076272)),true⟩,⟨(.ofNat (nat_lit 122697486711277)),(.ofNat (nat_lit 122697486849100)),true⟩,⟨(.ofNat (nat_lit 213174150411911)),(.ofNat (nat_lit 213174150617284)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 35559391)),(.ofNat (nat_lit 35591402)),true⟩,⟨(.ofNat (nat_lit 92280480)),(.ofNat (nat_lit 92312490)),true⟩,⟨(.ofNat (nat_lit 363902543026)),(.ofNat (nat_lit 363902575036)),true⟩,⟨(.ofNat (nat_lit 180573776165)),(.ofNat (nat_lit 180573808175)),true⟩,⟨(.ofNat (nat_lit 32644539202)),(.ofNat (nat_lit 32644571213)),true⟩,⟨(.ofNat (nat_lit 78110423476)),(.ofNat (nat_lit 78110455486)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 4423710079068)),(.ofNat (nat_lit 4423710114110)),true⟩,⟨(.ofNat (nat_lit 2109999715472)),(.ofNat (nat_lit 2109999748948)),true⟩,⟨(.ofNat (nat_lit 369864284139)),(.ofNat (nat_lit 369864316408)),true⟩,⟨(.ofNat (nat_lit 874747149547)),(.ofNat (nat_lit 874747182166)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 137101973251409546111)),(.ofNat (nat_lit 137101973251409548832)),true⟩⟩

theorem page449 : Span 4490 4500 list449 total449 :=
  ⟨.link (by decide +kernel) Page449.sums4490 <|
    .link (by decide +kernel) Page449.sums4491 <|
    .link (by decide +kernel) Page449.sums4492 <|
    .link (by decide +kernel) Page449.sums4493 <|
    .link (by decide +kernel) Page449.sums4494 <|
    .link (by decide +kernel) Page449.sums4495 <|
    .link (by decide +kernel) Page449.sums4496 <|
    .link (by decide +kernel) Page449.sums4497 <|
    .link (by decide +kernel) Page449.sums4498 <|
    .link (by decide +kernel) Page449.sums4499 <| .nil 4500,
    by decide +kernel⟩

noncomputable def list453 : List Wide := [Page453.cells4530,Page453.cells4531,Page453.cells4532,Page453.cells4533,Page453.cells4534,Page453.cells4535,Page453.cells4536,Page453.cells4537,Page453.cells4538,Page453.cells4539]

noncomputable def total453 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2695598766)),(.ofNat (nat_lit 2695630779)),true⟩,⟨(.ofNat (nat_lit 7748788267)),(.ofNat (nat_lit 7748820278)),true⟩,⟨(.ofNat (nat_lit 71769039767021)),(.ofNat (nat_lit 71769039799033)),true⟩,⟨(.ofNat (nat_lit 25814982083423)),(.ofNat (nat_lit 25814982115435)),true⟩,⟨(.ofNat (nat_lit 5678174726182)),(.ofNat (nat_lit 5678174758194)),true⟩,⟨(.ofNat (nat_lit 9840448340948)),(.ofNat (nat_lit 9840448372960)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 832369657144182)),(.ofNat (nat_lit 832369657718065)),true⟩,⟨(.ofNat (nat_lit 300465113833177)),(.ofNat (nat_lit 300465114088017)),true⟩,⟨(.ofNat (nat_lit 66217703976488)),(.ofNat (nat_lit 66217704063063)),true⟩,⟨(.ofNat (nat_lit 112836813573375)),(.ofNat (nat_lit 112836813693383)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8315708)),(.ofNat (nat_lit 8347718)),true⟩,⟨(.ofNat (nat_lit 21575437)),(.ofNat (nat_lit 21607447)),true⟩,⟨(.ofNat (nat_lit 41475131373)),(.ofNat (nat_lit 41475163383)),true⟩,⟨(.ofNat (nat_lit 19586246491)),(.ofNat (nat_lit 19586278501)),true⟩,⟨(.ofNat (nat_lit 4512596950)),(.ofNat (nat_lit 4512628960)),true⟩,⟨(.ofNat (nat_lit 9353991745)),(.ofNat (nat_lit 9354023755)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 442552392909)),(.ofNat (nat_lit 442552425173)),true⟩,⟨(.ofNat (nat_lit 199978222757)),(.ofNat (nat_lit 199978254884)),true⟩,⟨(.ofNat (nat_lit 45285455835)),(.ofNat (nat_lit 45285487871)),true⟩,⟨(.ofNat (nat_lit 91245525609)),(.ofNat (nat_lit 91245557674)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 177196600361255830112)),(.ofNat (nat_lit 177196600361255832833)),true⟩⟩

theorem page453 : Span 4530 4540 list453 total453 :=
  ⟨.link (by decide +kernel) Page453.sums4530 <|
    .link (by decide +kernel) Page453.sums4531 <|
    .link (by decide +kernel) Page453.sums4532 <|
    .link (by decide +kernel) Page453.sums4533 <|
    .link (by decide +kernel) Page453.sums4534 <|
    .link (by decide +kernel) Page453.sums4535 <|
    .link (by decide +kernel) Page453.sums4536 <|
    .link (by decide +kernel) Page453.sums4537 <|
    .link (by decide +kernel) Page453.sums4538 <|
    .link (by decide +kernel) Page453.sums4539 <| .nil 4540,
    by decide +kernel⟩

noncomputable def list457 : List Wide := [Page457.cells4570,Page457.cells4571,Page457.cells4572,Page457.cells4573,Page457.cells4574,Page457.cells4575,Page457.cells4576,Page457.cells4577,Page457.cells4578,Page457.cells4579]

noncomputable def total457 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3101483931)),(.ofNat (nat_lit 3101515945)),true⟩,⟨(.ofNat (nat_lit 8849237198)),(.ofNat (nat_lit 8849269208)),true⟩,⟨(.ofNat (nat_lit 75274252037078)),(.ofNat (nat_lit 75274252069092)),true⟩,⟨(.ofNat (nat_lit 26980651874218)),(.ofNat (nat_lit 26980651906230)),true⟩,⟨(.ofNat (nat_lit 5986665000326)),(.ofNat (nat_lit 5986665032337)),true⟩,⟨(.ofNat (nat_lit 10206037710571)),(.ofNat (nat_lit 10206037742583)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 817102379930712)),(.ofNat (nat_lit 817102380473276)),true⟩,⟨(.ofNat (nat_lit 294879627012765)),(.ofNat (nat_lit 294879627257676)),true⟩,⟨(.ofNat (nat_lit 65476702611932)),(.ofNat (nat_lit 65476702696788)),true⟩,⟨(.ofNat (nat_lit 110370608074344)),(.ofNat (nat_lit 110370608190746)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 167854)),(.ofNat (nat_lit 199864)),true⟩,⟨(.ofNat (nat_lit 493591)),(.ofNat (nat_lit 525601)),true⟩,⟨(.ofNat (nat_lit 3977156845)),(.ofNat (nat_lit 3977188855)),true⟩,⟨(.ofNat (nat_lit 1835660860)),(.ofNat (nat_lit 1835692870)),true⟩,⟨(.ofNat (nat_lit 438772720)),(.ofNat (nat_lit 438804730)),true⟩,⟨(.ofNat (nat_lit 835701696)),(.ofNat (nat_lit 835733706)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 49245851816)),(.ofNat (nat_lit 49245883857)),true⟩,⟨(.ofNat (nat_lit 21921888251)),(.ofNat (nat_lit 21921920275)),true⟩,⟨(.ofNat (nat_lit 5160048048)),(.ofNat (nat_lit 5160080061)),true⟩,⟨(.ofNat (nat_lit 9630512878)),(.ofNat (nat_lit 9630544893)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 199760794842628846967)),(.ofNat (nat_lit 199760794842628849688)),true⟩⟩

theorem page457 : Span 4570 4580 list457 total457 :=
  ⟨.link (by decide +kernel) Page457.sums4570 <|
    .link (by decide +kernel) Page457.sums4571 <|
    .link (by decide +kernel) Page457.sums4572 <|
    .link (by decide +kernel) Page457.sums4573 <|
    .link (by decide +kernel) Page457.sums4574 <|
    .link (by decide +kernel) Page457.sums4575 <|
    .link (by decide +kernel) Page457.sums4576 <|
    .link (by decide +kernel) Page457.sums4577 <|
    .link (by decide +kernel) Page457.sums4578 <|
    .link (by decide +kernel) Page457.sums4579 <| .nil 4580,
    by decide +kernel⟩

noncomputable def list461 : List Wide := [Page461.cells4610,Page461.cells4611,Page461.cells4612,Page461.cells4613,Page461.cells4614,Page461.cells4615,Page461.cells4616,Page461.cells4617,Page461.cells4618,Page461.cells4619]

noncomputable def total461 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2701929418)),(.ofNat (nat_lit 2701961428)),true⟩,⟨(.ofNat (nat_lit 7919765664)),(.ofNat (nat_lit 7919797674)),true⟩,⟨(.ofNat (nat_lit 128468351939769)),(.ofNat (nat_lit 128468351971779)),true⟩,⟨(.ofNat (nat_lit 46146523854365)),(.ofNat (nat_lit 46146523886375)),true⟩,⟨(.ofNat (nat_lit 10034761516518)),(.ofNat (nat_lit 10034761548529)),true⟩,⟨(.ofNat (nat_lit 17361563929979)),(.ofNat (nat_lit 17361563961991)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1726385003801613)),(.ofNat (nat_lit 1726385005074317)),true⟩,⟨(.ofNat (nat_lit 619035421875680)),(.ofNat (nat_lit 619035422400512)),true⟩,⟨(.ofNat (nat_lit 134794825659609)),(.ofNat (nat_lit 134794825808930)),true⟩,⟨(.ofNat (nat_lit 229234301968239)),(.ofNat (nat_lit 229234302190433)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 61965294)),(.ofNat (nat_lit 61997304)),true⟩,⟨(.ofNat (nat_lit 160990223)),(.ofNat (nat_lit 161022233)),true⟩,⟨(.ofNat (nat_lit 781953729820)),(.ofNat (nat_lit 781953761830)),true⟩,⟨(.ofNat (nat_lit 363533191013)),(.ofNat (nat_lit 363533223023)),true⟩,⟨(.ofNat (nat_lit 77432058447)),(.ofNat (nat_lit 77432090459)),true⟩,⟨(.ofNat (nat_lit 152998501366)),(.ofNat (nat_lit 152998533376)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 9713618542853)),(.ofNat (nat_lit 9713618581706)),true⟩,⟨(.ofNat (nat_lit 4340260781054)),(.ofNat (nat_lit 4340260816172)),true⟩,⟨(.ofNat (nat_lit 901852143337)),(.ofNat (nat_lit 901852175990)),true⟩,⟨(.ofNat (nat_lit 1751348448675)),(.ofNat (nat_lit 1751348481935)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 136400381299454634310)),(.ofNat (nat_lit 136400381299454637030)),true⟩⟩

theorem page461 : Span 4610 4620 list461 total461 :=
  ⟨.link (by decide +kernel) Page461.sums4610 <|
    .link (by decide +kernel) Page461.sums4611 <|
    .link (by decide +kernel) Page461.sums4612 <|
    .link (by decide +kernel) Page461.sums4613 <|
    .link (by decide +kernel) Page461.sums4614 <|
    .link (by decide +kernel) Page461.sums4615 <|
    .link (by decide +kernel) Page461.sums4616 <|
    .link (by decide +kernel) Page461.sums4617 <|
    .link (by decide +kernel) Page461.sums4618 <|
    .link (by decide +kernel) Page461.sums4619 <| .nil 4620,
    by decide +kernel⟩

noncomputable def list465 : List Wide := [Page465.cells4650,Page465.cells4651,Page465.cells4652,Page465.cells4653,Page465.cells4654,Page465.cells4655,Page465.cells4656,Page465.cells4657,Page465.cells4658,Page465.cells4659]

noncomputable def total465 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 3172402231)),(.ofNat (nat_lit 3172434244)),true⟩,⟨(.ofNat (nat_lit 9178584555)),(.ofNat (nat_lit 9178616565)),true⟩,⟨(.ofNat (nat_lit 101588225786245)),(.ofNat (nat_lit 101588225818256)),true⟩,⟨(.ofNat (nat_lit 36441713707243)),(.ofNat (nat_lit 36441713739256)),true⟩,⟨(.ofNat (nat_lit 8083222919565)),(.ofNat (nat_lit 8083222951576)),true⟩,⟨(.ofNat (nat_lit 13763592334374)),(.ofNat (nat_lit 13763592366385)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1210529167759013)),(.ofNat (nat_lit 1210529168587928)),true⟩,⟨(.ofNat (nat_lit 435384405238008)),(.ofNat (nat_lit 435384405595374)),true⟩,⟨(.ofNat (nat_lit 96420198728572)),(.ofNat (nat_lit 96420198840232)),true⟩,⟨(.ofNat (nat_lit 162187855614268)),(.ofNat (nat_lit 162187855773815)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 10998064)),(.ofNat (nat_lit 11030074)),true⟩,⟨(.ofNat (nat_lit 28557666)),(.ofNat (nat_lit 28589676)),true⟩,⟨(.ofNat (nat_lit 78404282230)),(.ofNat (nat_lit 78404314242)),true⟩,⟨(.ofNat (nat_lit 34426931416)),(.ofNat (nat_lit 34426963426)),true⟩,⟨(.ofNat (nat_lit 8976546701)),(.ofNat (nat_lit 8976578711)),true⟩,⟨(.ofNat (nat_lit 15224788435)),(.ofNat (nat_lit 15224820445)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 867299870133)),(.ofNat (nat_lit 867299902655)),true⟩,⟨(.ofNat (nat_lit 365585369847)),(.ofNat (nat_lit 365585402078)),true⟩,⟨(.ofNat (nat_lit 93471534873)),(.ofNat (nat_lit 93471566939)),true⟩,⟨(.ofNat (nat_lit 154579979222)),(.ofNat (nat_lit 154580011326)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 174365622534555932738)),(.ofNat (nat_lit 174365622534555935458)),true⟩⟩

theorem page465 : Span 4650 4660 list465 total465 :=
  ⟨.link (by decide +kernel) Page465.sums4650 <|
    .link (by decide +kernel) Page465.sums4651 <|
    .link (by decide +kernel) Page465.sums4652 <|
    .link (by decide +kernel) Page465.sums4653 <|
    .link (by decide +kernel) Page465.sums4654 <|
    .link (by decide +kernel) Page465.sums4655 <|
    .link (by decide +kernel) Page465.sums4656 <|
    .link (by decide +kernel) Page465.sums4657 <|
    .link (by decide +kernel) Page465.sums4658 <|
    .link (by decide +kernel) Page465.sums4659 <| .nil 4660,
    by decide +kernel⟩

noncomputable def list469 : List Wide := [Page469.cells4690,Page469.cells4691,Page469.cells4692,Page469.cells4693,Page469.cells4694,Page469.cells4695,Page469.cells4696,Page469.cells4697,Page469.cells4698,Page469.cells4699]

noncomputable def total469 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 4066000084)),(.ofNat (nat_lit 4066032095)),true⟩,⟨(.ofNat (nat_lit 11425969988)),(.ofNat (nat_lit 11426002000)),true⟩,⟨(.ofNat (nat_lit 106457703004785)),(.ofNat (nat_lit 106457703036801)),true⟩,⟨(.ofNat (nat_lit 37318430799678)),(.ofNat (nat_lit 37318430831693)),true⟩,⟨(.ofNat (nat_lit 8422408820472)),(.ofNat (nat_lit 8422408852483)),true⟩,⟨(.ofNat (nat_lit 13659052330488)),(.ofNat (nat_lit 13659052362501)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1016216900608182)),(.ofNat (nat_lit 1016216901231008)),true⟩,⟨(.ofNat (nat_lit 362719110124850)),(.ofNat (nat_lit 362719110408957)),true⟩,⟨(.ofNat (nat_lit 81901596206287)),(.ofNat (nat_lit 81901596302598)),true⟩,⟨(.ofNat (nat_lit 133357590342515)),(.ofNat (nat_lit 133357590474732)),true⟩⟩⟩,
   ⟨⟨⟨(.negSucc (nat_lit 10944)),(.ofNat (nat_lit 21065)),true⟩,⟨(.negSucc (nat_lit 2449)),(.ofNat (nat_lit 29560)),true⟩,⟨(.ofNat (nat_lit 124067211)),(.ofNat (nat_lit 124099221)),true⟩,⟨(.ofNat (nat_lit 49743594)),(.ofNat (nat_lit 49775604)),true⟩,⟨(.ofNat (nat_lit 13982223)),(.ofNat (nat_lit 14014233)),true⟩,⟨(.ofNat (nat_lit 20697031)),(.ofNat (nat_lit 20729041)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1520966068)),(.ofNat (nat_lit 1520998079)),true⟩,⟨(.ofNat (nat_lit 593142637)),(.ofNat (nat_lit 593174647)),true⟩,⟨(.ofNat (nat_lit 163693907)),(.ofNat (nat_lit 163725917)),true⟩,⟨(.ofNat (nat_lit 239036901)),(.ofNat (nat_lit 239068912)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 236098162400393492729)),(.ofNat (nat_lit 236098162400393495451)),true⟩⟩

theorem page469 : Span 4690 4700 list469 total469 :=
  ⟨.link (by decide +kernel) Page469.sums4690 <|
    .link (by decide +kernel) Page469.sums4691 <|
    .link (by decide +kernel) Page469.sums4692 <|
    .link (by decide +kernel) Page469.sums4693 <|
    .link (by decide +kernel) Page469.sums4694 <|
    .link (by decide +kernel) Page469.sums4695 <|
    .link (by decide +kernel) Page469.sums4696 <|
    .link (by decide +kernel) Page469.sums4697 <|
    .link (by decide +kernel) Page469.sums4698 <|
    .link (by decide +kernel) Page469.sums4699 <| .nil 4700,
    by decide +kernel⟩

noncomputable def list473 : List Wide := [Page473.cells4730,Page473.cells4731,Page473.cells4732,Page473.cells4733,Page473.cells4734,Page473.cells4735,Page473.cells4736,Page473.cells4737,Page473.cells4738,Page473.cells4739]

noncomputable def total473 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2509938233)),(.ofNat (nat_lit 2509970244)),true⟩,⟨(.ofNat (nat_lit 7265597893)),(.ofNat (nat_lit 7265629905)),true⟩,⟨(.ofNat (nat_lit 72414868952204)),(.ofNat (nat_lit 72414868984214)),true⟩,⟨(.ofNat (nat_lit 26190577171736)),(.ofNat (nat_lit 26190577203748)),true⟩,⟨(.ofNat (nat_lit 5749412277441)),(.ofNat (nat_lit 5749412309452)),true⟩,⟨(.ofNat (nat_lit 9960697251122)),(.ofNat (nat_lit 9960697283132)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 859072117904186)),(.ofNat (nat_lit 859072118500410)),true⟩,⟨(.ofNat (nat_lit 310693640570324)),(.ofNat (nat_lit 310693640833598)),true⟩,⟨(.ofNat (nat_lit 68321779356769)),(.ofNat (nat_lit 68321779445178)),true⟩,⟨(.ofNat (nat_lit 116235565598388)),(.ofNat (nat_lit 116235565721237)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 8870387)),(.ofNat (nat_lit 8902397)),true⟩,⟨(.ofNat (nat_lit 22971598)),(.ofNat (nat_lit 23003608)),true⟩,⟨(.ofNat (nat_lit 29800091953)),(.ofNat (nat_lit 29800123963)),true⟩,⟨(.ofNat (nat_lit 13967086250)),(.ofNat (nat_lit 13967118260)),true⟩,⟨(.ofNat (nat_lit 3257140300)),(.ofNat (nat_lit 3257172310)),true⟩,⟨(.ofNat (nat_lit 6256236437)),(.ofNat (nat_lit 6256268447)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 279530783708)),(.ofNat (nat_lit 279530815856)),true⟩,⟨(.ofNat (nat_lit 124390106044)),(.ofNat (nat_lit 124390138117)),true⟩,⟨(.ofNat (nat_lit 28414921851)),(.ofNat (nat_lit 28414953876)),true⟩,⟨(.ofNat (nat_lit 52702787650)),(.ofNat (nat_lit 52702819688)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 143108658077888675382)),(.ofNat (nat_lit 143108658077888678102)),true⟩⟩

theorem page473 : Span 4730 4740 list473 total473 :=
  ⟨.link (by decide +kernel) Page473.sums4730 <|
    .link (by decide +kernel) Page473.sums4731 <|
    .link (by decide +kernel) Page473.sums4732 <|
    .link (by decide +kernel) Page473.sums4733 <|
    .link (by decide +kernel) Page473.sums4734 <|
    .link (by decide +kernel) Page473.sums4735 <|
    .link (by decide +kernel) Page473.sums4736 <|
    .link (by decide +kernel) Page473.sums4737 <|
    .link (by decide +kernel) Page473.sums4738 <|
    .link (by decide +kernel) Page473.sums4739 <| .nil 4740,
    by decide +kernel⟩

noncomputable def list477 : List Wide := [Page477.cells4770,Page477.cells4771,Page477.cells4772,Page477.cells4773,Page477.cells4774,Page477.cells4775,Page477.cells4776,Page477.cells4777,Page477.cells4778,Page477.cells4779]

noncomputable def total477 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2441073237)),(.ofNat (nat_lit 2441105248)),true⟩,⟨(.ofNat (nat_lit 7145410517)),(.ofNat (nat_lit 7145442529)),true⟩,⟨(.ofNat (nat_lit 95745882714512)),(.ofNat (nat_lit 95745882746522)),true⟩,⟨(.ofNat (nat_lit 34574635860125)),(.ofNat (nat_lit 34574635892138)),true⟩,⟨(.ofNat (nat_lit 7473759959724)),(.ofNat (nat_lit 7473759991735)),true⟩,⟨(.ofNat (nat_lit 13066848606076)),(.ofNat (nat_lit 13066848638087)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1212625124883612)),(.ofNat (nat_lit 1212625125752998)),true⟩,⟨(.ofNat (nat_lit 437208205905561)),(.ofNat (nat_lit 437208206275542)),true⟩,⟨(.ofNat (nat_lit 94962772808214)),(.ofNat (nat_lit 94962772921252)),true⟩,⟨(.ofNat (nat_lit 162640462513318)),(.ofNat (nat_lit 162640462676805)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 27226897)),(.ofNat (nat_lit 27258908)),true⟩,⟨(.ofNat (nat_lit 70555225)),(.ofNat (nat_lit 70587235)),true⟩,⟨(.ofNat (nat_lit 178435758559)),(.ofNat (nat_lit 178435790569)),true⟩,⟨(.ofNat (nat_lit 83114558595)),(.ofNat (nat_lit 83114590605)),true⟩,⟨(.ofNat (nat_lit 17336205383)),(.ofNat (nat_lit 17336237394)),true⟩,⟨(.ofNat (nat_lit 35542689237)),(.ofNat (nat_lit 35542721247)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1985512539991)),(.ofNat (nat_lit 1985512573521)),true⟩,⟨(.ofNat (nat_lit 883483666203)),(.ofNat (nat_lit 883483698898)),true⟩,⟨(.ofNat (nat_lit 179252949330)),(.ofNat (nat_lit 179252981477)),true⟩,⟨(.ofNat (nat_lit 358964788925)),(.ofNat (nat_lit 358964821213)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 116556478747830503745)),(.ofNat (nat_lit 116556478747830506466)),true⟩⟩

theorem page477 : Span 4770 4780 list477 total477 :=
  ⟨.link (by decide +kernel) Page477.sums4770 <|
    .link (by decide +kernel) Page477.sums4771 <|
    .link (by decide +kernel) Page477.sums4772 <|
    .link (by decide +kernel) Page477.sums4773 <|
    .link (by decide +kernel) Page477.sums4774 <|
    .link (by decide +kernel) Page477.sums4775 <|
    .link (by decide +kernel) Page477.sums4776 <|
    .link (by decide +kernel) Page477.sums4777 <|
    .link (by decide +kernel) Page477.sums4778 <|
    .link (by decide +kernel) Page477.sums4779 <| .nil 4780,
    by decide +kernel⟩

noncomputable def list481 : List Wide := [Page481.cells4810,Page481.cells4811,Page481.cells4812,Page481.cells4813,Page481.cells4814,Page481.cells4815,Page481.cells4816,Page481.cells4817,Page481.cells4818,Page481.cells4819]

noncomputable def total481 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 2767519699)),(.ofNat (nat_lit 2767551712)),true⟩,⟨(.ofNat (nat_lit 8167102160)),(.ofNat (nat_lit 8167134172)),true⟩,⟨(.ofNat (nat_lit 146750350530147)),(.ofNat (nat_lit 146750350562158)),true⟩,⟨(.ofNat (nat_lit 52732453125497)),(.ofNat (nat_lit 52732453157511)),true⟩,⟨(.ofNat (nat_lit 11381294941733)),(.ofNat (nat_lit 11381294973744)),true⟩,⟨(.ofNat (nat_lit 19725517397134)),(.ofNat (nat_lit 19725517429147)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 1979583967636752)),(.ofNat (nat_lit 1979583969105274)),true⟩,⟨(.ofNat (nat_lit 709453054014745)),(.ofNat (nat_lit 709453054616291)),true⟩,⟨(.ofNat (nat_lit 153673994330589)),(.ofNat (nat_lit 153673994497575)),true⟩,⟨(.ofNat (nat_lit 261595041308002)),(.ofNat (nat_lit 261595041558845)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 80007444)),(.ofNat (nat_lit 80039454)),true⟩,⟨(.ofNat (nat_lit 207499997)),(.ofNat (nat_lit 207532007)),true⟩,⟨(.ofNat (nat_lit 955804308226)),(.ofNat (nat_lit 955804340236)),true⟩,⟨(.ofNat (nat_lit 423193849418)),(.ofNat (nat_lit 423193881428)),true⟩,⟨(.ofNat (nat_lit 87444948763)),(.ofNat (nat_lit 87444980774)),true⟩,⟨(.ofNat (nat_lit 165890892494)),(.ofNat (nat_lit 165890924505)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.negSucc (nat_lit 16009)),(.ofNat (nat_lit 16010)),true⟩,⟨(.ofNat (nat_lit 11502466821429)),(.ofNat (nat_lit 11502466863281)),true⟩,⟨(.ofNat (nat_lit 4880461039822)),(.ofNat (nat_lit 4880461076025)),true⟩,⟨(.ofNat (nat_lit 973823653986)),(.ofNat (nat_lit 973823686822)),true⟩,⟨(.ofNat (nat_lit 1821472057373)),(.ofNat (nat_lit 1821472090932)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 112525755000177362229)),(.ofNat (nat_lit 112525755000177364950)),true⟩⟩

theorem page481 : Span 4810 4820 list481 total481 :=
  ⟨.link (by decide +kernel) Page481.sums4810 <|
    .link (by decide +kernel) Page481.sums4811 <|
    .link (by decide +kernel) Page481.sums4812 <|
    .link (by decide +kernel) Page481.sums4813 <|
    .link (by decide +kernel) Page481.sums4814 <|
    .link (by decide +kernel) Page481.sums4815 <|
    .link (by decide +kernel) Page481.sums4816 <|
    .link (by decide +kernel) Page481.sums4817 <|
    .link (by decide +kernel) Page481.sums4818 <|
    .link (by decide +kernel) Page481.sums4819 <| .nil 4820,
    by decide +kernel⟩

noncomputable def list517 : List Wide := [Page517.cells5161,Page517.cells5162,Page517.cells5163,Page517.cells5164,Page517.cells5165,Page517.cells5166,Page517.cells5167,Page517.cells5168,Page517.cells5169,Page517.cells5170]

noncomputable def total517 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 303843781)),(.ofNat (nat_lit 303859791)),true⟩,⟨(.ofNat (nat_lit 965035833)),(.ofNat (nat_lit 965051843)),true⟩,⟨(.ofNat (nat_lit 37280730670840)),(.ofNat (nat_lit 37280730686851)),true⟩,⟨(.ofNat (nat_lit 13425286490870)),(.ofNat (nat_lit 13425286506881)),true⟩,⟨(.ofNat (nat_lit 2832859658143)),(.ofNat (nat_lit 2832859674155)),true⟩,⟨(.ofNat (nat_lit 5059859084029)),(.ofNat (nat_lit 5059859100039)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 575160028102081)),(.ofNat (nat_lit 575160028556362)),true⟩,⟨(.ofNat (nat_lit 206148218756302)),(.ofNat (nat_lit 206148218943182)),true⟩,⟨(.ofNat (nat_lit 43944540577877)),(.ofNat (nat_lit 43944540633475)),true⟩,⟨(.ofNat (nat_lit 76343679771164)),(.ofNat (nat_lit 76343679852602)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 295878)),(.ofNat (nat_lit 311888)),true⟩,⟨(.ofNat (nat_lit 848395)),(.ofNat (nat_lit 864405)),true⟩,⟨(.ofNat (nat_lit 8983835575)),(.ofNat (nat_lit 8983851585)),true⟩,⟨(.ofNat (nat_lit 4711815002)),(.ofNat (nat_lit 4711831012)),true⟩,⟨(.ofNat (nat_lit 769652022)),(.ofNat (nat_lit 769668032)),true⟩,⟨(.ofNat (nat_lit 2149724614)),(.ofNat (nat_lit 2149740624)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 123191870074)),(.ofNat (nat_lit 123191886172)),true⟩,⟨(.ofNat (nat_lit 62455837157)),(.ofNat (nat_lit 62455853216)),true⟩,⟨(.ofNat (nat_lit 9962332254)),(.ofNat (nat_lit 9962348270)),true⟩,⟨(.ofNat (nat_lit 27545081386)),(.ofNat (nat_lit 27545097415)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 56756950783084906970)),(.ofNat (nat_lit 56756950783084908333)),true⟩⟩

theorem page517 : Span 5161 5171 list517 total517 :=
  ⟨.link (by decide +kernel) Page517.sums5161 <|
    .link (by decide +kernel) Page517.sums5162 <|
    .link (by decide +kernel) Page517.sums5163 <|
    .link (by decide +kernel) Page517.sums5164 <|
    .link (by decide +kernel) Page517.sums5165 <|
    .link (by decide +kernel) Page517.sums5166 <|
    .link (by decide +kernel) Page517.sums5167 <|
    .link (by decide +kernel) Page517.sums5168 <|
    .link (by decide +kernel) Page517.sums5169 <|
    .link (by decide +kernel) Page517.sums5170 <| .nil 5171,
    by decide +kernel⟩

noncomputable def list685 : List Wide := [Page685.cells6841,Page685.cells6842,Page685.cells6843,Page685.cells6844,Page685.cells6845,Page685.cells6846,Page685.cells6847,Page685.cells6848,Page685.cells6849,Page685.cells6850]

noncomputable def total685 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 608311)),(.ofNat (nat_lit 624321)),true⟩,⟨(.ofNat (nat_lit 2473892)),(.ofNat (nat_lit 2489902)),true⟩,⟨(.ofNat (nat_lit 14190380325127)),(.ofNat (nat_lit 14190380341137)),true⟩,⟨(.ofNat (nat_lit 4877944902397)),(.ofNat (nat_lit 4877944918407)),true⟩,⟨(.ofNat (nat_lit 1037059717669)),(.ofNat (nat_lit 1037059733679)),true⟩,⟨(.ofNat (nat_lit 1733281400361)),(.ofNat (nat_lit 1733281416371)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 398075309815928)),(.ofNat (nat_lit 398075310263570)),true⟩,⟨(.ofNat (nat_lit 137345430744727)),(.ofNat (nat_lit 137345430914709)),true⟩,⟨(.ofNat (nat_lit 29248917624586)),(.ofNat (nat_lit 29248917674480)),true⟩,⟨(.ofNat (nat_lit 48797702002384)),(.ofNat (nat_lit 48797702073969)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 624)),(.ofNat (nat_lit 16634)),true⟩,⟨(.ofNat (nat_lit 20631)),(.ofNat (nat_lit 36641)),true⟩,⟨(.ofNat (nat_lit 24127827593)),(.ofNat (nat_lit 24127843603)),true⟩,⟨(.ofNat (nat_lit 7142224772)),(.ofNat (nat_lit 7142240783)),true⟩,⟨(.ofNat (nat_lit 1604396125)),(.ofNat (nat_lit 1604412136)),true⟩,⟨(.ofNat (nat_lit 2116535388)),(.ofNat (nat_lit 2116551398)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.negSucc (nat_lit 8009)),(.ofNat (nat_lit 8010)),true⟩,⟨(.ofNat (nat_lit 544376946159)),(.ofNat (nat_lit 544376963240)),true⟩,⟨(.ofNat (nat_lit 153348517710)),(.ofNat (nat_lit 153348534015)),true⟩,⟨(.ofNat (nat_lit 32695558770)),(.ofNat (nat_lit 32695574842)),true⟩,⟨(.ofNat (nat_lit 43170451785)),(.ofNat (nat_lit 43170467877)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 5922581806955836902)),(.ofNat (nat_lit 5922581806955838269)),true⟩⟩

theorem page685 : Span 6841 6851 list685 total685 :=
  ⟨.link (by decide +kernel) Page685.sums6841 <|
    .link (by decide +kernel) Page685.sums6842 <|
    .link (by decide +kernel) Page685.sums6843 <|
    .link (by decide +kernel) Page685.sums6844 <|
    .link (by decide +kernel) Page685.sums6845 <|
    .link (by decide +kernel) Page685.sums6846 <|
    .link (by decide +kernel) Page685.sums6847 <|
    .link (by decide +kernel) Page685.sums6848 <|
    .link (by decide +kernel) Page685.sums6849 <|
    .link (by decide +kernel) Page685.sums6850 <| .nil 6851,
    by decide +kernel⟩

end Domino.Motif.Bind.Spans
